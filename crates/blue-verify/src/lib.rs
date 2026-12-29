//! Z3-Backed Formal Verification (`blue verify`) & Adversarial L1 Crash-Subsumption Prover (`D4` & `D7`).
//!
//! Invokes `z3` (`Z3_BIN`, `PATH`, or Homebrew fallback) with deterministic `(set-option :rlimit 500000)`
//! step budgets (zero wall-clock non-determinism!) to:
//! 1. Prove `verify` state invariants & UTXO value conservation across arbitrary unbounded `Int` & `Bytes32` inputs.
//! 2. Prove **Adversarial L1 Crash-Subsumption**: erases an explicit runtime type/pair check `(assert (is_pair X))`
//!    ONLY when Z3 proves `UNSAT` on the query:
//!    `exists untrusted_solution: GuardTraps(solution) != BodyTraps(solution)`
//!    (eliminating Rue's `unchecked_cast::<EscrowLineage>(lineage)` unsound escape hatch at 0 on-chain bytes!).

use serde::{Deserialize, Serialize};
use std::io::Write;
use std::process::{Command, Stdio};

/// Deterministic Z3 resource-step cap ensuring 100% cross-machine reproducibility (Decision D7).
pub const DEFAULT_Z3_RLIMIT: u64 = 500_000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifyOutcome {
    Proven { obligation: String },
    Counterexample { obligation: String, model: String },
    Unknown { obligation: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtSort {
    Int,
    Bool,
    /// Tag modeling CLVM runtime value shape (`AtomNil`, `AtomBytes(len)`, `Pair(fst, rst)`).
    ClvmVal,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtExpr {
    Var(String),
    IntLit(i128),
    BoolLit(bool),
    Add(Box<SmtExpr>, Box<SmtExpr>),
    Sub(Box<SmtExpr>, Box<SmtExpr>),
    Mul(Box<SmtExpr>, Box<SmtExpr>),
    Eq(Box<SmtExpr>, Box<SmtExpr>),
    Ne(Box<SmtExpr>, Box<SmtExpr>),
    Gt(Box<SmtExpr>, Box<SmtExpr>),
    Ge(Box<SmtExpr>, Box<SmtExpr>),
    Lt(Box<SmtExpr>, Box<SmtExpr>),
    Le(Box<SmtExpr>, Box<SmtExpr>),
    And(Vec<SmtExpr>),
    Or(Vec<SmtExpr>),
    Not(Box<SmtExpr>),
    Implies(Box<SmtExpr>, Box<SmtExpr>),
    Ite(Box<SmtExpr>, Box<SmtExpr>, Box<SmtExpr>),
    /// CLVM shape predicates for crash-subsumption modeling
    IsPair(Box<SmtExpr>),
    IsNil(Box<SmtExpr>),
    IsBytes32(Box<SmtExpr>),
    Fst(Box<SmtExpr>),
    Rst(Box<SmtExpr>),
}

impl SmtExpr {
    pub fn to_smtlib2(&self) -> String {
        match self {
            Self::Var(name) => sanitize_ident(name),
            Self::IntLit(v) => {
                if *v < 0 {
                    format!("(- {})", -v)
                } else {
                    format!("{v}")
                }
            }
            Self::BoolLit(b) => format!("{b}"),
            Self::Add(a, b) => format!("(+ {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Sub(a, b) => format!("(- {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Mul(a, b) => format!("(* {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Eq(a, b) => format!("(= {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Ne(a, b) => format!("(not (= {} {}))", a.to_smtlib2(), b.to_smtlib2()),
            Self::Gt(a, b) => format!("(> {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Ge(a, b) => format!("(>= {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Lt(a, b) => format!("(< {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Le(a, b) => format!("(<= {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::And(items) if items.is_empty() => "true".to_string(),
            Self::And(items) => {
                let inner: Vec<String> = items.iter().map(Self::to_smtlib2).collect();
                format!("(and {})", inner.join(" "))
            }
            Self::Or(items) if items.is_empty() => "false".to_string(),
            Self::Or(items) => {
                let inner: Vec<String> = items.iter().map(Self::to_smtlib2).collect();
                format!("(or {})", inner.join(" "))
            }
            Self::Not(x) => format!("(not {})", x.to_smtlib2()),
            Self::Implies(a, b) => format!("(=> {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Ite(c, t, e) => {
                format!(
                    "(ite {} {} {})",
                    c.to_smtlib2(),
                    t.to_smtlib2(),
                    e.to_smtlib2()
                )
            }
            Self::IsPair(x) => format!("(is-ClvmPair {})", x.to_smtlib2()),
            Self::IsNil(x) => format!("(is-ClvmNil {})", x.to_smtlib2()),
            Self::IsBytes32(x) => format!(
                "(and (is-ClvmAtom {}) (= (atom-len {}) 32))",
                x.to_smtlib2(),
                x.to_smtlib2()
            ),
            Self::Fst(x) => format!("(pair-fst {})", x.to_smtlib2()),
            Self::Rst(x) => format!("(pair-rst {})", x.to_smtlib2()),
        }
    }
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Verification obligation submitted to Z3.
#[derive(Debug, Clone)]
pub struct ProofObligation {
    pub name: String,
    pub vars: Vec<(String, SmtSort)>,
    pub assumptions: Vec<SmtExpr>,
    pub goal: SmtExpr,
}

pub struct Z3Solver {
    binary_path: String,
    rlimit: u64,
}

impl Default for Z3Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Z3Solver {
    pub fn new() -> Self {
        let path = if let Ok(custom) = std::env::var("Z3_BIN") {
            if !custom.trim().is_empty() {
                custom
            } else if std::path::Path::new("/opt/homebrew/bin/z3").exists() {
                "/opt/homebrew/bin/z3".to_string()
            } else {
                "z3".to_string()
            }
        } else if std::path::Path::new("/opt/homebrew/bin/z3").exists() {
            "/opt/homebrew/bin/z3".to_string()
        } else {
            "z3".to_string()
        };
        Self {
            binary_path: path,
            rlimit: DEFAULT_Z3_RLIMIT,
        }
    }

    pub fn with_rlimit(mut self, rlimit: u64) -> Self {
        self.rlimit = rlimit;
        self
    }

    /// Build SMT-LIB2 script including inductive algebraic datatype `ClvmVal` for L1 S-expression proofs.
    pub fn build_smtlib2_query(&self, ob: &ProofObligation) -> String {
        let mut script = String::new();
        script.push_str(&format!("(set-option :rlimit {})\n", self.rlimit));
        script.push_str("(set-option :produce-models true)\n");

        let needs_clvm_dt = ob.vars.iter().any(|(_, s)| *s == SmtSort::ClvmVal);
        if needs_clvm_dt {
            script.push_str(
                "(declare-datatypes ((ClvmVal 0)) (((ClvmNil) (ClvmAtom (atom-len Int) (atom-int Int)) (ClvmPair (pair-fst ClvmVal) (pair-rst ClvmVal)))))\n",
            );
        }

        for (name, sort) in &ob.vars {
            let s_str = match sort {
                SmtSort::Int => "Int",
                SmtSort::Bool => "Bool",
                SmtSort::ClvmVal => "ClvmVal",
            };
            script.push_str(&format!(
                "(declare-const {} {s_str})\n",
                sanitize_ident(name)
            ));
        }

        for assume in &ob.assumptions {
            script.push_str(&format!("(assert {})\n", assume.to_smtlib2()));
        }

        // Refutation proof: assert `NOT(goal)`. `unsat` => `goal` holds universally!
        script.push_str(&format!("(assert (not {}))\n", ob.goal.to_smtlib2()));
        script.push_str("(check-sat)\n");
        script
    }

    pub fn verify(&self, ob: &ProofObligation) -> VerifyOutcome {
        let query = self.build_smtlib2_query(ob);
        let first_pass = match self.run_raw(&query) {
            Ok(out) => out,
            Err(err) => {
                return VerifyOutcome::Unknown {
                    obligation: ob.name.clone(),
                    reason: err,
                };
            }
        };

        let status = first_pass.lines().next().unwrap_or("").trim();
        match status {
            "unsat" => VerifyOutcome::Proven {
                obligation: ob.name.clone(),
            },
            "sat" => {
                // Re-run with `(get-model)` to give actionable counterexample shrinking!
                let model_query = format!("{query}(get-model)\n");
                let full = self.run_raw(&model_query).unwrap_or(first_pass);
                let model = full
                    .lines()
                    .skip(1)
                    .collect::<Vec<_>>()
                    .join("\n")
                    .trim()
                    .to_string();
                VerifyOutcome::Counterexample {
                    obligation: ob.name.clone(),
                    model,
                }
            }
            other => VerifyOutcome::Unknown {
                obligation: ob.name.clone(),
                reason: format!("Z3 returned '{other}' within rlimit {}", self.rlimit),
            },
        }
    }

    /// Adversarial L1 Crash-Subsumption Prover (Decision D4):
    /// Given a type-narrowing guard `is_pair(var)` (or custom `guard_holds`) and the predicate
    /// `downstream_does_not_trap` characterizing inputs on which the guarded body succeeds in CLVM
    /// without faulting (e.g. `(f var)` requires `is_pair(var)` and `coinid(a, b, amt)` requires
    /// `is_bytes32(a) && is_bytes32(b) && amt >= 0`), prove that ANY malicious L1 S-expression
    /// failing `guard_holds` ALREADY faults unconditionally inside the body (`downstream_does_not_trap ==> guard_holds`).
    ///
    /// When Z3 returns `Proven`, erasing the explicit `(i (l var) ... (x))` guard is 100% observationally
    /// equivalent across ALL possible untrusted L1 S-expression solutions!
    pub fn prove_crash_subsumption(
        &self,
        name: impl Into<String>,
        vars: Vec<(String, SmtSort)>,
        guard_holds: SmtExpr,
        downstream_does_not_trap: SmtExpr,
    ) -> VerifyOutcome {
        let ob = ProofObligation {
            name: name.into(),
            vars,
            assumptions: Vec::new(),
            goal: SmtExpr::Implies(Box::new(downstream_does_not_trap), Box::new(guard_holds)),
        };
        self.verify(&ob)
    }

    fn run_raw(&self, smtlib2: &str) -> Result<String, String> {
        let mut child = Command::new(&self.binary_path)
            .arg("-in")
            .arg("-smt2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("failed to launch Z3 at '{}': {e}", self.binary_path))?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(smtlib2.as_bytes())
                .map_err(|e| format!("failed writing query to Z3 stdin: {e}"))?;
        }

        let output = child
            .wait_with_output()
            .map_err(|e| format!("failed waiting on Z3: {e}"))?;
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_z3_proves_dao_escrow_lineage_crash_subsumption_without_unchecked_cast() {
        // Models `dao_escrow.rue` `parent_check`:
        // Guard we want to erase safely: `is_pair(lineage)` on `lineage: EscrowLineage | nil`
        // Downstream body evaluates:
        //   `lin.parent_parent_id` = `(f lineage)`  (CLVM faults unless `is_pair(lineage)`)
        //   `lin.my_outer_ph` = `(f (r lineage))`   (CLVM faults unless `is_pair(rst(lineage))`)
        //   `coinid(parent_parent_id, my_outer_ph, amt)` (CLVM faults unless both are 32-byte atoms!)
        let solver = Z3Solver::new();
        let lineage = SmtExpr::Var("lineage".into());
        let guard_holds = SmtExpr::IsPair(Box::new(lineage.clone()));

        let downstream_does_not_trap = SmtExpr::And(vec![
            SmtExpr::IsPair(Box::new(lineage.clone())),
            SmtExpr::IsPair(Box::new(SmtExpr::Rst(Box::new(lineage.clone())))),
            SmtExpr::IsBytes32(Box::new(SmtExpr::Fst(Box::new(lineage.clone())))),
            SmtExpr::IsBytes32(Box::new(SmtExpr::Fst(Box::new(SmtExpr::Rst(Box::new(
                lineage,
            )))))),
        ]);

        let res = solver.prove_crash_subsumption(
            "dao_escrow::parent_check::lineage_is_pair",
            vec![("lineage".into(), SmtSort::ClvmVal)],
            guard_holds,
            downstream_does_not_trap,
        );

        assert_eq!(
            res,
            VerifyOutcome::Proven {
                obligation: "dao_escrow::parent_check::lineage_is_pair".into()
            }
        );
    }

    #[test]
    fn test_z3_rejects_unsound_guard_erasure_when_body_ignores_field() {
        // Adversarial test: suppose a buggy helper checked `assert lineage is EscrowLineage`
        // and then returned `[AssertMyAmount(my_amount)]` WITHOUT dereferencing `lineage`!
        // Erasing `(l lineage)` would allow an attacker to pass `lineage = nil`!
        // Verify Z3 catches the counterexample (`lineage = ClvmNil`) and blocks guard erasure!
        let solver = Z3Solver::new();
        let lineage = SmtExpr::Var("lineage".into());
        let guard_holds = SmtExpr::IsPair(Box::new(lineage));
        let downstream_does_not_trap = SmtExpr::BoolLit(true);

        let res = solver.prove_crash_subsumption(
            "unsound_unused_lineage_guard",
            vec![("lineage".into(), SmtSort::ClvmVal)],
            guard_holds,
            downstream_does_not_trap,
        );

        assert!(
            matches!(res, VerifyOutcome::Counterexample { .. }),
            "Expected Z3 to catch unsound guard erasure with counterexample, got {res:?}"
        );
    }

    #[test]
    fn test_z3_proves_vault_payout_conservation_invariant() {
        // Prove `dao_vault_payout` invariant:
        // Given `total >= 0` and `change == my_amount - total` and `change >= 0`,
        // total value emitted (`total + (change != 0 ? change : 0)`) == `my_amount`!
        let solver = Z3Solver::new();
        let my_amount = SmtExpr::Var("my_amount".into());
        let total = SmtExpr::Var("total".into());
        let change = SmtExpr::Var("change".into());

        let emitted = SmtExpr::Add(
            Box::new(total.clone()),
            Box::new(SmtExpr::Ite(
                Box::new(SmtExpr::Ne(
                    Box::new(change.clone()),
                    Box::new(SmtExpr::IntLit(0)),
                )),
                Box::new(change.clone()),
                Box::new(SmtExpr::IntLit(0)),
            )),
        );

        let ob = ProofObligation {
            name: "dao_vault_payout::no_value_skimming".into(),
            vars: vec![
                ("my_amount".into(), SmtSort::Int),
                ("total".into(), SmtSort::Int),
                ("change".into(), SmtSort::Int),
            ],
            assumptions: vec![
                SmtExpr::Ge(Box::new(total.clone()), Box::new(SmtExpr::IntLit(0))),
                SmtExpr::Eq(
                    Box::new(change.clone()),
                    Box::new(SmtExpr::Sub(Box::new(my_amount.clone()), Box::new(total))),
                ),
                SmtExpr::Ge(Box::new(change), Box::new(SmtExpr::IntLit(0))),
            ],
            goal: SmtExpr::Eq(Box::new(emitted), Box::new(my_amount)),
        };

        assert_eq!(
            solver.verify(&ob),
            VerifyOutcome::Proven {
                obligation: "dao_vault_payout::no_value_skimming".into()
            }
        );
    }
}
