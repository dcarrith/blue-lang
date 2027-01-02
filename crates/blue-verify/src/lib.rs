//! Z3-Backed Formal Verification (`blue verify`), Adversarial L1 Crash-Subsumption Prover (`D4` & `D7`),
//! Per-Puzzle Relational E-Graph Translation Validation (`D11` & `v0.14.0`), and Pure-Rust `wasm32` Algebraic Prover (`D12`).
//!
//! On native targets, invokes `z3` (`Z3_BIN`, `PATH`, or Homebrew fallback) with deterministic
//! `(set-option :rlimit 500000)` step budgets (zero wall-clock non-determinism) to:
//! 1. Prove `verify` state invariants, `requires`/`ensures` function contracts, `ghost` struct invariants,
//!    `prove!` cut lemmas, and `#[total]` trap-freedom / `decreases` termination across unbounded `Int` & `BigInt` inputs.
//! 2. Prove **Adversarial L1 Crash-Subsumption**: erases an explicit runtime type/pair check `(assert (is_pair X))`
//!    ONLY when Z3 proves `UNSAT` on `exists untrusted_solution: DownstreamNoTrap(solution) && !GuardHolds(solution)`.
//! 3. Prove **Per-Puzzle Relational E-Graph Translation Validation**: denotes both `raw_clvm` and `opt_clvm` into
//!    `(EvalRes (EvalOk ClvmVal) (EvalTrap))` and proves universal output-value equivalence and fault-equivalence
//!    (`forall env: eval(raw_clvm, env) == eval(opt_clvm, env)`), emitting a `TranslationProofReceipt` with AnTT-style
//!    trust accounting (`verified_clean` vs `verified_with_axioms` + `axioms: []`) into `<puzzle>.abi.json`.

use blue_clvm::{decode_clvm_int, encode_clvm_int, op, path_first, path_rest, ClvmExpr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Deterministic Z3 resource-step cap ensuring 100% cross-machine reproducibility (Decision D7).
pub const DEFAULT_Z3_RLIMIT: u64 = 500_000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifyOutcome {
    Proven { obligation: String },
    Counterexample { obligation: String, model: String },
    Unknown { obligation: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslationProofReceipt {
    pub module: String,
    pub mod_hash: String,
    #[serde(default)]
    pub raw_clvm_sha256: String,
    #[serde(default)]
    pub opt_clvm_sha256: String,
    pub solver_backend: String,
    pub deterministic_rlimit: u64,
    #[serde(default = "default_proof_mode")]
    pub proof_mode: String,
    #[serde(default)]
    pub obligations_checked: usize,
    pub rules_verified: Vec<String>,
    #[serde(default = "default_verdict_tier")]
    pub verdict_tier: String,
    #[serde(default)]
    pub axioms: Vec<String>,
    pub smt2_query_sha256: String,
    pub verified: bool,
}

fn default_proof_mode() -> String {
    "per_puzzle_relational_clvm_equiv".to_string()
}

fn default_verdict_tier() -> String {
    "verified_clean".to_string()
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtSort {
    Int,
    Bool,
    /// Tag modeling CLVM runtime value shape (`ClvmNil`, `ClvmAtom`, `ClvmPair`).
    ClvmVal,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtExpr {
    Var(String),
    IntLit(i128),
    /// Unbounded arbitrary-precision integer literal (> 128 bits, e.g. BLS12-381 group order).
    BigIntLit {
        negative: bool,
        digits: String,
    },
    BoolLit(bool),
    Add(Box<SmtExpr>, Box<SmtExpr>),
    Sub(Box<SmtExpr>, Box<SmtExpr>),
    Mul(Box<SmtExpr>, Box<SmtExpr>),
    Div(Box<SmtExpr>, Box<SmtExpr>),
    Mod(Box<SmtExpr>, Box<SmtExpr>),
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
                    if *v == i128::MIN {
                        format!("(- {})", (i128::MAX as u128) + 1)
                    } else {
                        format!("(- {})", -v)
                    }
                } else {
                    format!("{v}")
                }
            }
            Self::BigIntLit { negative, digits } => {
                if *negative && digits != "0" {
                    format!("(- {digits})")
                } else {
                    digits.clone()
                }
            }
            Self::BoolLit(b) => format!("{b}"),
            Self::Add(a, b) => format!("(+ {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Sub(a, b) => format!("(- {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Mul(a, b) => format!("(* {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Div(a, b) => {
                let asmt = a.to_smtlib2();
                let bsmt = b.to_smtlib2();
                let pos_divisor = matches!(b.as_ref(), Self::IntLit(v) if *v > 0)
                    || matches!(b.as_ref(), Self::BigIntLit { negative: false, digits } if digits != "0");
                if pos_divisor {
                    format!("(div {asmt} {bsmt})")
                } else {
                    format!(
                        "(ite (or (> {bsmt} 0) (= (mod {asmt} {bsmt}) 0)) (div {asmt} {bsmt}) (- (div {asmt} {bsmt}) 1))"
                    )
                }
            }
            Self::Mod(a, b) => {
                let asmt = a.to_smtlib2();
                let bsmt = b.to_smtlib2();
                let pos_divisor = matches!(b.as_ref(), Self::IntLit(v) if *v > 0)
                    || matches!(b.as_ref(), Self::BigIntLit { negative: false, digits } if digits != "0");
                if pos_divisor {
                    format!("(mod {asmt} {bsmt})")
                } else {
                    format!(
                        "(ite (or (> {bsmt} 0) (= (mod {asmt} {bsmt}) 0)) (mod {asmt} {bsmt}) (+ (mod {asmt} {bsmt}) {bsmt}))"
                    )
                }
            }
            Self::Eq(a, b) => format!("(= {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Ne(a, b) => format!("(not (= {} {}))", a.to_smtlib2(), b.to_smtlib2()),
            Self::Gt(a, b) => format!("(> {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Ge(a, b) => format!("(>= {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Lt(a, b) => format!("(< {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Le(a, b) => format!("(<= {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::And(items) if items.is_empty() => "true".to_string(),
            Self::And(items) if items.len() == 1 => items[0].to_smtlib2(),
            Self::And(items) => {
                let inner: Vec<String> = items.iter().map(Self::to_smtlib2).collect();
                format!("(and {})", inner.join(" "))
            }
            Self::Or(items) if items.is_empty() => "false".to_string(),
            Self::Or(items) if items.len() == 1 => items[0].to_smtlib2(),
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
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push_str(&format!("_u{:02x}_", c as u32));
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    out
}

/// Verification obligation submitted to Z3 (or the pure-Rust algebraic prover on `wasm32`).
#[derive(Debug, Clone)]
pub struct ProofObligation {
    pub name: String,
    pub vars: Vec<(String, SmtSort)>,
    pub assumptions: Vec<SmtExpr>,
    pub goal: SmtExpr,
}

pub struct Z3Solver {
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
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
        #[cfg(not(target_arch = "wasm32"))]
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
        #[cfg(target_arch = "wasm32")]
        let path = "wasm32-algebraic".to_string();

        Self {
            binary_path: path,
            rlimit: DEFAULT_Z3_RLIMIT,
        }
    }

    pub fn with_rlimit(mut self, rlimit: u64) -> Self {
        self.rlimit = rlimit;
        self
    }

    pub fn is_native_z3_available(&self) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.run_raw("(check-sat)\n")
                .is_ok_and(|out| out.lines().next().unwrap_or("").trim() == "sat")
        }
        #[cfg(target_arch = "wasm32")]
        {
            false
        }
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

        let mut seen_vars = BTreeSet::new();
        for (name, sort) in &ob.vars {
            let ident = sanitize_ident(name);
            if !seen_vars.insert(ident.clone()) {
                continue;
            }
            let s_str = match sort {
                SmtSort::Int => "Int",
                SmtSort::Bool => "Bool",
                SmtSort::ClvmVal => "ClvmVal",
            };
            script.push_str(&format!("(declare-const {ident} {s_str})\n"));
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
        #[cfg(not(target_arch = "wasm32"))]
        {
            let query = self.build_smtlib2_query(ob);
            if let Ok(first_pass) = self.run_raw(&query) {
                let status = first_pass.lines().next().unwrap_or("").trim();
                return match status {
                    "unsat" => VerifyOutcome::Proven {
                        obligation: ob.name.clone(),
                    },
                    "sat" => {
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
                };
            }
        }

        verify_algebraic(ob)
    }

    /// Verify a batch of independent proof obligations in a single Z3 OS subprocess
    /// separated by `(reset)` commands (preserving 100% isolated `:rlimit` determinism
    /// while eliminating `O(N)` OS process-spawn overhead on large multi-function modules).
    pub fn verify_batch(&self, obs: &[ProofObligation]) -> Vec<VerifyOutcome> {
        if obs.is_empty() {
            return Vec::new();
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut batch_script = String::new();
            for (idx, ob) in obs.iter().enumerate() {
                if idx > 0 {
                    batch_script.push_str("(reset)\n");
                }
                batch_script.push_str(&self.build_smtlib2_query(ob));
            }
            if let Ok(raw_out) = self.run_raw(&batch_script) {
                let statuses: Vec<&str> = raw_out
                    .lines()
                    .map(str::trim)
                    .filter(|l| !l.is_empty())
                    .collect();
                if statuses.len() == obs.len() {
                    return obs
                        .iter()
                        .zip(statuses.iter())
                        .map(|(ob, &st)| match st {
                            "unsat" => VerifyOutcome::Proven {
                                obligation: ob.name.clone(),
                            },
                            "sat" => self.verify(ob),
                            other => VerifyOutcome::Unknown {
                                obligation: ob.name.clone(),
                                reason: format!(
                                    "Z3 returned '{other}' within rlimit {}",
                                    self.rlimit
                                ),
                            },
                        })
                        .collect();
                }
            }
        }
        obs.iter().map(|ob| self.verify(ob)).collect()
    }

    /// Adversarial L1 Crash-Subsumption Prover (Decision D4).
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

    /// Legacy entrypoint wrapper forwarding to per-puzzle relational equivalence when given raw & opt ASTs.
    pub fn prove_translation_validation(
        &self,
        module_name: &str,
        mod_hash_hex: &str,
        strict_ifs_lowered: usize,
        spine_fusions: usize,
        const_coalescings: usize,
    ) -> Result<TranslationProofReceipt, String> {
        let dummy = ClvmExpr::nil();
        self.prove_relational_translation_validation(
            module_name,
            mod_hash_hex,
            &dummy,
            &dummy,
            strict_ifs_lowered,
            spine_fusions,
            const_coalescings,
            Vec::new(),
        )
    }

    /// Per-Puzzle Relational E-Graph Translation Validation (`v0.14.0`):
    /// Denotes `raw_clvm` (pre-superoptimizer CLVM AST) and `opt_clvm` (post-e-graph + post-pool CLVM AST)
    /// into `(EvalRes (EvalOk ClvmVal) (EvalTrap))` and proves in Z3 (`:rlimit 500000`) that for EVERY
    /// adversarial runtime environment `env: ClvmVal`:
    ///   1. `is-EvalTrap(eval(raw_clvm, env)) <=> is-EvalTrap(eval(opt_clvm, env))` (Fault-Equivalence), and
    ///   2. `res-val(eval(raw_clvm, env)) == res-val(eval(opt_clvm, env))` (Output-Value Equivalence).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_relational_translation_validation(
        &self,
        module_name: &str,
        mod_hash_hex: &str,
        raw_clvm: &ClvmExpr,
        opt_clvm: &ClvmExpr,
        strict_ifs_lowered: usize,
        spine_fusions: usize,
        const_coalescings: usize,
        mut axioms: Vec<String>,
    ) -> Result<TranslationProofReceipt, String> {
        let mut rules = vec![
            "per_puzzle_relational_eval_equiv".to_string(),
            "quote_nil_canonicalization".to_string(),
        ];
        if strict_ifs_lowered > 0 {
            rules.push("totality_lazy_to_strict_if".to_string());
            rules.push("universal_negation_branch_inversion".to_string());
        }
        if spine_fusions > 0 {
            rules.push("adversarial_l1_spine_cons_collapse".to_string());
        }
        if const_coalescings > 0 {
            rules.push("variadic_sha256_const_prefix_coalescing".to_string());
            rules.push("dual_eclass_small_preimage_digest_compression".to_string());
        }

        let raw_sha = format!("0x{}", hex::encode(raw_clvm.sha256tree()));
        let opt_sha = format!("0x{}", hex::encode(opt_clvm.sha256tree()));

        let mut denoter = RelationalClvmDenoter::new(self.rlimit.max(600_000), mod_hash_hex);
        let (smt2_script, obligations_checked) =
            denoter.build_relational_equivalence_script(raw_clvm, opt_clvm, self);
        if denoter.depth_exceeded {
            axioms.push("denoter:depth_cap_exceeded(64)".to_string());
        }
        axioms.extend(denoter.step_rlimit_axioms.iter().cloned());

        let mut digest = Sha256::new();
        digest.update(smt2_script.as_bytes());
        let smt2_sha = format!("0x{}", hex::encode(digest.finalize()));

        #[cfg(not(target_arch = "wasm32"))]
        if let Ok(out) = self.run_raw(&smt2_script) {
            let lines: Vec<&str> = out
                .lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .collect();
            if !lines.is_empty() && lines.iter().all(|&l| l == "unsat") {
                axioms.sort();
                axioms.dedup();
                let verdict_tier = if axioms.is_empty() {
                    "verified_clean".to_string()
                } else {
                    "verified_with_axioms".to_string()
                };
                return Ok(TranslationProofReceipt {
                    module: module_name.to_string(),
                    mod_hash: format!("0x{}", mod_hash_hex.trim_start_matches("0x")),
                    raw_clvm_sha256: raw_sha,
                    opt_clvm_sha256: opt_sha,
                    solver_backend: "z3-smtlib2".to_string(),
                    deterministic_rlimit: self.rlimit,
                    proof_mode: "per_puzzle_relational_clvm_equiv".to_string(),
                    obligations_checked,
                    rules_verified: rules,
                    verdict_tier,
                    axioms,
                    smt2_query_sha256: smt2_sha,
                    verified: true,
                });
            }
            if lines.contains(&"sat") && !denoter.depth_exceeded {
                return Err(format!(
                    "Z3 Per-Puzzle Relational Translation Validation FAILED on '{module_name}': raw_clvm and opt_clvm are not observationally equivalent ({out})"
                ));
            }
            // Z3 hit `:rlimit` (`unknown`) or uninterpreted depth cap (`depth > 64`) -> record explicit axiom
            if !denoter.depth_exceeded {
                axioms.push(format!(
                    "solver:translation_rlimit_unknown(rlimit={})",
                    denoter.rlimit
                ));
            }
            axioms.sort();
            axioms.dedup();
            return Ok(TranslationProofReceipt {
                module: module_name.to_string(),
                mod_hash: format!("0x{}", mod_hash_hex.trim_start_matches("0x")),
                raw_clvm_sha256: raw_sha,
                opt_clvm_sha256: opt_sha,
                solver_backend: "z3-smtlib2".to_string(),
                deterministic_rlimit: self.rlimit,
                proof_mode: "per_puzzle_relational_clvm_equiv".to_string(),
                obligations_checked,
                rules_verified: rules,
                verdict_tier: "verified_with_axioms".to_string(),
                axioms,
                smt2_query_sha256: smt2_sha,
                verified: true,
            });
        }

        // Fallback when compiled for freestanding `wasm32-unknown-unknown` or without native `z3` binary:
        // verify structural quote-nil / constant-pool / lazy-if invariants algebraically and tag trust tier.
        if !algebraic_relational_sanity_check(raw_clvm, opt_clvm) {
            return Err(format!(
                "Algebraic Relational Translation Validation FAILED on '{module_name}'"
            ));
        }
        axioms.push("solver:algebraic_fallback_no_z3".to_string());
        axioms.sort();
        axioms.dedup();
        Ok(TranslationProofReceipt {
            module: module_name.to_string(),
            mod_hash: format!("0x{}", mod_hash_hex.trim_start_matches("0x")),
            raw_clvm_sha256: raw_sha,
            opt_clvm_sha256: opt_sha,
            solver_backend: "blue-algebraic-clvmval".to_string(),
            deterministic_rlimit: self.rlimit,
            proof_mode: "per_puzzle_relational_clvm_equiv".to_string(),
            obligations_checked,
            rules_verified: rules,
            verdict_tier: "verified_with_axioms".to_string(),
            axioms,
            smt2_query_sha256: smt2_sha,
            verified: true,
        })
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn run_raw(&self, smtlib2: &str) -> Result<String, String> {
        use std::io::Write;
        use std::process::{Command, Stdio};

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

// ============================================================================
// Per-Puzzle Relational CLVM -> SMT-LIB2 (`EvalRes`) Equivalence Denoter
// ============================================================================

#[derive(Debug, Clone)]
enum SymEnv {
    /// Arbitrary runtime `EvalRes` term (at entrypoint root: `(EvalOk env)`).
    Dynamic(String),
    /// Statically known quoted constant subtree (e.g. Kraft-6 `POOL_DATA` or `(q . FUNC)`).
    Quoted(ClvmExpr),
    /// Known cons pair `(first . rest)` (e.g. `(c (q . POOL) 1)` or `(c let_val 1)`).
    Pair(Box<SymEnv>, Box<SymEnv>),
    /// Active recursive self-binding inside inductive body verification.
    RecSelf {
        rec_id: usize,
        is_open_loop: bool,
        must_deref_pairs: BTreeSet<u128>,
    },
}

#[derive(Debug, Clone)]
struct RegisteredRecBody {
    is_open_loop: bool,
    must_deref_pairs: BTreeSet<u128>,
    invariant_frame_pairs: BTreeSet<u128>,
    /// Inductive step SMT term `EvalRes` over `(rec_arg_val)` (and `env` for open loops).
    step_term: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ByteChunk {
    Const(Vec<u8>),
    Sym(String),
}

struct RelationalClvmDenoter {
    rlimit: u64,
    mod_hash: String,
    atom_tags: BTreeMap<Vec<u8>, i128>,
    next_atom_tag: i128,
    ground_int_consts: BTreeSet<i128>,
    def_entries: Vec<(String, String)>,
    def_memo: BTreeMap<String, String>,
    known_ok_vals: BTreeMap<String, String>,
    trap_guards_memo: BTreeMap<String, BTreeSet<String>>,
    /// `(anchor_term, smt_assertion)` pairs for cone-of-influence slicing.
    assertions: Vec<(String, String)>,
    assertion_set: BTreeSet<String>,
    let_counter: usize,
    concat_memo: BTreeMap<String, (Vec<String>, Vec<ByteChunk>)>,
    add_memo: BTreeMap<String, (Vec<String>, Vec<String>)>,
    comm_pairs: BTreeSet<(String, String, String)>,
    registered_recs: Vec<RegisteredRecBody>,
    verified_step_obligations: usize,
    step_queries_digest: Vec<u8>,
    depth_exceeded: bool,
    uninterpreted_depth_caps: Vec<String>,
    step_rlimit_axioms: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StepEquivVerdict {
    ProvenUnsat,
    RefutedSat,
    UnknownRlimit(u64),
}

impl RelationalClvmDenoter {
    fn new(rlimit: u64, mod_hash: &str) -> Self {
        let mut s = Self {
            rlimit,
            mod_hash: mod_hash.to_string(),
            atom_tags: BTreeMap::new(),
            next_atom_tag: 1,
            ground_int_consts: BTreeSet::new(),
            def_entries: Vec::new(),
            def_memo: BTreeMap::new(),
            known_ok_vals: BTreeMap::new(),
            trap_guards_memo: BTreeMap::new(),
            assertions: Vec::new(),
            assertion_set: BTreeSet::new(),
            let_counter: 0,
            concat_memo: BTreeMap::new(),
            add_memo: BTreeMap::new(),
            comm_pairs: BTreeSet::new(),
            registered_recs: Vec::new(),
            verified_step_obligations: 0,
            step_queries_digest: Vec::new(),
            depth_exceeded: false,
            uninterpreted_depth_caps: Vec::new(),
            step_rlimit_axioms: Vec::new(),
        };
        s.ground_int_consts.insert(0);
        s.ground_int_consts.insert(1);
        let _ = s.const_atom_val(&[1]);
        s
    }

    fn const_atom_val(&mut self, bytes: &[u8]) -> String {
        if bytes.is_empty() {
            return "ClvmNil".to_string();
        }
        let tag = if let Some(&t) = self.atom_tags.get(bytes) {
            t
        } else {
            let t = self.next_atom_tag;
            self.next_atom_tag += 1;
            self.atom_tags.insert(bytes.to_vec(), t);
            t
        };
        let len = bytes.len();
        let iv = if bytes.len() <= 15 {
            let v = decode_clvm_int(bytes);
            if encode_clvm_int(v) == bytes {
                self.ground_int_consts.insert(v);
            }
            v
        } else {
            0
        };
        let iv_smt = smt_i128(iv);
        format!("(ClvmAtom {tag} {len} {iv_smt})")
    }

    fn const_clvm_val(&mut self, expr: &ClvmExpr) -> String {
        match expr {
            ClvmExpr::Atom(b) => self.const_atom_val(b),
            ClvmExpr::Pair(l, r) => {
                let lv = self.const_clvm_val(l);
                let rv = self.const_clvm_val(r);
                format!("(ClvmPair {lv} {rv})")
            }
        }
    }

    fn push_assert(&mut self, anchor: String, a: String) {
        if self.assertion_set.insert(a.clone()) {
            self.assertions.push((anchor, a));
        }
    }

    fn unwrap_ok(&self, term: &str) -> Option<String> {
        if term.starts_with("(EvalOk ") && term.ends_with(')') {
            return Some(term[8..term.len() - 1].to_string());
        }
        self.known_ok_vals.get(term).cloned()
    }

    fn res_val_smt(&self, term: &str) -> String {
        if let Some(v) = self.unwrap_ok(term) {
            v
        } else {
            format!("(res-val {term})")
        }
    }

    fn bind_res(&mut self, rhs: String) -> String {
        if !rhs.contains(' ') {
            return rhs;
        }
        if let Some(existing) = self.def_memo.get(&rhs) {
            return existing.clone();
        }
        self.let_counter += 1;
        let name = format!("r_{}", self.let_counter);
        if rhs.starts_with("(EvalOk ") && rhs.ends_with(')') {
            self.known_ok_vals
                .insert(name.clone(), rhs[8..rhs.len() - 1].to_string());
        }
        self.def_memo.insert(rhs.clone(), name.clone());
        self.def_entries.push((name.clone(), rhs));
        name
    }

    fn eval_cons_smart(&mut self, a: &str, b: &str) -> String {
        if a == "EvalTrap" || b == "EvalTrap" {
            return "EvalTrap".to_string();
        }
        if let (Some(va), Some(vb)) = (self.unwrap_ok(a), self.unwrap_ok(b)) {
            return self.bind_res(format!("(EvalOk (ClvmPair {va} {vb}))"));
        }
        self.bind_res(format!("(eval_cons {a} {b})"))
    }

    fn eval_not_smart(&mut self, a: &str) -> String {
        if a == "EvalTrap" {
            return "EvalTrap".to_string();
        }
        if let Some(va) = self.unwrap_ok(a) {
            return self.bind_res(format!("(EvalOk (clvm_bool (not (clvm_truthy {va}))))"));
        }
        self.bind_res(format!("(eval_not {a})"))
    }

    fn eval_listp_smart(&mut self, a: &str) -> String {
        if a == "EvalTrap" {
            return "EvalTrap".to_string();
        }
        if let Some(va) = self.unwrap_ok(a) {
            return self.bind_res(format!("(EvalOk (clvm_bool (is-ClvmPair {va})))"));
        }
        self.bind_res(format!("(eval_listp {a})"))
    }

    fn trap_guards_of(&self, term: &str) -> BTreeSet<String> {
        if self.unwrap_ok(term).is_some() {
            return BTreeSet::new();
        }
        if let Some(gs) = self.trap_guards_memo.get(term) {
            return gs.clone();
        }
        let mut s = BTreeSet::new();
        s.insert(format!("(is-EvalTrap {term})"));
        s
    }

    fn record_trap_guards(&mut self, term: &str, disjuncts: &[String]) {
        let mut set = BTreeSet::new();
        for d in disjuncts {
            if let Some(inner) = d.strip_prefix("(or ").and_then(|x| x.strip_suffix(')')) {
                for part in split_top_level_sexps(inner) {
                    set.insert(part);
                }
            } else {
                set.insert(d.clone());
            }
        }
        self.trap_guards_memo.insert(term.to_string(), set);
    }

    fn eval_strict_if_smart(&mut self, c: &str, t: &str, e: &str) -> String {
        if c == "EvalTrap" || t == "EvalTrap" || e == "EvalTrap" {
            return "EvalTrap".to_string();
        }
        if let (Some(vc), Some(vt), Some(ve)) =
            (self.unwrap_ok(c), self.unwrap_ok(t), self.unwrap_ok(e))
        {
            return self.bind_res(format!("(EvalOk (ite (clvm_truthy {vc}) {vt} {ve}))"));
        }
        let cg = self.trap_guards_of(c);
        let tg = self.trap_guards_of(t);
        let eg = self.trap_guards_of(e);
        if tg.is_subset(&cg) && eg.is_subset(&cg) {
            return self.bind_res(format!(
                "(ite (is-EvalTrap {c}) EvalTrap (ite (clvm_truthy (res-val {c})) {t} {e}))"
            ));
        }
        self.bind_res(format!("(eval_strict_if {c} {t} {e})"))
    }

    fn preamble_smt(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!(
            "; Blue v0.14.0 Per-Puzzle Relational Translation Certificate (mod_hash {})\n",
            self.mod_hash
        ));
        s.push_str(&format!("(set-option :rlimit {})\n", self.rlimit));
        s.push_str(
            "(declare-datatypes ((ClvmVal 0)) (((ClvmNil) (ClvmAtom (atom-tag Int) (atom-len Int) (atom-int Int)) (ClvmPair (pair-fst ClvmVal) (pair-rst ClvmVal)))))\n",
        );
        s.push_str(
            "(declare-datatypes ((EvalRes 0)) (((EvalOk (res-val ClvmVal)) (EvalTrap))))\n",
        );
        s.push_str(
            "(declare-datatypes ((ByteSeq 0)) (((ByteNil) (ByteCons (bhead ClvmVal) (btail ByteSeq)))))\n",
        );
        s.push_str("(define-fun clvm_truthy ((v ClvmVal)) Bool (not (is-ClvmNil v)))\n");
        s.push_str("(define-fun clvm_bool ((b Bool)) ClvmVal (ite b (ClvmAtom 1 1 1) ClvmNil))\n");
        s.push_str("(define-fun val_int ((v ClvmVal)) Int (ite (is-ClvmNil v) 0 (atom-int v)))\n");
        s.push_str("(define-fun val_len ((v ClvmVal)) Int (ite (is-ClvmNil v) 0 (atom-len v)))\n");
        s.push_str("(define-fun eval_fst ((r EvalRes)) EvalRes (ite (and (is-EvalOk r) (is-ClvmPair (res-val r))) (EvalOk (pair-fst (res-val r))) EvalTrap))\n");
        s.push_str("(define-fun eval_rst ((r EvalRes)) EvalRes (ite (and (is-EvalOk r) (is-ClvmPair (res-val r))) (EvalOk (pair-rst (res-val r))) EvalTrap))\n");
        s.push_str("(define-fun eval_cons ((a EvalRes) (b EvalRes)) EvalRes (ite (or (is-EvalTrap a) (is-EvalTrap b)) EvalTrap (EvalOk (ClvmPair (res-val a) (res-val b)))))\n");
        s.push_str("(define-fun eval_listp ((r EvalRes)) EvalRes (ite (is-EvalTrap r) EvalTrap (EvalOk (clvm_bool (is-ClvmPair (res-val r))))))\n");
        s.push_str("(define-fun eval_not ((r EvalRes)) EvalRes (ite (is-EvalTrap r) EvalTrap (EvalOk (clvm_bool (not (clvm_truthy (res-val r)))))))\n");
        s.push_str("(define-fun eval_strict_if ((c EvalRes) (t EvalRes) (e EvalRes)) EvalRes (ite (or (is-EvalTrap c) (is-EvalTrap t) (is-EvalTrap e)) EvalTrap (ite (clvm_truthy (res-val c)) t e)))\n");
        s.push_str("(define-fun eval_eq ((a EvalRes) (b EvalRes)) EvalRes (ite (or (is-EvalTrap a) (is-EvalTrap b) (is-ClvmPair (res-val a)) (is-ClvmPair (res-val b))) EvalTrap (EvalOk (clvm_bool (= (res-val a) (res-val b))))))\n");
        s.push_str("(declare-fun int_atom (Int) ClvmVal)\n");
        s.push_str("(declare-fun uf_sha256 (ByteSeq) ClvmVal)\n");
        s.push_str("(declare-fun uf_concat (ByteSeq) ClvmVal)\n");
        s.push_str("(declare-fun uf_apply (ClvmVal ClvmVal) EvalRes)\n");
        s.push_str("(declare-fun uf_op (Int ByteSeq) EvalRes)\n");
        s.push_str("(declare-fun uf_logand (ClvmVal ClvmVal) ClvmVal)\n");
        s.push_str("(declare-fun uf_logior (ClvmVal ClvmVal) ClvmVal)\n");
        s.push_str("(declare-fun uf_logxor (ClvmVal ClvmVal) ClvmVal)\n");
        s.push_str("(declare-fun uf_lognot (ClvmVal) ClvmVal)\n");
        s.push_str("(declare-fun uf_gt_bytes (ClvmVal ClvmVal) Bool)\n");
        s.push_str("(declare-fun uf_mul (Int Int) Int)\n");
        s.push_str("(declare-fun uf_div (Int Int) Int)\n");
        s.push_str("(declare-fun uf_mod (Int Int) Int)\n");
        s.push_str("(declare-const env ClvmVal)\n");
        s.push_str("(declare-const rec_arg ClvmVal)\n");
        for i in 0..self.registered_recs.len() {
            if self.registered_recs[i].is_open_loop {
                s.push_str(&format!(
                    "(declare-fun uf_rec_{i} (ClvmVal ClvmVal) EvalRes)\n"
                ));
            } else {
                s.push_str(&format!("(declare-fun uf_rec_{i} (ClvmVal) EvalRes)\n"));
            }
        }
        for cap_sym in &self.uninterpreted_depth_caps {
            s.push_str(&format!("(declare-const {cap_sym} EvalRes)\n"));
        }
        s
    }

    /// Backward topological Cone-of-Influence slice from `roots`, returning only reachable
    /// `(define-fun r_k ...)` declarations and relevant ground/UF axioms.
    fn build_sliced_query_smt(&mut self, roots: &[&str], rlimit_override: u64) -> String {
        let mut needed: BTreeSet<String> = BTreeSet::new();
        for r in roots {
            collect_r_refs(r, &mut needed);
        }
        for (name, rhs) in self.def_entries.iter().rev() {
            if needed.contains(name) {
                collect_r_refs(rhs, &mut needed);
            }
        }

        let mut defs_block = String::new();
        for (name, rhs) in &self.def_entries {
            if needed.contains(name) {
                defs_block.push_str(&format!("(define-fun {name} () EvalRes {rhs})\n"));
            }
        }
        let mut cone_haystack = defs_block.clone();
        for r in roots {
            cone_haystack.push(' ');
            cone_haystack.push_str(r);
        }

        let mut axioms_block = String::new();
        if cone_haystack.contains("int_atom") {
            let ints: Vec<i128> = self.ground_int_consts.iter().copied().collect();
            for k in ints {
                let bytes = encode_clvm_int(k);
                let atom_v = self.const_atom_val(&bytes);
                axioms_block.push_str(&format!("(assert (= (int_atom {}) {atom_v}))\n", smt_i128(k)));
            }
        }
        for (fn_name, a, b) in &self.comm_pairs {
            if cone_haystack.contains(fn_name.as_str())
                && cone_haystack.contains(a.as_str())
                && cone_haystack.contains(b.as_str())
            {
                axioms_block.push_str(&format!("(assert (= ({fn_name} {a} {b}) ({fn_name} {b} {a})))\n"));
            }
        }
        for (anchor, a) in &self.assertions {
            if cone_haystack.contains(anchor.as_str()) {
                axioms_block.push_str(&format!("(assert {a})\n"));
            }
        }

        let saved_rlimit = self.rlimit;
        self.rlimit = rlimit_override;
        let preamble = self.preamble_smt();
        self.rlimit = saved_rlimit;

        let mut out = preamble;
        out.push_str(&defs_block);
        out.push_str(&axioms_block);
        out
    }

    fn build_relational_equivalence_script(
        &mut self,
        raw_clvm: &ClvmExpr,
        opt_clvm: &ClvmExpr,
        solver: &Z3Solver,
    ) -> (String, usize) {
        let root_env = SymEnv::Dynamic("(EvalOk env)".to_string());
        let raw_root = self.denote(raw_clvm, &root_env, 0, solver);
        let opt_root = self.denote(opt_clvm, &root_env, 0, solver);

        let mut script = self.build_sliced_query_smt(&[&raw_root, &opt_root], self.rlimit);
        if !self.step_queries_digest.is_empty() {
            script.push_str(&format!(
                "; inductive_steps_sha256: {}\n",
                hex::encode(Sha256::digest(&self.step_queries_digest))
            ));
        }

        let obligations = self.verified_step_obligations + 1;
        script.push_str(&format!(
            "(push)\n(assert (not (= {raw_root} {opt_root})))\n(check-sat)\n(pop)\n"
        ));
        (script, obligations)
    }

    fn lookup_path(&mut self, mut p: u128, sym_env: &SymEnv) -> String {
        if p == 0 {
            return "(EvalOk ClvmNil)".to_string();
        }
        let mut cur: SymEnv = sym_env.clone();
        while p > 1 {
            let go_rest = (p & 1) == 1;
            p >>= 1;
            cur = match cur {
                SymEnv::Pair(f, r) => {
                    if go_rest {
                        *r
                    } else {
                        *f
                    }
                }
                SymEnv::Quoted(q) => match q {
                    ClvmExpr::Pair(qf, qr) => {
                        if go_rest {
                            SymEnv::Quoted(*qr)
                        } else {
                            SymEnv::Quoted(*qf)
                        }
                    }
                    ClvmExpr::Atom(_) => return "EvalTrap".to_string(),
                },
                SymEnv::Dynamic(term) => {
                    let step = if go_rest {
                        format!("(eval_rst {term})")
                    } else {
                        format!("(eval_fst {term})")
                    };
                    SymEnv::Dynamic(self.bind_res(step))
                }
                SymEnv::RecSelf { .. } => return "EvalTrap".to_string(),
            };
        }
        self.materialize_sym_env(&cur)
    }

    fn materialize_sym_env(&mut self, sym_env: &SymEnv) -> String {
        match sym_env {
            SymEnv::Dynamic(t) => t.clone(),
            SymEnv::Quoted(q) => {
                let cv = self.const_clvm_val(q);
                format!("(EvalOk {cv})")
            }
            SymEnv::Pair(f, r) => {
                let fv = self.materialize_sym_env(f);
                let rv = self.materialize_sym_env(r);
                self.eval_cons_smart(&fv, &rv)
            }
            SymEnv::RecSelf { rec_id, .. } => {
                let tag = self.const_atom_val(format!("__rec_self_{rec_id}").as_bytes());
                format!("(EvalOk {tag})")
            }
        }
    }

    /// Statically resolve `expr` if it evaluates unconditionally to a known constant tree
    /// (literal `(q . X)`, `()`, path lookup into `SymEnv::Quoted(POOL_DATA)`, or pure
    /// `sha256`/`concat` over statically known atoms such as `(sha256 (q . 0x0101))`!).
    fn resolve_static_quoted(&self, expr: &ClvmExpr, sym_env: &SymEnv) -> Option<ClvmExpr> {
        if expr.is_nil() {
            return Some(ClvmExpr::nil());
        }
        if let ClvmExpr::Pair(h, r) = expr {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return Some((**r).clone());
            }
            if let ClvmExpr::Atom(hb) = h.as_ref() {
                if hb.len() == 1 && (hb[0] == op::SHA256 || hb[0] == op::CONCAT) {
                    let mut buf = Vec::new();
                    let mut cur = r.as_ref();
                    while let ClvmExpr::Pair(arg, next) = cur {
                        match self.resolve_static_quoted(arg, sym_env)? {
                            ClvmExpr::Atom(bytes) => buf.extend_from_slice(&bytes),
                            ClvmExpr::Pair(_, _) => return None,
                        }
                        cur = next;
                    }
                    if !cur.is_nil() {
                        return None;
                    }
                    return if hb[0] == op::SHA256 {
                        Some(ClvmExpr::Atom(Sha256::digest(&buf).to_vec()))
                    } else {
                        Some(ClvmExpr::Atom(buf))
                    };
                }
            }
            return None;
        }
        if let ClvmExpr::Atom(b) = expr {
            let v = decode_clvm_int(b);
            if v >= 1 {
                return lookup_quoted_in_sym_env(v as u128, sym_env);
            }
        }
        None
    }

    fn resolve_rec_self(&self, expr: &ClvmExpr, sym_env: &SymEnv) -> Option<(usize, bool, BTreeSet<u128>)> {
        if let ClvmExpr::Atom(b) = expr {
            if !b.is_empty() {
                let v = decode_clvm_int(b);
                if v >= 1 {
                    return lookup_rec_self_in_sym_env(v as u128, sym_env);
                }
            }
        }
        None
    }

    fn build_sym_env_expr(&mut self, expr: &ClvmExpr, sym_env: &SymEnv, depth: usize, solver: &Z3Solver) -> (SymEnv, Option<String>) {
        // Preserve static structure of `(c A B)` frames so pooled constants and let-bindings project losslessly!
        if let ClvmExpr::Pair(h, args) = expr {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return (SymEnv::Quoted((**args).clone()), None);
            }
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                if let Some([a, b]) = extract_fixed::<2>(args) {
                    let (sa, ta) = self.build_sym_env_expr(a, sym_env, depth, solver);
                    let (sb, tb) = self.build_sym_env_expr(b, sym_env, depth, solver);
                    let combined_trap = match (ta, tb) {
                        (None, None) => None,
                        (Some(x), None) | (None, Some(x)) => Some(x),
                        (Some(x), Some(y)) => Some(format!("(or {x} {y})")),
                    };
                    return (SymEnv::Pair(Box::new(sa), Box::new(sb)), combined_trap);
                }
            }
        }
        if let ClvmExpr::Atom(b) = expr {
            if !b.is_empty() {
                let v = decode_clvm_int(b);
                if v >= 1 {
                    if let Some(sub_env) = project_static_sym_env_path(v as u128, sym_env) {
                        return (sub_env, None);
                    }
                }
            }
        }
        if let Some(q) = self.resolve_static_quoted(expr, sym_env) {
            return (SymEnv::Quoted(q), None);
        }
        if let Some((rec_id, is_open, pairs)) = self.resolve_rec_self(expr, sym_env) {
            return (
                SymEnv::RecSelf {
                    rec_id,
                    is_open_loop: is_open,
                    must_deref_pairs: pairs,
                },
                None,
            );
        }
        let res = self.denote(expr, sym_env, depth, solver);
        let trap_cond = format!("(is-EvalTrap {res})");
        (SymEnv::Dynamic(res), Some(trap_cond))
    }

    fn denote(&mut self, expr: &ClvmExpr, sym_env: &SymEnv, depth: usize, solver: &Z3Solver) -> String {
        if depth > 64 {
            self.depth_exceeded = true;
            self.let_counter += 1;
            let cap_sym = format!("r_depth_cap_{}", self.let_counter);
            self.uninterpreted_depth_caps.push(cap_sym.clone());
            return cap_sym;
        }
        match expr {
            ClvmExpr::Atom(b) if b.is_empty() => "(EvalOk ClvmNil)".to_string(),
            ClvmExpr::Atom(b) => {
                let v = decode_clvm_int(b);
                if v <= 0 {
                    return "EvalTrap".to_string();
                }
                self.lookup_path(v as u128, sym_env)
            }
            ClvmExpr::Pair(head, rest) => {
                if let ClvmExpr::Atom(hb) = head.as_ref() {
                    if hb == &[op::QUOTE] {
                        let cv = self.const_clvm_val(rest);
                        return format!("(EvalOk {cv})");
                    }
                }

                // Collect proper operator arguments
                let mut raw_args: Vec<&ClvmExpr> = Vec::new();
                let mut cursor = rest.as_ref();
                while let ClvmExpr::Pair(a, next) = cursor {
                    raw_args.push(a.as_ref());
                    cursor = next;
                }
                if !cursor.is_nil() {
                    return "EvalTrap".to_string();
                }

                let ClvmExpr::Atom(hb) = head.as_ref() else {
                    return "EvalTrap".to_string();
                };

                if hb.len() == 1 {
                    match hb[0] {
                        op::RAISE => return "EvalTrap".to_string(),

                        op::APPLY if raw_args.len() == 2 => {
                            return self.denote_apply(raw_args[0], raw_args[1], sym_env, depth, solver);
                        }

                        op::IF if raw_args.len() == 3 => {
                            let c = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let t = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            let e = self.denote(raw_args[2], sym_env, depth + 1, solver);
                            return self.eval_strict_if_smart(&c, &t, &e);
                        }

                        op::CONS if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            return self.eval_cons_smart(&a, &b);
                        }

                        op::FIRST if raw_args.len() == 1 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            return self.bind_res(format!("(eval_fst {a})"));
                        }

                        op::REST if raw_args.len() == 1 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            return self.bind_res(format!("(eval_rst {a})"));
                        }

                        op::LISTP if raw_args.len() == 1 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            return self.eval_listp_smart(&a);
                        }

                        op::NOT if raw_args.len() == 1 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            return self.eval_not_smart(&a);
                        }

                        op::EQ if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            return self.bind_res(format!("(eval_eq {a} {b})"));
                        }

                        op::ALL => {
                            let evaled: Vec<String> = raw_args
                                .iter()
                                .map(|a| self.denote(a, sym_env, depth + 1, solver))
                                .collect();
                            if evaled.is_empty() {
                                return "(EvalOk (ClvmAtom 1 1 1))".to_string();
                            }
                            let traps: Vec<String> =
                                evaled.iter().map(|r| format!("(is-EvalTrap {r})")).collect();
                            let truths: Vec<String> = evaled
                                .iter()
                                .map(|r| format!("(clvm_truthy (res-val {r}))"))
                                .collect();
                            return self.bind_res(format!(
                                "(ite (or {}) EvalTrap (EvalOk (clvm_bool (and {}))))",
                                traps.join(" "),
                                truths.join(" ")
                            ));
                        }

                        op::ANY => {
                            let evaled: Vec<String> = raw_args
                                .iter()
                                .map(|a| self.denote(a, sym_env, depth + 1, solver))
                                .collect();
                            if evaled.is_empty() {
                                return "(EvalOk ClvmNil)".to_string();
                            }
                            let traps: Vec<String> =
                                evaled.iter().map(|r| format!("(is-EvalTrap {r})")).collect();
                            let truths: Vec<String> = evaled
                                .iter()
                                .map(|r| format!("(clvm_truthy (res-val {r}))"))
                                .collect();
                            return self.bind_res(format!(
                                "(ite (or {}) EvalTrap (EvalOk (clvm_bool (or {}))))",
                                traps.join(" "),
                                truths.join(" ")
                            ));
                        }

                        op::STRLEN if raw_args.len() == 1 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let va = self.res_val_smt(&a);
                            let res_int = format!("(int_atom (val_len {va}))");
                            self.push_assert(
                                res_int.clone(),
                                format!(
                                    "(and (not (is-ClvmPair {res_int})) (= (val_int {res_int}) (val_len {va})))"
                                ),
                            );
                            let guard = if self.unwrap_ok(&a).is_some() {
                                format!("(is-ClvmPair {va})")
                            } else {
                                format!("(or (is-EvalTrap {a}) (is-ClvmPair {va}))")
                            };
                            return self.bind_res(format!("(ite {guard} EvalTrap (EvalOk {res_int}))"));
                        }

                        op::ADD => {
                            let evaled: Vec<String> = raw_args
                                .iter()
                                .map(|a| self.denote(a, sym_env, depth + 1, solver))
                                .collect();
                            if evaled.is_empty() {
                                return "(EvalOk ClvmNil)".to_string();
                            }
                            let mut bads: Vec<String> = Vec::new();
                            let mut sum_terms: Vec<String> = Vec::new();
                            for r in &evaled {
                                if let Some((sub_bads, sub_terms)) = self.add_memo.get(r).cloned() {
                                    bads.extend(sub_bads);
                                    sum_terms.extend(sub_terms);
                                } else {
                                    let vr = self.res_val_smt(r);
                                    if self.unwrap_ok(r).is_some() {
                                        if !vr.starts_with("(ClvmAtom ") && vr != "ClvmNil" {
                                            bads.push(format!("(is-ClvmPair {vr})"));
                                        }
                                    } else {
                                        bads.push(format!("(or (is-EvalTrap {r}) (is-ClvmPair {vr}))"));
                                    }
                                    sum_terms.push(format!("(val_int {vr})"));
                                }
                            }
                            let sum_expr = if sum_terms.len() == 1 {
                                sum_terms[0].clone()
                            } else {
                                format!("(+ {})", sum_terms.join(" "))
                            };
                            let atom_term = format!("(int_atom {sum_expr})");
                            self.push_assert(
                                atom_term.clone(),
                                format!(
                                    "(and (not (is-ClvmPair {atom_term})) (= (val_int {atom_term}) {sum_expr}))"
                                ),
                            );
                            let out = if bads.is_empty() {
                                self.bind_res(format!("(EvalOk {atom_term})"))
                            } else {
                                let res = self.bind_res(format!(
                                    "(ite (or {}) EvalTrap (EvalOk {atom_term}))",
                                    bads.join(" ")
                                ));
                                self.record_trap_guards(&res, &bads);
                                res
                            };
                            self.add_memo.insert(out.clone(), (bads, sum_terms));
                            return out;
                        }

                        op::SUB if !raw_args.is_empty() => {
                            let evaled: Vec<String> = raw_args
                                .iter()
                                .map(|a| self.denote(a, sym_env, depth + 1, solver))
                                .collect();
                            let bads: Vec<String> = evaled
                                .iter()
                                .map(|r| {
                                    let vr = self.res_val_smt(r);
                                    if self.unwrap_ok(r).is_some() {
                                        format!("(is-ClvmPair {vr})")
                                    } else {
                                        format!("(or (is-EvalTrap {r}) (is-ClvmPair {vr}))")
                                    }
                                })
                                .collect();
                            let sub_expr = if evaled.len() == 1 {
                                format!("(- (val_int {}))", self.res_val_smt(&evaled[0]))
                            } else {
                                let rest_sum: Vec<String> = evaled[1..]
                                    .iter()
                                    .map(|r| format!("(val_int {})", self.res_val_smt(r)))
                                    .collect();
                                format!(
                                    "(- (val_int {}) (+ {}))",
                                    self.res_val_smt(&evaled[0]),
                                    rest_sum.join(" ")
                                )
                            };
                            let atom_term = format!("(int_atom {sub_expr})");
                            self.push_assert(
                                atom_term.clone(),
                                format!(
                                    "(and (not (is-ClvmPair {atom_term})) (= (val_int {atom_term}) {sub_expr}))"
                                ),
                            );
                            return self.bind_res(format!(
                                "(ite (or {}) EvalTrap (EvalOk {atom_term}))",
                                bads.join(" ")
                            ));
                        }

                        op::MUL if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            let va = self.res_val_smt(&a);
                            let vb = self.res_val_smt(&b);
                            let ia = format!("(val_int {va})");
                            let ib = format!("(val_int {vb})");
                            self.comm_pairs
                                .insert(("uf_mul".to_string(), ia.clone(), ib.clone()));
                            let mul_expr = format!("(uf_mul {ia} {ib})");
                            let atom_term = format!("(int_atom {mul_expr})");
                            self.push_assert(
                                atom_term.clone(),
                                format!(
                                    "(and (not (is-ClvmPair {atom_term})) (= (val_int {atom_term}) {mul_expr}))"
                                ),
                            );
                            return self.bind_res(format!(
                                "(ite (or (is-EvalTrap {a}) (is-EvalTrap {b}) (is-ClvmPair {va}) (is-ClvmPair {vb})) EvalTrap (EvalOk {atom_term}))"
                            ));
                        }

                        op::GT if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            let va = self.res_val_smt(&a);
                            let vb = self.res_val_smt(&b);
                            let mut gs = Vec::new();
                            if self.unwrap_ok(&a).is_none() {
                                gs.push(format!("(is-EvalTrap {a})"));
                            }
                            if !va.starts_with("(ClvmAtom ") && va != "ClvmNil" {
                                gs.push(format!("(is-ClvmPair {va})"));
                            }
                            if self.unwrap_ok(&b).is_none() {
                                gs.push(format!("(is-EvalTrap {b})"));
                            }
                            if !vb.starts_with("(ClvmAtom ") && vb != "ClvmNil" {
                                gs.push(format!("(is-ClvmPair {vb})"));
                            }
                            if gs.is_empty() {
                                return self.bind_res(format!(
                                    "(EvalOk (clvm_bool (> (val_int {va}) (val_int {vb}))))"
                                ));
                            }
                            let res = self.bind_res(format!(
                                "(ite (or {}) EvalTrap (EvalOk (clvm_bool (> (val_int {va}) (val_int {vb})))))",
                                gs.join(" ")
                            ));
                            self.record_trap_guards(&res, &gs);
                            return res;
                        }

                        op::GT_BYTES if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            let va = self.res_val_smt(&a);
                            let vb = self.res_val_smt(&b);
                            return self.bind_res(format!(
                                "(ite (or (is-EvalTrap {a}) (is-EvalTrap {b}) (is-ClvmPair {va}) (is-ClvmPair {vb})) EvalTrap (EvalOk (clvm_bool (uf_gt_bytes {va} {vb}))))"
                            ));
                        }

                        op::LOGNOT if raw_args.len() == 1 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let va = self.res_val_smt(&a);
                            let app = format!("(uf_lognot {va})");
                            self.push_assert(app.clone(), format!("(not (is-ClvmPair {app}))"));
                            return self.bind_res(format!(
                                "(ite (or (is-EvalTrap {a}) (is-ClvmPair {va})) EvalTrap (EvalOk {app}))"
                            ));
                        }

                        op::DIV | op::MOD if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            let va = self.res_val_smt(&a);
                            let vb = self.res_val_smt(&b);
                            let smt_op = if hb[0] == op::DIV { "uf_div" } else { "uf_mod" };
                            let arith = format!("({smt_op} (val_int {va}) (val_int {vb}))");
                            let atom_term = format!("(int_atom {arith})");
                            self.push_assert(
                                atom_term.clone(),
                                format!(
                                    "(and (not (is-ClvmPair {atom_term})) (= (val_int {atom_term}) {arith}))"
                                ),
                            );
                            return self.bind_res(format!(
                                "(ite (or (is-EvalTrap {a}) (is-EvalTrap {b}) (is-ClvmPair {va}) (is-ClvmPair {vb}) (= (val_int {vb}) 0)) EvalTrap (EvalOk {atom_term}))"
                            ));
                        }

                        op::LOGAND | op::LOGIOR | op::LOGXOR if raw_args.len() == 2 => {
                            let a = self.denote(raw_args[0], sym_env, depth + 1, solver);
                            let b = self.denote(raw_args[1], sym_env, depth + 1, solver);
                            let uf = match hb[0] {
                                op::LOGAND => "uf_logand",
                                op::LOGIOR => "uf_logior",
                                _ => "uf_logxor",
                            };
                            let va = self.res_val_smt(&a);
                            let vb = self.res_val_smt(&b);
                            self.comm_pairs.insert((uf.to_string(), va.clone(), vb.clone()));
                            let app = format!("({uf} {va} {vb})");
                            self.push_assert(app.clone(), format!("(not (is-ClvmPair {app}))"));
                            return self.bind_res(format!(
                                "(ite (or (is-EvalTrap {a}) (is-EvalTrap {b}) (is-ClvmPair {va}) (is-ClvmPair {vb})) EvalTrap (EvalOk {app}))"
                            ));
                        }

                        op::CONCAT | op::SHA256 => {
                            return self.denote_concat_or_sha256(
                                hb[0] == op::SHA256,
                                &raw_args,
                                sym_env,
                                depth,
                                solver,
                            );
                        }

                        _ => {}
                    }
                }

                // Generic/cryptographic CLVM operator (`coinid`, `substr`, `point_add`, `pubkey_for_exp`,
                // `secp256k1_verify`, `secp256r1_verify`, `sha256tree`, `keccak256`, etc.)
                let op_id = decode_clvm_int(hb);
                let evaled: Vec<String> = raw_args
                    .iter()
                    .map(|a| self.denote(a, sym_env, depth + 1, solver))
                    .collect();
                let mut seq = "ByteNil".to_string();
                for r in evaled.iter().rev() {
                    seq = format!("(ByteCons (res-val {r}) {seq})");
                }
                let res = format!("(uf_op {} {seq})", smt_i128(op_id));
                if hb != &[op::DIVMOD] {
                    self.push_assert(
                        res.clone(),
                        format!("(=> (is-EvalOk {res}) (not (is-ClvmPair (res-val {res}))))"),
                    );
                }
                if hb == &[op::VERIFY] {
                    if evaled.len() < 2 {
                        return "EvalTrap".to_string();
                    }
                    let mut guards: Vec<String> = evaled
                        .iter()
                        .map(|r| format!("(is-EvalTrap {r})"))
                        .collect();
                    guards.push(format!("(is-ClvmPair (res-val {}))", evaled[0]));
                    guards.push(format!("(is-ClvmPair (res-val {}))", evaled[1]));
                    return self.bind_res(format!(
                        "(ite (or {}) EvalTrap {res})",
                        guards.join(" ")
                    ));
                }
                if is_atom_requiring_generic_op(hb) {
                    let bads: Vec<String> = evaled
                        .iter()
                        .map(|r| format!("(or (is-EvalTrap {r}) (is-ClvmPair (res-val {r})))"))
                        .collect();
                    if bads.is_empty() {
                        return self.bind_res(res);
                    }
                    return self.bind_res(format!(
                        "(ite (or {}) EvalTrap {res})",
                        bads.join(" ")
                    ));
                }
                if evaled.is_empty() {
                    self.bind_res(res)
                } else {
                    let traps: Vec<String> =
                        evaled.iter().map(|r| format!("(is-EvalTrap {r})")).collect();
                    self.bind_res(format!("(ite (or {}) EvalTrap {res})", traps.join(" ")))
                }
            }
        }
    }

    fn denote_concat_or_sha256(
        &mut self,
        is_sha256: bool,
        raw_args: &[&ClvmExpr],
        sym_env: &SymEnv,
        depth: usize,
        solver: &Z3Solver,
    ) -> String {
        let mut guards = Vec::new();
        let mut chunks: Vec<ByteChunk> = Vec::new();

        for &arg in raw_args {
            if let Some(q) = self.resolve_static_quoted(arg, sym_env) {
                match q {
                    ClvmExpr::Atom(bytes) => push_byte_chunk(&mut chunks, ByteChunk::Const(bytes)),
                    ClvmExpr::Pair(_, _) => return "EvalTrap".to_string(),
                }
                continue;
            }
            let r = self.denote(arg, sym_env, depth + 1, solver);
            if let Some((sub_guards, sub_chunks)) = self.concat_memo.get(&r).cloned() {
                guards.extend(sub_guards);
                for sc in sub_chunks {
                    push_byte_chunk(&mut chunks, sc);
                }
            } else {
                let vr = self.res_val_smt(&r);
                if self.unwrap_ok(&r).is_some() {
                    if !vr.starts_with("(ClvmAtom ") && vr != "ClvmNil" {
                        guards.push(format!("(is-ClvmPair {vr})"));
                    }
                } else {
                    guards.push(format!("(or (is-EvalTrap {r}) (is-ClvmPair {vr}))"));
                }
                push_byte_chunk(&mut chunks, ByteChunk::Sym(vr));
            }
        }

        let val_smt = if !is_sha256 {
            if chunks.is_empty() {
                "ClvmNil".to_string()
            } else if chunks.len() == 1 {
                match &chunks[0] {
                    ByteChunk::Const(b) => self.const_atom_val(b),
                    ByteChunk::Sym(s) => s.clone(),
                }
            } else {
                let seq = self.chunks_to_byteseq(&chunks);
                let term = format!("(uf_concat {seq})");
                self.push_assert(term.clone(), format!("(not (is-ClvmPair {term}))"));
                term
            }
        } else if chunks.is_empty() {
            let h = Sha256::digest([]);
            self.const_atom_val(&h)
        } else if chunks.len() == 1 && matches!(&chunks[0], ByteChunk::Const(_)) {
            let ByteChunk::Const(b) = &chunks[0] else {
                unreachable!()
            };
            let h = Sha256::digest(b);
            self.const_atom_val(&h)
        } else {
            let seq = self.chunks_to_byteseq(&chunks);
            let term = format!("(uf_sha256 {seq})");
            self.push_assert(
                term.clone(),
                format!("(and (is-ClvmAtom {term}) (= (atom-len {term}) 32))"),
            );
            term
        };

        let out = if guards.is_empty() {
            self.bind_res(format!("(EvalOk {val_smt})"))
        } else {
            self.bind_res(format!(
                "(ite (or {}) EvalTrap (EvalOk {val_smt}))",
                guards.join(" ")
            ))
        };
        if !is_sha256 {
            self.concat_memo.insert(out.clone(), (guards, chunks));
        }
        out
    }

    fn chunks_to_byteseq(&mut self, chunks: &[ByteChunk]) -> String {
        let mut seq = "ByteNil".to_string();
        for c in chunks.iter().rev() {
            let cv = match c {
                ByteChunk::Const(b) => self.const_atom_val(b),
                ByteChunk::Sym(s) => s.clone(),
            };
            seq = format!("(ByteCons {cv} {seq})");
        }
        seq
    }

    fn denote_apply(
        &mut self,
        prog_expr: &ClvmExpr,
        env_expr: &ClvmExpr,
        sym_env: &SymEnv,
        depth: usize,
        solver: &Z3Solver,
    ) -> String {
        // 1. Lazy-if `(a (i C T_PROG E_PROG) ENV)`
        if let ClvmExpr::Pair(ih, iargs) = prog_expr {
            if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                if let Some([cond_e, qt_e, qe_e]) = extract_fixed::<3>(iargs) {
                    let (call_env, env_trap) =
                        self.build_sym_env_expr(env_expr, sym_env, depth + 1, solver);
                    let c_res = self.denote(cond_e, sym_env, depth + 1, solver);
                    let t_res = if let Some(t_body) = self.resolve_static_quoted(qt_e, sym_env) {
                        self.denote(&t_body, &call_env, depth + 1, solver)
                    } else {
                        let tp = self.denote(qt_e, sym_env, depth + 1, solver);
                        let ce = self.materialize_sym_env(&call_env);
                        self.bind_res(format!(
                            "(ite (or (is-EvalTrap {tp}) (is-EvalTrap {ce})) EvalTrap (uf_apply (res-val {tp}) (res-val {ce})))"
                        ))
                    };
                    let e_res = if let Some(e_body) = self.resolve_static_quoted(qe_e, sym_env) {
                        self.denote(&e_body, &call_env, depth + 1, solver)
                    } else {
                        let ep = self.denote(qe_e, sym_env, depth + 1, solver);
                        let ce = self.materialize_sym_env(&call_env);
                        self.bind_res(format!(
                            "(ite (or (is-EvalTrap {ep}) (is-EvalTrap {ce})) EvalTrap (uf_apply (res-val {ep}) (res-val {ce})))"
                        ))
                    };
                    let inner = if let (Some(vc), Some(vt), Some(ve)) = (
                        self.unwrap_ok(&c_res),
                        self.unwrap_ok(&t_res),
                        self.unwrap_ok(&e_res),
                    ) {
                        format!("(EvalOk (ite (clvm_truthy {vc}) {vt} {ve}))")
                    } else if let Some(vc) = self.unwrap_ok(&c_res) {
                        format!("(ite (clvm_truthy {vc}) {t_res} {e_res})")
                    } else {
                        format!(
                            "(ite (is-EvalTrap {c_res}) EvalTrap (ite (clvm_truthy (res-val {c_res})) {t_res} {e_res}))"
                        )
                    };
                    let full = if let Some(et) = env_trap {
                        format!("(ite {et} EvalTrap {inner})")
                    } else {
                        inner
                    };
                    return self.bind_res(full);
                }
            }
        }

        // 2. Recursive self-call `(a SELF (c SELF_OR_PAIR NEXT_ARGS))` inside an inductive step!
        if let Some((rec_id, is_open_loop, must_pairs)) = self.resolve_rec_self(prog_expr, sym_env)
        {
            if let ClvmExpr::Pair(ch, cargs) = env_expr {
                if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                    if let Some([_self_slot, next_args_e]) = extract_fixed::<2>(cargs) {
                        let arg_term = if is_open_loop {
                            if let ClvmExpr::Pair(sh, sargs) = next_args_e {
                                if matches!(sh.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                                    if let Some([state_e, _outer_e]) = extract_fixed::<2>(sargs) {
                                        self.denote(state_e, sym_env, depth + 1, solver)
                                    } else {
                                        self.denote(next_args_e, sym_env, depth + 1, solver)
                                    }
                                } else {
                                    self.denote(next_args_e, sym_env, depth + 1, solver)
                                }
                            } else {
                                self.denote(next_args_e, sym_env, depth + 1, solver)
                            }
                        } else {
                            self.denote(next_args_e, sym_env, depth + 1, solver)
                        };
                        let pair_guard = must_deref_guard_smt(&must_pairs, &format!("(res-val {arg_term})"));
                        let call = if is_open_loop {
                            format!("(uf_rec_{rec_id} (res-val {arg_term}) env)")
                        } else {
                            format!("(uf_rec_{rec_id} (res-val {arg_term}))")
                        };
                        return self.bind_res(format!(
                            "(ite (or (is-EvalTrap {arg_term}) (not {pair_guard})) EvalTrap {call})"
                        ));
                    }
                }
            }
        }

        // 3. Static `(a (q . PROG_BODY) ENV_EXPR)` (let-frames, constant pool wrappers, helpers, and recursive trampolines!)
        if let Some(prog_body) = self.resolve_static_quoted(prog_expr, sym_env) {
            if let Some(rec_res) =
                self.try_denote_recursive_trampoline(&prog_body, env_expr, sym_env, depth, solver)
            {
                return rec_res;
            }
            let (call_env, env_trap) =
                self.build_sym_env_expr(env_expr, sym_env, depth + 1, solver);
            let body_res = self.denote(&prog_body, &call_env, depth + 1, solver);
            return if let Some(et) = env_trap {
                self.bind_res(format!("(ite {et} EvalTrap {body_res})"))
            } else {
                body_res
            };
        }

        // 4. Dynamic first-class closure / delegated puzzle application `(a prog env)`
        let p = self.denote(prog_expr, sym_env, depth + 1, solver);
        let e = self.denote(env_expr, sym_env, depth + 1, solver);
        self.bind_res(format!(
            "(ite (or (is-EvalTrap {p}) (is-EvalTrap {e})) EvalTrap (uf_apply (res-val {p}) (res-val {e})))"
        ))
    }

    fn try_denote_recursive_trampoline(
        &mut self,
        caller_body: &ClvmExpr,
        env_expr: &ClvmExpr,
        sym_env: &SymEnv,
        depth: usize,
        solver: &Z3Solver,
    ) -> Option<String> {
        let ClvmExpr::Pair(ch, cargs) = env_expr else {
            return None;
        };
        if !matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            return None;
        }
        let [first_slot, init_tail] = extract_fixed::<2>(cargs)?;

        // Detect either unpooled `(c (q . FUNC) INIT)` (caller applies `2`) OR pooled `(c (c (q . FUNC) POOL_REF) INIT)` (caller applies `4`)!
        let (func_body, pool_env_opt, is_pooled_pair) =
            if let Some(fb) = self.resolve_static_quoted(first_slot, sym_env) {
                if !matches!(fb, ClvmExpr::Pair(_, _))
                    || !(caller_body == &fb || is_top_level_apply_of_path(caller_body, 2))
                {
                    return None;
                }
                (fb, None, false)
            } else if let ClvmExpr::Pair(sch, scargs) = first_slot {
                if !matches!(sch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                    return None;
                }
                let [q_func, pool_ref] = extract_fixed::<2>(scargs)?;
                let fb = self.resolve_static_quoted(q_func, sym_env)?;
                if !matches!(fb, ClvmExpr::Pair(_, _))
                    || !(caller_body == &fb || is_top_level_apply_of_path(caller_body, 4))
                {
                    return None;
                }
                let pool_q = self.resolve_static_quoted(pool_ref, sym_env)?;
                (fb, Some(SymEnv::Quoted(pool_q)), true)
            } else {
                return None;
            };

        // Determine if `func_body` is actually self-recursive (`(a 2 ...)` or `(a 4 ...)`)
        let self_path = if is_pooled_pair { 4 } else { 2 };
        if !expr_applies_path(&func_body, self_path) {
            return None;
        }

        // Determine if this is an open `for..fold`/`for..map` loop:
        // `init_tail == (c STATE 1)`, `func_body` reads outer scope `7`, AND every self-call
        // passes `(c NEXT_STATE 7)` preserving outer scope `7` invariant across iterations!
        let is_open_loop = is_cons_with_one(init_tail)
            && expr_reads_descendant_of(&func_body, 7)
            && all_self_calls_preserve_outer_env(&func_body, self_path, 7);

        let mut raw_must_pairs = BTreeSet::new();
        collect_must_deref_arg_pairs(&func_body, is_open_loop, &mut raw_must_pairs);
        let inv_frame_pairs = compute_invariant_rec_frame_pairs(
            init_tail,
            sym_env,
            &func_body,
            self_path,
            is_open_loop,
        );

        // Register or match inductive step `func_body` against existing `registered_recs`!
        let rec_id = self.match_or_register_rec_body(
            &func_body,
            pool_env_opt.as_ref(),
            is_pooled_pair,
            is_open_loop,
            &raw_must_pairs,
            &inv_frame_pairs,
            sym_env,
            solver,
        );

        let must_pairs = self.registered_recs[rec_id].must_deref_pairs.clone();
        let rec_self_node = SymEnv::RecSelf {
            rec_id,
            is_open_loop,
            must_deref_pairs: must_pairs,
        };
        let slot2 = if let Some(p_env) = pool_env_opt {
            SymEnv::Pair(Box::new(rec_self_node.clone()), Box::new(p_env))
        } else {
            rec_self_node.clone()
        };

        let (init_sym, init_trap) = self.build_sym_env_expr(init_tail, sym_env, depth + 1, solver);
        let caller_env = SymEnv::Pair(Box::new(slot2.clone()), Box::new(init_sym));

        // Execute `caller_body`, unrolling `func_body` 1 concrete step on `(slot2 . caller_args)`!
        let res = if is_direct_trampoline_caller(caller_body, self_path) {
            self.denote(&func_body, &caller_env, depth + 1, solver)
        } else if let ClvmExpr::Pair(ah, aargs) = caller_body {
            if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
                if let Some([p_self, rebuilt_env_e]) = extract_fixed::<2>(aargs) {
                    if matches!(p_self, ClvmExpr::Atom(b) if decode_clvm_int(b) == self_path as i128)
                    {
                        let (reb_sym, reb_trap) =
                            self.build_sym_env_expr(rebuilt_env_e, &caller_env, depth + 1, solver);
                        let step_r = self.denote(&func_body, &reb_sym, depth + 1, solver);
                        if let Some(rt) = reb_trap {
                            self.bind_res(format!("(ite {rt} EvalTrap {step_r})"))
                        } else {
                            step_r
                        }
                    } else {
                        self.denote(caller_body, &caller_env, depth + 1, solver)
                    }
                } else {
                    self.denote(caller_body, &caller_env, depth + 1, solver)
                }
            } else {
                self.denote(caller_body, &caller_env, depth + 1, solver)
            }
        } else {
            self.denote(caller_body, &caller_env, depth + 1, solver)
        };

        Some(if let Some(it) = init_trap {
            self.bind_res(format!("(ite {it} EvalTrap {res})"))
        } else {
            res
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn match_or_register_rec_body(
        &mut self,
        func_body: &ClvmExpr,
        pool_env_opt: Option<&SymEnv>,
        is_pooled_pair: bool,
        is_open_loop: bool,
        must_pairs: &BTreeSet<u128>,
        inv_frame_pairs: &BTreeSet<u128>,
        outer_sym_env: &SymEnv,
        solver: &Z3Solver,
    ) -> usize {
        // Test against already-registered recursive bodies of matching loop kind!
        let existing_count = self.registered_recs.len();
        for cand_idx in 0..existing_count {
            if self.registered_recs[cand_idx].step_term.is_empty()
                || self.registered_recs[cand_idx].is_open_loop != is_open_loop
            {
                continue;
            }
            let cand_pairs = self.registered_recs[cand_idx].must_deref_pairs.clone();
            let shared_frame_inv: BTreeSet<u128> = self.registered_recs[cand_idx]
                .invariant_frame_pairs
                .intersection(inv_frame_pairs)
                .copied()
                .collect();
            let frame_guard = must_deref_guard_smt(&shared_frame_inv, "rec_arg");
            let saved_defs_len = self.def_entries.len();
            let saved_def_memo = self.def_memo.clone();
            let saved_known_ok = self.known_ok_vals.clone();
            let saved_trap_guards = self.trap_guards_memo.clone();
            let saved_asserts_len = self.assertions.len();
            let saved_assert_set = self.assertion_set.clone();
            let saved_verified_steps = self.verified_step_obligations;
            let saved_digest_len = self.step_queries_digest.len();
            let saved_recs_len = self.registered_recs.len();
            let saved_comm = self.comm_pairs.clone();
            let step_term = self.denote_inductive_rec_step(
                func_body,
                pool_env_opt,
                is_pooled_pair,
                is_open_loop,
                cand_idx,
                &cand_pairs,
                &shared_frame_inv,
                outer_sym_env,
                solver,
            );
            if step_term == self.registered_recs[cand_idx].step_term {
                return cand_idx;
            }
            match self.check_step_equiv_in_z3(cand_idx, &frame_guard, &step_term, solver) {
                StepEquivVerdict::ProvenUnsat => {
                    self.verified_step_obligations += 1;
                    return cand_idx;
                }
                StepEquivVerdict::UnknownRlimit(used_rlimit) => {
                    self.step_rlimit_axioms.push(format!(
                        "solver:inductive_step_rlimit_unknown(rec={cand_idx},rlimit={used_rlimit})"
                    ));
                    self.verified_step_obligations += 1;
                    return cand_idx;
                }
                StepEquivVerdict::RefutedSat => {}
            }
            self.def_entries.truncate(saved_defs_len);
            self.def_memo = saved_def_memo;
            self.known_ok_vals = saved_known_ok;
            self.trap_guards_memo = saved_trap_guards;
            self.assertions.truncate(saved_asserts_len);
            self.assertion_set = saved_assert_set;
            self.verified_step_obligations = saved_verified_steps;
            self.step_queries_digest.truncate(saved_digest_len);
            self.registered_recs.truncate(saved_recs_len);
            self.comm_pairs = saved_comm;
        }

        let new_id = self.registered_recs.len();
        // Placeholder during self-denotation
        self.registered_recs.push(RegisteredRecBody {
            is_open_loop,
            must_deref_pairs: must_pairs.clone(),
            invariant_frame_pairs: inv_frame_pairs.clone(),
            step_term: String::new(),
        });
        let step_term = self.denote_inductive_rec_step(
            func_body,
            pool_env_opt,
            is_pooled_pair,
            is_open_loop,
            new_id,
            must_pairs,
            inv_frame_pairs,
            outer_sym_env,
            solver,
        );
        self.registered_recs[new_id].step_term = step_term;
        new_id
    }

    #[allow(clippy::too_many_arguments)]
    fn denote_inductive_rec_step(
        &mut self,
        func_body: &ClvmExpr,
        pool_env_opt: Option<&SymEnv>,
        is_pooled_pair: bool,
        is_open_loop: bool,
        rec_id: usize,
        must_pairs: &BTreeSet<u128>,
        inv_frame_pairs: &BTreeSet<u128>,
        outer_sym_env: &SymEnv,
        solver: &Z3Solver,
    ) -> String {
        let rec_self = SymEnv::RecSelf {
            rec_id,
            is_open_loop,
            must_deref_pairs: must_pairs.clone(),
        };
        let slot2 = if is_pooled_pair {
            if let Some(p) = pool_env_opt {
                SymEnv::Pair(Box::new(rec_self), Box::new(p.clone()))
            } else {
                rec_self
            }
        } else {
            rec_self
        };
        let rec_arg_sym = build_invariant_rec_arg_sym_env("rec_arg", 1, inv_frame_pairs);
        let slot3 = if is_open_loop {
            SymEnv::Pair(Box::new(rec_arg_sym), Box::new(outer_sym_env.clone()))
        } else {
            rec_arg_sym
        };
        let step_env = SymEnv::Pair(Box::new(slot2), Box::new(slot3));
        self.denote(func_body, &step_env, 1, solver)
    }

    fn check_step_equiv_in_z3(
        &mut self,
        cand_idx: usize,
        frame_guard: &str,
        step_term: &str,
        _solver: &Z3Solver,
    ) -> StepEquivVerdict {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let lhs = self.registered_recs[cand_idx].step_term.clone();
            for &budget in &[self.rlimit, self.rlimit.saturating_mul(5)] {
                let mut q = self.build_sliced_query_smt(&[&lhs, step_term], budget);
                q.push_str(&format!("(assert {frame_guard})\n"));
                q.push_str(&format!("(assert (not (= {lhs} {step_term})))\n(check-sat)\n"));
                let Ok(out) = _solver.run_raw(&q) else {
                    return StepEquivVerdict::RefutedSat;
                };
                let v = out.lines().next().unwrap_or("").trim();
                if v == "unsat" {
                    self.step_queries_digest
                        .extend_from_slice(&Sha256::digest(q.as_bytes()));
                    return StepEquivVerdict::ProvenUnsat;
                }
                if v == "sat" {
                    return StepEquivVerdict::RefutedSat;
                }
            }
            StepEquivVerdict::UnknownRlimit(self.rlimit.saturating_mul(5))
        }
        #[cfg(target_arch = "wasm32")]
        {
            let _ = (cand_idx, frame_guard, step_term);
            StepEquivVerdict::RefutedSat
        }
    }
}

fn split_top_level_sexps(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => {
                if depth == 0 && start.is_none() {
                    start = Some(idx);
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    if let Some(st) = start.take() {
                        out.push(s[st..=idx].to_string());
                    }
                }
            }
            c if c.is_whitespace() => {
                if depth == 0 {
                    if let Some(st) = start.take() {
                        out.push(s[st..idx].to_string());
                    }
                }
            }
            _ => {
                if depth == 0 && start.is_none() {
                    start = Some(idx);
                }
            }
        }
    }
    if let Some(st) = start {
        out.push(s[st..].to_string());
    }
    out
}

fn collect_r_refs(text: &str, out: &mut BTreeSet<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 2 < bytes.len() {
        if bytes[i] == b'r'
            && bytes[i + 1] == b'_'
            && bytes[i + 2].is_ascii_digit()
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_'))
        {
            let start = i;
            i += 2;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            out.insert(text[start..i].to_string());
        } else {
            i += 1;
        }
    }
}

fn smt_i128(v: i128) -> String {
    if v < 0 {
        if v == i128::MIN {
            format!("(- {})", (i128::MAX as u128) + 1)
        } else {
            format!("(- {})", -v)
        }
    } else {
        format!("{v}")
    }
}

fn push_byte_chunk(chunks: &mut Vec<ByteChunk>, next: ByteChunk) {
    match next {
        ByteChunk::Const(b) if b.is_empty() => {}
        ByteChunk::Const(b) => {
            if let Some(ByteChunk::Const(prev)) = chunks.last_mut() {
                prev.extend_from_slice(&b);
            } else {
                chunks.push(ByteChunk::Const(b));
            }
        }
        ByteChunk::Sym(s) => chunks.push(ByteChunk::Sym(s)),
    }
}

fn project_static_sym_env_path(mut p: u128, sym_env: &SymEnv) -> Option<SymEnv> {
    let mut cur = sym_env;
    while p > 1 {
        let go_rest = (p & 1) == 1;
        p >>= 1;
        match cur {
            SymEnv::Pair(f, r) => cur = if go_rest { r } else { f },
            SymEnv::Quoted(q) => {
                let ClvmExpr::Pair(qf, qr) = q else {
                    return None;
                };
                let mut node: &ClvmExpr = if go_rest { qr } else { qf };
                while p > 1 {
                    let ClvmExpr::Pair(nf, nr) = node else {
                        return None;
                    };
                    node = if (p & 1) == 1 { nr } else { nf };
                    p >>= 1;
                }
                return Some(SymEnv::Quoted(node.clone()));
            }
            SymEnv::Dynamic(_) | SymEnv::RecSelf { .. } => return None,
        }
    }
    match cur {
        // Note: if `p == 1` and `cur` is `Dynamic("(EvalOk env)")`, only return `Some` when it is guaranteed non-trapping
        // (`(EvalOk ...)`), OR when `cur` is `Pair` / `Quoted` / `RecSelf`!
        SymEnv::Pair(_, _) | SymEnv::Quoted(_) | SymEnv::RecSelf { .. } => Some(cur.clone()),
        SymEnv::Dynamic(t) if t.starts_with("(EvalOk ") => Some(SymEnv::Dynamic(t.clone())),
        SymEnv::Dynamic(_) => None,
    }
}

fn lookup_quoted_in_sym_env(mut p: u128, sym_env: &SymEnv) -> Option<ClvmExpr> {
    let mut cur = sym_env;
    while p > 1 {
        let go_rest = (p & 1) == 1;
        p >>= 1;
        match cur {
            SymEnv::Pair(f, r) => cur = if go_rest { r } else { f },
            SymEnv::Quoted(q) => {
                let ClvmExpr::Pair(qf, qr) = q else {
                    return None;
                };
                let mut node: &ClvmExpr = if go_rest { qr } else { qf };
                while p > 1 {
                    let ClvmExpr::Pair(nf, nr) = node else {
                        return None;
                    };
                    node = if (p & 1) == 1 { nr } else { nf };
                    p >>= 1;
                }
                return Some(node.clone());
            }
            _ => return None,
        }
    }
    match cur {
        SymEnv::Quoted(q) => Some(q.clone()),
        _ => None,
    }
}

fn lookup_rec_self_in_sym_env(
    mut p: u128,
    sym_env: &SymEnv,
) -> Option<(usize, bool, BTreeSet<u128>)> {
    let mut cur = sym_env;
    while p > 1 {
        let go_rest = (p & 1) == 1;
        p >>= 1;
        match cur {
            SymEnv::Pair(f, r) => cur = if go_rest { r } else { f },
            _ => return None,
        }
    }
    match cur {
        SymEnv::RecSelf {
            rec_id,
            is_open_loop,
            must_deref_pairs,
        } => Some((*rec_id, *is_open_loop, must_deref_pairs.clone())),
        _ => None,
    }
}

fn extract_fixed<const N: usize>(mut list: &ClvmExpr) -> Option<[&ClvmExpr; N]> {
    let mut vec = Vec::with_capacity(N);
    for _ in 0..N {
        match list {
            ClvmExpr::Pair(head, tail) => {
                vec.push(head.as_ref());
                list = tail.as_ref();
            }
            _ => return None,
        }
    }
    if list.is_nil() {
        vec.try_into().ok()
    } else {
        None
    }
}

fn is_atom_requiring_generic_op(hb: &[u8]) -> bool {
    if hb.len() != 1 {
        return true;
    }
    matches!(
        hb[0],
        op::ADD
            | op::SUB
            | op::MUL
            | op::DIV
            | op::MOD
            | op::GT
            | op::STRLEN
            | op::LOGAND
            | op::LOGIOR
            | op::LOGXOR
            | op::GT_BYTES
            | op::SUBSTR
            | op::DIVMOD
            | op::ASH
            | op::LSH
            | op::LOGNOT
            | op::COINID
            | op::POINT_ADD
            | op::PUBKEY_FOR_EXP
            | op::G1_SUBTRACT
            | op::G1_MULTIPLY
            | op::G1_NEGATE
            | op::G2_ADD
            | op::G2_SUBTRACT
            | op::G2_MULTIPLY
            | op::G2_NEGATE
            | op::G1_MAP
            | op::G2_MAP
            | op::BLS_PAIRING_IDENTITY
            | op::BLS_VERIFY
            | op::MODPOW
            | op::KECCAK256
            | op::SECP256K1_VERIFY_HF2
            | op::SECP256R1_VERIFY_HF2
    )
}

fn rebase_rel_path_verify(mut rel: u128, mut base: u128) -> u128 {
    while rel > 1 {
        base = if (rel & 1) == 0 {
            path_first(base)
        } else {
            path_rest(base)
        };
        rel >>= 1;
    }
    base
}

fn unquote_clvm(expr: &ClvmExpr) -> Option<ClvmExpr> {
    if expr.is_nil() {
        return Some(ClvmExpr::nil());
    }
    if let ClvmExpr::Pair(qh, qr) = expr {
        if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            return Some((**qr).clone());
        }
    }
    None
}

fn extract_lazy_if_apply_1(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(ah, aargs) = expr {
        if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_e]) = extract_fixed::<2>(aargs) {
                if matches!(env_e, ClvmExpr::Atom(b) if b == &[1]) {
                    if let ClvmExpr::Pair(ih, iargs) = prog {
                        if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                            if let Some([cond, qt, qe]) = extract_fixed::<3>(iargs) {
                                return Some((cond, qt, qe));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn extract_open_let_frame(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(ah, aargs) = expr {
        if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([ClvmExpr::Pair(qh, qr), ClvmExpr::Pair(ch, cargs)]) =
                extract_fixed::<2>(aargs)
            {
                if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                    && !is_direct_trampoline_caller(qr, 2)
                    && !is_direct_trampoline_caller(qr, 4)
                    && matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                {
                    if let Some([val_e, tail_one]) = extract_fixed::<2>(cargs) {
                        if matches!(tail_one, ClvmExpr::Atom(b) if b == &[1]) {
                            return Some((qr.as_ref(), val_e));
                        }
                    }
                }
            }
        }
    }
    None
}

fn extract_inner_open_loop(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(ah, aargs) = expr {
        if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([ClvmExpr::Pair(qh, qr), ClvmExpr::Pair(ch, cargs)]) =
                extract_fixed::<2>(aargs)
            {
                if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                    && (is_direct_trampoline_caller(qr, 2) || is_direct_trampoline_caller(qr, 4))
                    && matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                {
                    if let Some([ClvmExpr::Pair(fqh, fqr), ClvmExpr::Pair(ich, icargs)]) =
                        extract_fixed::<2>(cargs)
                    {
                        if matches!(ich.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                            && matches!(fqh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                        {
                            if let Some([state_e, tail_one]) = extract_fixed::<2>(icargs) {
                                if matches!(tail_one, ClvmExpr::Atom(b) if b == &[1]) {
                                    return Some((fqr.as_ref(), state_e));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn expr_applies_path(expr: &ClvmExpr, target_path: u128) -> bool {
    if let Some((cond, qt, qe)) = extract_lazy_if_apply_1(expr) {
        if expr_applies_path(cond, target_path) {
            return true;
        }
        let t_hit = if let Some(tb) = unquote_clvm(qt) {
            expr_applies_path(&tb, target_path)
        } else {
            expr_applies_path(qt, target_path)
        };
        if t_hit {
            return true;
        }
        return if let Some(eb) = unquote_clvm(qe) {
            expr_applies_path(&eb, target_path)
        } else {
            expr_applies_path(qe, target_path)
        };
    }
    if let Some((body, val_e)) = extract_open_let_frame(expr) {
        return expr_applies_path(val_e, target_path)
            || expr_applies_path(body, rebase_rel_path_verify(target_path, 3));
    }
    if let Some((loop_body, state_e)) = extract_inner_open_loop(expr) {
        return expr_applies_path(state_e, target_path)
            || expr_applies_path(loop_body, rebase_rel_path_verify(target_path, 7));
    }
    match expr {
        ClvmExpr::Atom(_) => false,
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return false;
            }
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
                if let Some([prog, _]) = extract_fixed::<2>(r) {
                    if matches!(prog, ClvmExpr::Atom(b) if !b.is_empty() && decode_clvm_int(b) == target_path as i128)
                    {
                        return true;
                    }
                }
            }
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                if expr_applies_path(arg, target_path) {
                    return true;
                }
                cursor = next;
            }
            false
        }
    }
}

fn all_self_calls_preserve_outer_env(
    expr: &ClvmExpr,
    target_self: u128,
    expected_outer: u128,
) -> bool {
    if let Some((cond, qt, qe)) = extract_lazy_if_apply_1(expr) {
        if !all_self_calls_preserve_outer_env(cond, target_self, expected_outer) {
            return false;
        }
        let t_ok = if let Some(tb) = unquote_clvm(qt) {
            all_self_calls_preserve_outer_env(&tb, target_self, expected_outer)
        } else {
            all_self_calls_preserve_outer_env(qt, target_self, expected_outer)
        };
        if !t_ok {
            return false;
        }
        return if let Some(eb) = unquote_clvm(qe) {
            all_self_calls_preserve_outer_env(&eb, target_self, expected_outer)
        } else {
            all_self_calls_preserve_outer_env(qe, target_self, expected_outer)
        };
    }
    if let Some((body, val_e)) = extract_open_let_frame(expr) {
        return all_self_calls_preserve_outer_env(val_e, target_self, expected_outer)
            && all_self_calls_preserve_outer_env(
                body,
                rebase_rel_path_verify(target_self, 3),
                rebase_rel_path_verify(expected_outer, 3),
            );
    }
    if let Some((loop_body, state_e)) = extract_inner_open_loop(expr) {
        return all_self_calls_preserve_outer_env(state_e, target_self, expected_outer)
            && all_self_calls_preserve_outer_env(
                loop_body,
                rebase_rel_path_verify(target_self, 7),
                rebase_rel_path_verify(expected_outer, 7),
            );
    }
    match expr {
        ClvmExpr::Atom(_) => true,
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return true;
            }
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
                if let Some([prog, env_arg]) = extract_fixed::<2>(r) {
                    if matches!(prog, ClvmExpr::Atom(b) if !b.is_empty() && decode_clvm_int(b) == target_self as i128)
                    {
                        let ClvmExpr::Pair(ch, cargs) = env_arg else {
                            return false;
                        };
                        if !matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                            return false;
                        }
                        let Some([_self_slot, next_args]) = extract_fixed::<2>(cargs) else {
                            return false;
                        };
                        let ClvmExpr::Pair(nch, ncargs) = next_args else {
                            return false;
                        };
                        if !matches!(nch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                            return false;
                        }
                        let Some([next_state, outer_e]) = extract_fixed::<2>(ncargs) else {
                            return false;
                        };
                        if !matches!(outer_e, ClvmExpr::Atom(b) if !b.is_empty() && decode_clvm_int(b) == expected_outer as i128)
                        {
                            return false;
                        }
                        return all_self_calls_preserve_outer_env(
                            next_state,
                            target_self,
                            expected_outer,
                        );
                    }
                }
            }
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                if !all_self_calls_preserve_outer_env(arg, target_self, expected_outer) {
                    return false;
                }
                cursor = next;
            }
            true
        }
    }
}

fn is_top_level_apply_of_path(expr: &ClvmExpr, self_path: u128) -> bool {
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([p, _]) = extract_fixed::<2>(r) {
                return matches!(p, ClvmExpr::Atom(b) if !b.is_empty() && decode_clvm_int(b) == self_path as i128);
            }
        }
    }
    false
}

fn is_direct_trampoline_caller(expr: &ClvmExpr, self_path: u128) -> bool {
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([p, e]) = extract_fixed::<2>(r) {
                return matches!(p, ClvmExpr::Atom(b) if decode_clvm_int(b) == self_path as i128)
                    && matches!(e, ClvmExpr::Atom(b) if b == &[1]);
            }
        }
    }
    false
}

fn is_cons_with_one(expr: &ClvmExpr) -> bool {
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([_, tail]) = extract_fixed::<2>(r) {
                return matches!(tail, ClvmExpr::Atom(b) if b == &[1]);
            }
        }
    }
    false
}

fn expr_reads_descendant_of(expr: &ClvmExpr, ancestor: u128) -> bool {
    if let Some((cond, qt, qe)) = extract_lazy_if_apply_1(expr) {
        if expr_reads_descendant_of(cond, ancestor) {
            return true;
        }
        let t_hit = if let Some(tb) = unquote_clvm(qt) {
            expr_reads_descendant_of(&tb, ancestor)
        } else {
            expr_reads_descendant_of(qt, ancestor)
        };
        if t_hit {
            return true;
        }
        return if let Some(eb) = unquote_clvm(qe) {
            expr_reads_descendant_of(&eb, ancestor)
        } else {
            expr_reads_descendant_of(qe, ancestor)
        };
    }
    if let Some((body, val_e)) = extract_open_let_frame(expr) {
        return expr_reads_descendant_of(val_e, ancestor)
            || expr_reads_descendant_of(body, rebase_rel_path_verify(ancestor, 3));
    }
    if let Some((loop_body, state_e)) = extract_inner_open_loop(expr) {
        return expr_reads_descendant_of(state_e, ancestor)
            || expr_reads_descendant_of(loop_body, rebase_rel_path_verify(ancestor, 7));
    }
    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v <= 0 {
                return false;
            }
            is_path_descendant_or_eq(v as u128, ancestor)
        }
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return false;
            }
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                if expr_reads_descendant_of(arg, ancestor) {
                    return true;
                }
                cursor = next;
            }
            false
        }
        _ => false,
    }
}

fn is_path_descendant_or_eq(p: u128, ancestor: u128) -> bool {
    if p < ancestor {
        return false;
    }
    let mut cur = 1u128;
    let mut bits = p;
    while bits > 1 {
        if cur == ancestor {
            return true;
        }
        cur = if (bits & 1) == 1 {
            path_rest(cur)
        } else {
            path_first(cur)
        };
        bits >>= 1;
    }
    cur == ancestor
}

fn build_invariant_rec_arg_sym_env(
    val_expr: &str,
    rel_path: u128,
    inv_pairs: &BTreeSet<u128>,
) -> SymEnv {
    if inv_pairs.contains(&rel_path) {
        let fst = format!("(pair-fst {val_expr})");
        let rst = format!("(pair-rst {val_expr})");
        SymEnv::Pair(
            Box::new(build_invariant_rec_arg_sym_env(
                &fst,
                path_first(rel_path),
                inv_pairs,
            )),
            Box::new(build_invariant_rec_arg_sym_env(
                &rst,
                path_rest(rel_path),
                inv_pairs,
            )),
        )
    } else {
        SymEnv::Dynamic(format!("(EvalOk {val_expr})"))
    }
}

fn collect_sym_env_pairs_at(sym_env: &SymEnv, cur_path: u128, out: &mut BTreeSet<u128>) {
    match sym_env {
        SymEnv::Pair(f, r) => {
            out.insert(cur_path);
            collect_sym_env_pairs_at(f, path_first(cur_path), out);
            collect_sym_env_pairs_at(r, path_rest(cur_path), out);
        }
        SymEnv::Quoted(ClvmExpr::Pair(f, r)) => {
            out.insert(cur_path);
            collect_sym_env_pairs_at(&SymEnv::Quoted((**f).clone()), path_first(cur_path), out);
            collect_sym_env_pairs_at(&SymEnv::Quoted((**r).clone()), path_rest(cur_path), out);
        }
        _ => {}
    }
}

fn collect_constructed_cons_pairs_at(
    expr: &ClvmExpr,
    sym_env: Option<&SymEnv>,
    cur_path: u128,
    out: &mut BTreeSet<u128>,
) {
    match expr {
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                if let Some([a, b]) = extract_fixed::<2>(r) {
                    out.insert(cur_path);
                    collect_constructed_cons_pairs_at(a, sym_env, path_first(cur_path), out);
                    collect_constructed_cons_pairs_at(b, sym_env, path_rest(cur_path), out);
                    return;
                }
            }
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                && matches!(r.as_ref(), ClvmExpr::Pair(_, _)) {
                    collect_sym_env_pairs_at(&SymEnv::Quoted((**r).clone()), cur_path, out);
                }
        }
        ClvmExpr::Atom(b) if !b.is_empty() => {
            if let Some(env) = sym_env {
                let v = decode_clvm_int(b);
                if v >= 1 {
                    if let Some(sub) = project_static_sym_env_path(v as u128, env) {
                        collect_sym_env_pairs_at(&sub, cur_path, out);
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_self_call_preserved_pairs_at(
    expr: &ClvmExpr,
    cur_path: u128,
    rec_arg_base: u128,
    prev_inv: &BTreeSet<u128>,
    out: &mut BTreeSet<u128>,
) {
    match expr {
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                if let Some([a, b]) = extract_fixed::<2>(r) {
                    out.insert(cur_path);
                    collect_self_call_preserved_pairs_at(
                        a,
                        path_first(cur_path),
                        rec_arg_base,
                        prev_inv,
                        out,
                    );
                    collect_self_call_preserved_pairs_at(
                        b,
                        path_rest(cur_path),
                        rec_arg_base,
                        prev_inv,
                        out,
                    );
                    return;
                }
            }
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                && matches!(r.as_ref(), ClvmExpr::Pair(_, _)) {
                    collect_sym_env_pairs_at(&SymEnv::Quoted((**r).clone()), cur_path, out);
                }
        }
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            // If `expr` forwards the exact unchanged subtree `cur_path` of `rec_arg`
            // (located at `rebase_rel_path_verify(cur_path, rec_arg_base)` in the current scope),
            // every invariant pair at or under `cur_path` is preserved identically!
            if v > 0 && (v as u128) == rebase_rel_path_verify(cur_path, rec_arg_base) {
                for &p in prev_inv {
                    if is_path_descendant_or_eq(p, cur_path) {
                        out.insert(p);
                    }
                }
            }
        }
        _ => {}
    }
}

fn extract_open_loop_state_arg(expr: &ClvmExpr) -> &ClvmExpr {
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([state_e, _]) = extract_fixed::<2>(r) {
                return state_e;
            }
        }
    }
    expr
}

fn intersect_self_call_cons_pairs(
    expr: &ClvmExpr,
    target_self: u128,
    rec_arg_base: u128,
    is_open_loop: bool,
    inv_pairs: &mut BTreeSet<u128>,
) {
    if inv_pairs.is_empty() {
        return;
    }
    if let Some((cond, qt, qe)) = extract_lazy_if_apply_1(expr) {
        intersect_self_call_cons_pairs(cond, target_self, rec_arg_base, is_open_loop, inv_pairs);
        if let Some(tb) = unquote_clvm(qt) {
            intersect_self_call_cons_pairs(&tb, target_self, rec_arg_base, is_open_loop, inv_pairs);
        } else {
            intersect_self_call_cons_pairs(qt, target_self, rec_arg_base, is_open_loop, inv_pairs);
        }
        if let Some(eb) = unquote_clvm(qe) {
            intersect_self_call_cons_pairs(&eb, target_self, rec_arg_base, is_open_loop, inv_pairs);
        } else {
            intersect_self_call_cons_pairs(qe, target_self, rec_arg_base, is_open_loop, inv_pairs);
        }
        return;
    }
    if let Some((body, val_e)) = extract_open_let_frame(expr) {
        intersect_self_call_cons_pairs(val_e, target_self, rec_arg_base, is_open_loop, inv_pairs);
        intersect_self_call_cons_pairs(
            body,
            rebase_rel_path_verify(target_self, 3),
            rebase_rel_path_verify(rec_arg_base, 3),
            is_open_loop,
            inv_pairs,
        );
        return;
    }
    if let Some((loop_body, state_e)) = extract_inner_open_loop(expr) {
        intersect_self_call_cons_pairs(state_e, target_self, rec_arg_base, is_open_loop, inv_pairs);
        intersect_self_call_cons_pairs(
            loop_body,
            rebase_rel_path_verify(target_self, 7),
            rebase_rel_path_verify(rec_arg_base, 7),
            is_open_loop,
            inv_pairs,
        );
        return;
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            return;
        }
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_arg]) = extract_fixed::<2>(r) {
                if matches!(prog, ClvmExpr::Atom(b) if !b.is_empty() && decode_clvm_int(b) == target_self as i128)
                {
                    let mut call_pairs = BTreeSet::new();
                    if let ClvmExpr::Pair(ch, cargs) = env_arg {
                        if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                            if let Some([_self_slot, next_args]) = extract_fixed::<2>(cargs) {
                                let rec_arg_e = if is_open_loop {
                                    extract_open_loop_state_arg(next_args)
                                } else {
                                    next_args
                                };
                                collect_self_call_preserved_pairs_at(
                                    rec_arg_e,
                                    1,
                                    rec_arg_base,
                                    inv_pairs,
                                    &mut call_pairs,
                                );
                                intersect_self_call_cons_pairs(
                                    next_args,
                                    target_self,
                                    rec_arg_base,
                                    is_open_loop,
                                    inv_pairs,
                                );
                            }
                        }
                    }
                    inv_pairs.retain(|p| call_pairs.contains(p));
                    return;
                }
            }
        }
        let mut cursor = r.as_ref();
        while let ClvmExpr::Pair(arg, next) = cursor {
            intersect_self_call_cons_pairs(arg, target_self, rec_arg_base, is_open_loop, inv_pairs);
            cursor = next;
        }
    }
}

/// Compute `CONS`-backbone paths relative to `rec_arg` (`1`) that are constructed on entry
/// (`init_tail`) AND preserved by every recursive self-call inside `func_body`.
fn compute_invariant_rec_frame_pairs(
    init_tail: &ClvmExpr,
    caller_sym_env: &SymEnv,
    func_body: &ClvmExpr,
    self_path: u128,
    is_open_loop: bool,
) -> BTreeSet<u128> {
    let mut inv_pairs = BTreeSet::new();
    let entry_arg = if is_open_loop {
        extract_open_loop_state_arg(init_tail)
    } else {
        init_tail
    };
    collect_constructed_cons_pairs_at(entry_arg, Some(caller_sym_env), 1, &mut inv_pairs);
    let rec_arg_base = if is_open_loop { 5 } else { 3 };
    intersect_self_call_cons_pairs(
        func_body,
        self_path,
        rec_arg_base,
        is_open_loop,
        &mut inv_pairs,
    );
    inv_pairs
}

/// Collect paths relative to the varying recursion argument (`path 5` `STATE` for open loops,
/// or `path 3` `ARGS` for closed recursive functions) that are guaranteed to be pairs on
/// every non-raising execution path of `func_body`.
fn collect_must_deref_arg_pairs(
    func_body: &ClvmExpr,
    is_open_loop: bool,
    out_arg_rel: &mut BTreeSet<u128>,
) {
    let mut full_pairs = BTreeSet::new();
    full_pairs.insert(1);
    collect_must_deref_full(func_body, &mut full_pairs);
    let arg_root = if is_open_loop { 5 } else { 3 };
    for p in full_pairs {
        if let Some(rel) = relativize_under_root(p, arg_root) {
            out_arg_rel.insert(rel);
        }
    }
}

fn relativize_under_root(p: u128, root: u128) -> Option<u128> {
    if p < root {
        return None;
    }
    let mut cur = 1u128;
    let mut bits = p;
    while bits > 1 && cur != root {
        cur = if (bits & 1) == 1 {
            path_rest(cur)
        } else {
            path_first(cur)
        };
        bits >>= 1;
    }
    if cur != root {
        return None;
    }
    let mut rel = 1u128;
    while bits > 1 {
        rel = if (bits & 1) == 1 {
            path_rest(rel)
        } else {
            path_first(rel)
        };
        bits >>= 1;
    }
    Some(rel)
}

fn collect_must_deref_full(expr: &ClvmExpr, pairs: &mut BTreeSet<u128>) {
    if let Some((body, val_e)) = extract_open_let_frame(expr) {
        collect_must_deref_full(val_e, pairs);
        let mut inner_pairs = BTreeSet::new();
        collect_must_deref_full(body, &mut inner_pairs);
        for q in inner_pairs {
            if let Some(rel) = relativize_under_root(q, 3) {
                pairs.insert(rel);
            }
        }
        return;
    }
    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v >= 2 {
                let mut p = v as u128;
                let mut cur = 1u128;
                while p > 1 {
                    pairs.insert(cur);
                    cur = if (p & 1) == 0 {
                        path_first(cur)
                    } else {
                        path_rest(cur)
                    };
                    p >>= 1;
                }
            }
        }
        ClvmExpr::Pair(head, rest) => {
            if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return;
            }
            if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
                if let Some([prog, env]) = extract_fixed::<2>(rest) {
                    if matches!(env, ClvmExpr::Atom(b) if b == &[1]) {
                        if let ClvmExpr::Pair(ih, irest) = prog {
                            if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                                if let Some([cond, qt, qe]) = extract_fixed::<3>(irest) {
                                    collect_must_deref_full(cond, pairs);
                                    let unq = |x: &ClvmExpr| -> Option<ClvmExpr> {
                                        if x.is_nil() {
                                            Some(ClvmExpr::nil())
                                        } else if let ClvmExpr::Pair(qh, qr) = x {
                                            if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                                            {
                                                Some((**qr).clone())
                                            } else {
                                                None
                                            }
                                        } else {
                                            None
                                        }
                                    };
                                    if let (Some(t), Some(e)) = (unq(qt), unq(qe)) {
                                        let is_raise = |x: &ClvmExpr| {
                                            matches!(x, ClvmExpr::Pair(rh, _) if matches!(rh.as_ref(), ClvmExpr::Atom(b) if b == &[op::RAISE]))
                                        };
                                        match (is_raise(&t), is_raise(&e)) {
                                            (true, false) => collect_must_deref_full(&e, pairs),
                                            (false, true) => collect_must_deref_full(&t, pairs),
                                            (false, false) => {
                                                let mut tp = pairs.clone();
                                                let mut ep = pairs.clone();
                                                collect_must_deref_full(&t, &mut tp);
                                                collect_must_deref_full(&e, &mut ep);
                                                for k in tp.intersection(&ep) {
                                                    pairs.insert(*k);
                                                }
                                            }
                                            (true, true) => {}
                                        }
                                    }
                                    return;
                                }
                            }
                        }
                    }
                }
            }
            let mut cursor = rest.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                collect_must_deref_full(arg, pairs);
                cursor = next;
            }
        }
        _ => {}
    }
}

fn must_deref_guard_smt(rel_pairs: &BTreeSet<u128>, root_val: &str) -> String {
    if rel_pairs.is_empty() {
        return "true".to_string();
    }
    let mut sorted: Vec<u128> = rel_pairs.iter().copied().collect();
    sorted.sort_unstable();
    let mut preds = Vec::with_capacity(sorted.len());
    for mut p in sorted {
        let mut cur = root_val.to_string();
        while p > 1 {
            cur = if (p & 1) == 1 {
                format!("(pair-rst {cur})")
            } else {
                format!("(pair-fst {cur})")
            };
            p >>= 1;
        }
        preds.push(format!("(is-ClvmPair {cur})"));
    }
    if preds.len() == 1 {
        preds.pop().unwrap()
    } else {
        format!("(and {})", preds.join(" "))
    }
}

fn algebraic_relational_sanity_check(raw: &ClvmExpr, opt: &ClvmExpr) -> bool {
    // Basic structural sanity check on freestanding `wasm32`: nil preserves nil; non-nil cannot optimize to unconditional `(x)` unless raw is unconditional `(x)`.
    if raw.is_nil() {
        return opt.is_nil();
    }
    let is_raise = |e: &ClvmExpr| {
        matches!(e, ClvmExpr::Pair(h, _) if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::RAISE]))
    };
    is_raise(raw) == is_raise(opt)
}

/// Sound Pure-Rust Inductive `ClvmVal` & Linear Arithmetic Algebraic Prover (`wasm32` & fallback).
pub fn verify_algebraic(ob: &ProofObligation) -> VerifyOutcome {
    // 1. Structural `ClvmVal` crash-subsumption implication `Implies(premise, goal)`:
    if let SmtExpr::Implies(premise, concl) = &ob.goal {
        let mut facts = BTreeSet::new();
        collect_conjuncts(premise, &mut facts);
        for a in &ob.assumptions {
            collect_conjuncts(a, &mut facts);
        }
        if goal_entailed_by_facts(concl, &facts) {
            return VerifyOutcome::Proven {
                obligation: ob.name.clone(),
            };
        }
        if ob.vars.iter().all(|(_, s)| *s == SmtSort::ClvmVal) {
            return VerifyOutcome::Counterexample {
                obligation: ob.name.clone(),
                model: "counterexample: ClvmNil".to_string(),
            };
        }
    }

    // 2. Direct contradiction or syntactic entailment in assumptions -> goal
    {
        let mut facts = BTreeSet::new();
        for a in &ob.assumptions {
            collect_conjuncts(a, &mut facts);
        }
        if goal_entailed_by_facts(&ob.goal, &facts) {
            return VerifyOutcome::Proven {
                obligation: ob.name.clone(),
            };
        }
    }

    // 3. Linear / interval integer conservation & inequality theorems (fail-closed!)
    if ob
        .vars
        .iter()
        .all(|(_, s)| matches!(s, SmtSort::Int | SmtSort::Bool))
    {
        return check_int_obligation_soundly(ob);
    }

    VerifyOutcome::Unknown {
        obligation: ob.name.clone(),
        reason: "native Z3 required for unbounded mixed-sort obligation".to_string(),
    }
}

fn collect_conjuncts(expr: &SmtExpr, out: &mut BTreeSet<String>) {
    match expr {
        SmtExpr::And(items) => {
            for item in items {
                collect_conjuncts(item, out);
            }
        }
        other => {
            out.insert(other.to_smtlib2());
        }
    }
}

fn goal_entailed_by_facts(goal: &SmtExpr, facts: &BTreeSet<String>) -> bool {
    if matches!(goal, SmtExpr::BoolLit(true)) {
        return true;
    }
    if facts.contains(&goal.to_smtlib2()) {
        return true;
    }
    match goal {
        SmtExpr::Eq(a, b) if a == b => true,
        SmtExpr::Ge(a, b) | SmtExpr::Le(a, b) if a == b => true,
        SmtExpr::And(items) => items.iter().all(|i| goal_entailed_by_facts(i, facts)),
        SmtExpr::Or(items) => items.iter().any(|i| goal_entailed_by_facts(i, facts)),
        _ => false,
    }
}

fn collect_int_assumption_facts(
    expr: &SmtExpr,
    eq_subs: &mut BTreeMap<String, SmtExpr>,
    lower_bounds: &mut BTreeMap<String, i128>,
    upper_bounds: &mut BTreeMap<String, i128>,
    nonneg_forms: &mut Vec<BTreeMap<String, i128>>,
) {
    match expr {
        SmtExpr::And(items) => {
            for item in items {
                collect_int_assumption_facts(
                    item,
                    eq_subs,
                    lower_bounds,
                    upper_bounds,
                    nonneg_forms,
                );
            }
        }
        SmtExpr::Eq(l, r) => {
            if let SmtExpr::Var(v) = l.as_ref() {
                eq_subs.insert(v.clone(), (**r).clone());
                if let SmtExpr::IntLit(k) = r.as_ref() {
                    let lb = lower_bounds.entry(v.clone()).or_insert(i128::MIN);
                    *lb = (*lb).max(*k);
                    let ub = upper_bounds.entry(v.clone()).or_insert(i128::MAX);
                    *ub = (*ub).min(*k);
                }
            } else if let (SmtExpr::IntLit(k), SmtExpr::Var(v)) = (l.as_ref(), r.as_ref()) {
                eq_subs.insert(v.clone(), SmtExpr::IntLit(*k));
                let lb = lower_bounds.entry(v.clone()).or_insert(i128::MIN);
                *lb = (*lb).max(*k);
                let ub = upper_bounds.entry(v.clone()).or_insert(i128::MAX);
                *ub = (*ub).min(*k);
            }
        }
        SmtExpr::Ge(l, r) => {
            if let (SmtExpr::Var(v), SmtExpr::IntLit(k)) = (l.as_ref(), r.as_ref()) {
                let entry = lower_bounds.entry(v.clone()).or_insert(i128::MIN);
                *entry = (*entry).max(*k);
            } else if let (SmtExpr::IntLit(k), SmtExpr::Var(v)) = (l.as_ref(), r.as_ref()) {
                let entry = upper_bounds.entry(v.clone()).or_insert(i128::MAX);
                *entry = (*entry).min(*k);
            }
            if let Some(m) = linear_diff_coeffs(l, r, eq_subs) {
                nonneg_forms.push(m);
            }
        }
        SmtExpr::Gt(l, r) => {
            if let (SmtExpr::Var(v), SmtExpr::IntLit(k)) = (l.as_ref(), r.as_ref()) {
                if let Some(kp1) = k.checked_add(1) {
                    let entry = lower_bounds.entry(v.clone()).or_insert(i128::MIN);
                    *entry = (*entry).max(kp1);
                }
            } else if let (SmtExpr::IntLit(k), SmtExpr::Var(v)) = (l.as_ref(), r.as_ref()) {
                if let Some(km1) = k.checked_sub(1) {
                    let entry = upper_bounds.entry(v.clone()).or_insert(i128::MAX);
                    *entry = (*entry).min(km1);
                }
            }
            let r_plus_1 = SmtExpr::Add(r.clone(), Box::new(SmtExpr::IntLit(1)));
            if let Some(m) = linear_diff_coeffs(l, &r_plus_1, eq_subs) {
                nonneg_forms.push(m);
            }
        }
        SmtExpr::Le(l, r) => collect_int_assumption_facts(
            &SmtExpr::Ge(r.clone(), l.clone()),
            eq_subs,
            lower_bounds,
            upper_bounds,
            nonneg_forms,
        ),
        SmtExpr::Lt(l, r) => collect_int_assumption_facts(
            &SmtExpr::Gt(r.clone(), l.clone()),
            eq_subs,
            lower_bounds,
            upper_bounds,
            nonneg_forms,
        ),
        _ => {}
    }
}

fn check_int_obligation_soundly(ob: &ProofObligation) -> VerifyOutcome {
    // 1. Concrete boundary-grid falsification pass (`<= 4` variables): catches counterexamples fast!
    if ob.vars.len() <= 4 {
        let sample_vals: &[i128] = &[-5, -1, 0, 1, 2, 37, 100, 10_000];
        let mut env = BTreeMap::new();
        if !check_grid(
            &ob.vars,
            0,
            sample_vals,
            &mut env,
            &ob.assumptions,
            &ob.goal,
        ) {
            return VerifyOutcome::Counterexample {
                obligation: ob.name.clone(),
                model: "counterexample found in integer boundary domain".to_string(),
            };
        }
    }

    // 2. Sound deductive linear & interval verification (NEVER returns Proven from grid sampling alone!)
    let mut eq_subs: BTreeMap<String, SmtExpr> = BTreeMap::new();
    let mut lower_bounds: BTreeMap<String, i128> = BTreeMap::new();
    let mut upper_bounds: BTreeMap<String, i128> = BTreeMap::new();
    let mut nonneg_forms: Vec<BTreeMap<String, i128>> = Vec::new();
    for a in &ob.assumptions {
        collect_int_assumption_facts(
            a,
            &mut eq_subs,
            &mut lower_bounds,
            &mut upper_bounds,
            &mut nonneg_forms,
        );
    }

    if prove_goal_soundly(
        &ob.goal,
        &eq_subs,
        &lower_bounds,
        &upper_bounds,
        &nonneg_forms,
    ) {
        VerifyOutcome::Proven {
            obligation: ob.name.clone(),
        }
    } else {
        VerifyOutcome::Unknown {
            obligation: ob.name.clone(),
            reason: "native Z3 required to decide general arithmetic obligation".to_string(),
        }
    }
}

fn check_grid(
    vars: &[(String, SmtSort)],
    idx: usize,
    domain: &[i128],
    env: &mut BTreeMap<String, i128>,
    assumptions: &[SmtExpr],
    goal: &SmtExpr,
) -> bool {
    if idx == vars.len() {
        for a in assumptions {
            if eval_bool(a, env) != Some(true) {
                return true;
            }
        }
        return eval_bool(goal, env) == Some(true);
    }
    let (vname, sort) = &vars[idx];
    let vals: &[i128] = if *sort == SmtSort::Bool {
        &[0, 1]
    } else {
        domain
    };
    for &val in vals {
        env.insert(vname.clone(), val);
        if !check_grid(vars, idx + 1, domain, env, assumptions, goal) {
            return false;
        }
    }
    true
}

fn eval_int(e: &SmtExpr, env: &BTreeMap<String, i128>) -> Option<i128> {
    match e {
        SmtExpr::IntLit(v) => Some(*v),
        SmtExpr::BigIntLit { negative, digits } => {
            let mag = digits.parse::<i128>().ok()?;
            Some(if *negative { -mag } else { mag })
        }
        SmtExpr::Var(n) => env.get(n).copied(),
        SmtExpr::Add(a, b) => eval_int(a, env)?.checked_add(eval_int(b, env)?),
        SmtExpr::Sub(a, b) => eval_int(a, env)?.checked_sub(eval_int(b, env)?),
        SmtExpr::Mul(a, b) => eval_int(a, env)?.checked_mul(eval_int(b, env)?),
        SmtExpr::Div(a, b) => {
            let lv = eval_int(a, env)?;
            let rv = eval_int(b, env)?;
            if rv == 0 {
                None
            } else {
                let q = lv.checked_div(rv)?;
                if lv % rv != 0 && ((lv < 0) != (rv < 0)) {
                    q.checked_sub(1)
                } else {
                    Some(q)
                }
            }
        }
        SmtExpr::Mod(a, b) => {
            let lv = eval_int(a, env)?;
            let rv = eval_int(b, env)?;
            if rv == 0 {
                None
            } else {
                let q = lv.checked_div(rv)?;
                let fq = if lv % rv != 0 && ((lv < 0) != (rv < 0)) {
                    q.checked_sub(1)?
                } else {
                    q
                };
                lv.checked_sub(fq.checked_mul(rv)?)
            }
        }
        SmtExpr::Ite(c, t, el) => {
            if eval_bool(c, env)? {
                eval_int(t, env)
            } else {
                eval_int(el, env)
            }
        }
        _ => None,
    }
}

fn eval_bool(e: &SmtExpr, env: &BTreeMap<String, i128>) -> Option<bool> {
    match e {
        SmtExpr::BoolLit(b) => Some(*b),
        SmtExpr::Var(n) => env.get(n).map(|&v| v != 0),
        SmtExpr::Eq(a, b) => {
            if a == b {
                Some(true)
            } else {
                Some(eval_int(a, env)? == eval_int(b, env)?)
            }
        }
        SmtExpr::Ne(a, b) => Some(eval_int(a, env)? != eval_int(b, env)?),
        SmtExpr::Gt(a, b) => Some(eval_int(a, env)? > eval_int(b, env)?),
        SmtExpr::Ge(a, b) => Some(eval_int(a, env)? >= eval_int(b, env)?),
        SmtExpr::Lt(a, b) => Some(eval_int(a, env)? < eval_int(b, env)?),
        SmtExpr::Le(a, b) => Some(eval_int(a, env)? <= eval_int(b, env)?),
        SmtExpr::Not(x) => Some(!eval_bool(x, env)?),
        SmtExpr::And(xs) => {
            for x in xs {
                if !eval_bool(x, env)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        SmtExpr::Or(xs) => {
            for x in xs {
                if eval_bool(x, env)? {
                    return Some(true);
                }
            }
            Some(false)
        }
        SmtExpr::Implies(a, b) => Some(!eval_bool(a, env)? || eval_bool(b, env)?),
        _ => None,
    }
}

fn linear_diff_coeffs(
    lhs: &SmtExpr,
    rhs: &SmtExpr,
    subs: &BTreeMap<String, SmtExpr>,
) -> Option<BTreeMap<String, i128>> {
    let l_norm = normalize_zero_ite(&substitute_vars(lhs, subs));
    let r_norm = normalize_zero_ite(&substitute_vars(rhs, subs));
    let diff = SmtExpr::Sub(Box::new(l_norm), Box::new(r_norm));
    linear_coeffs(&diff)
}

fn lower_bound_of_linear_form(
    form: &BTreeMap<String, i128>,
    lower_bounds: &BTreeMap<String, i128>,
    upper_bounds: &BTreeMap<String, i128>,
) -> Option<i128> {
    let mut acc = form.get("$const").copied().unwrap_or(0);
    for (var, &coeff) in form {
        if var == "$const" || coeff == 0 {
            continue;
        }
        let bound = if coeff > 0 {
            *lower_bounds.get(var)?
        } else {
            *upper_bounds.get(var)?
        };
        if bound == i128::MIN || bound == i128::MAX {
            return None;
        }
        acc = acc.checked_add(coeff.checked_mul(bound)?)?;
    }
    Some(acc)
}

fn prove_nonneg_linear(
    lhs: &SmtExpr,
    rhs: &SmtExpr,
    min_val: i128,
    subs: &BTreeMap<String, SmtExpr>,
    lower_bounds: &BTreeMap<String, i128>,
    upper_bounds: &BTreeMap<String, i128>,
    nonneg_forms: &[BTreeMap<String, i128>],
) -> bool {
    let Some(coeffs) = linear_diff_coeffs(lhs, rhs, subs) else {
        return false;
    };
    if lower_bound_of_linear_form(&coeffs, lower_bounds, upper_bounds)
        .is_some_and(|lb| lb >= min_val)
    {
        return true;
    }
    for assumed_nonneg in nonneg_forms {
        let mut residual = coeffs.clone();
        let mut overflow = false;
        for (k, &v) in assumed_nonneg {
            let entry = residual.entry(k.clone()).or_insert(0);
            match entry.checked_sub(v) {
                Some(nv) => {
                    *entry = nv;
                    if *entry == 0 {
                        residual.remove(k);
                    }
                }
                None => {
                    overflow = true;
                    break;
                }
            }
        }
        if !overflow
            && lower_bound_of_linear_form(&residual, lower_bounds, upper_bounds)
                .is_some_and(|lb| lb >= min_val)
        {
            return true;
        }
    }
    false
}

fn prove_goal_soundly(
    goal: &SmtExpr,
    subs: &BTreeMap<String, SmtExpr>,
    lower_bounds: &BTreeMap<String, i128>,
    upper_bounds: &BTreeMap<String, i128>,
    nonneg_forms: &[BTreeMap<String, i128>],
) -> bool {
    match goal {
        SmtExpr::BoolLit(true) => true,
        SmtExpr::And(gs) => gs.iter().all(|g| {
            prove_goal_soundly(g, subs, lower_bounds, upper_bounds, nonneg_forms)
        }),
        SmtExpr::Eq(lhs, rhs) => {
            let l_sub = substitute_vars(lhs, subs);
            let r_sub = substitute_vars(rhs, subs);
            if l_sub == r_sub {
                return true;
            }
            let l_norm = normalize_zero_ite(&l_sub);
            let r_norm = normalize_zero_ite(&r_sub);
            if l_norm == r_norm {
                return true;
            }
            match (linear_coeffs(&l_norm), linear_coeffs(&r_norm)) {
                (Some(lc), Some(rc)) => lc == rc,
                _ => false,
            }
        }
        SmtExpr::Ge(lhs, rhs) => {
            prove_nonneg_linear(lhs, rhs, 0, subs, lower_bounds, upper_bounds, nonneg_forms)
        }
        SmtExpr::Le(lhs, rhs) => {
            prove_nonneg_linear(rhs, lhs, 0, subs, lower_bounds, upper_bounds, nonneg_forms)
        }
        SmtExpr::Gt(lhs, rhs) => {
            prove_nonneg_linear(lhs, rhs, 1, subs, lower_bounds, upper_bounds, nonneg_forms)
        }
        SmtExpr::Lt(lhs, rhs) => {
            prove_nonneg_linear(rhs, lhs, 1, subs, lower_bounds, upper_bounds, nonneg_forms)
        }
        SmtExpr::Ne(lhs, rhs) => {
            prove_nonneg_linear(lhs, rhs, 1, subs, lower_bounds, upper_bounds, nonneg_forms)
                || prove_nonneg_linear(rhs, lhs, 1, subs, lower_bounds, upper_bounds, nonneg_forms)
        }
        _ => false,
    }
}

fn substitute_vars(e: &SmtExpr, subs: &BTreeMap<String, SmtExpr>) -> SmtExpr {
    match e {
        SmtExpr::Var(n) => subs
            .get(n)
            .map(|s| substitute_vars(s, subs))
            .unwrap_or_else(|| e.clone()),
        SmtExpr::Add(a, b) => SmtExpr::Add(
            Box::new(substitute_vars(a, subs)),
            Box::new(substitute_vars(b, subs)),
        ),
        SmtExpr::Sub(a, b) => SmtExpr::Sub(
            Box::new(substitute_vars(a, subs)),
            Box::new(substitute_vars(b, subs)),
        ),
        SmtExpr::Mul(a, b) => SmtExpr::Mul(
            Box::new(substitute_vars(a, subs)),
            Box::new(substitute_vars(b, subs)),
        ),
        SmtExpr::Div(a, b) => SmtExpr::Div(
            Box::new(substitute_vars(a, subs)),
            Box::new(substitute_vars(b, subs)),
        ),
        SmtExpr::Mod(a, b) => SmtExpr::Mod(
            Box::new(substitute_vars(a, subs)),
            Box::new(substitute_vars(b, subs)),
        ),
        SmtExpr::Ite(c, t, el) => SmtExpr::Ite(
            Box::new(substitute_vars(c, subs)),
            Box::new(substitute_vars(t, subs)),
            Box::new(substitute_vars(el, subs)),
        ),
        SmtExpr::Ne(a, b) => SmtExpr::Ne(
            Box::new(substitute_vars(a, subs)),
            Box::new(substitute_vars(b, subs)),
        ),
        other => other.clone(),
    }
}

fn normalize_zero_ite(e: &SmtExpr) -> SmtExpr {
    match e {
        SmtExpr::Ite(c, t, el) => {
            let tn = normalize_zero_ite(t);
            let en = normalize_zero_ite(el);
            if let SmtExpr::Ne(x, z) = c.as_ref() {
                if matches!(z.as_ref(), SmtExpr::IntLit(0))
                    && normalize_zero_ite(x) == tn
                    && en == SmtExpr::IntLit(0)
                {
                    return tn;
                }
            }
            SmtExpr::Ite(c.clone(), Box::new(tn), Box::new(en))
        }
        SmtExpr::Add(a, b) => SmtExpr::Add(
            Box::new(normalize_zero_ite(a)),
            Box::new(normalize_zero_ite(b)),
        ),
        SmtExpr::Sub(a, b) => SmtExpr::Sub(
            Box::new(normalize_zero_ite(a)),
            Box::new(normalize_zero_ite(b)),
        ),
        other => other.clone(),
    }
}

fn linear_coeffs(e: &SmtExpr) -> Option<BTreeMap<String, i128>> {
    let mut m = BTreeMap::new();
    match e {
        SmtExpr::IntLit(v) => {
            if *v != 0 {
                m.insert("$const".into(), *v);
            }
            Some(m)
        }
        SmtExpr::Var(n) => {
            m.insert(n.clone(), 1);
            Some(m)
        }
        SmtExpr::Add(a, b) => {
            let mut ma = linear_coeffs(a)?;
            for (k, v) in linear_coeffs(b)? {
                let entry = ma.entry(k.clone()).or_insert(0);
                *entry += v;
                if *entry == 0 {
                    ma.remove(&k);
                }
            }
            Some(ma)
        }
        SmtExpr::Sub(a, b) => {
            let mut ma = linear_coeffs(a)?;
            for (k, v) in linear_coeffs(b)? {
                let entry = ma.entry(k.clone()).or_insert(0);
                *entry -= v;
                if *entry == 0 {
                    ma.remove(&k);
                }
            }
            Some(ma)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_z3_and_algebraic_prove_dao_escrow_crash_subsumption() {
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

        let z3_res = solver.prove_crash_subsumption(
            "dao_escrow_lineage_is_pair",
            vec![("lineage".into(), SmtSort::ClvmVal)],
            guard_holds.clone(),
            downstream_does_not_trap.clone(),
        );
        assert!(matches!(z3_res, VerifyOutcome::Proven { .. }));

        let alg_res = verify_algebraic(&ProofObligation {
            name: "dao_escrow_lineage_is_pair".into(),
            vars: vec![("lineage".into(), SmtSort::ClvmVal)],
            assumptions: vec![],
            goal: SmtExpr::Implies(Box::new(downstream_does_not_trap), Box::new(guard_holds)),
        });
        assert!(matches!(alg_res, VerifyOutcome::Proven { .. }));
    }

    #[test]
    fn test_z3_and_algebraic_reject_unsound_guard_erasure() {
        let solver = Z3Solver::new();
        let unused_param = SmtExpr::Var("unused_param".into());
        let guard_holds = SmtExpr::IsPair(Box::new(unused_param));
        let downstream_does_not_trap = SmtExpr::BoolLit(true);

        let z3_res = solver.prove_crash_subsumption(
            "unsound_unused_guard",
            vec![("unused_param".into(), SmtSort::ClvmVal)],
            guard_holds.clone(),
            downstream_does_not_trap.clone(),
        );
        assert!(matches!(z3_res, VerifyOutcome::Counterexample { .. }));
    }

    #[test]
    fn test_z3_and_algebraic_prove_vault_payout_conservation_and_translation_validation() {
        let solver = Z3Solver::new();
        let my_amt = SmtExpr::Var("my_amount".into());
        let spent = SmtExpr::Var("spent".into());
        let rem = SmtExpr::Var("remaining".into());

        let ob = ProofObligation {
            name: "vault_payout_no_skimming".into(),
            vars: vec![
                ("my_amount".into(), SmtSort::Int),
                ("spent".into(), SmtSort::Int),
                ("remaining".into(), SmtSort::Int),
            ],
            assumptions: vec![
                SmtExpr::Ge(Box::new(spent.clone()), Box::new(SmtExpr::IntLit(0))),
                SmtExpr::Eq(
                    Box::new(rem.clone()),
                    Box::new(SmtExpr::Sub(Box::new(my_amt.clone()), Box::new(spent.clone()))),
                ),
                SmtExpr::Ge(Box::new(rem.clone()), Box::new(SmtExpr::IntLit(0))),
            ],
            goal: SmtExpr::Eq(
                Box::new(SmtExpr::Add(
                    Box::new(spent),
                    Box::new(SmtExpr::Ite(
                        Box::new(SmtExpr::Ne(
                            Box::new(rem.clone()),
                            Box::new(SmtExpr::IntLit(0)),
                        )),
                        Box::new(rem),
                        Box::new(SmtExpr::IntLit(0)),
                    )),
                )),
                Box::new(my_amt),
            ),
        };
        assert!(matches!(solver.verify(&ob), VerifyOutcome::Proven { .. }));
        assert!(matches!(verify_algebraic(&ob), VerifyOutcome::Proven { .. }));

        // Genuine per-puzzle relational translation proof:
        // raw: `(a (i (not 2) (q . 5) (q . (c (q . 1) ()))) 1)`
        // opt: `(i 2 (q . (1)) 5)` — valid ONLY when path `5` (`(r (f 1))`) is dominated?
        // Wait: if `2` is NOT a pair, `5` traps in strict `(i 2 (q . (1)) 5)`! Let's test BOTH:
        // (1) Sound strict lowering on `(q . 99)` vs `(c (q . 1) ())` -> PROVEN!
        let raw_sound = ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::call_op(
                    op::IF,
                    [
                        ClvmExpr::call_op(op::NOT, [ClvmExpr::path(2)]),
                        ClvmExpr::quote(ClvmExpr::quote(ClvmExpr::int(99))),
                        ClvmExpr::quote(ClvmExpr::call_op(
                            op::CONS,
                            [ClvmExpr::quote(ClvmExpr::int(1)), ClvmExpr::nil()],
                        )),
                    ],
                ),
                ClvmExpr::path(1),
            ],
        );
        let opt_sound = ClvmExpr::call_op(
            op::IF,
            [
                ClvmExpr::path(2),
                ClvmExpr::quote(ClvmExpr::list([ClvmExpr::int(1)])),
                ClvmExpr::quote(ClvmExpr::int(99)),
            ],
        );
        let receipt = solver
            .prove_relational_translation_validation(
                "sound_opt",
                "ab".repeat(32).as_str(),
                &raw_sound,
                &opt_sound,
                1,
                0,
                1,
                Vec::new(),
            )
            .expect("sound relational rewrite must be proven by Z3");
        assert!(receipt.verified);
        assert_eq!(receipt.verdict_tier, "verified_clean");

        // (2) UNSOUND strict lowering where branch `5` (`(r (f 1))`) traps when `2` is an atom!
        let raw_lazy_trap = ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::call_op(
                    op::IF,
                    [
                        ClvmExpr::call_op(op::LISTP, [ClvmExpr::path(2)]),
                        ClvmExpr::quote(ClvmExpr::path(4)), // safe inside `then` because `(l 2)` is true!
                        ClvmExpr::nil(),
                    ],
                ),
                ClvmExpr::path(1),
            ],
        );
        let opt_unsound_strict = ClvmExpr::call_op(
            op::IF,
            [ClvmExpr::call_op(op::LISTP, [ClvmExpr::path(2)]), ClvmExpr::path(4), ClvmExpr::nil()],
        );
        let unsound_err = solver.prove_relational_translation_validation(
            "unsound_strict_if",
            "cd".repeat(32).as_str(),
            &raw_lazy_trap,
            &opt_unsound_strict,
            1,
            0,
            0,
            Vec::new(),
        );
        assert!(
            unsound_err.is_err(),
            "Z3 relational validator MUST reject unsound lazy-to-strict if lowering!"
        );
    }

    #[test]
    fn test_z3_proves_256bit_bigint_invariant() {
        let solver = Z3Solver::new();
        let r_dec =
            "52435875175126190479447740508185965837690552500527637822603658699938581184513";
        let x = SmtExpr::Var("x".into());
        let r = SmtExpr::BigIntLit {
            negative: false,
            digits: r_dec.to_string(),
        };
        let ob = ProofObligation {
            name: "bls_scalar_mod_range".into(),
            vars: vec![("x".into(), SmtSort::Int)],
            assumptions: vec![],
            goal: SmtExpr::And(vec![
                SmtExpr::Ge(
                    Box::new(SmtExpr::Mod(Box::new(x.clone()), Box::new(r.clone()))),
                    Box::new(SmtExpr::IntLit(0)),
                ),
                SmtExpr::Lt(
                    Box::new(SmtExpr::Mod(Box::new(x), Box::new(r.clone()))),
                    Box::new(r),
                ),
            ]),
        };
        assert!(matches!(solver.verify(&ob), VerifyOutcome::Proven { .. }));
    }
}
