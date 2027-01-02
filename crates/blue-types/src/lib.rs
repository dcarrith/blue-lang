//! Full Bidirectional Static Type Checker, Blood Typed-Effect Checker (`needs` / `fails`),
//! and Airtight Lifetime-Free Linear Capability Checker (`linear struct`, Decision D5 & v0.14.0).

use blue_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckedModuleSummary {
    pub linear_structs: BTreeSet<String>,
    pub struct_defs: BTreeMap<String, StructDecl>,
    pub fn_effects: BTreeMap<String, FnEffectSig>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnEffectSig {
    pub needs: BTreeSet<String>,
    pub fails: BTreeSet<String>,
    pub enforces_effects: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LinearState {
    Unconsumed,
    Consumed,
}

/// Map a Chia condition struct constructor to its canonical `needs` capability name.
pub fn condition_capability(struct_name: &str) -> Option<&'static str> {
    match struct_name {
        "CreateCoin" | "ReserveCreateCoin" | "ReserveCondition" => Some("Ledger.CreateCoin"),
        "ReserveFee" => Some("Ledger.ReserveFee"),
        "TransferNft" => Some("Nft.Transfer"),
        "RunTailCondition" => Some("Cat.RunTail"),
        "Remark" => Some("Ledger.Remark"),
        "AssertMyAmount" => Some("Coin.AssertAmount"),
        "AssertMyPuzzleHash" => Some("Coin.AssertPuzzleHash"),
        "AssertMyParentId" => Some("Coin.AssertParentId"),
        "AssertMyCoinId" => Some("Coin.AssertCoinId"),
        "AssertEphemeral" => Some("Coin.AssertEphemeral"),
        "CreateCoinAnnouncement" => Some("Announce.Coin"),
        "AssertCoinAnnouncement" => Some("Announce.AssertCoin"),
        "CreatePuzzleAnnouncement" => Some("Announce.Puzzle"),
        "AssertPuzzleAnnouncement" => Some("Announce.AssertPuzzle"),
        "ReceiveMessage" => Some("Msg.Receive"),
        "SendMessage" => Some("Msg.Send"),
        "AssertConcurrentSpend" | "AssertConcurrentPuzzle" => Some("Coin.AssertConcurrent"),
        "AggSigMe"
        | "AggSigParent"
        | "AggSigPuzzle"
        | "AggSigAmount"
        | "AggSigPuzzleAmount"
        | "AggSigParentAmount"
        | "AggSigParentPuzzle" => Some("Sig.AggSigMe"),
        "AggSigUnsafe" => Some("Sig.AggSigUnsafe"),
        "Softfork" => Some("Ledger.Softfork"),
        "AssertMyBirthSeconds"
        | "AssertMyBirthHeight"
        | "AssertSecondsRelative"
        | "AssertSecondsAbsolute"
        | "AssertHeightRelative"
        | "AssertHeightAbsolute"
        | "AssertBeforeSecondsRelative"
        | "AssertBeforeSecondsAbsolute"
        | "AssertBeforeHeightRelative"
        | "AssertBeforeHeightAbsolute" => Some("Time.Assert"),
        _ => None,
    }
}

/// Map a `consume(linear_token, action, ...)` sink to the condition capability it emits.
pub fn consume_action_capability(linear_type: &str, action: &str) -> Result<&'static str, String> {
    match (linear_type, action) {
        ("SingletonLineage", "advance") | ("SingletonLineage", "melt") => Ok("Ledger.CreateCoin"),
        ("MojoBalance", "pay_all") | ("MojoBalance", "pay_change") => Ok("Ledger.CreateCoin"),
        ("MojoBalance", "burn_fee") => Ok("Coin.AssertAmount"),
        ("TailMeltAuth", "run_tail") => Ok("Cat.RunTail"),
        (_, "drop_verified") => Ok("Coin.AssertAmount"),
        _ => Err(format!(
            "unknown linear consume action '{action}' on linear capability '{linear_type}'"
        )),
    }
}

fn make_field(name: &str, ty: TypeExpr, is_rest_spread: bool) -> StructField {
    StructField {
        name: name.to_string(),
        ty: Some(ty),
        fixed_value: None,
        is_rest_spread,
        is_ghost: false,
        ghost_invariant: None,
    }
}

fn make_fixed_op(code: i128) -> StructField {
    StructField {
        name: "opcode".to_string(),
        ty: Some(TypeExpr::Named("Int".into())),
        fixed_value: Some(Expr::Int(code)),
        is_rest_spread: false,
        is_ghost: false,
        ghost_invariant: None,
    }
}

fn builtin_struct_defs() -> BTreeMap<String, StructDecl> {
    let mut m = BTreeMap::new();
    let mut add = |name: &str, is_linear: bool, fields: Vec<StructField>| {
        m.insert(
            name.to_string(),
            StructDecl {
                exported: true,
                is_linear,
                name: name.to_string(),
                fields,
                span: Span::default(),
            },
        );
    };

    add(
        "SingletonLineage",
        true,
        vec![
            make_field("launcher_id", TypeExpr::Named("Bytes32".into()), false),
            make_field(
                "inner_puzzle_hash",
                TypeExpr::Named("Bytes32".into()),
                false,
            ),
            make_field("amount", TypeExpr::Named("Int".into()), false),
        ],
    );
    add(
        "MojoBalance",
        true,
        vec![make_field("amount", TypeExpr::Named("Int".into()), false)],
    );
    add(
        "TailMeltAuth",
        true,
        vec![
            make_field("tail_hash", TypeExpr::Named("Bytes32".into()), false),
            make_field("delta", TypeExpr::Named("Int".into()), false),
        ],
    );
    add(
        "Memos",
        false,
        vec![make_field("value", TypeExpr::Named("Any".into()), false)],
    );

    // Built-in Chia consensus condition structs
    add(
        "CreateCoin",
        false,
        vec![
            make_fixed_op(51),
            make_field("puzzle_hash", TypeExpr::Named("Bytes32".into()), false),
            make_field("amount", TypeExpr::Named("Int".into()), false),
            make_field("memos", TypeExpr::Named("Any".into()), true),
        ],
    );
    add(
        "ReserveCreateCoin",
        false,
        vec![
            make_fixed_op(-42),
            make_field("puzzle_hash", TypeExpr::Named("Bytes32".into()), false),
            make_field("amount", TypeExpr::Named("Int".into()), false),
            make_field("memos", TypeExpr::Named("Any".into()), true),
        ],
    );
    add(
        "SendMessage",
        false,
        vec![
            make_fixed_op(66),
            make_field("mode", TypeExpr::Named("Int".into()), false),
            make_field("message", TypeExpr::Named("Bytes".into()), false),
            make_field("receiver", TypeExpr::Named("Any".into()), true),
        ],
    );
    add(
        "ReceiveMessage",
        false,
        vec![
            make_fixed_op(67),
            make_field("mode", TypeExpr::Named("Int".into()), false),
            make_field("message", TypeExpr::Named("Bytes".into()), false),
            make_field("sender", TypeExpr::Named("Any".into()), true),
        ],
    );
    for (cname, code) in [
        ("AggSigParent", 43),
        ("AggSigPuzzle", 44),
        ("AggSigAmount", 45),
        ("AggSigPuzzleAmount", 46),
        ("AggSigParentAmount", 47),
        ("AggSigParentPuzzle", 48),
        ("AggSigUnsafe", 49),
        ("AggSigMe", 50),
    ] {
        add(
            cname,
            false,
            vec![
                make_fixed_op(code),
                make_field("public_key", TypeExpr::Named("PublicKey".into()), false),
                make_field("message", TypeExpr::Named("Bytes".into()), false),
            ],
        );
    }
    for (cname, code, fname) in [
        ("CreateCoinAnnouncement", 60, "message"),
        ("CreatePuzzleAnnouncement", 62, "message"),
    ] {
        add(
            cname,
            false,
            vec![
                make_fixed_op(code),
                make_field(fname, TypeExpr::Named("Bytes".into()), false),
            ],
        );
    }
    for (cname, code, fname) in [
        ("AssertCoinAnnouncement", 61, "id"),
        ("AssertPuzzleAnnouncement", 63, "id"),
        ("AssertConcurrentSpend", 64, "coin_id"),
        ("AssertConcurrentPuzzle", 65, "puzzle_hash"),
        ("AssertMyCoinId", 70, "coin_id"),
        ("AssertMyParentId", 71, "parent_id"),
        ("AssertMyPuzzleHash", 72, "puzzle_hash"),
    ] {
        add(
            cname,
            false,
            vec![
                make_fixed_op(code),
                make_field(fname, TypeExpr::Named("Bytes32".into()), false),
            ],
        );
    }
    for (cname, code, fname) in [
        ("ReserveFee", 52, "amount"),
        ("AssertMyAmount", 73, "amount"),
        ("AssertMyBirthSeconds", 74, "seconds"),
        ("AssertMyBirthHeight", 75, "height"),
        ("AssertSecondsRelative", 80, "seconds"),
        ("AssertSecondsAbsolute", 81, "seconds"),
        ("AssertHeightRelative", 82, "height"),
        ("AssertHeightAbsolute", 83, "height"),
        ("AssertBeforeSecondsRelative", 84, "seconds"),
        ("AssertBeforeSecondsAbsolute", 85, "seconds"),
        ("AssertBeforeHeightRelative", 86, "height"),
        ("AssertBeforeHeightAbsolute", 87, "height"),
    ] {
        add(
            cname,
            false,
            vec![
                make_fixed_op(code),
                make_field(fname, TypeExpr::Named("Int".into()), false),
            ],
        );
    }
    add("AssertEphemeral", false, vec![make_fixed_op(76)]);
    add(
        "Remark",
        false,
        vec![
            make_fixed_op(1),
            make_field("rest", TypeExpr::Named("Any".into()), true),
        ],
    );
    add(
        "Softfork",
        false,
        vec![
            make_fixed_op(90),
            make_field("cost", TypeExpr::Named("Int".into()), false),
            make_field("rest", TypeExpr::Named("Any".into()), true),
        ],
    );
    add(
        "RunTailCondition",
        false,
        vec![
            make_fixed_op(51),
            make_field("tail_reveal", TypeExpr::Named("Any".into()), false),
            make_field("tail_solution", TypeExpr::Named("Any".into()), false),
        ],
    );

    m
}

fn builtin_const_types() -> BTreeMap<String, TypeExpr> {
    let mut m = BTreeMap::new();
    for int_c in [
        "REMARK",
        "AGG_SIG_PARENT",
        "AGG_SIG_PUZZLE",
        "AGG_SIG_AMOUNT",
        "AGG_SIG_PUZZLE_AMOUNT",
        "AGG_SIG_PARENT_AMOUNT",
        "AGG_SIG_PARENT_PUZZLE",
        "AGG_SIG_UNSAFE",
        "AGG_SIG_ME",
        "CREATE_COIN",
        "RESERVE_FEE",
        "CREATE_COIN_ANNOUNCEMENT",
        "ASSERT_COIN_ANNOUNCEMENT",
        "CREATE_PUZZLE_ANNOUNCEMENT",
        "ASSERT_PUZZLE_ANNOUNCEMENT",
        "ASSERT_CONCURRENT_SPEND",
        "ASSERT_CONCURRENT_PUZZLE",
        "SEND_MESSAGE",
        "RECEIVE_MESSAGE",
        "ASSERT_MY_COIN_ID",
        "ASSERT_MY_PARENT_ID",
        "ASSERT_MY_PUZZLEHASH",
        "ASSERT_MY_AMOUNT",
        "ASSERT_MY_BIRTH_SECONDS",
        "ASSERT_MY_BIRTH_HEIGHT",
        "ASSERT_EPHEMERAL",
        "ASSERT_SECONDS_RELATIVE",
        "ASSERT_SECONDS_ABSOLUTE",
        "ASSERT_HEIGHT_RELATIVE",
        "ASSERT_HEIGHT_ABSOLUTE",
        "ASSERT_BEFORE_SECONDS_RELATIVE",
        "ASSERT_BEFORE_SECONDS_ABSOLUTE",
        "ASSERT_BEFORE_HEIGHT_RELATIVE",
        "ASSERT_BEFORE_HEIGHT_ABSOLUTE",
        "SENDER_COIN",
        "SENDER_PUZZLE",
        "SENDER_AMOUNT",
        "RECEIVER_COIN",
        "RECEIVER_PUZZLE",
        "RECEIVER_AMOUNT",
        "MSG_COIN_TO_COIN",
        "MSG_PUZZLE_TO_COIN",
        "MSG_PUZZLE_TO_PUZZLE",
        "MSG_SUPPLY_MODE",
        "MSG_VOTE_MODE",
        "MSG_REJECT_MODE",
        "SINGLETON_MELT_AMOUNT",
        "CAT_TAIL_MAGIC",
        "BPS_DENOMINATOR",
    ] {
        m.insert(int_c.to_string(), TypeExpr::Named("Int".into()));
    }
    for b32_c in [
        "SINGLETON_MOD_HASH_HASH",
        "SINGLETON_LAUNCHER_HASH_HASH",
        "CAT_MOD_HASH_HASH",
        "SINGLETON_MOD_HASH",
        "SINGLETON_LAUNCHER_HASH",
        "CAT_MOD_HASH",
        "H_NIL",
    ] {
        m.insert(b32_c.to_string(), TypeExpr::Named("Bytes32".into()));
    }
    m
}

fn is_primitive_type_name(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Bool"
            | "Bytes"
            | "Bytes32"
            | "Bytes48"
            | "PublicKey"
            | "Signature"
            | "K1PublicKey"
            | "R1PublicKey"
            | "K1Signature"
            | "R1Signature"
            | "String"
            | "Program"
            | "Any"
            | "Condition"
            | "CatCondition"
            | "NftCondition"
            | "ActionCondition"
            | "Memos"
            | "SingletonLineage"
            | "MojoBalance"
            | "TailMeltAuth"
    )
}

fn is_bytes_family_name(name: &str) -> bool {
    matches!(
        name,
        "Bytes"
            | "Bytes32"
            | "Bytes48"
            | "PublicKey"
            | "Signature"
            | "K1PublicKey"
            | "R1PublicKey"
            | "K1Signature"
            | "R1Signature"
            | "String"
    )
}

struct ModuleTypeEnv {
    linear_structs: BTreeSet<String>,
    all_structs: BTreeMap<String, StructDecl>,
    user_structs: BTreeMap<String, StructDecl>,
    type_aliases: BTreeMap<String, TypeExpr>,
    const_types: BTreeMap<String, TypeExpr>,
    fn_decls: BTreeMap<String, FnDecl>,
    fn_effects: BTreeMap<String, FnEffectSig>,
}

impl ModuleTypeEnv {
    fn resolve_type(&self, ty: &TypeExpr) -> TypeExpr {
        self.resolve_type_depth(ty, 0)
    }

    fn resolve_type_depth(&self, ty: &TypeExpr, depth: usize) -> TypeExpr {
        if depth > 12 {
            return ty.clone();
        }
        match ty {
            TypeExpr::Named(n) => {
                if let Some(target) = self.type_aliases.get(n) {
                    self.resolve_type_depth(target, depth + 1)
                } else {
                    TypeExpr::Named(n.clone())
                }
            }
            TypeExpr::List(inner) => {
                TypeExpr::List(Box::new(self.resolve_type_depth(inner, depth + 1)))
            }
            TypeExpr::Tuple(elems) => TypeExpr::Tuple(
                elems
                    .iter()
                    .map(|e| self.resolve_type_depth(e, depth + 1))
                    .collect(),
            ),
            TypeExpr::Union(parts) => {
                let mut flat = Vec::new();
                for p in parts {
                    match self.resolve_type_depth(p, depth + 1) {
                        TypeExpr::Union(sub) => {
                            for s in sub {
                                if !flat.contains(&s) {
                                    flat.push(s);
                                }
                            }
                        }
                        other => {
                            if !flat.contains(&other) {
                                flat.push(other);
                            }
                        }
                    }
                }
                if flat.len() == 1 {
                    flat.pop().unwrap()
                } else {
                    TypeExpr::Union(flat)
                }
            }
            TypeExpr::Fn { params, ret } => TypeExpr::Fn {
                params: params
                    .iter()
                    .map(|p| Param {
                        ty: self.resolve_type_depth(&p.ty, depth + 1),
                        ..p.clone()
                    })
                    .collect(),
                ret: Box::new(self.resolve_type_depth(ret, depth + 1)),
            },
            other => other.clone(),
        }
    }

    fn linear_type_label(&self, ty: &TypeExpr) -> Option<String> {
        let resolved = self.resolve_type(ty);
        self.linear_type_label_resolved(&resolved)
    }

    fn linear_type_label_resolved(&self, ty: &TypeExpr) -> Option<String> {
        match ty {
            TypeExpr::Named(n) if self.linear_structs.contains(n) => Some(n.clone()),
            TypeExpr::Tuple(elems) => {
                if elems.iter().any(|e| self.linear_type_label_resolved(e).is_some()) {
                    Some(ty.display_name())
                } else {
                    None
                }
            }
            TypeExpr::List(inner) => self
                .linear_type_label_resolved(inner)
                .map(|_| ty.display_name()),
            TypeExpr::Union(parts) => {
                if parts.iter().any(|p| self.linear_type_label_resolved(p).is_some()) {
                    Some(ty.display_name())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn validate_type_well_formed(&self, ty: &TypeExpr, line: usize, errors: &mut Vec<String>) {
        match ty {
            TypeExpr::Named(n) => {
                if !is_primitive_type_name(n)
                    && !self.all_structs.contains_key(n)
                    && !self.type_aliases.contains_key(n)
                {
                    errors.push(format!(
                        "UnknownTypeError at line {line}: unknown type '{n}'"
                    ));
                }
            }
            TypeExpr::List(inner) => self.validate_type_well_formed(inner, line, errors),
            TypeExpr::Tuple(elems) | TypeExpr::Union(elems) => {
                for e in elems {
                    self.validate_type_well_formed(e, line, errors);
                }
            }
            TypeExpr::Fn { params, ret } => {
                for p in params {
                    self.validate_type_well_formed(&p.ty, line, errors);
                }
                self.validate_type_well_formed(ret, line, errors);
            }
            TypeExpr::Nil | TypeExpr::Unit => {}
        }
    }

    fn is_condition_struct_name(&self, name: &str) -> bool {
        if condition_capability(name).is_some() {
            return true;
        }
        if let Some(sd) = self.all_structs.get(name) {
            return sd
                .fields
                .iter().find(|f| !f.is_ghost)
                .is_some_and(|f| f.name == "opcode" && f.fixed_value.is_some());
        }
        false
    }

    /// Bidirectional assignability check (`from <: to`), strictly forbidding linear laundering to `Any`.
    fn is_assignable(&self, from: &TypeExpr, to: &TypeExpr) -> bool {
        let f = self.resolve_type(from);
        let t = self.resolve_type(to);

        let from_is_linear = self.linear_type_label_resolved(&f).is_some();
        let to_is_linear = self.linear_type_label_resolved(&t).is_some();

        // Anti-laundering invariant: a linear type can NEVER coerce into a non-linear type (including `Any`)!
        if from_is_linear && !to_is_linear {
            return false;
        }
        // Conversely, an untyped `Any` cannot materialize a linear capability without construction.
        if !from_is_linear && to_is_linear {
            return false;
        }

        if f == t {
            return true;
        }

        if matches!(&t, TypeExpr::Named(n) if n == "Any") {
            return !from_is_linear;
        }
        if matches!(&f, TypeExpr::Named(n) if n == "Any") {
            return !to_is_linear;
        }

        if let TypeExpr::Union(f_parts) = &f {
            return f_parts.iter().all(|fp| self.is_assignable(fp, &t));
        }
        if let TypeExpr::Union(t_parts) = &t {
            return t_parts.iter().any(|tp| self.is_assignable(&f, tp));
        }

        match (&f, &t) {
            (TypeExpr::Nil, TypeExpr::Nil | TypeExpr::Unit | TypeExpr::List(_)) => true,
            (TypeExpr::Unit, TypeExpr::Nil | TypeExpr::Unit) => true,
            (TypeExpr::Nil, TypeExpr::Named(tn))
                if matches!(tn.as_str(), "Bytes" | "String" | "Memos") =>
            {
                true
            }
            (TypeExpr::Named(fnm), TypeExpr::Named(tnm)) => {
                if fnm == tnm {
                    return true;
                }
                // All fixed/specialized byte atoms are subtypes of `Bytes`.
                if is_bytes_family_name(fnm) && (tnm == "Bytes" || tnm == "String") {
                    return true;
                }
                // Secp256k1 / Secp256r1 byte-atom compatibility for `Bytes32` / `Bytes` test buffers
                if matches!(fnm.as_str(), "Bytes" | "Bytes32")
                    && matches!(
                        tnm.as_str(),
                        "K1PublicKey" | "R1PublicKey" | "K1Signature" | "R1Signature"
                    )
                {
                    return true;
                }
                // Builtin & custom condition structs are subtypes of `Condition`.
                if self.is_condition_struct_name(fnm)
                    && matches!(
                        tnm.as_str(),
                        "Condition" | "CatCondition" | "NftCondition" | "ActionCondition"
                    )
                {
                    return true;
                }
                if matches!(
                    fnm.as_str(),
                    "Condition" | "CatCondition" | "NftCondition" | "ActionCondition"
                ) && tnm == "Condition"
                {
                    return true;
                }
                if fnm == "Memos" && tnm == "Bytes" {
                    return true;
                }
                if fnm == "Program" && tnm == "Bytes" {
                    return false;
                }
                false
            }
            (TypeExpr::Named(fnm), TypeExpr::List(_)) if fnm == "Memos" => true,
            (TypeExpr::List(fa), TypeExpr::List(tb)) => self.is_assignable(fa, tb),
            (TypeExpr::Tuple(fs), TypeExpr::Tuple(ts)) if fs.len() == ts.len() => fs
                .iter()
                .zip(ts.iter())
                .all(|(a, b)| self.is_assignable(a, b)),
            (TypeExpr::Tuple(fs), TypeExpr::List(tb)) if fs.len() == 2 => {
                self.is_assignable(&fs[0], tb)
                    && self.is_assignable(&fs[1], &TypeExpr::List(tb.clone()))
            }
            (TypeExpr::Fn { .. }, TypeExpr::Named(tnm)) if tnm == "Program" => true,
            (TypeExpr::Named(fnm), TypeExpr::Fn { .. }) if fnm == "Program" => true,
            (
                TypeExpr::Fn {
                    params: fp,
                    ret: fr,
                },
                TypeExpr::Fn {
                    params: tp,
                    ret: tr,
                },
            ) => {
                let fp_var = fp.last().is_some_and(|p| p.is_rest_spread);
                let tp_var = tp.last().is_some_and(|p| p.is_rest_spread);
                if !fp_var && !tp_var && fp.len() != tp.len() {
                    return false;
                }
                self.is_assignable(fr, tr)
                    && fp
                        .iter()
                        .zip(tp.iter())
                        .all(|(a, b)| self.is_assignable(&b.ty, &a.ty))
            }
            _ => false,
        }
    }

    fn unify_branch_types(&self, a: &TypeExpr, b: &TypeExpr) -> TypeExpr {
        let ra = self.resolve_type(a);
        let rb = self.resolve_type(b);
        if ra == rb {
            return ra;
        }
        if matches!(ra, TypeExpr::Named(ref n) if n == "Any")
            && self.linear_type_label_resolved(&rb).is_none()
        {
            return TypeExpr::Named("Any".into());
        }
        if matches!(rb, TypeExpr::Named(ref n) if n == "Any")
            && self.linear_type_label_resolved(&ra).is_none()
        {
            return TypeExpr::Named("Any".into());
        }
        if self.is_assignable(&ra, &rb) {
            return rb;
        }
        if self.is_assignable(&rb, &ra) {
            return ra;
        }
        self.resolve_type(&TypeExpr::Union(vec![ra, rb]))
    }
}

pub fn check_module(module: &Module) -> Result<CheckedModuleSummary, Vec<String>> {
    let expanded_storage;
    let module = match blue_syntax::expand_std_imports(module) {
        Ok(Some(m)) => {
            expanded_storage = m;
            &expanded_storage
        }
        Ok(None) => module,
        Err(err) => return Err(vec![err]),
    };
    let mut errors = Vec::new();
    let mut linear_structs: BTreeSet<String> = [
        "SingletonLineage".to_string(),
        "MojoBalance".to_string(),
        "TailMeltAuth".to_string(),
    ]
    .into_iter()
    .collect();

    let mut all_structs = builtin_struct_defs();
    let mut user_structs = BTreeMap::new();
    let mut type_aliases = BTreeMap::new();
    let mut const_types = builtin_const_types();
    let mut fn_decls = BTreeMap::new();
    let mut fn_effects = BTreeMap::new();

    for item in &module.items {
        match item {
            Item::TypeAlias(ta) => {
                type_aliases.insert(ta.name.clone(), ta.target.clone());
            }
            Item::Struct(s) => {
                if s.is_linear {
                    linear_structs.insert(s.name.clone());
                }
                all_structs.insert(s.name.clone(), s.clone());
                user_structs.insert(s.name.clone(), s.clone());
            }
            Item::Const(c) => {
                const_types.insert(c.name.clone(), c.ty.clone());
            }
            Item::Fn(f) => {
                let enforces = !f.needs.is_empty() || !f.fails.is_empty();
                fn_effects.insert(
                    f.name.clone(),
                    FnEffectSig {
                        needs: f.needs.iter().cloned().collect(),
                        fails: f.fails.iter().cloned().collect(),
                        enforces_effects: enforces,
                    },
                );
                fn_decls.insert(f.name.clone(), f.clone());
            }
            Item::Verify(_) | Item::Test(_) => {}
        }
    }

    let mut env = ModuleTypeEnv {
        linear_structs,
        all_structs,
        user_structs,
        type_aliases,
        const_types,
        fn_decls,
        fn_effects,
    };

    // Compute transitive linear containment across all struct definitions!
    loop {
        let mut added = false;
        let names: Vec<String> = env.all_structs.keys().cloned().collect();
        for sname in names {
            if env.linear_structs.contains(&sname) {
                continue;
            }
            let has_linear_field = env.all_structs[&sname]
                .fields
                .iter()
                .filter(|f| !f.is_ghost)
                .any(|f| {
                    f.ty.as_ref()
                        .is_some_and(|fty| env.linear_type_label(fty).is_some())
                });
            if has_linear_field {
                env.linear_structs.insert(sname);
                added = true;
            }
        }
        if !added {
            break;
        }
    }

    // Validate well-formedness of type aliases, consts, structs (including `ghost` invariants), fns, verify, and tests
    for item in &module.items {
        match item {
            Item::TypeAlias(ta) => {
                env.validate_type_well_formed(&ta.target, ta.span.line, &mut errors);
            }
            Item::Const(c) => {
                env.validate_type_well_formed(&c.ty, c.span.line, &mut errors);
                check_const(c, &env, &mut errors);
            }
            Item::Struct(s) => {
                check_struct_decl(s, &env, &mut errors);
            }
            Item::Fn(f) => {
                check_fn(f, &env, &mut errors);
            }
            Item::Verify(v) => {
                check_verify_decl(v, &env, &mut errors);
            }
            Item::Test(t) => {
                check_test_decl(t, &env, &mut errors);
            }
        }
    }

    if errors.is_empty() {
        Ok(CheckedModuleSummary {
            linear_structs: env.linear_structs,
            struct_defs: env.user_structs,
            fn_effects: env.fn_effects,
        })
    } else {
        Err(errors)
    }
}

fn dummy_fn_for_pure_check(name: &str, line: usize) -> FnDecl {
    FnDecl {
        exported: false,
        is_inline: false,
        is_puzzle: false,
        is_spec: true,
        is_total: false,
        is_partial: false,
        abi: PuzzleAbi::ChiaStandard,
        name: name.to_string(),
        params: Vec::new(),
        ret_ty: None,
        needs: Vec::new(),
        fails: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        max_cost: None,
        body: Vec::new(),
        span: Span {
            start: 0,
            end: 0,
            line,
            col: 1,
        },
    }
}

fn check_const(c: &ConstDecl, env: &ModuleTypeEnv, errors: &mut Vec<String>) {
    let dummy = dummy_fn_for_pure_check(&format!("const::{}", c.name), c.span.line);
    let sig = FnEffectSig::default();
    let mut ctx = FnCheckCtx {
        fn_decl: &dummy,
        sig: &sig,
        env,
        in_spec_context: false,
        allow_emitted_observer: false,
        allow_struct_wildcard_pattern: false,
        var_types: BTreeMap::new(),
        linear_env: BTreeMap::new(),
        errors,
    };
    let val_ty = infer_and_check_expr(&c.value, Some(&c.ty), c.span.line, &mut ctx);
    // Allow `const X: Bytes = 128;` unsigned big-endian byte idiom supported by `blue-hir`
    let const_int_to_bytes = matches!(
        (env.resolve_type(&c.ty), &c.value),
        (TypeExpr::Named(n), Expr::Int(_)) if n == "Bytes" || n == "Bytes32" || n == "Bytes48"
    );
    if !const_int_to_bytes && !check_literal_bytes_compat(&c.value, &env.resolve_type(&c.ty)) && !env.is_assignable(&val_ty, &c.ty) {
        ctx.errors.push(format!(
            "TypeMismatchError at line {}: const '{}' declared as '{}', found '{}'",
            c.span.line,
            c.name,
            c.ty.display_name(),
            val_ty.display_name()
        ));
    }
}

fn check_struct_decl(s: &StructDecl, env: &ModuleTypeEnv, errors: &mut Vec<String>) {
    let mut field_scope = BTreeMap::new();
    for f in &s.fields {
        if f.is_ghost {
            continue;
        }
        if let Some(fty) = &f.ty {
            env.validate_type_well_formed(fty, s.span.line, errors);
            field_scope.insert(f.name.clone(), fty.clone());
        } else if f.fixed_value.is_some() {
            field_scope.insert(f.name.clone(), TypeExpr::Named("Any".into()));
        }
    }
    for f in &s.fields {
        if f.is_ghost {
            if let Some(inv) = &f.ghost_invariant {
                let dummy =
                    dummy_fn_for_pure_check(&format!("{}::ghost::{}", s.name, f.name), s.span.line);
                let sig = FnEffectSig::default();
                let mut ctx = FnCheckCtx {
                    fn_decl: &dummy,
                    sig: &sig,
                    env,
                    in_spec_context: true,
                    allow_emitted_observer: false,
                    allow_struct_wildcard_pattern: false,
                    var_types: field_scope.clone(),
                    linear_env: BTreeMap::new(),
                    errors,
                };
                let bool_ty = TypeExpr::Named("Bool".into());
                let inv_ty = infer_and_check_expr(inv, Some(&bool_ty), s.span.line, &mut ctx);
                if !env.is_assignable(&inv_ty, &bool_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {}: ghost invariant '{}.{}' must have type 'Bool', found '{}'",
                        s.span.line,
                        s.name,
                        f.name,
                        inv_ty.display_name()
                    ));
                }
            }
        }
    }
}

fn check_verify_decl(v: &VerifyDecl, env: &ModuleTypeEnv, errors: &mut Vec<String>) {
    let dummy = dummy_fn_for_pure_check(&format!("verify::{}", v.name), v.span.line);
    let sig = FnEffectSig::default();
    let mut ctx = FnCheckCtx {
        fn_decl: &dummy,
        sig: &sig,
        env,
        in_spec_context: true,
        allow_emitted_observer: false,
        allow_struct_wildcard_pattern: false,
        var_types: BTreeMap::new(),
        linear_env: BTreeMap::new(),
        errors,
    };
    for p in &v.params {
        env.validate_type_well_formed(&p.ty, v.span.line, ctx.errors);
        ctx.var_types.insert(p.name.clone(), p.ty.clone());
    }
    let bool_ty = TypeExpr::Named("Bool".into());
    for vs in &v.body {
        match vs {
            VerifyStmt::Assume(e) | VerifyStmt::Assert(e) => {
                let t = infer_and_check_expr(e, Some(&bool_ty), v.span.line, &mut ctx);
                if !env.is_assignable(&t, &bool_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {}: verify '{}' predicate must be 'Bool', found '{}'",
                        v.span.line,
                        v.name,
                        t.display_name()
                    ));
                }
            }
            VerifyStmt::Let { name, value } => {
                let t = infer_and_check_expr(value, None, v.span.line, &mut ctx);
                ctx.var_types.insert(name.clone(), t);
            }
        }
    }
}

fn check_test_decl(t: &TestDecl, env: &ModuleTypeEnv, errors: &mut Vec<String>) {
    let mut dummy = dummy_fn_for_pure_check(&format!("test::{}", t.name), t.span.line);
    dummy.is_spec = false;
    let sig = FnEffectSig::default();
    let mut ctx = FnCheckCtx {
        fn_decl: &dummy,
        sig: &sig,
        env,
        in_spec_context: false,
        allow_emitted_observer: false,
        allow_struct_wildcard_pattern: false,
        var_types: BTreeMap::new(),
        linear_env: BTreeMap::new(),
        errors,
    };
    let diverges = check_block(&t.body, &mut ctx);
    if !diverges {
        for (vname, (lty, state)) in &ctx.linear_env {
            if *state == LinearState::Unconsumed {
                ctx.errors.push(format!(
                    "LinearUnconsumedResourceError in test '{}' (line {}): linear capability '{vname}' ({lty}) exits scope without being consumed",
                    t.name, t.span.line
                ));
            }
        }
    }
}

struct FnCheckCtx<'a> {
    fn_decl: &'a FnDecl,
    sig: &'a FnEffectSig,
    env: &'a ModuleTypeEnv,
    in_spec_context: bool,
    allow_emitted_observer: bool,
    allow_struct_wildcard_pattern: bool,
    var_types: BTreeMap<String, TypeExpr>,
    linear_env: BTreeMap<String, (String, LinearState)>,
    errors: &'a mut Vec<String>,
}

impl<'a> FnCheckCtx<'a> {
    fn is_linear_type(&self, ty: &TypeExpr) -> Option<String> {
        self.env.linear_type_label(ty)
    }

    fn require_need(&mut self, cap: &str, line: usize) {
        if self.fn_decl.is_spec {
            self.errors.push(format!(
                "SpecPurityError at line {line}: `spec fn '{}'` cannot perform runtime effect '{cap}'",
                self.fn_decl.name
            ));
            return;
        }
        if !self.in_spec_context && self.sig.enforces_effects && !self.sig.needs.contains(cap) {
            self.errors.push(format!(
                "EffectViolation at line {line}: fn '{}' requires capability '{cap}' which is missing from `needs {{ ... }}`",
                self.fn_decl.name
            ));
        }
    }

    fn require_fail(&mut self, tag: &str, line: usize) {
        if self.fn_decl.is_spec {
            self.errors.push(format!(
                "SpecPurityError at line {line}: `spec fn '{}'` cannot fail with '{tag}'",
                self.fn_decl.name
            ));
            return;
        }
        if self.in_spec_context {
            return;
        }
        let is_ident_tag = tag
            .chars()
            .next()
            .map(|c| c.is_ascii_alphabetic())
            .unwrap_or(false)
            && !tag.contains(' ')
            && !tag.contains(':');
        if !self.fn_decl.fails.is_empty() && is_ident_tag && !self.sig.fails.contains(tag) {
            self.errors.push(format!(
                "UndeclaredFailureTag at line {line}: fn '{}' can fail with '{tag}', which is missing from `fails {{ ... }}`",
                self.fn_decl.name
            ));
        }
    }

    fn consume_linear_var(&mut self, var: &str, line: usize) -> Option<String> {
        if let Some((lty, state)) = self.linear_env.get_mut(var) {
            let lty_name = lty.clone();
            if *state == LinearState::Consumed {
                self.errors.push(format!(
                    "LinearDoubleSpendError at line {line}: linear capability '{var}' ({lty_name}) was already consumed"
                ));
            } else {
                *state = LinearState::Consumed;
            }
            Some(lty_name)
        } else {
            None
        }
    }

    fn ensure_not_shadowing_unconsumed(&mut self, name: &str, line: usize) {
        if let Some((old_lty, LinearState::Unconsumed)) = self.linear_env.get(name) {
            let old_lty = old_lty.clone();
            self.errors.push(format!(
                "LinearUnconsumedResourceError at line {line}: variable '{name}' shadows unconsumed linear capability ({old_lty}); consume it before rebinding"
            ));
        }
    }

    fn finish_lexical_linear_scope(&mut self, outer_keys: &BTreeSet<String>, line: usize) {
        let local_keys: Vec<String> = self
            .linear_env
            .keys()
            .filter(|k| !outer_keys.contains(*k))
            .cloned()
            .collect();
        for k in local_keys {
            if let Some((lty, state)) = self.linear_env.remove(&k) {
                if state == LinearState::Unconsumed {
                    self.errors.push(format!(
                        "LinearUnconsumedResourceError at line {line}: block-scoped linear capability '{k}' ({lty}) exits scope without being consumed"
                    ));
                }
            }
        }
    }
}

fn check_fn(f: &FnDecl, env: &ModuleTypeEnv, errors: &mut Vec<String>) {
    if f.is_spec && (!f.needs.is_empty() || !f.fails.is_empty()) {
        errors.push(format!(
            "SpecPurityError at line {}: `spec fn '{}'` must be pure and cannot declare `needs` or `fails`",
            f.span.line, f.name
        ));
    }

    for p in &f.params {
        env.validate_type_well_formed(&p.ty, f.span.line, errors);
        if f.is_spec && env.linear_type_label(&p.ty).is_some() {
            errors.push(format!(
                "SpecPurityError at line {}: `spec fn '{}'` cannot accept linear capability parameter '{}'",
                f.span.line, f.name, p.name
            ));
        }
    }
    if let Some(rt) = &f.ret_ty {
        env.validate_type_well_formed(rt, f.span.line, errors);
    }

    let sig = &env.fn_effects[&f.name];

    // 1. Check `requires`, `ensures`, and `decreases` in a pure non-consuming spec context
    {
        let mut spec_vars = BTreeMap::new();
        for p in &f.params {
            spec_vars.insert(p.name.clone(), p.ty.clone());
        }
        let mut spec_ctx = FnCheckCtx {
            fn_decl: f,
            sig,
            env,
            in_spec_context: true,
            allow_emitted_observer: false,
            allow_struct_wildcard_pattern: false,
            var_types: spec_vars.clone(),
            linear_env: BTreeMap::new(),
            errors,
        };
        let bool_ty = TypeExpr::Named("Bool".into());
        for req in &f.requires {
            let rt = infer_and_check_expr(req, Some(&bool_ty), f.span.line, &mut spec_ctx);
            if !env.is_assignable(&rt, &bool_ty) {
                spec_ctx.errors.push(format!(
                    "TypeMismatchError at line {}: `requires` clause in fn '{}' must be 'Bool', found '{}'",
                    f.span.line,
                    f.name,
                    rt.display_name()
                ));
            }
        }
        if let Some(dec) = &f.decreases {
            let int_ty = TypeExpr::Named("Int".into());
            let dt = infer_and_check_expr(dec, Some(&int_ty), f.span.line, &mut spec_ctx);
            if !env.is_assignable(&dt, &int_ty) {
                spec_ctx.errors.push(format!(
                    "TypeMismatchError at line {}: `decreases` measure in fn '{}' must be 'Int', found '{}'",
                    f.span.line,
                    f.name,
                    dt.display_name()
                ));
            }
        }

        if !f.ensures.is_empty() {
            let result_ty = f.ret_ty.clone().unwrap_or_else(|| {
                if !f.needs.is_empty() || f.is_puzzle {
                    TypeExpr::List(Box::new(TypeExpr::Named("Condition".into())))
                } else {
                    TypeExpr::Unit
                }
            });
            spec_ctx.var_types.insert("result".to_string(), result_ty);
            spec_ctx.allow_emitted_observer = true;
            for ens in &f.ensures {
                let et = infer_and_check_expr(ens, Some(&bool_ty), f.span.line, &mut spec_ctx);
                if !env.is_assignable(&et, &bool_ty) {
                    spec_ctx.errors.push(format!(
                        "TypeMismatchError at line {}: `ensures` clause in fn '{}' must be 'Bool', found '{}'",
                        f.span.line,
                        f.name,
                        et.display_name()
                    ));
                }
            }
        }
    }

    // 2. Check function body with full bidirectional type-checking and linear resource tracking
    let mut ctx = FnCheckCtx {
        fn_decl: f,
        sig,
        env,
        in_spec_context: f.is_spec,
        allow_emitted_observer: false,
        allow_struct_wildcard_pattern: false,
        var_types: BTreeMap::new(),
        linear_env: BTreeMap::new(),
        errors,
    };

    for p in &f.params {
        ctx.var_types.insert(p.name.clone(), p.ty.clone());
        if let Some(lty) = ctx.is_linear_type(&p.ty) {
            ctx.linear_env
                .insert(p.name.clone(), (lty, LinearState::Unconsumed));
        }
    }

    let diverges = check_block(&f.body, &mut ctx);
    if !diverges {
        for (vname, (lty, state)) in &ctx.linear_env {
            if *state == LinearState::Unconsumed {
                ctx.errors.push(format!(
                    "LinearUnconsumedResourceError in fn '{}' (line {}): linear capability '{vname}' ({lty}) exits scope without being consumed",
                    f.name, f.span.line
                ));
            }
        }
    }
}

fn check_literal_bytes_compat(expr: &Expr, resolved_target: &TypeExpr) -> bool {
    match (expr, resolved_target) {
        (Expr::Bytes(b), TypeExpr::Named(n)) => match n.as_str() {
            "Bytes" | "String" => true,
            "Bytes32" => b.len() == 32,
            "Bytes48" | "PublicKey" => b.len() == 48,
            "Signature" => b.len() == 96,
            "K1PublicKey" | "R1PublicKey" => b.len() == 33,
            "K1Signature" | "R1Signature" => b.len() == 64,
            _ => false,
        },
        (Expr::Bytes(_), TypeExpr::Union(parts)) => {
            parts.iter().any(|p| check_literal_bytes_compat(expr, p))
        }
        _ => false,
    }
}

fn check_scoped_block(stmts: &[Stmt], end_line: usize, ctx: &mut FnCheckCtx<'_>) -> bool {
    let outer_keys: BTreeSet<String> = ctx.linear_env.keys().cloned().collect();
    let diverges = check_block(stmts, ctx);
    if !diverges {
        ctx.finish_lexical_linear_scope(&outer_keys, end_line);
    } else {
        ctx.linear_env.retain(|k, _| outer_keys.contains(k));
    }
    diverges
}

fn matches_tup_proj(expr: &Expr, tup_name: &str, idx: usize, total: usize) -> bool {
    let mut expected = Expr::Ident(tup_name.to_string());
    for _ in 0..idx {
        expected = Expr::Field {
            base: Box::new(expected),
            field: "rest".into(),
        };
    }
    if idx + 1 < total {
        expected = Expr::Field {
            base: Box::new(expected),
            field: "first".into(),
        };
    }
    expr == &expected
}

fn is_followed_by_complete_tuple_unpack(tup_name: &str, rem: &[Stmt]) -> bool {
    // Check if `rem` starts with `k >= 2` consecutive `Stmt::Let` statements reading
    // `tup_name.first`, `tup_name.rest.first`, ..., `tup_name.rest^(k-1)` (covering 100% of the tuple)!
    let max_k = rem.len().min(16);
    for k in 2..=max_k {
        let all_match = (0..k).all(|i| match &rem[i] {
            Stmt::Let { value, .. } => matches_tup_proj(value, tup_name, i, k),
            _ => false,
        });
        if all_match {
            return true;
        }
    }
    false
}

/// Returns `true` if block unconditionally diverges via `fail` or `return`.
fn check_block(stmts: &[Stmt], ctx: &mut FnCheckCtx<'_>) -> bool {
    for (idx, stmt) in stmts.iter().enumerate() {
        let is_tail = idx + 1 == stmts.len();
        let rem = &stmts[idx + 1..];
        if check_stmt(stmt, is_tail, rem, ctx) {
            return true;
        }
    }
    false
}

fn check_stmt(
    stmt: &Stmt,
    is_tail_in_block: bool,
    remaining_stmts: &[Stmt],
    ctx: &mut FnCheckCtx<'_>,
) -> bool {
    match stmt {
        Stmt::Let {
            name,
            ty,
            value,
            span,
        } => {
            if let Some(t) = ty {
                ctx.env.validate_type_well_formed(t, span.line, ctx.errors);
            }
            let val_ty = infer_and_check_expr(value, ty.as_ref(), span.line, ctx);
            let effective_ty = if let Some(annot) = ty {
                let resolved_annot = ctx.env.resolve_type(annot);
                if ctx.is_linear_type(&val_ty).is_some() && ctx.is_linear_type(annot).is_none() {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {}: cannot erase linear capability of type '{}' into '{}'",
                        span.line,
                        val_ty.display_name(),
                        annot.display_name()
                    ));
                } else if !check_literal_bytes_compat(value, &resolved_annot)
                    && !ctx.env.is_assignable(&val_ty, annot)
                {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {}: variable '{name}' annotated as '{}', found '{}'",
                        span.line,
                        annot.display_name(),
                        val_ty.display_name()
                    ));
                }
                annot.clone()
            } else {
                val_ty.clone()
            };

            if name == "_" {
                if let Some(lty) = ctx.is_linear_type(&effective_ty).or_else(|| ctx.is_linear_type(&val_ty)) {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {}: cannot discard linear capability ({lty}) via `let _ = ...;`",
                        span.line
                    ));
                }
                return false;
            }

            // Clear any narrowed dotted-path overrides rooted at `name.` when `name` is rebound!
            let prefix = format!("{name}.");
            ctx.var_types.retain(|k, _| !k.starts_with(&prefix));
            ctx.var_types.insert(name.clone(), effective_ty.clone());
            // Synthetic tuple-destructuring binding `__tup_L_C` immediately unpacks its fields into subsequent `let`s
            // ONLY when `effective_ty` is a tuple AND `remaining_stmts` immediately unpacks 100% of its elements!
            let skip_for_complete_tuple_unpack = name.starts_with("__tup_")
                && matches!(ctx.env.resolve_type(&effective_ty), TypeExpr::Tuple(_))
                && is_followed_by_complete_tuple_unpack(name, remaining_stmts);
            if !skip_for_complete_tuple_unpack {
                ctx.ensure_not_shadowing_unconsumed(name, span.line);
                if let Some(lty) = ctx.is_linear_type(&effective_ty) {
                    ctx.linear_env
                        .insert(name.clone(), (lty, LinearState::Unconsumed));
                } else {
                    ctx.linear_env.remove(name);
                }
            }
            false
        }

        Stmt::LetStructDestructure {
            struct_name,
            bindings,
            allow_omitted,
            value,
            span,
        } => {
            let expected_ty = TypeExpr::Named(struct_name.clone());
            let val_ty = infer_and_check_expr(value, Some(&expected_ty), span.line, ctx);
            if !ctx.env.is_assignable(&val_ty, &expected_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {}: cannot destructure '{}' as struct '{struct_name}'",
                    span.line,
                    val_ty.display_name()
                ));
            }
            let Some(sdecl) = ctx.env.all_structs.get(struct_name).cloned() else {
                ctx.errors.push(format!(
                    "UnknownTypeError at line {}: unknown struct '{struct_name}' in destructuring binding",
                    span.line
                ));
                return false;
            };

            let mut bound_fields = BTreeSet::new();
            for (field_name, alias) in bindings {
                bound_fields.insert(field_name.as_str());
                let Some(sf) = sdecl
                    .fields
                    .iter()
                    .find(|f| !f.is_ghost && f.name == *field_name)
                else {
                    ctx.errors.push(format!(
                        "UnknownFieldError at line {}: struct '{struct_name}' has no runtime field '{field_name}'",
                        span.line
                    ));
                    continue;
                };
                let fty = sf
                    .ty
                    .clone()
                    .unwrap_or_else(|| TypeExpr::Named("Any".into()));
                if alias == "_" {
                    if let Some(lty) = ctx.is_linear_type(&fty) {
                        ctx.errors.push(format!(
                            "LinearLaunderingError at line {}: cannot discard linear field '{struct_name}.{field_name}' ({lty}) via `_`",
                            span.line
                        ));
                    }
                    continue;
                }
                ctx.ensure_not_shadowing_unconsumed(alias, span.line);
                ctx.var_types.insert(alias.clone(), fty.clone());
                if let Some(lty) = ctx.is_linear_type(&fty) {
                    ctx.linear_env
                        .insert(alias.clone(), (lty, LinearState::Unconsumed));
                } else {
                    ctx.linear_env.remove(alias);
                }
            }

            // Ensure no linear field was silently omitted (and if `!allow_omitted`, all runtime non-fixed fields are bound)
            for sf in sdecl.fields.iter().filter(|f| !f.is_ghost) {
                if !bound_fields.contains(sf.name.as_str()) {
                    if let Some(fty) = &sf.ty {
                        if let Some(lty) = ctx.is_linear_type(fty) {
                            ctx.errors.push(format!(
                                "LinearLaunderingError at line {}: destructuring '{struct_name}' omits linear field '{}' ({lty})",
                                span.line, sf.name
                            ));
                            continue;
                        }
                    }
                    if !*allow_omitted && sf.fixed_value.is_none() {
                        ctx.errors.push(format!(
                            "MissingFieldError at line {}: destructuring '{struct_name}' omits field '{}' (use `..` to ignore non-linear fields)",
                            span.line, sf.name
                        ));
                    }
                }
            }
            false
        }

        Stmt::Prove { expr, span } => {
            let saved_spec = ctx.in_spec_context;
            let saved_linear = ctx.linear_env.clone();
            ctx.in_spec_context = true;
            let bool_ty = TypeExpr::Named("Bool".into());
            let t = infer_and_check_expr(expr, Some(&bool_ty), span.line, ctx);
            if !ctx.env.is_assignable(&t, &bool_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {}: `prove!` assertion must have type 'Bool', found '{}'",
                    span.line,
                    t.display_name()
                ));
            }
            ctx.in_spec_context = saved_spec;
            // `prove! { ... }` is ghost/compile-time and never consumes runtime linear variables!
            ctx.linear_env = saved_linear;
            false
        }

        Stmt::Emit { condition, span } => {
            if ctx.fn_decl.is_spec {
                ctx.errors.push(format!(
                    "SpecPurityError at line {}: `spec fn '{}'` cannot `emit` runtime conditions",
                    span.line, ctx.fn_decl.name
                ));
            }
            let cond_ty = TypeExpr::Named("Condition".into());
            let actual = infer_and_check_expr(condition, Some(&cond_ty), span.line, ctx);
            if let Expr::StructInit { name, .. } = condition {
                if let Some(cap) = condition_capability(name) {
                    ctx.require_need(cap, span.line);
                }
            }
            if !ctx.env.is_assignable(&actual, &cond_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {}: `emit` expects a 'Condition', found '{}'",
                    span.line,
                    actual.display_name()
                ));
            }
            false
        }

        Stmt::Consume {
            token,
            action,
            args,
            span,
        } => {
            if ctx.fn_decl.is_spec {
                ctx.errors.push(format!(
                    "SpecPurityError at line {}: `spec fn '{}'` cannot `consume` linear capabilities",
                    span.line, ctx.fn_decl.name
                ));
            }
            for a in args {
                let _ = infer_and_check_expr(a, None, span.line, ctx);
            }
            match ctx.consume_linear_var(token, span.line) {
                Some(lty) => match consume_action_capability(&lty, action) {
                    Ok(cap) => ctx.require_need(cap, span.line),
                    Err(msg) => ctx.errors.push(format!("Line {}: {msg}", span.line)),
                },
                None => ctx.errors.push(format!(
                    "Line {}: `consume({token}, ...)` called on non-linear or unknown variable '{token}'",
                    span.line
                )),
            }
            false
        }

        Stmt::Assert {
            cond,
            fail_tag,
            span,
        } => {
            let bool_ty = TypeExpr::Named("Bool".into());
            let cond_ty = infer_and_check_expr(cond, Some(&bool_ty), span.line, ctx);
            if !ctx.env.is_assignable(&cond_ty, &bool_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {}: `assert` condition must be 'Bool', found '{}'",
                    span.line,
                    cond_ty.display_name()
                ));
            }
            if let Some(tag) = fail_tag {
                ctx.require_fail(tag, span.line);
            }
            // Apply flow-sensitive narrowing for downstream statements!
            let (narrowed_true, _) = narrow_types_for_cond(cond, &ctx.var_types, ctx.env);
            ctx.var_types = narrowed_true;
            false
        }

        Stmt::Fail { tag, span } => {
            ctx.require_fail(tag, span.line);
            true
        }

        Stmt::Return { value, span } => {
            let ret_val_ty = if let Some(v) = value {
                infer_and_check_expr(v, ctx.fn_decl.ret_ty.as_ref(), span.line, ctx)
            } else {
                TypeExpr::Unit
            };
            if let Some(expected_ret) = &ctx.fn_decl.ret_ty {
                let resolved_ret = ctx.env.resolve_type(expected_ret);
                if ctx.is_linear_type(&ret_val_ty).is_some()
                    && ctx.is_linear_type(expected_ret).is_none()
                {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {}: fn '{}' cannot return linear capability '{}' as '{}'",
                        span.line,
                        ctx.fn_decl.name,
                        ret_val_ty.display_name(),
                        expected_ret.display_name()
                    ));
                } else {
                    let lit_ok = value
                        .as_ref()
                        .is_some_and(|v| check_literal_bytes_compat(v, &resolved_ret));
                    let void_puzzle_return =
                        value.is_none() && (!ctx.fn_decl.needs.is_empty() || ctx.fn_decl.is_puzzle);
                    if !lit_ok
                        && !void_puzzle_return
                        && !ctx.env.is_assignable(&ret_val_ty, expected_ret)
                    {
                        ctx.errors.push(format!(
                            "TypeMismatchError at line {}: fn '{}' declared return type '{}', found '{}'",
                            span.line,
                            ctx.fn_decl.name,
                            expected_ret.display_name(),
                            ret_val_ty.display_name()
                        ));
                    }
                }
            } else if value.is_some() && ctx.is_linear_type(&ret_val_ty).is_some() {
                ctx.errors.push(format!(
                    "LinearLaunderingError at line {}: fn '{}' returns linear capability '{}' without declaring linear return type",
                    span.line,
                    ctx.fn_decl.name,
                    ret_val_ty.display_name()
                ));
            }
            for (vname, (lty, state)) in &ctx.linear_env {
                if *state == LinearState::Unconsumed {
                    ctx.errors.push(format!(
                        "LinearUnconsumedResourceError at return (line {}): linear capability '{vname}' ({lty}) not consumed before return",
                        span.line
                    ));
                }
            }
            true
        }

        Stmt::If {
            cond,
            then_branch,
            else_branch,
            span,
        } => {
            let bool_ty = TypeExpr::Named("Bool".into());
            let cond_ty = infer_and_check_expr(cond, Some(&bool_ty), span.line, ctx);
            if !ctx.env.is_assignable(&cond_ty, &bool_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {}: `if` condition must be 'Bool', found '{}'",
                    span.line,
                    cond_ty.display_name()
                ));
            }

            let saved_linear = ctx.linear_env.clone();
            let saved_types = ctx.var_types.clone();
            let (then_types, else_types) = narrow_types_for_cond(cond, &saved_types, ctx.env);

            ctx.var_types = then_types;
            let then_div = check_scoped_block(then_branch, span.line, ctx);
            let then_linear = ctx.linear_env.clone();

            ctx.linear_env = saved_linear;
            ctx.var_types = else_types.clone();
            let else_div = if let Some(eb) = else_branch {
                check_scoped_block(eb, span.line, ctx)
            } else {
                false
            };
            let else_linear = ctx.linear_env.clone();

            match (then_div, else_div) {
                (true, true) => {
                    ctx.var_types = saved_types;
                    true
                }
                (true, false) => {
                    // `then` diverged -> continuation executes strictly under `else_types`!
                    ctx.linear_env = else_linear;
                    ctx.var_types = else_types;
                    false
                }
                (false, true) => {
                    ctx.linear_env = then_linear;
                    let (t_types, _) = narrow_types_for_cond(cond, &saved_types, ctx.env);
                    ctx.var_types = t_types;
                    false
                }
                (false, false) => {
                    for (vname, (lty, t_state)) in &then_linear {
                        if let Some((_, e_state)) = else_linear.get(vname) {
                            if t_state != e_state {
                                ctx.errors.push(format!(
                                    "LinearBranchMismatchError at line {}: linear capability '{vname}' ({lty}) is {:?} in `then` branch but {:?} in `else` branch",
                                    span.line, t_state, e_state
                                ));
                            }
                        }
                    }
                    ctx.linear_env = then_linear;
                    ctx.var_types = saved_types;
                    false
                }
            }
        }

        Stmt::Expr(e) => {
            let line = ctx.fn_decl.span.line;
            let expr_ty = infer_and_check_expr(e, None, line, ctx);
            if let Some(lty) = ctx.is_linear_type(&expr_ty) {
                let valid_tail_linear_return = is_tail_in_block
                    && ctx
                        .fn_decl
                        .ret_ty
                        .as_ref()
                        .is_some_and(|rt| ctx.env.is_assignable(&expr_ty, rt));
                if !valid_tail_linear_return {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {line}: expression statement drops linear capability ({lty}) without consuming it"
                    ));
                }
            }
            false
        }
    }
}

fn expr_narrow_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            let b = expr_narrow_key(base)?;
            Some(format!("{b}.{field}"))
        }
        _ => None,
    }
}

fn is_synth_tup_chain(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(id) => id.starts_with("__tup_"),
        Expr::Field { base, .. } => is_synth_tup_chain(base),
        _ => false,
    }
}

fn infer_path_type_from_map(
    expr: &Expr,
    map: &BTreeMap<String, TypeExpr>,
    env: &ModuleTypeEnv,
) -> Option<TypeExpr> {
    if let Some(key) = expr_narrow_key(expr) {
        if let Some(t) = map.get(&key) {
            return Some(t.clone());
        }
    }
    match expr {
        Expr::Ident(name) => map.get(name).cloned(),
        Expr::Field { base, field } => {
            let bty = env.resolve_type(&infer_path_type_from_map(base, map, env)?);
            match (field.as_str(), bty) {
                ("first", TypeExpr::List(inner)) => Some(*inner),
                ("first", TypeExpr::Tuple(ts)) if !ts.is_empty() => Some(ts[0].clone()),
                ("rest", TypeExpr::List(inner)) => Some(TypeExpr::List(inner)),
                ("rest", TypeExpr::Tuple(ts)) if ts.len() == 2 => Some(ts[1].clone()),
                (fname, TypeExpr::Named(sname)) => env
                    .all_structs
                    .get(&sname)
                    .and_then(|sd| sd.fields.iter().find(|f| !f.is_ghost && f.name == fname))
                    .and_then(|sf| sf.ty.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

fn narrow_types_for_cond(
    cond: &Expr,
    base: &BTreeMap<String, TypeExpr>,
    env: &ModuleTypeEnv,
) -> (BTreeMap<String, TypeExpr>, BTreeMap<String, TypeExpr>) {
    let mut t_map = base.clone();
    let mut e_map = base.clone();

    match cond {
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            let (sub_t, sub_e) = narrow_types_for_cond(inner, base, env);
            return (sub_e, sub_t);
        }
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::BitAnd,
            left,
            right,
        } => {
            let (t1, _) = narrow_types_for_cond(left, base, env);
            let (t2, _) = narrow_types_for_cond(right, &t1, env);
            return (t2, e_map);
        }
        Expr::IsType {
            expr: target,
            ty: tested_ty,
        } => {
            if let Some(key) = expr_narrow_key(target) {
                let cur_opt = infer_path_type_from_map(target, base, env);
                if matches!(tested_ty, TypeExpr::Nil) {
                    t_map.insert(key.clone(), TypeExpr::Nil);
                    if let Some(cur) = cur_opt {
                        e_map.insert(key, strip_nil_type(&env.resolve_type(&cur)));
                    }
                } else if cur_opt
                    .as_ref()
                    .is_none_or(|cur| env.linear_type_label(cur).is_none())
                {
                    t_map.insert(key, tested_ty.clone());
                }
            }
        }
        _ => {}
    }

    (t_map, e_map)
}

fn strip_nil_type(ty: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::List(inner) => {
            // A non-nil `List<T>` in CLVM is guaranteed to be a cons cell `(T, List<T>)`!
            TypeExpr::Tuple(vec![(**inner).clone(), TypeExpr::List(inner.clone())])
        }
        TypeExpr::Union(parts) => {
            let kept: Vec<TypeExpr> = parts
                .iter()
                .filter(|p| !matches!(p, TypeExpr::Nil))
                .cloned()
                .collect();
            if kept.is_empty() {
                TypeExpr::Named("Any".into())
            } else if kept.len() == 1 {
                kept.into_iter().next().unwrap()
            } else {
                TypeExpr::Union(kept)
            }
        }
        other => other.clone(),
    }
}

fn parse_builtin_param_type(param_spec: &str) -> (bool, bool, TypeExpr) {
    let trimmed = param_spec.trim();
    let is_variadic = trimmed.starts_with("...");
    let rest = trimmed.trim_start_matches("...");
    let mut parts = rest.splitn(2, ':');
    let name_part = parts.next().unwrap_or("").trim();
    let is_optional = name_part.ends_with('?');
    let ty_str = parts.next().unwrap_or("Any").trim();
    let ty = Parser::parse_source(&format!("type __T = {ty_str};"))
        .ok()
        .and_then(|m| match m.items.into_iter().next() {
            Some(Item::TypeAlias(ta)) => Some(ta.target),
            _ => None,
        })
        .unwrap_or_else(|| TypeExpr::Named("Any".into()));
    (is_variadic, is_optional, ty)
}

fn parse_builtin_return_type(signature: &str) -> TypeExpr {
    if let Some((_, ret_part)) = signature.split_once("->") {
        let ty_str = ret_part.trim();
        Parser::parse_source(&format!("type __R = {ty_str};"))
            .ok()
            .and_then(|m| match m.items.into_iter().next() {
                Some(Item::TypeAlias(ta)) => Some(ta.target),
                _ => None,
            })
            .unwrap_or_else(|| TypeExpr::Named("Any".into()))
    } else {
        TypeExpr::Unit
    }
}

fn infer_and_check_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    line: usize,
    ctx: &mut FnCheckCtx<'_>,
) -> TypeExpr {
    match expr {
        Expr::Int(_) | Expr::BigInt { .. } => TypeExpr::Named("Int".into()),
        Expr::Bytes(b) => {
            let resolved_exp = expected.map(|t| ctx.env.resolve_type(t));
            let wants_named = |target: &str| match resolved_exp.as_ref() {
                Some(TypeExpr::Named(n)) => n == target,
                Some(TypeExpr::Union(parts)) => parts
                    .iter()
                    .any(|p| matches!(p, TypeExpr::Named(n) if n == target)),
                _ => false,
            };
            match b.len() {
                32 => TypeExpr::Named("Bytes32".into()),
                48 if wants_named("PublicKey") => TypeExpr::Named("PublicKey".into()),
                48 => TypeExpr::Named("Bytes48".into()),
                96 if wants_named("Signature") => TypeExpr::Named("Signature".into()),
                _ => TypeExpr::Named("Bytes".into()),
            }
        }
        Expr::Str(_) => TypeExpr::Named("Bytes".into()),
        Expr::Bool(_) => TypeExpr::Named("Bool".into()),
        Expr::Nil => TypeExpr::Nil,

        Expr::Ident(name) => {
            if ctx.allow_emitted_observer && name == "emitted" {
                return TypeExpr::Named("__EmittedObserver".into());
            }
            if !ctx.in_spec_context && ctx.linear_env.contains_key(name) {
                ctx.consume_linear_var(name, line);
            }
            if let Some(t) = ctx.var_types.get(name) {
                return t.clone();
            }
            if let Some(ct) = ctx.env.const_types.get(name) {
                return ct.clone();
            }
            if let Some(f) = ctx.env.fn_decls.get(name) {
                return TypeExpr::Fn {
                    params: f.params.clone(),
                    ret: Box::new(
                        f.ret_ty
                            .clone()
                            .unwrap_or_else(|| TypeExpr::Named("Any".into())),
                    ),
                };
            }
            ctx.errors.push(format!(
                "UnknownIdentifierError at line {line}: unknown identifier '{name}'"
            ));
            TypeExpr::Named("Any".into())
        }

        Expr::Unary { op, expr: inner } => {
            let inner_ty = infer_and_check_expr(inner, None, line, ctx);
            let resolved = ctx.env.resolve_type(&inner_ty);
            match op {
                UnaryOp::Neg => {
                    if matches!(
                        &resolved,
                        TypeExpr::Named(n)
                            if matches!(n.as_str(), "Int" | "PublicKey" | "Signature" | "Any")
                    ) {
                        resolved
                    } else {
                        ctx.errors.push(format!(
                            "TypeMismatchError at line {line}: unary `-` requires 'Int', 'PublicKey', or 'Signature', found '{}'",
                            inner_ty.display_name()
                        ));
                        TypeExpr::Named("Int".into())
                    }
                }
                UnaryOp::Not => {
                    let bool_ty = TypeExpr::Named("Bool".into());
                    if !ctx.env.is_assignable(&resolved, &bool_ty) {
                        ctx.errors.push(format!(
                            "TypeMismatchError at line {line}: unary `!` requires 'Bool', found '{}'",
                            inner_ty.display_name()
                        ));
                    }
                    bool_ty
                }
            }
        }

        Expr::Binary { op, left, right } => {
            let lt = infer_and_check_expr(left, None, line, ctx);
            let is_short_circuit = matches!(op, BinOp::LogAnd | BinOp::LogOr);
            let (t_vars, e_vars) = if is_short_circuit {
                narrow_types_for_cond(left, &ctx.var_types, ctx.env)
            } else {
                (ctx.var_types.clone(), ctx.var_types.clone())
            };
            let saved_vars = ctx.var_types.clone();
            let pre_rhs_linear = if is_short_circuit {
                Some(ctx.linear_env.clone())
            } else {
                None
            };
            if *op == BinOp::LogAnd {
                ctx.var_types = t_vars;
            } else if *op == BinOp::LogOr {
                ctx.var_types = e_vars;
            }
            let rt = infer_and_check_expr(right, None, line, ctx);
            if let Some(pre_lin) = pre_rhs_linear {
                for (k, (lty, pre_st)) in &pre_lin {
                    if *pre_st == LinearState::Unconsumed
                        && matches!(ctx.linear_env.get(k), Some((_, LinearState::Consumed)))
                    {
                        ctx.errors.push(format!(
                            "LinearBranchMismatchError at line {line}: cannot consume linear capability '{k}' ({lty}) on right-hand side of short-circuit `{op:?}`"
                        ));
                    }
                }
                ctx.linear_env = pre_lin;
            }
            ctx.var_types = saved_vars;

            check_binary_op(*op, left, &lt, right, &rt, line, ctx)
        }

        Expr::Field { base, field } => {
            // Check flow-sensitive narrowed dotted-path override (e.g. `!(sol.new_slot_data_hash is nil)`)!
            if let Some(key) = expr_narrow_key(expr) {
                if let Some(narrowed) = ctx.var_types.get(&key).cloned() {
                    return narrowed;
                }
            }

            // Postcondition `emitted.*` observer (`emitted.created_mojos`, `emitted.count`)
            if ctx.allow_emitted_observer
                && matches!(base.as_ref(), Expr::Ident(id) if id == "emitted")
            {
                return match field.as_str() {
                    "created_mojos" | "count" => TypeExpr::Named("Int".into()),
                    other => {
                        ctx.errors.push(format!(
                            "UnknownFieldError at line {line}: unknown `emitted` observer '.{other}' (expected `created_mojos`, `count`, or `has`)"
                        ));
                        TypeExpr::Named("Any".into())
                    }
                };
            }

            // Field projection borrows non-linear metadata without moving a linear variable!
            let base_ty = if let Expr::Ident(bname) = base.as_ref() {
                if let Some(t) = ctx.var_types.get(bname) {
                    t.clone()
                } else {
                    infer_and_check_expr(base, None, line, ctx)
                }
            } else {
                infer_and_check_expr(base, None, line, ctx)
            };

            let resolved_base = ctx.env.resolve_type(&base_ty);
            let is_synth_tuple_unpack = is_synth_tup_chain(base);
            let base_is_linear = ctx.is_linear_type(&resolved_base).is_some();
            if !ctx.in_spec_context
                && base_is_linear
                && !is_synth_tuple_unpack
                && !matches!(base.as_ref(), Expr::Ident(_))
            {
                ctx.errors.push(format!(
                    "LinearLaunderingError at line {line}: cannot project field '.{field}' from temporary linear value of type '{}' without binding and consuming it",
                    base_ty.display_name()
                ));
            }

            if field == "length" {
                let bytes_ty = TypeExpr::Named("Bytes".into());
                let list_ok = ctx.in_spec_context && matches!(resolved_base, TypeExpr::List(_));
                if !list_ok && !ctx.env.is_assignable(&resolved_base, &bytes_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: `.length` requires a byte atom ('Bytes'), found '{}'",
                        base_ty.display_name()
                    ));
                }
                return TypeExpr::Named("Int".into());
            }

            if field == "first" {
                let out_ty = match &resolved_base {
                    TypeExpr::List(inner) => (**inner).clone(),
                    TypeExpr::Tuple(ts) if !ts.is_empty() => ts[0].clone(),
                    TypeExpr::Named(n) if n == "Any" => TypeExpr::Named("Any".into()),
                    _ => {
                        ctx.errors.push(format!(
                            "TypeMismatchError at line {line}: `.first` requires a `List<T>` or tuple, found '{}'",
                            base_ty.display_name()
                        ));
                        TypeExpr::Named("Any".into())
                    }
                };
                if base_is_linear
                    && !is_synth_tuple_unpack
                    && !ctx.in_spec_context
                    && ctx.is_linear_type(&out_ty).is_some()
                {
                    ctx.errors.push(format!(
                        "LinearProjectionError at line {line}: cannot project linear element `.first` without destructuring `let (a, b) = ...;`"
                    ));
                }
                return out_ty;
            }

            if field == "rest" {
                let out_ty = match &resolved_base {
                    TypeExpr::List(_) => resolved_base.clone(),
                    TypeExpr::Tuple(ts) if ts.len() == 2 => ts[1].clone(),
                    TypeExpr::Tuple(ts) if ts.len() > 2 => TypeExpr::Tuple(ts[1..].to_vec()),
                    TypeExpr::Named(n) if n == "Any" => TypeExpr::Named("Any".into()),
                    TypeExpr::Named(sname) if ctx.env.all_structs.contains_key(sname) => {
                        if let Some(sf) = ctx.env.all_structs[sname]
                            .fields
                            .iter()
                            .find(|f| !f.is_ghost && f.name == "rest")
                        {
                            sf.ty
                                .clone()
                                .unwrap_or_else(|| TypeExpr::Named("Any".into()))
                        } else {
                            ctx.errors.push(format!(
                                "UnknownFieldError at line {line}: struct '{sname}' has no field 'rest'"
                            ));
                            TypeExpr::Named("Any".into())
                        }
                    }
                    _ => {
                        ctx.errors.push(format!(
                            "TypeMismatchError at line {line}: `.rest` requires a `List<T>` or tuple, found '{}'",
                            base_ty.display_name()
                        ));
                        TypeExpr::Named("Any".into())
                    }
                };
                if base_is_linear
                    && !is_synth_tuple_unpack
                    && !ctx.in_spec_context
                    && ctx.is_linear_type(&out_ty).is_some()
                {
                    ctx.errors.push(format!(
                        "LinearProjectionError at line {line}: cannot project linear element `.rest` without destructuring `let (a, b) = ...;`"
                    ));
                }
                return out_ty;
            }

            if matches!(&resolved_base, TypeExpr::Named(n) if n == "Any") {
                return TypeExpr::Named("Any".into());
            }

            if let TypeExpr::Named(sname) = &resolved_base {
                if let Some(sdecl) = ctx.env.all_structs.get(sname) {
                    if let Some(sf) = sdecl.fields.iter().find(|f| f.name == *field) {
                        if sf.is_ghost {
                            ctx.errors.push(format!(
                                "GhostFieldAccessError at line {line}: ghost invariant field '{sname}.{field}' does not exist at runtime"
                            ));
                            return TypeExpr::Named("Bool".into());
                        }
                        let fty = sf
                            .ty
                            .clone()
                            .unwrap_or_else(|| TypeExpr::Named("Int".into()));
                        if base_is_linear
                            && !ctx.in_spec_context
                            && ctx.is_linear_type(&fty).is_some()
                        {
                            ctx.errors.push(format!(
                                "LinearProjectionError at line {line}: cannot project linear field '{sname}.{field}' without destructuring `let {sname} {{ {field}, .. }} = ...;`"
                            ));
                        }
                        return fty;
                    }
                    ctx.errors.push(format!(
                        "UnknownFieldError at line {line}: struct '{sname}' has no field '{field}'"
                    ));
                    return TypeExpr::Named("Any".into());
                }
            }

            ctx.errors.push(format!(
                "TypeMismatchError at line {line}: cannot access field '.{field}' on value of type '{}'",
                base_ty.display_name()
            ));
            TypeExpr::Named("Any".into())
        }

        Expr::Index { base, index } => {
            let bty = infer_and_check_expr(base, None, line, ctx);
            let ity = infer_and_check_expr(index, None, line, ctx);
            let bytes_ty = TypeExpr::Named("Bytes".into());
            let int_ty = TypeExpr::Named("Int".into());
            if !ctx.env.is_assignable(&bty, &bytes_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: byte index `s[i]` requires 'Bytes', found '{}'",
                    bty.display_name()
                ));
            }
            if !ctx.env.is_assignable(&ity, &int_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: byte index `i` in `s[i]` must be 'Int', found '{}'",
                    ity.display_name()
                ));
            }
            bytes_ty
        }

        Expr::Slice { base, start, end } => {
            let bty = infer_and_check_expr(base, None, line, ctx);
            let bytes_ty = TypeExpr::Named("Bytes".into());
            let int_ty = TypeExpr::Named("Int".into());
            if !ctx.env.is_assignable(&bty, &bytes_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: byte slice `s[a..b]` requires 'Bytes', found '{}'",
                    bty.display_name()
                ));
            }
            if let Some(s) = start {
                let sty = infer_and_check_expr(s, Some(&int_ty), line, ctx);
                if !ctx.env.is_assignable(&sty, &int_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: slice start index must be 'Int', found '{}'",
                        sty.display_name()
                    ));
                }
            }
            if let Some(e) = end {
                let ety = infer_and_check_expr(e, Some(&int_ty), line, ctx);
                if !ctx.env.is_assignable(&ety, &int_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: slice end index must be 'Int', found '{}'",
                        ety.display_name()
                    ));
                }
            }
            bytes_ty
        }

        Expr::IsType { expr: inner, ty } => {
            ctx.env.validate_type_well_formed(ty, line, ctx.errors);
            // `x is T` inspects runtime structure without consuming a linear variable if `x` is an ident
            if let Expr::Ident(vname) = inner.as_ref() {
                if !ctx.var_types.contains_key(vname) && !ctx.env.const_types.contains_key(vname) {
                    let _ = infer_and_check_expr(inner, None, line, ctx);
                }
            } else {
                let _ = infer_and_check_expr(inner, None, line, ctx);
            }
            TypeExpr::Named("Bool".into())
        }

        Expr::Cast { expr: inner, ty } => {
            ctx.env.validate_type_well_formed(ty, line, ctx.errors);
            let inner_ty = infer_and_check_expr(inner, None, line, ctx);
            let src_lin = ctx.is_linear_type(&inner_ty);
            let dst_lin = ctx.is_linear_type(ty);
            if src_lin.is_some() && src_lin != dst_lin {
                ctx.errors.push(format!(
                    "LinearLaunderingError at line {line}: cannot cast linear capability '{}' to '{}'",
                    inner_ty.display_name(),
                    ty.display_name()
                ));
            }
            ty.clone()
        }

        Expr::Invoke { callee, args } => {
            // Postcondition `emitted.count(CreateCoin)` and `emitted.has(CreateCoin { ... })`
            if ctx.allow_emitted_observer {
                if let Expr::Field { base, field } = callee.as_ref() {
                    if matches!(base.as_ref(), Expr::Ident(id) if id == "emitted") {
                        return check_emitted_observer_call(field, args, line, ctx);
                    }
                }
            }

            // Module function called with `...spread` (`main(a, ...sol)`)
            if let Expr::Ident(cname) = callee.as_ref() {
                if !ctx.var_types.contains_key(cname) && ctx.env.fn_decls.contains_key(cname) {
                    let f = ctx.env.fn_decls[cname].clone();
                    for (i, item) in args.iter().enumerate() {
                        match item {
                            ListItem::Elem(e) => {
                                let expected_p = f
                                    .params
                                    .get(i)
                                    .or_else(|| f.params.last().filter(|p| p.is_rest_spread));
                                let exp_ty = expected_p.map(|p| &p.ty);
                                let arg_ty = infer_and_check_expr(e, exp_ty, line, ctx);
                                if let Some(lty) = ctx.is_linear_type(&arg_ty) {
                                    let param_is_lin =
                                        exp_ty.is_some_and(|pt| ctx.is_linear_type(pt).is_some());
                                    if !param_is_lin {
                                        ctx.errors.push(format!(
                                            "LinearLaunderingError at line {line}: cannot pass linear capability ({lty}) into non-linear parameter of fn '{cname}'"
                                        ));
                                    }
                                }
                            }
                            ListItem::Spread(e) => {
                                let arg_ty = infer_and_check_expr(e, None, line, ctx);
                                if let Some(lty) = ctx.is_linear_type(&arg_ty) {
                                    ctx.errors.push(format!(
                                        "LinearLaunderingError at line {line}: cannot spread linear list ({lty}) into invocation of fn '{cname}'"
                                    ));
                                }
                            }
                        }
                    }
                    if let Some(callee_sig) = ctx.env.fn_effects.get(cname) {
                        for cap in &callee_sig.needs {
                            ctx.require_need(cap, line);
                        }
                        for tag in &callee_sig.fails {
                            ctx.require_fail(tag, line);
                        }
                    }
                    return f.ret_ty.unwrap_or_else(|| {
                        if !f.needs.is_empty() || f.is_puzzle {
                            TypeExpr::List(Box::new(TypeExpr::Named("Condition".into())))
                        } else {
                            TypeExpr::Unit
                        }
                    });
                }
            }

            let callee_ty = infer_and_check_expr(callee, None, line, ctx);
            let resolved_callee = ctx.env.resolve_type(&callee_ty);
            let fn_params = match &resolved_callee {
                TypeExpr::Fn { params, .. } => Some(params.as_slice()),
                _ => None,
            };
            for (i, item) in args.iter().enumerate() {
                match item {
                    ListItem::Elem(e) => {
                        let expected_p = fn_params.and_then(|ps| {
                            ps.get(i)
                                .or_else(|| ps.last().filter(|p| p.is_rest_spread))
                        });
                        let exp_ty = expected_p.map(|p| &p.ty);
                        let arg_ty = infer_and_check_expr(e, exp_ty, line, ctx);
                        if let Some(lty) = ctx.is_linear_type(&arg_ty) {
                            let param_is_lin =
                                exp_ty.is_some_and(|pt| ctx.is_linear_type(pt).is_some());
                            if !param_is_lin {
                                ctx.errors.push(format!(
                                    "LinearLaunderingError at line {line}: cannot pass linear capability ({lty}) to non-linear or untyped invocation parameter"
                                ));
                            }
                        }
                    }
                    ListItem::Spread(e) => {
                        let arg_ty = infer_and_check_expr(e, None, line, ctx);
                        if let Some(lty) = ctx.is_linear_type(&arg_ty) {
                            ctx.errors.push(format!(
                                "LinearLaunderingError at line {line}: cannot spread linear capability ({lty}) into dynamic invocation"
                            ));
                        }
                    }
                }
            }
            match resolved_callee {
                TypeExpr::Fn { ret, .. } => *ret,
                TypeExpr::Named(n) if n == "Any" || n == "Program" => {
                    TypeExpr::Named("Any".into())
                }
                other => {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: cannot invoke non-callable expression of type '{}'",
                        other.display_name()
                    ));
                    TypeExpr::Named("Any".into())
                }
            }
        }

        Expr::Call { callee, args } => check_call_expr(callee, args, line, ctx),

        Expr::StructInit { name, fields } => check_struct_init(name, fields, line, ctx),

        Expr::ListLit(items) => {
            let expected_elem = expected
                .map(|t| ctx.env.resolve_type(t))
                .and_then(|rt| match rt {
                    TypeExpr::List(inner) => Some(*inner),
                    TypeExpr::Union(parts) => parts.into_iter().find_map(|p| match p {
                        TypeExpr::List(inner) => Some(*inner),
                        _ => None,
                    }),
                    _ => None,
                });

            let mut elem_ty: Option<TypeExpr> = None;
            for item in items {
                match item {
                    ListItem::Elem(e) => {
                        let t = infer_and_check_expr(e, expected_elem.as_ref(), line, ctx);
                        if matches!(&expected_elem, Some(TypeExpr::Named(n)) if n == "Any") {
                            if let Some(lty) = ctx.is_linear_type(&t) {
                                ctx.errors.push(format!(
                                    "LinearLaunderingError at line {line}: cannot store linear capability ({lty}) inside `List<Any>`"
                                ));
                            }
                        }
                        elem_ty = Some(match elem_ty {
                            None => t,
                            Some(prev) => ctx.env.unify_branch_types(&prev, &t),
                        });
                    }
                    ListItem::Spread(e) => {
                        let st = infer_and_check_expr(e, None, line, ctx);
                        let rst = ctx.env.resolve_type(&st);
                        match rst {
                            TypeExpr::List(inner) => {
                                elem_ty = Some(match elem_ty {
                                    None => *inner,
                                    Some(prev) => ctx.env.unify_branch_types(&prev, &inner),
                                });
                            }
                            TypeExpr::Nil => {}
                            TypeExpr::Named(n) if n == "Any" => {
                                elem_ty = Some(match elem_ty {
                                    None => TypeExpr::Named("Any".into()),
                                    Some(prev) => prev,
                                });
                            }
                            other => {
                                ctx.errors.push(format!(
                                    "TypeMismatchError at line {line}: list spread `...expr` requires `List<T>`, found '{}'",
                                    other.display_name()
                                ));
                            }
                        }
                    }
                }
            }
            TypeExpr::List(Box::new(
                elem_ty
                    .or(expected_elem)
                    .unwrap_or_else(|| TypeExpr::Named("Any".into())),
            ))
        }

        Expr::Tuple(elems) => {
            if elems.is_empty() {
                return TypeExpr::Unit;
            }
            let expected_elems = expected
                .map(|t| ctx.env.resolve_type(t))
                .and_then(|rt| match rt {
                    TypeExpr::Tuple(ts) if ts.len() == elems.len() => Some(ts),
                    _ => None,
                });
            let mut out = Vec::with_capacity(elems.len());
            for (idx, e) in elems.iter().enumerate() {
                let exp_i = expected_elems.as_ref().and_then(|ts| ts.get(idx));
                let et = infer_and_check_expr(e, exp_i, line, ctx);
                if matches!(exp_i, Some(TypeExpr::Named(n)) if n == "Any") {
                    if let Some(lty) = ctx.is_linear_type(&et) {
                        ctx.errors.push(format!(
                            "LinearLaunderingError at line {line}: cannot erase linear tuple element ({lty}) into `Any`"
                        ));
                    }
                }
                out.push(et);
            }
            TypeExpr::Tuple(out)
        }

        Expr::Block { stmts, expr: tail } => {
            let saved_vars = ctx.var_types.clone();
            let outer_keys: BTreeSet<String> = ctx.linear_env.keys().cloned().collect();
            let diverges = check_block(stmts, ctx);
            let tail_ty = infer_and_check_expr(tail, expected, line, ctx);
            if !diverges {
                ctx.finish_lexical_linear_scope(&outer_keys, line);
            } else {
                ctx.linear_env.retain(|k, _| outer_keys.contains(k));
            }
            ctx.var_types = saved_vars;
            tail_ty
        }

        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let bool_ty = TypeExpr::Named("Bool".into());
            let cty = infer_and_check_expr(cond, Some(&bool_ty), line, ctx);
            if !ctx.env.is_assignable(&cty, &bool_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: `if` condition must be 'Bool', found '{}'",
                    cty.display_name()
                ));
            }
            let saved_linear = ctx.linear_env.clone();
            let saved_types = ctx.var_types.clone();
            let (t_types, e_types) = narrow_types_for_cond(cond, &saved_types, ctx.env);

            ctx.var_types = t_types;
            let tt = infer_and_check_expr(then_expr, expected, line, ctx);
            let then_linear = ctx.linear_env.clone();

            ctx.linear_env = saved_linear;
            ctx.var_types = e_types;
            let et = infer_and_check_expr(else_expr, expected, line, ctx);
            let else_linear = ctx.linear_env.clone();

            for (vname, (lty, t_state)) in &then_linear {
                if let Some((_, e_state)) = else_linear.get(vname) {
                    if t_state != e_state {
                        ctx.errors.push(format!(
                            "LinearBranchMismatchError at line {line}: linear capability '{vname}' ({lty}) is {:?} in `then` arm but {:?} in `else` arm",
                            t_state, e_state
                        ));
                    }
                }
            }
            ctx.linear_env = then_linear;
            ctx.var_types = saved_types;
            ctx.env.unify_branch_types(&tt, &et)
        }

        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            let lty = infer_and_check_expr(list_expr, None, line, ctx);
            let rlty = ctx.env.resolve_type(&lty);
            let item_ty = match rlty {
                TypeExpr::List(inner) => *inner,
                TypeExpr::Nil => TypeExpr::Named("Any".into()),
                TypeExpr::Named(n) if n == "Any" => TypeExpr::Named("Any".into()),
                other => {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: `for .. in list` requires `List<T>`, found '{}'",
                        other.display_name()
                    ));
                    TypeExpr::Named("Any".into())
                }
            };
            let init_ty = infer_and_check_expr(init_expr, expected, line, ctx);
            let saved_vars = ctx.var_types.clone();
            let pre_loop_linear = ctx.linear_env.clone();
            let outer_keys: BTreeSet<String> = pre_loop_linear.keys().cloned().collect();

            ctx.ensure_not_shadowing_unconsumed(item_var, line);
            ctx.ensure_not_shadowing_unconsumed(acc_var, line);
            ctx.var_types.insert(item_var.clone(), item_ty.clone());
            ctx.var_types.insert(acc_var.clone(), init_ty.clone());
            let item_lin = ctx.is_linear_type(&item_ty);
            let acc_lin = ctx.is_linear_type(&init_ty);
            if let Some(ref il) = item_lin {
                ctx.linear_env
                    .insert(item_var.clone(), (il.clone(), LinearState::Unconsumed));
            } else {
                ctx.linear_env.remove(item_var);
            }
            if let Some(ref al) = acc_lin {
                ctx.linear_env
                    .insert(acc_var.clone(), (al.clone(), LinearState::Unconsumed));
            } else {
                ctx.linear_env.remove(acc_var);
            }

            let diverges = check_block(body_stmts, ctx);
            let step_ty = infer_and_check_expr(result_expr, Some(&init_ty), line, ctx);

            for k in &outer_keys {
                if k == item_var || k == acc_var {
                    continue;
                }
                if let Some((olty, LinearState::Unconsumed)) = pre_loop_linear.get(k) {
                    if matches!(ctx.linear_env.get(k), Some((_, LinearState::Consumed))) {
                        ctx.errors.push(format!(
                            "LinearLoopConsumeError at line {line}: cannot consume outer linear capability '{k}' ({olty}) inside `for..fold` loop (loop may execute 0 or multiple times)"
                        ));
                    }
                }
            }
            if !diverges {
                if let Some(ref il) = item_lin {
                    if matches!(
                        ctx.linear_env.get(item_var),
                        Some((_, LinearState::Unconsumed))
                    ) {
                        ctx.errors.push(format!(
                            "LinearUnconsumedResourceError at line {line}: linear loop element '{item_var}' ({il}) must be consumed on every iteration"
                        ));
                    }
                }
                if let Some(ref al) = acc_lin {
                    if matches!(
                        ctx.linear_env.get(acc_var),
                        Some((_, LinearState::Unconsumed))
                    ) {
                        ctx.errors.push(format!(
                            "LinearUnconsumedResourceError at line {line}: linear fold accumulator '{acc_var}' ({al}) must be consumed on every iteration"
                        ));
                    }
                    if ctx.is_linear_type(&step_ty).is_none() {
                        ctx.errors.push(format!(
                            "LinearLaunderingError at line {line}: linear `for..fold` accumulator ({al}) step result is non-linear ('{}')",
                            step_ty.display_name()
                        ));
                    }
                }
                ctx.linear_env.remove(item_var);
                ctx.linear_env.remove(acc_var);
                ctx.finish_lexical_linear_scope(&outer_keys, line);
            }
            if !ctx.env.is_assignable(&step_ty, &init_ty) && !ctx.env.is_assignable(&init_ty, &step_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: `for..fold` accumulator initialized as '{}', but step produces '{}'",
                    init_ty.display_name(),
                    step_ty.display_name()
                ));
            }
            ctx.linear_env = pre_loop_linear;
            ctx.var_types = saved_vars;
            ctx.env.unify_branch_types(&init_ty, &step_ty)
        }

        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            let lty = infer_and_check_expr(list_expr, None, line, ctx);
            let rlty = ctx.env.resolve_type(&lty);
            let item_ty = match rlty {
                TypeExpr::List(inner) => *inner,
                TypeExpr::Nil => TypeExpr::Named("Any".into()),
                TypeExpr::Named(n) if n == "Any" => TypeExpr::Named("Any".into()),
                other => {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: `for .. in list` requires `List<T>`, found '{}'",
                        other.display_name()
                    ));
                    TypeExpr::Named("Any".into())
                }
            };
            let saved_vars = ctx.var_types.clone();
            let pre_loop_linear = ctx.linear_env.clone();
            let outer_keys: BTreeSet<String> = pre_loop_linear.keys().cloned().collect();

            ctx.ensure_not_shadowing_unconsumed(item_var, line);
            ctx.var_types.insert(item_var.clone(), item_ty.clone());
            let item_lin = ctx.is_linear_type(&item_ty);
            if let Some(ref il) = item_lin {
                if filter_cond.is_some() {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {line}: cannot filter `for {item_var} in ... if ...` when element carries linear capability ({il}) — filtered elements would be silently dropped"
                    ));
                }
                ctx.linear_env
                    .insert(item_var.clone(), (il.clone(), LinearState::Unconsumed));
            } else {
                ctx.linear_env.remove(item_var);
            }
            if let Some(fc) = filter_cond {
                let bool_ty = TypeExpr::Named("Bool".into());
                let fct = infer_and_check_expr(fc, Some(&bool_ty), line, ctx);
                if !ctx.env.is_assignable(&fct, &bool_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: `for..if` filter must be 'Bool', found '{}'",
                        fct.display_name()
                    ));
                }
                let (t_vars, _) = narrow_types_for_cond(fc, &ctx.var_types, ctx.env);
                ctx.var_types = t_vars;
            }
            let diverges = check_block(body_stmts, ctx);
            let elem_ty = infer_and_check_expr(result_expr, None, line, ctx);
            for k in &outer_keys {
                if k == item_var {
                    continue;
                }
                if let Some((olty, LinearState::Unconsumed)) = pre_loop_linear.get(k) {
                    if matches!(ctx.linear_env.get(k), Some((_, LinearState::Consumed))) {
                        ctx.errors.push(format!(
                            "LinearLoopConsumeError at line {line}: cannot consume outer linear capability '{k}' ({olty}) inside `for` loop (loop may execute 0 or multiple times)"
                        ));
                    }
                }
            }
            if !diverges {
                if let Some(ref il) = item_lin {
                    if matches!(
                        ctx.linear_env.get(item_var),
                        Some((_, LinearState::Unconsumed))
                    ) {
                        ctx.errors.push(format!(
                            "LinearUnconsumedResourceError at line {line}: linear loop element '{item_var}' ({il}) must be consumed on every iteration"
                        ));
                    }
                }
                ctx.linear_env.remove(item_var);
                ctx.finish_lexical_linear_scope(&outer_keys, line);
            }
            ctx.linear_env = pre_loop_linear;
            ctx.var_types = saved_vars;
            TypeExpr::List(Box::new(elem_ty))
        }

        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => {
            for p in params {
                ctx.env.validate_type_well_formed(&p.ty, line, ctx.errors);
            }
            if let Some(rt) = ret_ty {
                ctx.env.validate_type_well_formed(rt, line, ctx.errors);
            }
            let bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut free = BTreeSet::new();
            blue_syntax::walk::free_vars_expr(body, &bound, &mut free);
            for name in &free {
                if let Some((lty, _)) = ctx.linear_env.get(name) {
                    ctx.errors.push(format!(
                        "LinearCaptureError at line {line}: closure captures linear capability '{name}' ({lty}); pass it as a parameter and consume it exactly once instead"
                    ));
                }
            }
            let saved_types = ctx.var_types.clone();
            let saved_linear = ctx.linear_env.clone();
            for p in params {
                ctx.var_types.insert(p.name.clone(), p.ty.clone());
                if let Some(lty) = ctx.is_linear_type(&p.ty) {
                    ctx.linear_env
                        .insert(p.name.clone(), (lty, LinearState::Unconsumed));
                } else {
                    ctx.linear_env.remove(&p.name);
                }
            }
            let body_ty = infer_and_check_expr(body, ret_ty.as_ref(), line, ctx);
            if let Some(rt) = ret_ty {
                if !ctx.env.is_assignable(&body_ty, rt) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: closure declared return type '{}', found '{}'",
                        rt.display_name(),
                        body_ty.display_name()
                    ));
                }
            }
            for p in params {
                if let Some((lty, LinearState::Unconsumed)) = ctx.linear_env.get(&p.name) {
                    ctx.errors.push(format!(
                        "LinearUnconsumedResourceError at line {line}: closure linear parameter '{}' ({lty}) is not consumed",
                        p.name
                    ));
                }
            }
            ctx.var_types = saved_types;
            ctx.linear_env = saved_linear;
            TypeExpr::Fn {
                params: params.clone(),
                ret: Box::new(ret_ty.clone().unwrap_or(body_ty)),
            }
        }
    }
}

fn check_emitted_observer_call(
    method: &str,
    args: &[ListItem],
    line: usize,
    ctx: &mut FnCheckCtx<'_>,
) -> TypeExpr {
    match method {
        "count" => {
            if args.len() > 1 {
                ctx.errors.push(format!(
                    "ArityError at line {line}: `emitted.count(...)` accepts at most 1 condition type argument"
                ));
            }
            if let Some(ListItem::Elem(Expr::Ident(cname))) = args.first() {
                if !ctx.env.is_condition_struct_name(cname) && cname != "Condition" {
                    ctx.errors.push(format!(
                        "UnknownTypeError at line {line}: '{cname}' is not a known Chia condition struct in `emitted.count({cname})`"
                    ));
                }
            }
            TypeExpr::Named("Int".into())
        }
        "has" => {
            if args.len() != 1 {
                ctx.errors.push(format!(
                    "ArityError at line {line}: `emitted.has(...)` requires exactly 1 condition type or pattern argument"
                ));
                return TypeExpr::Named("Bool".into());
            }
            if let ListItem::Elem(arg) = &args[0] {
                match arg {
                    Expr::Ident(cname) if ctx.env.is_condition_struct_name(cname) => {}
                    Expr::StructInit { .. } => {
                        let prev = ctx.allow_struct_wildcard_pattern;
                        ctx.allow_struct_wildcard_pattern = true;
                        let _ = infer_and_check_expr(arg, None, line, ctx);
                        ctx.allow_struct_wildcard_pattern = prev;
                    }
                    other => {
                        let cond_ty = TypeExpr::Named("Condition".into());
                        let t = infer_and_check_expr(other, Some(&cond_ty), line, ctx);
                        if !ctx.env.is_assignable(&t, &cond_ty) {
                            ctx.errors.push(format!(
                                "TypeMismatchError at line {line}: `emitted.has(...)` expects a condition struct or pattern, found '{}'",
                                t.display_name()
                            ));
                        }
                    }
                }
            }
            TypeExpr::Named("Bool".into())
        }
        other => {
            ctx.errors.push(format!(
                "UnknownFunctionError at line {line}: unknown `emitted` observer method '{other}'"
            ));
            TypeExpr::Named("Any".into())
        }
    }
}

fn is_single_byte_domain_tag_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if (0..=127).contains(v))
}

fn check_binary_op(
    op: BinOp,
    left_expr: &Expr,
    lt: &TypeExpr,
    right_expr: &Expr,
    rt: &TypeExpr,
    line: usize,
    ctx: &mut FnCheckCtx<'_>,
) -> TypeExpr {
    let l = ctx.env.resolve_type(lt);
    let r = ctx.env.resolve_type(rt);
    let int_ty = TypeExpr::Named("Int".into());
    let bool_ty = TypeExpr::Named("Bool".into());
    let bytes_ty = TypeExpr::Named("Bytes".into());
    let pk_ty = TypeExpr::Named("PublicKey".into());
    let sig_ty = TypeExpr::Named("Signature".into());

    let l_any = matches!(&l, TypeExpr::Named(n) if n == "Any");
    let r_any = matches!(&r, TypeExpr::Named(n) if n == "Any");

    match op {
        BinOp::Add => {
            if !l_any && !r_any {
                if l == pk_ty && r == pk_ty {
                    return pk_ty;
                }
                if l == sig_ty && r == sig_ty {
                    return sig_ty;
                }
            }
            let l_bytes = !l_any && ctx.env.is_assignable(&l, &bytes_ty) && !matches!(l, TypeExpr::Nil);
            let r_bytes = !r_any && ctx.env.is_assignable(&r, &bytes_ty) && !matches!(r, TypeExpr::Nil);
            if l_bytes || r_bytes {
                let l_ok = ctx.env.is_assignable(&l, &bytes_ty)
                    || is_single_byte_domain_tag_literal(left_expr);
                let r_ok = ctx.env.is_assignable(&r, &bytes_ty)
                    || is_single_byte_domain_tag_literal(right_expr);
                if !l_ok || !r_ok {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: byte concatenation `+` requires two 'Bytes' operands, found '{}' and '{}'",
                        lt.display_name(),
                        rt.display_name()
                    ));
                }
                return bytes_ty;
            }
            if (!ctx.env.is_assignable(&l, &int_ty) || !ctx.env.is_assignable(&r, &int_ty))
                && !(l == pk_ty && r_any || l_any && r == pk_ty || l == sig_ty && r_any || l_any && r == sig_ty) {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: `+` requires compatible 'Int', 'Bytes', 'PublicKey', or 'Signature' operands, found '{}' and '{}'",
                        lt.display_name(),
                        rt.display_name()
                    ));
                }
            int_ty
        }
        BinOp::Sub => {
            if !l_any && !r_any {
                if l == pk_ty && r == pk_ty {
                    return pk_ty;
                }
                if l == sig_ty && r == sig_ty {
                    return sig_ty;
                }
            }
            if !ctx.env.is_assignable(&l, &int_ty) || !ctx.env.is_assignable(&r, &int_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: `-` requires 'Int', 'PublicKey', or 'Signature' operands, found '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
            }
            int_ty
        }
        BinOp::Mul => {
            if (!l_any && l == pk_ty && ctx.env.is_assignable(&r, &int_ty))
                || (!r_any && r == pk_ty && ctx.env.is_assignable(&l, &int_ty))
            {
                return pk_ty;
            }
            if (!l_any && l == sig_ty && ctx.env.is_assignable(&r, &int_ty))
                || (!r_any && r == sig_ty && ctx.env.is_assignable(&l, &int_ty))
            {
                return sig_ty;
            }
            if !ctx.env.is_assignable(&l, &int_ty) || !ctx.env.is_assignable(&r, &int_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: `*` requires 'Int' (or curve point * 'Int') operands, found '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
            }
            int_ty
        }
        BinOp::Div | BinOp::Mod | BinOp::Shl | BinOp::Shr | BinOp::UShr | BinOp::BitXor => {
            if !ctx.env.is_assignable(&l, &int_ty) || !ctx.env.is_assignable(&r, &int_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: integer operator `{op:?}` requires 'Int' operands, found '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
            }
            int_ty
        }
        BinOp::BitAnd | BinOp::BitOr => {
            let both_int = ctx.env.is_assignable(&l, &int_ty) && ctx.env.is_assignable(&r, &int_ty);
            let both_bool =
                ctx.env.is_assignable(&l, &bool_ty) && ctx.env.is_assignable(&r, &bool_ty);
            if both_int && (!both_bool || (!l_any && l == int_ty) || (!r_any && r == int_ty)) {
                int_ty
            } else if both_bool {
                bool_ty
            } else {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: bitwise/eager boolean operator requires both 'Int' or both 'Bool', found '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
                bool_ty
            }
        }
        BinOp::LogAnd | BinOp::LogOr => {
            if !ctx.env.is_assignable(&l, &bool_ty) || !ctx.env.is_assignable(&r, &bool_ty) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: logical `&&`/`||` requires 'Bool' operands, found '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
            }
            bool_ty
        }
        BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le => {
            let both_int = ctx.env.is_assignable(&l, &int_ty) && ctx.env.is_assignable(&r, &int_ty);
            let both_bytes =
                ctx.env.is_assignable(&l, &bytes_ty) && ctx.env.is_assignable(&r, &bytes_ty);
            if !both_int && !both_bytes {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: ordering comparison requires both 'Int' or both 'Bytes', found '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
            }
            bool_ty
        }
        BinOp::Eq | BinOp::Ne => {
            let compatible = l_any
                || r_any
                || ctx.env.is_assignable(&l, &r)
                || ctx.env.is_assignable(&r, &l)
                || (ctx.env.is_assignable(&l, &bytes_ty) && ctx.env.is_assignable(&r, &bytes_ty));
            if !compatible {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: cannot compare incompatible types '{}' and '{}'",
                    lt.display_name(),
                    rt.display_name()
                ));
            }
            bool_ty
        }
    }
}

fn check_call_expr(
    callee: &str,
    args: &[Expr],
    line: usize,
    ctx: &mut FnCheckCtx<'_>,
) -> TypeExpr {
    // 0. Pure specification measure `tree_size(expr) -> Int` (valid inside `decreases` / `requires` / `ensures` / `spec fn`)
    if ctx.in_spec_context && callee == "tree_size" {
        if args.len() != 1 {
            ctx.errors.push(format!(
                "ArityError at line {line}: `tree_size(expr)` expects 1 argument, found {}",
                args.len()
            ));
        }
        for a in args {
            let _ = infer_and_check_expr(a, None, line, ctx);
        }
        return TypeExpr::Named("Int".into());
    }

    // 1. Local variable / parameter holding a closure (`TypeExpr::Fn`) or first-class CLVM program (`Any` / `Program`)
    if let Some(local_ty) = ctx.var_types.get(callee).cloned() {
        let resolved_local = ctx.env.resolve_type(&local_ty);
        match resolved_local {
            TypeExpr::Fn { params, ret } => {
                let variadic = params.last().is_some_and(|p| p.is_rest_spread);
                if (!variadic && args.len() != params.len())
                    || (variadic && args.len() + 1 < params.len())
                {
                    ctx.errors.push(format!(
                        "ArityError at line {line}: closure '{callee}' expects {} argument(s), found {}",
                        params.len(),
                        args.len()
                    ));
                }
                for (i, a) in args.iter().enumerate() {
                    let expected_p = params
                        .get(i)
                        .or_else(|| params.last().filter(|p| p.is_rest_spread));
                    let exp_ty = expected_p.map(|p| &p.ty);
                    let at = infer_and_check_expr(a, exp_ty, line, ctx);
                    if let Some(pt) = exp_ty {
                        if ctx.is_linear_type(&at).is_some() && ctx.is_linear_type(pt).is_none() {
                            ctx.errors.push(format!(
                                "LinearLaunderingError at line {line}: cannot pass linear capability '{}' to parameter typed '{}'",
                                at.display_name(),
                                pt.display_name()
                            ));
                        } else if !check_literal_bytes_compat(a, &ctx.env.resolve_type(pt))
                            && !ctx.env.is_assignable(&at, pt)
                        {
                            ctx.errors.push(format!(
                                "TypeMismatchError at line {line}: argument {} to '{callee}' expected '{}', found '{}'",
                                i + 1,
                                pt.display_name(),
                                at.display_name()
                            ));
                        }
                    }
                }
                return *ret;
            }
            TypeExpr::Named(n) if n == "Any" || n == "Program" => {
                for a in args {
                    let at = infer_and_check_expr(a, None, line, ctx);
                    if let Some(lty) = ctx.is_linear_type(&at) {
                        ctx.errors.push(format!(
                            "LinearLaunderingError at line {line}: cannot pass linear capability ({lty}) to untyped program '{callee}'"
                        ));
                    }
                }
                return TypeExpr::Named("Any".into());
            }
            other => {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: variable '{callee}' of type '{}' is not callable",
                    other.display_name()
                ));
                return TypeExpr::Named("Any".into());
            }
        }
    }

    // 2. Module-declared function (`fn` or `spec fn`)
    if let Some(target_fn) = ctx.env.fn_decls.get(callee).cloned() {
        if target_fn.is_spec && !ctx.in_spec_context {
            ctx.errors.push(format!(
                "SpecCallInRuntimeError at line {line}: pure specification function '{callee}' (`spec fn`) cannot be called from runtime code"
            ));
        }
        let variadic = target_fn.params.last().is_some_and(|p| p.is_rest_spread);
        if (!variadic && args.len() != target_fn.params.len())
            || (variadic && args.len() + 1 < target_fn.params.len())
        {
            ctx.errors.push(format!(
                "ArityError at line {line}: fn '{callee}' expects {} argument(s), found {}",
                target_fn.params.len(),
                args.len()
            ));
        }
        for (i, a) in args.iter().enumerate() {
            let expected_p = target_fn
                .params
                .get(i)
                .or_else(|| target_fn.params.last().filter(|p| p.is_rest_spread));
            let exp_ty = expected_p.map(|p| &p.ty);
            let at = infer_and_check_expr(a, exp_ty, line, ctx);
            if let Some(pt) = exp_ty {
                if ctx.is_linear_type(&at).is_some() && ctx.is_linear_type(pt).is_none() {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {line}: cannot pass linear capability '{}' into parameter '{}' typed '{}' in fn '{callee}'",
                        at.display_name(),
                        expected_p.map(|p| p.name.as_str()).unwrap_or("?"),
                        pt.display_name()
                    ));
                } else if !check_literal_bytes_compat(a, &ctx.env.resolve_type(pt))
                    && !ctx.env.is_assignable(&at, pt)
                {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: argument {} ('{}') to fn '{callee}' expected '{}', found '{}'",
                        i + 1,
                        expected_p.map(|p| p.name.as_str()).unwrap_or("?"),
                        pt.display_name(),
                        at.display_name()
                    ));
                }
            }
        }
        if let Some(callee_sig) = ctx.env.fn_effects.get(callee) {
            for cap in &callee_sig.needs {
                ctx.require_need(cap, line);
            }
            for tag in &callee_sig.fails {
                ctx.require_fail(tag, line);
            }
        }
        return target_fn.ret_ty.unwrap_or_else(|| {
            if !target_fn.needs.is_empty() || target_fn.is_puzzle {
                TypeExpr::List(Box::new(TypeExpr::Named("Condition".into())))
            } else {
                TypeExpr::Unit
            }
        });
    }

    // 3. Builtin intrinsic from `blue_syntax::BUILTINS`
    if let Some(spec) = blue_syntax::lookup_builtin(callee) {
        if args.len() < spec.min_args || spec.max_args.is_some_and(|m| args.len() > m) {
            ctx.errors.push(format!(
                "ArityError at line {line}: builtin '{callee}' called with {} argument(s); signature: {}",
                args.len(),
                spec.signature
            ));
        }
        if callee == "bls_pairing_identity" && !args.len().is_multiple_of(2) {
            ctx.errors.push(format!(
                "ArityError at line {line}: builtin 'bls_pairing_identity' requires an even number of (PublicKey, Signature) arguments, found {}",
                args.len()
            ));
        }
        if callee == "bls_verify" && (args.is_empty() || args.len().is_multiple_of(2)) {
            ctx.errors.push(format!(
                "ArityError at line {line}: builtin 'bls_verify' requires `1 + 2*k` arguments `(signature: Signature, ...(public_key: PublicKey, message: Bytes))`, found {}",
                args.len()
            ));
        }
        let parsed_params: Vec<(bool, bool, TypeExpr)> = spec
            .params
            .iter()
            .map(|ps| parse_builtin_param_type(ps))
            .collect();
        let pk_ty = TypeExpr::Named("PublicKey".into());
        let sig_ty = TypeExpr::Named("Signature".into());
        let bytes_ty = TypeExpr::Named("Bytes".into());
        for (i, a) in args.iter().enumerate() {
            let alternating_ty = match callee {
                "bls_pairing_identity" => {
                    Some(if i % 2 == 0 { &pk_ty } else { &sig_ty })
                }
                "bls_verify" => Some(if i == 0 {
                    &sig_ty
                } else if i % 2 == 1 {
                    &pk_ty
                } else {
                    &bytes_ty
                }),
                _ => None,
            };
            let p_entry = parsed_params
                .get(i)
                .or_else(|| parsed_params.last().filter(|(var, _, _)| *var));
            let exp_ty = alternating_ty.or_else(|| p_entry.map(|(_, _, t)| t));
            let at = infer_and_check_expr(a, exp_ty, line, ctx);
            if let Some(pt) = exp_ty {
                if ctx.is_linear_type(&at).is_some() && ctx.is_linear_type(pt).is_none() {
                    ctx.errors.push(format!(
                        "LinearLaunderingError at line {line}: cannot pass linear capability '{}' to builtin '{callee}'",
                        at.display_name()
                    ));
                } else if !check_literal_bytes_compat(a, &ctx.env.resolve_type(pt))
                    && !ctx.env.is_assignable(&at, pt)
                {
                    ctx.errors.push(format!(
                        "TypeMismatchError at line {line}: argument {} to builtin '{callee}' expected '{}', found '{}'",
                        i + 1,
                        pt.display_name(),
                        at.display_name()
                    ));
                }
            }
        }
        return parse_builtin_return_type(spec.signature);
    }

    ctx.errors.push(format!(
        "UnknownFunctionError at line {line}: unknown function '{callee}'"
    ));
    TypeExpr::Named("Any".into())
}

fn check_struct_init(
    name: &str,
    fields: &[(String, Expr)],
    line: usize,
    ctx: &mut FnCheckCtx<'_>,
) -> TypeExpr {
    if let Some(cap) = condition_capability(name) {
        if !ctx.allow_struct_wildcard_pattern {
            ctx.require_need(cap, line);
        }
    }

    let Some(sdecl) = ctx.env.all_structs.get(name).cloned() else {
        ctx.errors.push(format!(
            "UnknownTypeError at line {line}: unknown struct '{name}' in initializer"
        ));
        for (_, v) in fields {
            let _ = infer_and_check_expr(v, None, line, ctx);
        }
        return TypeExpr::Named(name.to_string());
    };

    let is_builtin_cond = !ctx.env.user_structs.contains_key(name) && condition_capability(name).is_some();
    let mut has_spread_base = false;
    let mut has_wildcard = false;
    let mut provided_names = BTreeSet::new();

    for (fname, fval) in fields {
        if fname == "__spread_base" {
            has_spread_base = true;
            let expected_base = TypeExpr::Named(name.to_string());
            let bt = infer_and_check_expr(fval, Some(&expected_base), line, ctx);
            if let Some(lty) = ctx.is_linear_type(&bt).or_else(|| ctx.is_linear_type(&expected_base)) {
                ctx.errors.push(format!(
                    "LinearLaunderingError at line {line}: cannot use struct spread `...base` on linear struct '{name}' ({lty}) because overwritten linear fields would be dropped"
                ));
            } else if !ctx.env.is_assignable(&bt, &expected_base) {
                ctx.errors.push(format!(
                    "TypeMismatchError at line {line}: struct spread `...base` in '{name}' expected '{name}', found '{}'",
                    bt.display_name()
                ));
            }
            continue;
        }
        if fname == "__wildcard_rest" {
            has_wildcard = true;
            if !ctx.allow_struct_wildcard_pattern {
                ctx.errors.push(format!(
                    "SyntaxError at line {line}: wildcard `..` in '{name} {{ .. }}' is only valid inside `emitted.has(...)` patterns"
                ));
            }
            continue;
        }

        provided_names.insert(fname.as_str());

        // Resolve canonical field on `sdecl` (supporting Chia condition aliases `pubkey` -> `public_key`, `id`/`message` on announcements)
        let canonical_field = sdecl
            .fields
            .iter()
            .find(|sf| sf.name == *fname)
            .or_else(|| {
                if is_builtin_cond {
                    match (name, fname.as_str()) {
                        (
                            "AggSigMe"
                            | "AggSigUnsafe"
                            | "AggSigParent"
                            | "AggSigPuzzle"
                            | "AggSigAmount"
                            | "AggSigPuzzleAmount"
                            | "AggSigParentAmount"
                            | "AggSigParentPuzzle",
                            "pubkey",
                        ) => {
                            sdecl.fields.iter().find(|sf| sf.name == "public_key")
                        }
                        (
                            "CreateCoinAnnouncement"
                            | "AssertCoinAnnouncement"
                            | "CreatePuzzleAnnouncement"
                            | "AssertPuzzleAnnouncement",
                            "message" | "id",
                        ) => sdecl.fields.get(1),
                        _ => None,
                    }
                } else {
                    None
                }
            });

        let Some(sf) = canonical_field else {
            let _ = infer_and_check_expr(fval, None, line, ctx);
            ctx.errors.push(format!(
                "UnknownFieldError at line {line}: struct '{name}' has no field '{fname}'"
            ));
            continue;
        };

        if sf.is_ghost {
            let _ = infer_and_check_expr(fval, None, line, ctx);
            ctx.errors.push(format!(
                "GhostFieldInitError at line {line}: ghost invariant field '{name}.{fname}' is proven automatically by Z3 and cannot be initialized at runtime"
            ));
            continue;
        }

        let fty = sf
            .ty
            .clone()
            .unwrap_or_else(|| TypeExpr::Named("Any".into()));
        let vt = infer_and_check_expr(fval, Some(&fty), line, ctx);
        if ctx.is_linear_type(&vt).is_some() && ctx.is_linear_type(&fty).is_none() {
            ctx.errors.push(format!(
                "LinearLaunderingError at line {line}: cannot store linear capability '{}' in non-linear field '{name}.{fname}' ('{}')",
                vt.display_name(),
                fty.display_name()
            ));
        } else if !check_literal_bytes_compat(fval, &ctx.env.resolve_type(&fty))
            && !ctx.env.is_assignable(&vt, &fty)
        {
            ctx.errors.push(format!(
                "TypeMismatchError at line {line}: field '{name}.{fname}' expected '{}', found '{}'",
                fty.display_name(),
                vt.display_name()
            ));
        }
    }

    if !has_spread_base && !has_wildcard {
        for sf in &sdecl.fields {
            if sf.is_ghost || sf.fixed_value.is_some() {
                continue;
            }
            let optional_builtin_field = (is_builtin_cond
                && matches!(
                    (name, sf.name.as_str()),
                    ("CreateCoin" | "ReserveCreateCoin", "memos")
                        | ("SendMessage", "receiver")
                        | ("ReceiveMessage", "sender")
                        | ("Remark" | "Softfork", "rest")
                ))
                || (is_builtin_cond
                    && matches!(
                        name,
                        "AggSigMe"
                            | "AggSigUnsafe"
                            | "AggSigParent"
                            | "AggSigPuzzle"
                            | "AggSigAmount"
                            | "AggSigPuzzleAmount"
                            | "AggSigParentAmount"
                            | "AggSigParentPuzzle"
                    )
                    && sf.name == "public_key"
                    && provided_names.contains("pubkey"))
                || (is_builtin_cond
                    && matches!(
                        name,
                        "CreateCoinAnnouncement"
                            | "AssertCoinAnnouncement"
                            | "CreatePuzzleAnnouncement"
                            | "AssertPuzzleAnnouncement"
                    )
                    && (provided_names.contains("message") || provided_names.contains("id")))
                || (name == "Memos" && fields.is_empty());
            if optional_builtin_field {
                continue;
            }
            if !provided_names.contains(sf.name.as_str()) {
                ctx.errors.push(format!(
                    "MissingFieldError at line {line}: missing required field '{}' in struct '{name}'",
                    sf.name
                ));
            }
        }
    }

    TypeExpr::Named(name.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_effect_checker_catches_undeclared_create_coin_capability() {
        let src = r#"
            #[puzzle]
            export fn rogue_puzzle(ph: Bytes32, amt: Int)
              needs { Coin.AssertAmount }
              fails { BadAmt } {
                assert amt > 0, BadAmt;
                emit CreateCoin { puzzle_hash: ph, amount: amt, memos: nil };
            }
        "#;
        let m = Parser::parse_source(src).unwrap();
        let err = check_module(&m).unwrap_err();
        assert!(
            err.iter()
                .any(|e| e.contains("EffectViolation") && e.contains("Ledger.CreateCoin")),
            "Expected EffectViolation for Ledger.CreateCoin, got {err:?}"
        );
    }

    #[test]
    fn test_linear_checker_catches_dropped_and_double_spent_singleton_lineage() {
        let dropped_src = r#"
            #[puzzle]
            export fn leak_singleton(ph: Bytes32, lin: SingletonLineage)
              needs { Coin.AssertAmount } {
                emit AssertMyAmount { amount: 1 };
            }
        "#;
        let m1 = Parser::parse_source(dropped_src).unwrap();
        let err1 = check_module(&m1).unwrap_err();
        assert!(err1
            .iter()
            .any(|e| e.contains("LinearUnconsumedResourceError")));

        let double_src = r#"
            #[puzzle]
            export fn clone_singleton(ph: Bytes32, lin: SingletonLineage)
              needs { Ledger.CreateCoin } {
                consume(lin, advance, ph);
                consume(lin, melt);
            }
        "#;
        let m2 = Parser::parse_source(double_src).unwrap();
        let err2 = check_module(&m2).unwrap_err();
        assert!(err2.iter().any(|e| e.contains("LinearDoubleSpendError")));
    }

    #[test]
    fn test_linear_checker_allows_advance_or_cat_melt_across_branches() {
        let valid_src = r#"
            #[puzzle]
            export fn rotate_or_melt(mode: Int, next_ph: Bytes32, lin: SingletonLineage)
              needs { Ledger.CreateCoin }
              fails { InvalidMode } {
                if mode == 1 {
                    consume(lin, advance, next_ph);
                } else if mode == 2 {
                    consume(lin, melt);
                } else {
                    fail InvalidMode;
                }
            }
        "#;
        let m = Parser::parse_source(valid_src).unwrap();
        assert!(check_module(&m).is_ok());
    }

    #[test]
    fn test_bidirectional_type_checker_rejects_type_mismatches_and_missing_fields() {
        let bad_arith = r#"
            #[puzzle]
            export fn bad(a: Int, b: Bytes32) -> Int {
                return a + b;
            }
        "#;
        let err = check_module(&Parser::parse_source(bad_arith).unwrap()).unwrap_err();
        assert!(err.iter().any(|e| e.contains("TypeMismatchError")), "{err:?}");

        let bad_ret = r#"
            #[puzzle]
            export fn bad_ret(a: Int) -> Bytes32 {
                return a + 1;
            }
        "#;
        let err2 = check_module(&Parser::parse_source(bad_ret).unwrap()).unwrap_err();
        assert!(err2.iter().any(|e| e.contains("TypeMismatchError")), "{err2:?}");

        let missing_field = r#"
            struct PairBox { a: Int, b: Bytes32 }
            #[puzzle]
            export fn mf(x: Int) -> PairBox {
                return PairBox { a: x };
            }
        "#;
        let err3 = check_module(&Parser::parse_source(missing_field).unwrap()).unwrap_err();
        assert!(err3.iter().any(|e| e.contains("MissingFieldError")), "{err3:?}");
    }

    #[test]
    fn test_transitive_linearity_and_anti_laundering_enforcement() {
        // 1. Struct containing a linear field becomes transitively linear!
        let transitive_leak = r#"
            struct VaultEnvelope {
                lineage: SingletonLineage,
                nonce: Int,
            }
            #[puzzle]
            export fn leak_envelope(env: VaultEnvelope) {
                let n = env.nonce;
            }
        "#;
        let err1 = check_module(&Parser::parse_source(transitive_leak).unwrap()).unwrap_err();
        assert!(
            err1.iter().any(|e| e.contains("LinearUnconsumedResourceError")),
            "expected transitive linear unconsumed error, got {err1:?}"
        );

        // 2. Destructuring a transitive linear struct unpacks its linear field cleanly for consumption!
        let valid_destructure = r#"
            struct VaultEnvelope {
                lineage: SingletonLineage,
                nonce: Int,
            }
            fn wrap(lin: SingletonLineage, nonce: Int) -> VaultEnvelope {
                return VaultEnvelope { lineage: lin, nonce };
            }
            #[puzzle]
            export fn spend_envelope(next_ph: Bytes32, lin: SingletonLineage)
              needs { Ledger.CreateCoin } {
                let env = wrap(lin, 7);
                let VaultEnvelope { lineage: inner_lin, .. } = env;
                consume(inner_lin, advance, next_ph);
            }
        "#;
        assert!(
            check_module(&Parser::parse_source(valid_destructure).unwrap()).is_ok(),
            "destructuring & consuming transitive linear struct must succeed"
        );

        // 3. `let _ = lin;` laundering is rejected!
        let wildcard_launder = r#"
            #[puzzle]
            export fn launder_wildcard(lin: SingletonLineage) {
                let _ = lin;
            }
        "#;
        let err3 = check_module(&Parser::parse_source(wildcard_launder).unwrap()).unwrap_err();
        assert!(err3.iter().any(|e| e.contains("LinearLaunderingError")), "{err3:?}");

        // 4. `lin as Any` and passing `lin` to `Any` parameter are rejected!
        let cast_launder = r#"
            fn sink(x: Any) -> Int { return 0; }
            #[puzzle]
            export fn launder_any(lin: SingletonLineage) -> Int {
                return sink(lin as Any);
            }
        "#;
        let err4 = check_module(&Parser::parse_source(cast_launder).unwrap()).unwrap_err();
        assert!(err4.iter().any(|e| e.contains("LinearLaunderingError")), "{err4:?}");

        // 5. Projecting linear field `.lineage` without destructuring is rejected!
        let dup_proj = r#"
            struct VaultEnvelope {
                lineage: SingletonLineage,
                nonce: Int,
            }
            #[puzzle]
            export fn duplicate_via_field(next_ph: Bytes32, env: VaultEnvelope)
              needs { Ledger.CreateCoin } {
                let stolen = env.lineage;
                consume(stolen, advance, next_ph);
            }
        "#;
        let err5 = check_module(&Parser::parse_source(dup_proj).unwrap()).unwrap_err();
        assert!(err5.iter().any(|e| e.contains("LinearProjectionError")), "{err5:?}");
    }
}
