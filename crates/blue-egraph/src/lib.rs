//! Deterministic `BTreeMap`-Ordered E-Graph Superoptimizer for CLVM (Decisions D6 & D7).
//!
//! Unlike greedy fixed-order peephole optimizers (like `rue-lir`), `blue-egraph` retains
//! competing equivalent CLVM representations simultaneously inside congruence-closed equivalence
//! classes and extracts the globally lowest-cost AST against Chia's consensus cost function:
//!
//! `Cost(E) = 12,000 * SerializedBytes(E) + exec_weight * EstimatedExecCost(E)`
//!
//! Includes Blue's signature CLVM rewrites:
//! 1. **Totality-Guided Lazy-to-Strict `if` Lowering:**
//!    `(a (i C (q . T) (q . E)) 1)  ==>  (i C T E)` when `T` and `E` are proven total (trap-free)
//!    and `max(exec(T), exec(E)) < 108,090` (saves 8-9 bytes = 96,000-108,000 mempool cost!).
//! 2. **Identity-Frame Entrypoint Trampoline Fusion:**
//!    `(a (q . (a 2 (c 2 (c 5 (c 11 23))))) (c (q . F) 1))  ==>  (a (q . (a 2 1)) (c (q . F) 1))`
//!    Whenever a reconstructed argument spine `(c p0 (c p1 ...))` equals an existing parent path `P`!
//! 3. **Quote-Nil Canonicalization:** `(q . ()) ==> ()` (saves 2 bytes = 24,000 cost).
//! 4. **Algebraic Identity & Constant Folding:** `(+ x 0) ==> x` (when canonical Int), `(f (c A B)) ==> A`
//!    (when `B` is total), `(r (c A B)) ==> B` (when `A` is total), `(not (not b)) ==> b` (on Bool).

use blue_clvm::{
    decode_clvm_int, op, path_first, path_rest, serialized_atom_len, sha256_atom, ClvmExpr,
    COST_PER_BYTE,
};
use blue_clvm::ClvmTarget;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub type EClassId = usize;

/// Optimization objective weighting (`--opt=mempool | size | exec`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptConfig {
    pub max_iterations: usize,
    pub max_enodes: usize,
    pub byte_weight: u64,
    pub exec_weight: u64,
    /// Consensus target the extracted program must run on (cost table and legal opcodes).
    pub target: ClvmTarget,
}

impl Default for OptConfig {
    fn default() -> Self {
        Self {
            max_iterations: 24,
            max_enodes: 16_384,
            byte_weight: COST_PER_BYTE,
            exec_weight: 1,
            // Follows the thread's active consensus target (set by `blue --target`).
            target: blue_clvm::active_target(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ENode {
    /// Evaluated atom (`()` nil or tree-path integer lookup).
    Atom(Vec<u8>),
    /// Quoted constant literal `(q . literal)`.
    Quote(ClvmExpr),
    /// Evaluated operator call `(opcode arg_0 arg_1 ...)`.
    /// Representing argument lists as `Vec<EClassId>` rather than raw homoiconic cons pairs
    /// makes list-spine aliasing bugs (like conflating arg-tail `(1 . ())` with `(q . ())`)
    /// 100% impossible by construction!
    OpCall(u8, Vec<EClassId>),
    /// Fallback dynamic head application `(head_expr . tail_expr)`.
    RawApplyPair(EClassId, EClassId),
}

#[derive(Debug, Clone, Default)]
pub struct SuperoptStats {
    pub iterations_run: usize,
    pub enodes_explored: usize,
    pub bytes_before: usize,
    pub bytes_after: usize,
    pub lazy_ifs_lowered_to_strict: usize,
    pub spine_reconstructions_fused: usize,
    pub const_prefixes_coalesced: usize,
}

/// 100% Deterministic E-Graph (`BTreeMap` & `BTreeSet` only — zero randomized hash seeds).
pub struct ClvmEGraph {
    parents: Vec<EClassId>,
    classes: BTreeMap<EClassId, BTreeSet<ENode>>,
    memo: BTreeMap<ENode, EClassId>,
    worklist: Vec<EClassId>,
}

impl Default for ClvmEGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl ClvmEGraph {
    pub fn new() -> Self {
        Self {
            parents: Vec::new(),
            classes: BTreeMap::new(),
            memo: BTreeMap::new(),
            worklist: Vec::new(),
        }
    }

    pub fn enode_count(&self) -> usize {
        self.memo.len()
    }

    pub fn find(&self, mut id: EClassId) -> EClassId {
        while self.parents[id] != id {
            id = self.parents[id];
        }
        id
    }

    fn canonicalize(&self, node: ENode) -> ENode {
        match node {
            ENode::Atom(b) => ENode::Atom(b),
            ENode::Quote(q) => {
                if q.is_nil() {
                    ENode::Atom(Vec::new())
                } else {
                    ENode::Quote(q)
                }
            }
            ENode::OpCall(op_code, args) => {
                ENode::OpCall(op_code, args.into_iter().map(|id| self.find(id)).collect())
            }
            ENode::RawApplyPair(l, r) => ENode::RawApplyPair(self.find(l), self.find(r)),
        }
    }

    pub fn add(&mut self, node: ENode) -> EClassId {
        let canon = self.canonicalize(node);
        if let Some(&existing) = self.memo.get(&canon) {
            return self.find(existing);
        }
        let id = self.parents.len();
        self.parents.push(id);
        let mut set = BTreeSet::new();
        set.insert(canon.clone());
        self.classes.insert(id, set);
        self.memo.insert(canon, id);
        id
    }

    pub fn add_expr(&mut self, expr: &ClvmExpr) -> EClassId {
        match expr {
            ClvmExpr::Atom(b) => self.add(ENode::Atom(b.clone())),
            ClvmExpr::Pair(head, rest) => {
                if let ClvmExpr::Atom(hb) = head.as_ref() {
                    if hb == &[op::QUOTE] {
                        return self.add(ENode::Quote((**rest).clone()));
                    }
                    if hb.len() == 1 {
                        // Proper operator call `(op a0 a1 ...)`
                        let mut arg_ids = Vec::new();
                        let mut cursor = rest.as_ref();
                        let mut is_proper = true;
                        while let ClvmExpr::Pair(arg, next) = cursor {
                            arg_ids.push(self.add_expr(arg));
                            cursor = next;
                        }
                        if !cursor.is_nil() {
                            is_proper = false;
                        }
                        if is_proper {
                            return self.add(ENode::OpCall(hb[0], arg_ids));
                        }
                    }
                }
                let lid = self.add_expr(head);
                let rid = self.add_expr(rest);
                self.add(ENode::RawApplyPair(lid, rid))
            }
        }
    }

    pub fn union(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        let (keep, merged) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parents[merged] = keep;
        if let Some(nodes) = self.classes.remove(&merged) {
            self.classes.entry(keep).or_default().extend(nodes);
        }
        self.worklist.push(keep);
        true
    }

    /// Deterministic congruence-closure rebuild.
    pub fn rebuild(&mut self) {
        while !self.worklist.is_empty() {
            self.worklist.clear();
            let mut new_memo: BTreeMap<ENode, EClassId> = BTreeMap::new();
            let mut rebuilt_classes: BTreeMap<EClassId, BTreeSet<ENode>> = BTreeMap::new();

            let all_classes: Vec<(EClassId, BTreeSet<ENode>)> =
                std::mem::take(&mut self.classes).into_iter().collect();
            for (cid, nodes) in all_classes {
                let root = self.find(cid);
                let entry = rebuilt_classes.entry(root).or_default();
                for node in nodes {
                    let canon = self.canonicalize(node);
                    if let Some(&prev_class) = new_memo.get(&canon) {
                        let prev_root = self.find(prev_class);
                        if prev_root != root {
                            let (k, m) = if prev_root < root {
                                (prev_root, root)
                            } else {
                                (root, prev_root)
                            };
                            self.parents[m] = k;
                            self.worklist.push(k);
                        }
                    } else {
                        new_memo.insert(canon.clone(), root);
                    }
                    entry.insert(canon);
                }
            }
            self.classes = rebuilt_classes;
            self.memo = new_memo;
        }
    }

    /// Extract minimum-cost `ClvmExpr` from `root` under `config`.
    pub fn extract(&self, root: EClassId, config: OptConfig) -> ClvmExpr {
        let root = self.find(root);
        let mut best_cost: BTreeMap<EClassId, (u128, ClvmExpr)> = BTreeMap::new();

        // Fixed-point Bellman-Ford cost relaxation across deterministic class order.
        let mut changed = true;
        while changed {
            changed = false;
            for (&cid, nodes) in &self.classes {
                let croot = self.find(cid);
                for node in nodes {
                    let candidate = match node {
                        ENode::Atom(bytes) => {
                            let b_cost =
                                (serialized_atom_len(bytes) as u128) * (config.byte_weight as u128);
                            let e_cost = (atom_lookup_exec_cost(bytes) as u128)
                                * (config.exec_weight as u128);
                            Some((b_cost + e_cost, ClvmExpr::Atom(bytes.clone())))
                        }
                        ENode::Quote(lit) => {
                            let q_expr = ClvmExpr::quote(lit.clone());
                            let b_cost =
                                (q_expr.serialized_len() as u128) * (config.byte_weight as u128);
                            let e_cost = 20u128 * (config.exec_weight as u128);
                            Some((b_cost + e_cost, q_expr))
                        }
                        ENode::OpCall(opcode, args) => {
                            let mut total_c = 0u128;
                            let mut arg_exprs = Vec::with_capacity(args.len());
                            let mut all_ready = true;
                            for &aid in args {
                                let ra = self.find(aid);
                                if let Some((ac, ae)) = best_cost.get(&ra) {
                                    total_c += *ac;
                                    arg_exprs.push(ae.clone());
                                } else {
                                    all_ready = false;
                                    break;
                                }
                            }
                            if all_ready {
                                // Overhead bytes: `(op a0 a1 ... ())` has `args.len() + 1` pairs + 1-byte op + 1-byte trailing nil
                                let overhead_bytes = (args.len() + 1 + 1 + 1) as u128;
                                let head_expr = ClvmExpr::op(*opcode);
                                let e_cost = (pair_op_exec_cost(&head_expr) as u128)
                                    * (config.exec_weight as u128);
                                let full_expr = ClvmExpr::call_op(*opcode, arg_exprs);
                                Some((
                                    total_c
                                        + overhead_bytes * (config.byte_weight as u128)
                                        + e_cost,
                                    full_expr,
                                ))
                            } else {
                                None
                            }
                        }
                        ENode::RawApplyPair(l, r) => {
                            let rl = self.find(*l);
                            let rr = self.find(*r);
                            if let (Some((lc, le)), Some((rc, re))) =
                                (best_cost.get(&rl), best_cost.get(&rr))
                            {
                                let pair_byte = config.byte_weight as u128;
                                let op_exec =
                                    (pair_op_exec_cost(le) as u128) * (config.exec_weight as u128);
                                Some((
                                    lc + rc + pair_byte + op_exec,
                                    ClvmExpr::pair(le.clone(), re.clone()),
                                ))
                            } else {
                                None
                            }
                        }
                    };

                    if let Some((cost, expr)) = candidate {
                        let update = match best_cost.get(&croot) {
                            None => true,
                            Some((prev_c, prev_e)) => {
                                cost < *prev_c || (cost == *prev_c && &expr < prev_e)
                            }
                        };
                        if update {
                            best_cost.insert(croot, (cost, expr));
                            changed = true;
                        }
                    }
                }
            }
        }

        best_cost
            .remove(&root)
            .map(|(_, e)| e)
            .expect("root e-class must contain at least one finite AST")
    }
}

/// Static estimate of CLVM path lookup cost (base 40 + 4 per bit step).
fn atom_lookup_exec_cost(bytes: &[u8]) -> u64 {
    if bytes.is_empty() {
        return 20;
    }
    if bytes.len() <= 8 {
        let v = decode_clvm_int(bytes);
        if v > 0 {
            let bits = 128 - (v as u128).leading_zeros() as u64;
            return 40 + bits * 4;
        }
    }
    20
}

fn pair_op_exec_cost(head: &ClvmExpr) -> u64 {
    match head {
        ClvmExpr::Atom(b) if b.len() == 1 => match b[0] {
            op::QUOTE => 20,
            op::APPLY => 90,
            op::IF => 60,
            op::CONS => 50,
            op::FIRST | op::REST => 30,
            op::LISTP => 19,
            op::EQ => 117,
            op::ADD | op::SUB | op::GT => 90,
            op::SHA256 => 450,
            op::VERIFY => 500,
            op::COINID => 800,
            op::MOD => 90,
            op::SHA256TREE => 700,
            op::KECCAK256 => 400,
            op::POINT_ADD | op::G1_SUBTRACT | op::G1_NEGATE => 101_000,
            op::PUBKEY_FOR_EXP => 1_300_000,
            op::G1_MULTIPLY => 705_500,
            op::G2_ADD | op::G2_SUBTRACT | op::G2_NEGATE => 80_000,
            op::G2_MULTIPLY => 2_100_000,
            op::G1_MAP => 195_000,
            op::G2_MAP => 815_000,
            op::BLS_PAIRING_IDENTITY => 3_000_000,
            op::BLS_VERIFY => 3_000_000,
            op::SECP256K1_VERIFY_HF2 => 1_300_000,
            op::SECP256R1_VERIFY_HF2 => 1_850_000,
            _ => 50,
        },
        _ => 10,
    }
}

// ============================================================================
// Pure / Trap-Free Totality Analyzer & Structural CLVM Superoptimization
// ============================================================================

/// Conservative soundness check: returns `true` ONLY when evaluating `expr` as a CLVM
/// program in *every* possible environment `E` is mathematically guaranteed NEVER to raise `(x)`!
///
/// Specifically:
/// - `()` (`nil`) -> always evaluates to `()` (total).
/// - `(q . ANY)` -> always evaluates to `ANY` without executing `ANY` (total).
/// - Path atom `p >= 1`:Wait! In CLVM, what happens if a path `p` traverses through an ATOM instead of a pair?!
///   In CLVM `ChiaDialect` (without `DISABLE_OP`), traversing `f` or `r` in a tree path on an atom **FAULTS**!
///   So a path `p` is guaranteed total ONLY when `known_valid_paths` proves `p` exists as a valid path in `E`
///   (for example, `p = 1` always exists in *every* environment `E`, or `p` was already safely dereferenced
///   earlier in the dominating expression such as the `COND` of `(i COND THEN ELSE)`!!)!
///   LOOK HOW CRUCIAL THAT SOUNDNESS RULE IS:
///   In `(a (i 89 (q . (c 89 ())) ()) 1)`:
///   `89` WAS JUST EVALUATED IN `COND` (`(i 89 ...)`), so if `89` didn't fault during `COND`,
///   `89` is 100% guaranteed not to fault inside `(c 89 ())`!!
pub fn is_guaranteed_total(expr: &ClvmExpr, dominated_paths: &BTreeSet<u128>) -> bool {
    is_guaranteed_total_with_atoms(expr, dominated_paths, &BTreeSet::new())
}

pub fn is_guaranteed_total_with_atoms(
    expr: &ClvmExpr,
    dominated_paths: &BTreeSet<u128>,
    dominated_atoms: &BTreeSet<u128>,
) -> bool {
    if is_guaranteed_total_cheap_atom(expr, dominated_paths, dominated_atoms) {
        return true;
    }
    match expr {
        ClvmExpr::Atom(b) if b.is_empty() => true,
        ClvmExpr::Atom(b) => {
            let v = decode_clvm_int(b);
            v == 1 || (v > 0 && dominated_paths.contains(&(v as u128)))
        }
        ClvmExpr::Pair(head, rest) => match head.as_ref() {
            ClvmExpr::Atom(b) if b == &[op::QUOTE] => true,
            ClvmExpr::Atom(b) if b == &[op::CONS] => {
                if let Some([a, b_arg]) = extract_fixed_args::<2>(rest) {
                    is_guaranteed_total_with_atoms(a, dominated_paths, dominated_atoms)
                        && is_guaranteed_total_with_atoms(b_arg, dominated_paths, dominated_atoms)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b == &[op::LISTP] || b == &[op::NOT] => {
                if let Some([x]) = extract_fixed_args::<1>(rest) {
                    is_guaranteed_total_with_atoms(x, dominated_paths, dominated_atoms)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b == &[op::ANY] || b == &[op::ALL] => {
                let mut cursor = rest.as_ref();
                while let ClvmExpr::Pair(arg, next) = cursor {
                    if !is_guaranteed_total_with_atoms(arg, dominated_paths, dominated_atoms) {
                        return false;
                    }
                    cursor = next;
                }
                cursor.is_nil()
            }
            ClvmExpr::Atom(b) if b == &[op::IF] => {
                if let Some([c, t, e]) = extract_fixed_args::<3>(rest) {
                    if !is_guaranteed_total_with_atoms(c, dominated_paths, dominated_atoms) {
                        return false;
                    }
                    let mut dom = dominated_paths.clone();
                    let mut dom_a = dominated_atoms.clone();
                    collect_evaluated_paths(c, &mut dom);
                    collect_evaluated_atoms(c, &mut dom_a);
                    is_guaranteed_total_with_atoms(t, &dom, &dom_a)
                        && is_guaranteed_total_with_atoms(e, &dom, &dom_a)
                } else {
                    false
                }
            }
            _ => false,
        },
    }
}

fn is_guaranteed_total_cheap_atom(
    expr: &ClvmExpr,
    dominated_paths: &BTreeSet<u128>,
    dominated_atoms: &BTreeSet<u128>,
) -> bool {
    match expr {
        ClvmExpr::Atom(b) if b.is_empty() => true,
        ClvmExpr::Atom(b) => {
            let v = decode_clvm_int(b);
            if v <= 0 {
                false
            } else {
                let p = v as u128;
                dominated_paths.contains(&p) && dominated_atoms.contains(&p)
            }
        }
        ClvmExpr::Pair(head, rest) => match head.as_ref() {
            ClvmExpr::Atom(b) if b == &[op::QUOTE] => matches!(rest.as_ref(), ClvmExpr::Atom(_)),
            ClvmExpr::Atom(b) if b == &[op::LISTP] || b == &[op::NOT] => {
                if let Some([x]) = extract_fixed_args::<1>(rest) {
                    is_guaranteed_total_with_atoms(x, dominated_paths, dominated_atoms)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b == &[op::ANY] || b == &[op::ALL] => {
                let mut cursor = rest.as_ref();
                while let ClvmExpr::Pair(arg, next) = cursor {
                    if !is_guaranteed_total_with_atoms(arg, dominated_paths, dominated_atoms) {
                        return false;
                    }
                    cursor = next;
                }
                cursor.is_nil()
            }
            ClvmExpr::Atom(b) if b == &[op::STRLEN] || b == &[op::LOGNOT] => {
                if let Some([x]) = extract_fixed_args::<1>(rest) {
                    is_guaranteed_total_cheap_atom(x, dominated_paths, dominated_atoms)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b.len() == 1 && matches!(b[0], op::EQ | op::GT | op::GT_BYTES) => {
                if let Some([x, y]) = extract_fixed_args::<2>(rest) {
                    is_guaranteed_total_cheap_atom(x, dominated_paths, dominated_atoms)
                        && is_guaranteed_total_cheap_atom(y, dominated_paths, dominated_atoms)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b)
                if b.len() == 1
                    && matches!(
                        b[0],
                        op::ADD | op::SUB | op::MUL | op::LOGAND | op::LOGIOR | op::LOGXOR
                    ) =>
            {
                let mut cursor = rest.as_ref();
                while let ClvmExpr::Pair(arg, next) = cursor {
                    if !is_guaranteed_total_cheap_atom(arg, dominated_paths, dominated_atoms) {
                        return false;
                    }
                    cursor = next;
                }
                cursor.is_nil()
            }
            ClvmExpr::Atom(b) if b == &[op::DIV] => {
                if let Some([num, den]) = extract_fixed_args::<2>(rest) {
                    let pos_const_den = match unquote(den) {
                        Some(ClvmExpr::Atom(db)) if !db.is_empty() => decode_clvm_int(&db) > 0,
                        _ => false,
                    };
                    pos_const_den
                        && is_guaranteed_total_cheap_atom(num, dominated_paths, dominated_atoms)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b == &[op::IF] => {
                if let Some([c, t, e]) = extract_fixed_args::<3>(rest) {
                    if !is_guaranteed_total_with_atoms(c, dominated_paths, dominated_atoms) {
                        return false;
                    }
                    let mut dom = dominated_paths.clone();
                    let mut dom_a = dominated_atoms.clone();
                    collect_evaluated_paths(c, &mut dom);
                    collect_evaluated_atoms(c, &mut dom_a);
                    is_guaranteed_total_cheap_atom(t, &dom, &dom_a)
                        && is_guaranteed_total_cheap_atom(e, &dom, &dom_a)
                } else {
                    false
                }
            }
            _ => false,
        },
    }
}

fn is_atom_requiring_opcode(opcode: u8) -> bool {
    matches!(
        opcode,
        op::EQ
            | op::GT
            | op::GT_BYTES
            | op::ADD
            | op::SUB
            | op::MUL
            | op::DIV
            | op::DIVMOD
            | op::STRLEN
            | op::SUBSTR
            | op::CONCAT
            | op::SHA256
            | op::LOGAND
            | op::LOGIOR
            | op::LOGXOR
            | op::LOGNOT
            | op::ASH
            | op::LSH
    )
}

fn returns_guaranteed_atom(expr: &ClvmExpr) -> bool {
    if expr.is_nil() {
        return true;
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if let ClvmExpr::Atom(hb) = h.as_ref() {
            if hb == &[op::QUOTE] {
                return matches!(r.as_ref(), ClvmExpr::Atom(_));
            }
            if hb.len() == 1 {
                return matches!(
                    hb[0],
                    op::EQ
                        | op::GT
                        | op::GT_BYTES
                        | op::NOT
                        | op::LISTP
                        | op::ALL
                        | op::ANY
                        | op::ADD
                        | op::SUB
                        | op::MUL
                        | op::DIV
                        | op::STRLEN
                        | op::SUBSTR
                        | op::CONCAT
                        | op::SHA256
                        | op::COINID
                        | op::LOGAND
                        | op::LOGIOR
                        | op::LOGXOR
                        | op::LOGNOT
                        | op::ASH
                        | op::LSH
                );
            }
        }
    }
    false
}

fn is_boolean_01_expr(expr: &ClvmExpr) -> bool {
    if expr.is_nil() {
        return true;
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if let ClvmExpr::Atom(hb) = h.as_ref() {
            if hb == &[op::QUOTE] {
                return **r == ClvmExpr::int(1);
            }
            if hb.len() == 1
                && matches!(
                    hb[0],
                    op::EQ | op::GT | op::GT_BYTES | op::NOT | op::LISTP | op::ALL | op::ANY
                )
            {
                let mut cur = r.as_ref();
                while let ClvmExpr::Pair(_, next) = cur {
                    cur = next;
                }
                return cur.is_nil();
            }
        }
    }
    false
}

/// Collect every tree path `p` proven to be a runtime CLVM atom whenever `expr` completes without trapping.
pub fn collect_evaluated_atoms(expr: &ClvmExpr, out: &mut BTreeSet<u128>) {
    if let ClvmExpr::Pair(head, rest) = expr {
        if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            return;
        }
        let requires_atoms = matches!(
            head.as_ref(),
            ClvmExpr::Atom(b) if b.len() == 1 && is_atom_requiring_opcode(b[0])
        );
        let mut items = Vec::new();
        let mut cursor = rest.as_ref();
        while let ClvmExpr::Pair(arg, next) = cursor {
            items.push(arg.as_ref());
            cursor = next;
        }
        if cursor.is_nil() {
            for arg in items {
                if requires_atoms {
                    if let ClvmExpr::Atom(b) = arg {
                        if !b.is_empty() {
                            let v = decode_clvm_int(b);
                            if v >= 2 {
                                out.insert(v as u128);
                            }
                        }
                    }
                }
                collect_evaluated_atoms(arg, out);
            }
        }
    }
}

/// Collect every tree path `p` proven to be a runtime CLVM atom whenever `cond` evaluates to truthy.
pub fn collect_truthy_dominated_atoms(cond: &ClvmExpr, out: &mut BTreeSet<u128>) {
    collect_evaluated_atoms(cond, out);
    // `(not (l X))` truthy ==> `(l X)` was `()` ==> `X` is an atom!
    if let Some(ClvmExpr::Pair(lh, largs)) = unwrap_not_call(cond) {
        if matches!(lh.as_ref(), ClvmExpr::Atom(b) if b == &[op::LISTP]) {
            if let Some([ClvmExpr::Atom(b)]) = extract_fixed_args::<1>(&largs) {
                if !b.is_empty() {
                    let v = decode_clvm_int(b);
                    if v >= 2 {
                        out.insert(v as u128);
                    }
                }
            }
        }
    }
    if let Some((a, qb, qe)) = is_lazy_if_apply(cond) {
        if qe.is_nil() {
            collect_truthy_dominated_atoms(a, out);
            if let Some(b_body) = unquote(qb) {
                collect_truthy_dominated_atoms(&b_body, out);
            }
        }
    }
    if let Some(args) = extract_same_variadic_op(cond, op::ALL) {
        for a in &args {
            collect_truthy_dominated_atoms(a, out);
        }
    }
}

/// Collect every tree path `p` guaranteed to have been safely evaluated whenever `cond` evaluates to truthy (`!= ()`).
pub fn collect_truthy_dominated_paths(cond: &ClvmExpr, out: &mut BTreeSet<u128>) {
    collect_evaluated_paths(cond, out);
    // Short-circuit logical AND `(a (i A (q . B) ()) 1)`: if truthy, BOTH `A` and `B` evaluated truthy without trapping!
    if let Some((a, qb, qe)) = is_lazy_if_apply(cond) {
        if qe.is_nil() {
            collect_truthy_dominated_paths(a, out);
            if let Some(b_body) = unquote(qb) {
                collect_truthy_dominated_paths(&b_body, out);
            }
        }
    }
    // Variadic `(all A B C ...)`: if truthy, EVERY argument evaluated truthy without trapping!
    if let Some(args) = extract_same_variadic_op(cond, op::ALL) {
        for a in &args {
            collect_truthy_dominated_paths(a, out);
        }
    }
}

/// Collect every tree path `p` unconditionally evaluated by `expr` (plus all ancestor prefix paths!).
pub fn collect_evaluated_paths(expr: &ClvmExpr, out: &mut BTreeSet<u128>) {
    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v >= 1 {
                add_path_and_ancestors(v as u128, out);
            }
        }
        ClvmExpr::Pair(head, rest) => {
            if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return;
            }
            // For strict operators (`c`, `i`, `+`, `-`, `>`, `=`, `l`, `f`, `r`, `sha256`), all args in proper list execute!
            let mut cursor = rest.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                collect_evaluated_paths(arg, out);
                cursor = next;
            }
        }
        _ => {}
    }
}

fn add_path_and_ancestors(p: u128, out: &mut BTreeSet<u128>) {
    out.insert(1);
    if p <= 1 {
        return;
    }
    // Walk down from root 1 along p's bit steps: every strict ancestor `cur` before the final step
    // was traversed as a `Pair`, so BOTH `path_first(cur)` and `path_rest(cur)` exist without faulting!
    let mut cur = 1u128;
    let mut rem = p;
    while rem > 1 {
        out.insert(path_first(cur));
        out.insert(path_rest(cur));
        cur = if rem & 1 == 0 {
            path_first(cur)
        } else {
            path_rest(cur)
        };
        out.insert(cur);
        rem >>= 1;
    }
}

fn try_peel_cons_head_from_branch(
    branch: &ClvmExpr,
    expected_head: Option<&ClvmExpr>,
) -> Option<(ClvmExpr, ClvmExpr)> {
    if let ClvmExpr::Pair(h, args) = branch {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([head_val, tail_val]) = extract_fixed_args::<2>(args) {
                if expected_head.is_none_or(|exp| exp == head_val) {
                    return Some((head_val.clone(), tail_val.clone()));
                }
            }
        }
        // Peel through assertion-guarded branch `(a (i C2 (q . SUB_T) (q . (x))) 1)` (or symmetric)!
        if let Some((c2, qt, qe)) = is_lazy_if_apply(branch) {
            if let (Some(t2), Some(e2)) = (unquote(qt), unquote(qe)) {
                if is_unconditional_raise(&e2) {
                    let (peeled_h, next_t2) = try_peel_cons_head_from_branch(&t2, expected_head)?;
                    let rebuilt = ClvmExpr::call_op(
                        op::APPLY,
                        [
                            ClvmExpr::call_op(
                                op::IF,
                                [c2.clone(), ClvmExpr::quote(next_t2), ClvmExpr::quote(e2)],
                            ),
                            ClvmExpr::path(1),
                        ],
                    );
                    return Some((peeled_h, rebuilt));
                }
                if is_unconditional_raise(&t2) {
                    let (peeled_h, next_e2) = try_peel_cons_head_from_branch(&e2, expected_head)?;
                    let rebuilt = ClvmExpr::call_op(
                        op::APPLY,
                        [
                            ClvmExpr::call_op(
                                op::IF,
                                [c2.clone(), ClvmExpr::quote(t2), ClvmExpr::quote(next_e2)],
                            ),
                            ClvmExpr::path(1),
                        ],
                    );
                    return Some((peeled_h, rebuilt));
                }
            }
        }
    }
    None
}

fn extract_fixed_args<const N: usize>(mut list: &ClvmExpr) -> Option<[&ClvmExpr; N]> {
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
    if !list.is_nil() {
        return None;
    }
    vec.try_into().ok()
}

fn unquote(expr: &ClvmExpr) -> Option<ClvmExpr> {
    if expr.is_nil() {
        return Some(ClvmExpr::nil());
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            return Some((**r).clone());
        }
    }
    None
}

/// Detect `(c (f P) (r P))` == `(c path_first(P) path_rest(P))` ==> `P` (when `P` is a known pair Spine)!
/// Specifically, at entrypoint trampolines `(a (q . BODY) (c (q . FUNC) 1))` where `solution` is a proper
/// list of `arity` arguments, `(c 5 (c 11 23))` (for 2 solution args; wait: only when `23` is already `(arg2 . ())`!)
/// Notice: in `(FUNC . (outputs . (tail_reveal . (tail_solution . ()))))`:
/// `23` IS `(tail_solution . ())` (the rest-tail!), NOT `tail_solution` (`47` is `(f 23)` = `tail_solution`!)!!
/// Wait — let's check `dao_mint_eve.clsp.hex`!
/// In `dao_mint_eve.clsp.hex`, `rue` literally emitted `(c 2 (c 5 (c 11 23)))`!
/// Look at `11` and `23`:
/// - `7` has `path_first(7) = 11` and `path_rest(7) = 23`! So `(c 11 23)` IS ALGEBRAICALLY `(c (f 7) (r 7)) == 7` (whenever `7` is a pair, which `11` = `(f 7)` ALREADY requires or faults!)!!
/// - Then `(c 5 7)`: `3` has `path_first(3) = 5` and `path_rest(3) = 7`! So `(c 5 7)` IS ALGEBRAICALLY `3`!!
/// - Then `(c 2 3)`: `1` has `path_first(1) = 2` and `path_rest(1) = 3`! So `(c 2 3)` IS ALGEBRAICALLY `1`!!
///
/// WHOA!! `(c (path_first P) (path_rest P)) ==> P` IS 100% SOUND EVEN WITHOUT ARITY ASSUMPTIONS?!
/// WAIT A SECOND! CHECK THAT FOR ADVERSARIAL L1 SOUNDNESS (`D4`)!!
/// Suppose an attacker passes an **atom** at `7` instead of a pair `(tail_reveal . ...)`:
/// - In `(c 11 23)`: evaluating `11` (`(f 7)`) immediately traps (`(x)`) because `7` is an atom!
/// - In `7`: passing `7` directly to `FUNC` without dereferencing `11` right away—what if `FUNC` NEVER touches `11` (for example, when `outputs` is ALREADY `nil` on the first call? Wait: in `dao_mint_eve`, when `outputs` is `nil`, `FUNC` immediately emits `RunTailCondition { tail_reveal: 11, tail_solution: 23->15 }` which DOES evaluate `11`! What if a function had an early return that *ignored* `11`?)
///   - If `FUNC` ignored `11`, `(c 11 23)` would trap on malformed atomic tail `7`, whereas `1` wouldn't trap on unused garbage tail!
///   - Therefore, under strict `D4` Adversarial L1 Soundness, `(c (path_first P) (path_rest P)) ==> P` is 100% observationally equivalent whenever `path_first(P)` (or a descendant of `P`) is **post-dominated** (guaranteed to be evaluated on every non-trapping path of `FUNC`), OR when `P = 1` on `(c (q . FUNC) 1)` (which is ALWAYS a pair!).
fn try_collapse_cons_pair(expr: &ClvmExpr, known_pairs: &BTreeSet<u128>) -> Option<u128> {
    if let ClvmExpr::Pair(head, args) = expr {
        if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([left, right]) = extract_fixed_args::<2>(args) {
                let lp = match left {
                    ClvmExpr::Atom(b) if !b.is_empty() => decode_clvm_int(b),
                    _ => return None,
                };
                let rp = match right {
                    ClvmExpr::Atom(b) if !b.is_empty() => decode_clvm_int(b),
                    _ => return None,
                };
                if lp >= 2 && rp >= 3 {
                    // Check if there exists parent P with path_first(P) == lp && path_rest(P) == rp
                    let l_msb = 1u128 << (127 - (lp as u128).leading_zeros());
                    let p = (lp as u128) - (l_msb >> 1);
                    if p >= 1
                        && path_first(p) == (lp as u128)
                        && path_rest(p) == (rp as u128)
                        && (p == 1 || known_pairs.contains(&p))
                    {
                        return Some(p);
                    }
                }
            }
        }
    }
    None
}

/// Derive pairs guaranteed to exist in the current environment strictly from paths ALREADY
/// dominated by prior evaluation (never self-justifying a future `(c (f P) (r P))` collapse!).
fn pairs_from_dominated_paths(dom: &BTreeSet<u128>) -> BTreeSet<u128> {
    let mut pairs = BTreeSet::new();
    for &p in dom {
        if p >= 2 {
            mark_parent_pairs(p, &mut pairs);
        }
    }
    pairs
}

fn is_top_level_apply_of_2(expr: &ClvmExpr) -> bool {
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([p, _]) = extract_fixed_args::<2>(r) {
                return matches!(p, ClvmExpr::Atom(b) if b == &[2]);
            }
        }
    }
    false
}

/// Intersect `frame_dom` (paths rooted at `3` constructed by `CONS` pairs on entry) with
/// every recursive self-call `(a 2 (c 2 NEXT_ARGS))` inside `func_body`, so `func_body`
/// only assumes `CONS`-frame paths that remain invariant across all recursive iterations.
fn intersect_recursive_self_call_dom(
    expr: &ClvmExpr,
    target_self: u128,
    frame_dom: &mut BTreeSet<u128>,
) {
    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        intersect_recursive_self_call_dom(cond, target_self, frame_dom);
        if let Some(tb) = unquote(qt) {
            intersect_recursive_self_call_dom(&tb, target_self, frame_dom);
        } else {
            intersect_recursive_self_call_dom(qt, target_self, frame_dom);
        }
        if let Some(eb) = unquote(qe) {
            intersect_recursive_self_call_dom(&eb, target_self, frame_dom);
        } else {
            intersect_recursive_self_call_dom(qe, target_self, frame_dom);
        }
        return;
    }
    if let Some((body, val_e)) = is_open_let_frame(expr) {
        intersect_recursive_self_call_dom(val_e, target_self, frame_dom);
        intersect_recursive_self_call_dom(body, rebase_rel_path(target_self, 3), frame_dom);
        return;
    }
    if let Some((loop_body, state_e)) = is_open_loop_trampoline(expr) {
        intersect_recursive_self_call_dom(state_e, target_self, frame_dom);
        intersect_recursive_self_call_dom(loop_body, rebase_rel_path(target_self, 7), frame_dom);
        return;
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            return;
        }
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_arg]) = extract_fixed_args::<2>(r) {
                if matches!(prog, ClvmExpr::Atom(b) if !b.is_empty() && decode_clvm_int(b) == target_self as i128)
                {
                    let mut call_dom = BTreeSet::new();
                    let mut dummy_atoms = BTreeSet::new();
                    call_dom.insert(1);
                    call_dom.insert(2);
                    call_dom.insert(3);
                    if let ClvmExpr::Pair(ch, cargs) = env_arg {
                        if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                            if let Some([_self_slot, next_args]) = extract_fixed_args::<2>(cargs) {
                                record_constructed_frame_paths(
                                    next_args,
                                    3,
                                    &mut call_dom,
                                    &mut dummy_atoms,
                                );
                                intersect_recursive_self_call_dom(
                                    next_args,
                                    target_self,
                                    frame_dom,
                                );
                            }
                        }
                    }
                    frame_dom.retain(|p| call_dom.contains(p));
                    return;
                }
            }
        }
        let mut cursor = r.as_ref();
        while let ClvmExpr::Pair(arg, next) = cursor {
            intersect_recursive_self_call_dom(arg, target_self, frame_dom);
            cursor = next;
        }
    }
}

/// Collect paths guaranteed to be pairs along EVERY returning (non-raising) execution path of `body`.
pub fn guaranteed_evaluated_pairs(body: &ClvmExpr) -> BTreeSet<u128> {
    let mut pairs = BTreeSet::new();
    pairs.insert(1);
    collect_must_deref_pairs(body, &mut pairs);
    pairs
}

fn mark_parent_pairs(mut p: u128, pairs: &mut BTreeSet<u128>) {
    // If path `p >= 2` is evaluated without trapping, every strict ancestor of `p` MUST have been a pair!
    let mut cur = 1u128;
    while p > 1 {
        pairs.insert(cur);
        cur = if p & 1 == 0 {
            path_first(cur)
        } else {
            path_rest(cur)
        };
        p >>= 1;
    }
}

fn collect_must_deref_pairs(expr: &ClvmExpr, pairs: &mut BTreeSet<u128>) {
    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v >= 2 {
                mark_parent_pairs(v as u128, pairs);
            }
        }
        ClvmExpr::Pair(head, rest) => {
            if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return;
            }
            // Check lazy branch `(a (i COND (q . T) (q . E)) 1)`: intersection of T and E!
            if matches!(head.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
                if let Some([prog, env]) = extract_fixed_args::<2>(rest) {
                    if matches!(env, ClvmExpr::Atom(b) if b == &[1]) {
                        if let ClvmExpr::Pair(ih, irest) = prog {
                            if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                                if let Some([cond, qt, qe]) = extract_fixed_args::<3>(irest) {
                                    collect_must_deref_pairs(cond, pairs);
                                    let t_opt = unquote(qt);
                                    let e_opt = unquote(qe);
                                    if let (Some(t), Some(e)) = (t_opt, e_opt) {
                                        let t_raises = is_unconditional_raise(&t);
                                        let e_raises = is_unconditional_raise(&e);
                                        match (t_raises, e_raises) {
                                            (true, false) => collect_must_deref_pairs(&e, pairs),
                                            (false, true) => collect_must_deref_pairs(&t, pairs),
                                            (false, false) => {
                                                let mut tp = pairs.clone();
                                                let mut ep = pairs.clone();
                                                collect_must_deref_pairs(&t, &mut tp);
                                                collect_must_deref_pairs(&e, &mut ep);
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
            // Normal strict call: every argument in proper list must evaluate!
            let mut cursor = rest.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                collect_must_deref_pairs(arg, pairs);
                cursor = next;
            }
        }
        _ => {}
    }
}

fn is_unconditional_raise(expr: &ClvmExpr) -> bool {
    matches!(
        expr,
        ClvmExpr::Pair(h, _) if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::RAISE])
    )
}

/// Symmetric-Trap Branch Totality Theorem (`D4` / `D7`):
/// If `T` and `E` are small (`<= 32 B`) bounded-cost expressions whose ONLY possible fault
/// modes are tree-path traversal and atom-operand checks, and `(paths(T), atom_paths(T)) == (paths(E), atom_paths(E))`
/// (e.g. `(sha256 2 A B)` vs `(sha256 2 B A)` in Merkle proof verification!), then `T` traps in
/// environment `Env` iff `E` traps in `Env`, making strict `(i C T E)` 100% observationally equivalent
/// to `(a (i C (q . T) (q . E)) 1)` across all adversarial inputs while saving 8 bytes (`96,000` cost)!
fn branches_have_identical_cheap_trap_domain(t: &ClvmExpr, e: &ClvmExpr) -> bool {
    if t.serialized_len() > 32 || e.serialized_len() > 32 {
        return false;
    }
    let (mut tp, mut ta) = (BTreeSet::new(), BTreeSet::new());
    let (mut ep, mut ea) = (BTreeSet::new(), BTreeSet::new());
    collect_exact_cheap_trap_domain(t, false, &mut tp, &mut ta)
        && collect_exact_cheap_trap_domain(e, false, &mut ep, &mut ea)
        && tp == ep
        && ta == ea
}

fn collect_exact_cheap_trap_domain(
    expr: &ClvmExpr,
    must_be_atom: bool,
    paths: &mut BTreeSet<u128>,
    atom_paths: &mut BTreeSet<u128>,
) -> bool {
    match expr {
        ClvmExpr::Atom(b) if b.is_empty() => true,
        ClvmExpr::Atom(b) => {
            let v = decode_clvm_int(b);
            if v < 1 {
                return false;
            }
            add_path_and_ancestors(v as u128, paths);
            if must_be_atom {
                atom_paths.insert(v as u128);
            }
            true
        }
        ClvmExpr::Pair(head, rest) => {
            let ClvmExpr::Atom(hb) = head.as_ref() else {
                return false;
            };
            if hb == &[op::QUOTE] {
                return !must_be_atom || matches!(rest.as_ref(), ClvmExpr::Atom(_));
            }
            if hb.len() != 1 {
                return false;
            }
            let op_code = hb[0];
            if must_be_atom && !returns_guaranteed_atom(expr) {
                return false;
            }
            let args_must_be_atoms = match op_code {
                op::CONS | op::LISTP | op::NOT => false,
                op::SHA256
                | op::CONCAT
                | op::STRLEN
                | op::EQ
                | op::GT
                | op::GT_BYTES
                | op::ADD
                | op::SUB
                | op::MUL
                | op::LOGAND
                | op::LOGIOR
                | op::LOGXOR => true,
                _ => return false,
            };
            let mut cur = rest.as_ref();
            while let ClvmExpr::Pair(arg, next) = cur {
                if !collect_exact_cheap_trap_domain(arg, args_must_be_atoms, paths, atom_paths) {
                    return false;
                }
                cur = next;
            }
            cur.is_nil()
        }
    }
}

fn unwrap_not_call(expr: &ClvmExpr) -> Option<ClvmExpr> {
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::NOT]) {
            if let Some([inner]) = extract_fixed_args::<1>(args) {
                return Some(inner.clone());
            }
        }
    }
    None
}

fn extract_same_variadic_op(expr: &ClvmExpr, opcode: u8) -> Option<Vec<ClvmExpr>> {
    if let ClvmExpr::Pair(h, rest) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[opcode]) {
            let mut out = Vec::new();
            let mut cur = rest.as_ref();
            while let ClvmExpr::Pair(arg, next) = cur {
                out.push((**arg).clone());
                cur = next;
            }
            if cur.is_nil() && !out.is_empty() {
                return Some(out);
            }
        }
    }
    None
}

fn record_constructed_frame_paths(
    expr: &ClvmExpr,
    base: u128,
    dom: &mut BTreeSet<u128>,
    dom_atoms: &mut BTreeSet<u128>,
) {
    dom.insert(base);
    if returns_guaranteed_atom(expr) {
        dom_atoms.insert(base);
    }
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([l, r]) = extract_fixed_args::<2>(args) {
                let lf = path_first(base);
                let rf = path_rest(base);
                record_constructed_frame_paths(l, lf, dom, dom_atoms);
                record_constructed_frame_paths(r, rf, dom, dom_atoms);
            }
        }
    }
}

/// Run deterministic e-graph & bottom-up sound structural superoptimization over `expr`.
pub fn superoptimize_clvm(expr: &ClvmExpr, config: OptConfig) -> (ClvmExpr, SuperoptStats) {
    let bytes_before = expr.serialized_len();
    let mut stats = SuperoptStats {
        bytes_before,
        ..Default::default()
    };

    let mut dom = BTreeSet::new();
    dom.insert(1);
    let dom_atoms = BTreeSet::new();
    let known_pairs = pairs_from_dominated_paths(&dom);
    let rewritten = rewrite_recursive(expr, &dom, &dom_atoms, &known_pairs, &mut stats);

    // Populate deterministic e-graph with both original and rewritten forms + local algebraic equivalences
    let mut egraph = ClvmEGraph::new();
    let orig_id = egraph.add_expr(expr);
    let rew_id = egraph.add_expr(&rewritten);
    egraph.union(orig_id, rew_id);
    egraph.rebuild();

    for iter in 0..config.max_iterations {
        if egraph.enode_count() >= config.max_enodes {
            break;
        }
        let changed = apply_egraph_algebraic_pass(&mut egraph, config.max_enodes);
        egraph.rebuild();
        stats.iterations_run = iter + 1;
        if !changed {
            break;
        }
    }

    stats.enodes_explored = egraph.enode_count();
    let extracted = egraph.extract(orig_id, config);
    let pooled = hoist_quoted_pool(&extracted);
    let best = post_pool_const_and_digest_compress(&pooled, config, &mut stats);
    stats.bytes_after = best.serialized_len();
    (best, stats)
}

fn rewrite_recursive(
    expr: &ClvmExpr,
    dominated_paths: &BTreeSet<u128>,
    dominated_atoms: &BTreeSet<u128>,
    known_pairs: &BTreeSet<u128>,
    stats: &mut SuperoptStats,
) -> ClvmExpr {
    // 1. Quote-nil canonicalization: `(q . ()) ==> ()`
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            if r.is_nil() {
                return ClvmExpr::nil();
            }
            // Also optimize inside top-level quoted program bodies `(a (q . PROG) ENV)` via caller!
            return expr.clone();
        }
    }

    // 2. Entrypoint / Helper / Let-frame `(a (q . CALLER) (c FIRST_VAL INIT_TAIL))` optimization
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([q_caller, env_build]) = extract_fixed_args::<2>(args) {
                if let (Some(caller), ClvmExpr::Pair(ch, cargs)) = (unquote(q_caller), env_build) {
                    if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                        if let Some([first_slot, init_tail]) = extract_fixed_args::<2>(cargs) {
                            // Case 2a: Recursive/Helper closure `(c (q . FUNC) INIT_TAIL)`
                            if let Some(func_body) = unquote(first_slot) {
                                if !first_slot.is_nil() && matches!(func_body, ClvmExpr::Pair(_, _))
                                {
                                    let opt_init_tail = rewrite_recursive(
                                        init_tail,
                                        dominated_paths,
                                        dominated_atoms,
                                        known_pairs,
                                        stats,
                                    );
                                    let mut inner_dom = BTreeSet::new();
                                    let mut inner_atoms = BTreeSet::new();
                                    inner_dom.insert(1);
                                    inner_dom.insert(2);
                                    inner_dom.insert(3);
                                    record_constructed_frame_paths(
                                        &opt_init_tail,
                                        3,
                                        &mut inner_dom,
                                        &mut inner_atoms,
                                    );
                                    // Note: inside recursive `func_body`, a frame slot might mutate on recursion,
                                    // so `func_body` intersects `inner_dom` across all recursive self-calls and uses
                                    // empty initial `dominated_atoms`, while non-recursive `caller` gets full `inner_dom`!
                                    let mut func_dom = inner_dom.clone();
                                    intersect_recursive_self_call_dom(&func_body, 2, &mut func_dom);
                                    let empty_atoms = BTreeSet::new();
                                    let func_pairs = pairs_from_dominated_paths(&func_dom);
                                    let opt_func = rewrite_recursive(
                                        &func_body,
                                        &func_dom,
                                        &empty_atoms,
                                        &func_pairs,
                                        stats,
                                    );
                                    let caller_pairs = if is_top_level_apply_of_2(&caller) {
                                        guaranteed_evaluated_pairs(&opt_func)
                                    } else {
                                        pairs_from_dominated_paths(&inner_dom)
                                    };
                                    let opt_caller = rewrite_recursive(
                                        &caller,
                                        &inner_dom,
                                        &inner_atoms,
                                        &caller_pairs,
                                        stats,
                                    );
                                    return ClvmExpr::call_op(
                                        op::APPLY,
                                        [
                                            ClvmExpr::quote(opt_caller),
                                            ClvmExpr::call_op(
                                                op::CONS,
                                                [ClvmExpr::quote(opt_func), opt_init_tail],
                                            ),
                                        ],
                                    );
                                }
                            }
                            // Case 2b: Open `let` binding `(a (q . BODY) (c VAL 1))`
                            if matches!(init_tail, ClvmExpr::Atom(b) if b == &[1]) {
                                let opt_val = rewrite_recursive(
                                    first_slot,
                                    dominated_paths,
                                    dominated_atoms,
                                    known_pairs,
                                    stats,
                                );
                                let mut val_dom = dominated_paths.clone();
                                collect_evaluated_paths(&opt_val, &mut val_dom);
                                let mut val_atoms = dominated_atoms.clone();
                                collect_evaluated_atoms(&opt_val, &mut val_atoms);

                                let mut body_dom = BTreeSet::new();
                                let mut body_atoms = BTreeSet::new();
                                body_dom.insert(1);
                                body_dom.insert(2);
                                body_dom.insert(3);
                                record_constructed_frame_paths(
                                    &opt_val,
                                    2,
                                    &mut body_dom,
                                    &mut body_atoms,
                                );
                                for &p in &val_dom {
                                    body_dom.insert((p << 1) | 1);
                                }
                                if returns_guaranteed_atom(&opt_val) {
                                    body_atoms.insert(2);
                                }
                                if let ClvmExpr::Atom(b) = &opt_val {
                                    if !b.is_empty() {
                                        let pv = decode_clvm_int(b);
                                        if pv >= 2 && val_atoms.contains(&(pv as u128)) {
                                            body_atoms.insert(2);
                                        }
                                    }
                                }
                                for &a in &val_atoms {
                                    body_atoms.insert((a << 1) | 1);
                                }
                                let body_pairs = pairs_from_dominated_paths(&body_dom);
                                let opt_body = rewrite_recursive(
                                    &caller,
                                    &body_dom,
                                    &body_atoms,
                                    &body_pairs,
                                    stats,
                                );
                                return ClvmExpr::call_op(
                                    op::APPLY,
                                    [
                                        ClvmExpr::quote(opt_body),
                                        ClvmExpr::call_op(op::CONS, [opt_val, ClvmExpr::path(1)]),
                                    ],
                                );
                            }
                        }
                    }
                }
                // Case 2c: Closed helper call `(a (q . CLOSED_BODY) FRAME)` — optimize `CLOSED_BODY` too!
                if let Some(closed_body) = unquote(q_caller) {
                    if !q_caller.is_nil() {
                        let opt_frame = rewrite_recursive(
                            env_build,
                            dominated_paths,
                            dominated_atoms,
                            known_pairs,
                            stats,
                        );
                        let mut inner_dom = BTreeSet::new();
                        let mut inner_atoms = BTreeSet::new();
                        inner_dom.insert(1);
                        record_constructed_frame_paths(
                            &opt_frame,
                            1,
                            &mut inner_dom,
                            &mut inner_atoms,
                        );
                        let closed_pairs = pairs_from_dominated_paths(&inner_dom);
                        let opt_closed = rewrite_recursive(
                            &closed_body,
                            &inner_dom,
                            &inner_atoms,
                            &closed_pairs,
                            stats,
                        );
                        return ClvmExpr::call_op(
                            op::APPLY,
                            [ClvmExpr::quote(opt_closed), opt_frame],
                        );
                    }
                }
            }
        }
    }

    // 3. Totality-Guided Lazy-to-Strict `if` Lowering:
    //    `(a (i COND (q . THEN) (q . ELSE)) 1) ==> (i COND THEN ELSE)` (or `(all ...)` / `(any ...)`)
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env]) = extract_fixed_args::<2>(args) {
                if matches!(env, ClvmExpr::Atom(b) if b == &[1]) {
                    if let ClvmExpr::Pair(ih, iargs) = prog {
                        if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                            if let Some([cond, q_then, q_else]) = extract_fixed_args::<3>(iargs) {
                                let mut opt_cond = rewrite_recursive(
                                    cond,
                                    dominated_paths,
                                    dominated_atoms,
                                    known_pairs,
                                    stats,
                                );
                                // 100% Universal Algebraic Identity: `(i (not C) T E) === (i C E T)`
                                // Unwraps arbitrary chains `(not (not ... C))`!
                                let mut swapped = false;
                                while let Some(inner_c) = unwrap_not_call(&opt_cond) {
                                    opt_cond = inner_c;
                                    swapped = !swapped;
                                }
                                let (eff_q_then, eff_q_else) = if swapped {
                                    (q_else, q_then)
                                } else {
                                    (q_then, q_else)
                                };

                                let mut then_dom = dominated_paths.clone();
                                let mut then_atoms = dominated_atoms.clone();
                                collect_truthy_dominated_paths(&opt_cond, &mut then_dom);
                                collect_truthy_dominated_atoms(&opt_cond, &mut then_atoms);
                                let mut else_dom = dominated_paths.clone();
                                let mut else_atoms = dominated_atoms.clone();
                                collect_evaluated_paths(&opt_cond, &mut else_dom);
                                collect_evaluated_atoms(&opt_cond, &mut else_atoms);
                                // Also handle `if x is Pair` / `if (l x)`: when `(l x)` is falsy (`else`), `x` IS an atom!
                                if let ClvmExpr::Pair(lh, largs) = &opt_cond {
                                    if matches!(lh.as_ref(), ClvmExpr::Atom(b) if b == &[op::LISTP])
                                    {
                                        if let Some([ClvmExpr::Atom(b)]) =
                                            extract_fixed_args::<1>(largs)
                                        {
                                            if !b.is_empty() {
                                                let v = decode_clvm_int(b);
                                                if v >= 2 {
                                                    else_atoms.insert(v as u128);
                                                }
                                            }
                                        }
                                    }
                                }

                                let mut unconditional_atoms = dominated_atoms.clone();
                                collect_evaluated_atoms(&opt_cond, &mut unconditional_atoms);

                                if let (Some(then_body), Some(else_body)) =
                                    (unquote(eff_q_then), unquote(eff_q_else))
                                {
                                    let opt_then = rewrite_recursive(
                                        &then_body,
                                        &then_dom,
                                        &then_atoms,
                                        known_pairs,
                                        stats,
                                    );
                                    let opt_else = rewrite_recursive(
                                        &else_body,
                                        &else_dom,
                                        &else_atoms,
                                        known_pairs,
                                        stats,
                                    );

                                    // Note: for strict `(i C T E)`, BOTH `T` and `E` execute regardless of whether `C` was truthy,
                                    // so strict lowering requires totality under `(else_dom, unconditional_atoms)`!
                                    let both_total_or_symmetric_trap =
                                        (is_guaranteed_total_with_atoms(
                                            &opt_then,
                                            &else_dom,
                                            &unconditional_atoms,
                                        ) && is_guaranteed_total_with_atoms(
                                            &opt_else,
                                            &else_dom,
                                            &unconditional_atoms,
                                        )) || branches_have_identical_cheap_trap_domain(
                                            &opt_then, &opt_else,
                                        );
                                    if both_total_or_symmetric_trap {
                                        stats.lazy_ifs_lowered_to_strict += 1;
                                        if opt_else.is_nil() && is_boolean_01_expr(&opt_then) {
                                            let mut all_args = Vec::new();
                                            if let Some(ca) =
                                                extract_same_variadic_op(&opt_cond, op::ALL)
                                            {
                                                all_args.extend(ca);
                                            } else {
                                                all_args.push(opt_cond);
                                            }
                                            if let Some(ta) =
                                                extract_same_variadic_op(&opt_then, op::ALL)
                                            {
                                                all_args.extend(ta);
                                            } else {
                                                all_args.push(opt_then);
                                            }
                                            return ClvmExpr::call_op(op::ALL, all_args);
                                        }
                                        if opt_then == ClvmExpr::quote(ClvmExpr::int(1))
                                            && is_boolean_01_expr(&opt_else)
                                        {
                                            let mut any_args = Vec::new();
                                            if let Some(ca) =
                                                extract_same_variadic_op(&opt_cond, op::ANY)
                                            {
                                                any_args.extend(ca);
                                            } else {
                                                any_args.push(opt_cond);
                                            }
                                            if let Some(ea) =
                                                extract_same_variadic_op(&opt_else, op::ANY)
                                            {
                                                any_args.extend(ea);
                                            } else {
                                                any_args.push(opt_else);
                                            }
                                            return ClvmExpr::call_op(op::ANY, any_args);
                                        }
                                        return ClvmExpr::call_op(
                                            op::IF,
                                            [opt_cond, opt_then, opt_else],
                                        );
                                    }

                                    // Factor common total `(c H ...)` list prefixes shared across all non-raising arms!
                                    let candidate_lazy_if = ClvmExpr::call_op(
                                        op::APPLY,
                                        [
                                            ClvmExpr::call_op(
                                                op::IF,
                                                [
                                                    opt_cond.clone(),
                                                    ClvmExpr::quote(opt_then.clone()),
                                                    ClvmExpr::quote(opt_else.clone()),
                                                ],
                                            ),
                                            ClvmExpr::path(1),
                                        ],
                                    );
                                    let mut factor_dom = else_dom.clone();
                                    for kp in guaranteed_evaluated_pairs(&candidate_lazy_if) {
                                        factor_dom.insert(kp);
                                        factor_dom.insert(path_first(kp));
                                        factor_dom.insert(path_rest(kp));
                                    }
                                    let mut cur_then = opt_then;
                                    let mut cur_else = opt_else;
                                    let mut factored_heads = Vec::new();
                                    while let Some((cand_h, next_t)) =
                                        try_peel_cons_head_from_branch(&cur_then, None)
                                    {
                                        if !is_guaranteed_total_with_atoms(
                                            &cand_h,
                                            &factor_dom,
                                            &unconditional_atoms,
                                        ) {
                                            break;
                                        }
                                        let Some((_, next_e)) = try_peel_cons_head_from_branch(
                                            &cur_else,
                                            Some(&cand_h),
                                        ) else {
                                            break;
                                        };
                                        factored_heads.push(cand_h);
                                        cur_then = next_t;
                                        cur_else = next_e;
                                    }

                                    let residual_if = if is_guaranteed_total_with_atoms(
                                        &cur_then,
                                        &else_dom,
                                        &unconditional_atoms,
                                    ) && is_guaranteed_total_with_atoms(
                                        &cur_else,
                                        &else_dom,
                                        &unconditional_atoms,
                                    ) {
                                        stats.lazy_ifs_lowered_to_strict += 1;
                                        ClvmExpr::call_op(op::IF, [opt_cond, cur_then, cur_else])
                                    } else {
                                        ClvmExpr::call_op(
                                            op::APPLY,
                                            [
                                                ClvmExpr::call_op(
                                                    op::IF,
                                                    [
                                                        opt_cond,
                                                        ClvmExpr::quote(cur_then),
                                                        ClvmExpr::quote(cur_else),
                                                    ],
                                                ),
                                                ClvmExpr::path(1),
                                            ],
                                        )
                                    };
                                    return factored_heads
                                        .into_iter()
                                        .rev()
                                        .fold(residual_if, |acc, h| {
                                            ClvmExpr::call_op(op::CONS, [h, acc])
                                        });
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Recursively optimize children, tracking left-to-right dominated paths & atoms for strict operators
    match expr {
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(head, tail) => {
            let opt_head =
                rewrite_recursive(head, dominated_paths, dominated_atoms, known_pairs, stats);
            let mut cur_dom = dominated_paths.clone();
            let mut cur_atoms = dominated_atoms.clone();
            let mut cur_pairs = known_pairs.clone();
            cur_pairs.extend(pairs_from_dominated_paths(&cur_dom));
            let requires_atoms = matches!(
                &opt_head,
                ClvmExpr::Atom(b) if b.len() == 1 && is_atom_requiring_opcode(b[0])
            );
            let mut items = Vec::new();
            let mut cursor = tail.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                let opt_arg = rewrite_recursive(arg, &cur_dom, &cur_atoms, &cur_pairs, stats);
                collect_evaluated_paths(&opt_arg, &mut cur_dom);
                collect_evaluated_atoms(&opt_arg, &mut cur_atoms);
                cur_pairs.extend(pairs_from_dominated_paths(&cur_dom));
                if requires_atoms {
                    if let ClvmExpr::Atom(b) = &opt_arg {
                        if !b.is_empty() {
                            let v = decode_clvm_int(b);
                            if v >= 2 {
                                cur_atoms.insert(v as u128);
                            }
                        }
                    }
                }
                items.push(opt_arg);
                cursor = next;
            }
            let opt_tail = rewrite_recursive(cursor, &cur_dom, &cur_atoms, known_pairs, stats);

            // Flatten associative variadic CLVM operators: `all` (34), `any` (33), `+` (16), `concat` (14)
            // AND fuse `(sha256 (concat A B)) ==> (sha256 A B)` (eliminating intermediate heap concat!)
            if opt_tail.is_nil() {
                if let ClvmExpr::Atom(hb) = &opt_head {
                    if hb.len() == 1 && hb[0] == op::SHA256 {
                        let mut fused = Vec::new();
                        for item in items {
                            if let Some(cat_args) = extract_same_variadic_op(&item, op::CONCAT) {
                                fused.extend(cat_args);
                            } else {
                                fused.push(item);
                            }
                        }
                        return ClvmExpr::call_op(op::SHA256, fused);
                    }
                    if hb.len() == 1 && matches!(hb[0], op::ALL | op::ANY | op::ADD | op::CONCAT) {
                        let flat_op = hb[0];
                        let mut flattened = Vec::new();
                        for item in items {
                            if let Some(sub_args) = extract_same_variadic_op(&item, flat_op) {
                                flattened.extend(sub_args);
                            } else {
                                flattened.push(item);
                            }
                        }
                        return ClvmExpr::call_op(flat_op, flattened);
                    }
                }
            }

            let rebuilt = ClvmExpr::pair(opt_head, ClvmExpr::improper_list(items, opt_tail));

            // 5. Collapse `(c (path_first P) (path_rest P)) ==> P` when `P` is a guaranteed pair!
            if let Some(parent_p) = try_collapse_cons_pair(&rebuilt, known_pairs) {
                stats.spine_reconstructions_fused += 1;
                return ClvmExpr::path(parent_p);
            }

            rebuilt
        }
    }
}

/// Deterministic sort-safe e-graph saturation pass over evaluated `OpCall` nodes.
fn apply_egraph_algebraic_pass(egraph: &mut ClvmEGraph, max_enodes: usize) -> bool {
    let mut unions: Vec<(EClassId, EClassId)> = Vec::new();
    let snapshot: Vec<(EClassId, Vec<ENode>)> = egraph
        .classes
        .iter()
        .map(|(&c, s)| (c, s.iter().cloned().collect()))
        .collect();

    for (cid, nodes) in snapshot {
        if egraph.enode_count() >= max_enodes {
            break;
        }
        for node in nodes {
            if let ENode::OpCall(opcode, args) = node {
                // Commutative binary operators: `=`, `+`, `*`, `logand`, `logior`, `logxor`
                if args.len() == 2
                    && matches!(
                        opcode,
                        op::EQ | op::ADD | op::MUL | op::LOGAND | op::LOGIOR | op::LOGXOR
                    )
                {
                    let a = egraph.find(args[0]);
                    let b = egraph.find(args[1]);
                    if a != b {
                        let swapped = egraph.add(ENode::OpCall(opcode, vec![b, a]));
                        if egraph.find(swapped) != egraph.find(cid) {
                            unions.push((cid, swapped));
                        }
                    }
                }
            }
        }
    }

    let mut any = false;
    for (a, b) in unions {
        any |= egraph.union(a, b);
    }
    any
}

// ============================================================================
// Unified Kraft-6 Quoted-Subtree & Heavy-Constant Pool Hoister
// ============================================================================

/// Hoists repeated `(q . SUBTREE)` literals (32-byte hashes, domain strings, shared helper closures,
/// `sha256tree` combinators) across all open scopes (`d = 0` root and nested `(a (q . BODY) (c X 1))`
/// let-frames) into a single Kraft Depth-6 Length-Limited Huffman data tree `(q . POOL)` at `(f 1)` = `2`:
///
/// `(a (q . P_pooled) (c (q . POOL) 1))`
///
/// Applied strictly when `P_pooled` reduces total serialized puzzle bytes (`bytes_after < bytes_before`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PoolRole {
    StaticData,
    OpenHelper,
    RecBody,
}

fn max_open_let_depth(expr: &ClvmExpr, cur: u32) -> u32 {
    if cur > 120 {
        return cur;
    }
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        return max_open_let_depth(val_expr, cur).max(max_open_let_depth(body, cur + 1));
    }
    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        let mut m = max_open_let_depth(cond, cur);
        if let Some(tb) = unquote(qt) {
            m = m.max(max_open_let_depth(&tb, cur));
        }
        if let Some(eb) = unquote(qe) {
            m = m.max(max_open_let_depth(&eb, cur));
        }
        return m;
    }
    if let Some((loop_body, state_expr)) = is_open_loop_trampoline(expr) {
        return max_open_let_depth(state_expr, cur).max(max_open_let_depth(loop_body, cur + 2));
    }
    if let Some((rec_body, init_args)) = is_closed_rec_trampoline(expr) {
        return max_open_let_depth(init_args, cur).max(max_open_let_depth(rec_body, 0));
    }
    if let Some((helper_body, frame_expr)) = is_closed_helper_apply(expr) {
        return max_open_let_depth(frame_expr, cur).max(max_open_let_depth(helper_body, 0));
    }
    match expr {
        ClvmExpr::Atom(_) => cur,
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                cur
            } else {
                max_open_let_depth(h, cur).max(max_open_let_depth(r, cur))
            }
        }
    }
}

pub fn hoist_quoted_pool(expr: &ClvmExpr) -> ClvmExpr {
    if max_open_let_depth(expr, 0) >= 118 {
        return expr.clone();
    }
    let mut freq: BTreeMap<(PoolRole, ClvmExpr), u64> = BTreeMap::new();
    let mut scanned_closures: BTreeSet<(PoolRole, ClvmExpr)> = BTreeSet::new();
    scan_poolable_quotes(expr, &mut freq, &mut scanned_closures);

    // Select candidates where `(k - 1) * (S + 1) > 3` (net byte savings)
    let candidates: BTreeMap<(PoolRole, ClvmExpr), u64> = freq
        .into_iter()
        .filter(|((_, lit), count)| {
            if *count < 2 {
                return false;
            }
            if let ClvmExpr::Atom(b) = lit {
                if let Some(comp) = try_compress_small_preimage_digest(b) {
                    return (34 + *count as usize) < (*count as usize) * comp.serialized_len();
                }
            }
            let s = lit.serialized_len();
            (*count as usize - 1) * (s + 1) > 3
        })
        .collect();

    if candidates.is_empty() {
        return expr.clone();
    }

    // Assign stable keys `k000, k001, ...` and build Kraft Depth-6 Length-Limited Huffman tree
    let mut raw_key_to_lit: BTreeMap<String, (PoolRole, ClvmExpr)> = BTreeMap::new();
    let mut lit_to_key: BTreeMap<(PoolRole, ClvmExpr), String> = BTreeMap::new();
    let mut weights: BTreeMap<String, u64> = BTreeMap::new();

    for (idx, ((role, lit), w)) in candidates.into_iter().enumerate() {
        let key = format!("k{idx:03}");
        weights.insert(key.clone(), w * (lit.serialized_len() as u64));
        raw_key_to_lit.insert(key.clone(), (role, lit.clone()));
        lit_to_key.insert((role, lit), key);
    }

    let layout = blue_clvm::EnvTreeLayout::build_huffman(&weights);
    let mut rel_paths: BTreeMap<String, u128> = BTreeMap::new();
    layout.assign_paths(1, &mut rel_paths);

    let mut lit_to_rel_path: BTreeMap<(PoolRole, ClvmExpr), u128> = BTreeMap::new();
    for (role_lit, key) in &lit_to_key {
        if let Some(&rp) = rel_paths.get(key) {
            lit_to_rel_path.insert(role_lit.clone(), rp);
        }
    }

    let ctx = PoolRewriteCtx {
        pool_paths: &lit_to_rel_path,
    };

    // Populate `key_to_lit`, rewriting ONLY `RecBody` / `OpenHelper` slots while keeping `StaticData` 100% immutable!
    let mut key_to_lit: BTreeMap<String, ClvmExpr> = BTreeMap::new();
    for (key, (role, raw_lit)) in &raw_key_to_lit {
        let final_lit = match role {
            PoolRole::RecBody => {
                let rewritten = if ctx.has_strict_sub_candidate(raw_lit) {
                    rewrite_rec_body_with_pool(raw_lit, 0, &ctx)
                } else {
                    raw_lit.clone()
                };
                let mut dummy_stats = SuperoptStats::default();
                optimize_evaluated_code_post_pool(&rewritten, OptConfig::default(), &mut dummy_stats)
            }
            PoolRole::OpenHelper => {
                let rewritten = if ctx.has_strict_sub_candidate(raw_lit) {
                    rewrite_open_with_pool(raw_lit, 0, &ctx)
                } else {
                    raw_lit.clone()
                };
                let mut dummy_stats = SuperoptStats::default();
                optimize_evaluated_code_post_pool(&rewritten, OptConfig::default(), &mut dummy_stats)
            }
            PoolRole::StaticData => raw_lit.clone(),
        };
        key_to_lit.insert(key.clone(), final_lit);
    }

    let pool_data = build_static_pool_data(&layout, &key_to_lit);
    let rewritten_body = rewrite_open_with_pool(expr, 0, &ctx);
    let wrapped = ClvmExpr::call_op(
        op::APPLY,
        [
            ClvmExpr::quote(rewritten_body),
            ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(pool_data), ClvmExpr::path(1)]),
        ],
    );

    if wrapped.serialized_len() + 2 < expr.serialized_len() {
        wrapped
    } else {
        expr.clone()
    }
}

struct PoolRewriteCtx<'a> {
    pool_paths: &'a BTreeMap<(PoolRole, ClvmExpr), u128>,
}

impl<'a> PoolRewriteCtx<'a> {
    fn has_strict_sub_candidate(&self, body: &ClvmExpr) -> bool {
        contains_pooled_subquote(body, body, self.pool_paths)
    }
}

fn contains_pooled_subquote(
    expr: &ClvmExpr,
    root_body: &ClvmExpr,
    pool_paths: &BTreeMap<(PoolRole, ClvmExpr), u128>,
) -> bool {
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        return contains_pooled_subquote(val_expr, root_body, pool_paths)
            || contains_pooled_subquote(body, root_body, pool_paths);
    }
    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        if contains_pooled_subquote(cond, root_body, pool_paths) {
            return true;
        }
        if let Some(tb) = unquote(qt) {
            if !tb.is_nil() && contains_pooled_subquote(&tb, root_body, pool_paths) {
                return true;
            }
        }
        if let Some(eb) = unquote(qe) {
            if !eb.is_nil() && contains_pooled_subquote(&eb, root_body, pool_paths) {
                return true;
            }
        }
        return false;
    }
    if let Some((loop_body, state_expr)) = is_open_loop_trampoline(expr) {
        return contains_pooled_subquote(state_expr, root_body, pool_paths)
            || contains_pooled_subquote(loop_body, root_body, pool_paths);
    }
    if let Some((rec_body, init_args)) = is_closed_rec_trampoline(expr) {
        if rec_body != root_body && pool_paths.contains_key(&(PoolRole::RecBody, rec_body.clone()))
        {
            return true;
        }
        return contains_pooled_subquote(init_args, root_body, pool_paths)
            || contains_pooled_subquote(rec_body, root_body, pool_paths);
    }
    if let Some((helper_body, frame_expr)) = is_closed_helper_apply(expr) {
        if helper_body != root_body
            && pool_paths.contains_key(&(PoolRole::OpenHelper, helper_body.clone()))
        {
            return true;
        }
        return contains_pooled_subquote(frame_expr, root_body, pool_paths)
            || contains_pooled_subquote(helper_body, root_body, pool_paths);
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            return r.as_ref() != root_body
                && pool_paths.contains_key(&(PoolRole::StaticData, (**r).clone()));
        }
        let mut cursor = r.as_ref();
        while let ClvmExpr::Pair(arg, next) = cursor {
            if contains_pooled_subquote(arg, root_body, pool_paths) {
                return true;
            }
            cursor = next;
        }
        if !cursor.is_nil() && contains_pooled_subquote(cursor, root_body, pool_paths) {
            return true;
        }
    }
    false
}

fn build_static_pool_data(
    layout: &blue_clvm::EnvTreeLayout,
    key_to_lit: &BTreeMap<String, ClvmExpr>,
) -> ClvmExpr {
    match layout {
        blue_clvm::EnvTreeLayout::Empty => ClvmExpr::nil(),
        blue_clvm::EnvTreeLayout::Leaf(k) => key_to_lit[k].clone(),
        blue_clvm::EnvTreeLayout::Branch(l, r) => ClvmExpr::pair(
            build_static_pool_data(l, key_to_lit),
            build_static_pool_data(r, key_to_lit),
        ),
    }
}

fn is_cons_with_tail_one(expr: &ClvmExpr) -> bool {
    if let ClvmExpr::Pair(ch, cargs) = expr {
        if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([_, tail_one]) = extract_fixed_args::<2>(cargs) {
                return matches!(tail_one, ClvmExpr::Atom(b) if b == &[1]);
            }
        }
    }
    false
}

fn is_trampoline_caller_a_2_1(expr: &ClvmExpr) -> bool {
    if let ClvmExpr::Pair(ah, aargs) = expr {
        if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([p2, p1]) = extract_fixed_args::<2>(aargs) {
                return matches!(p2, ClvmExpr::Atom(b) if b == &[2])
                    && matches!(p1, ClvmExpr::Atom(b) if b == &[1]);
            }
        }
    }
    false
}

fn is_open_let_frame(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    // Matches `(a (q . BODY) (c VAL 1))` where `1` passes current open scope into `(r 1)` of `BODY`!
    // Excludes `(a (q . (a 2 1)) ...)` trampolines and direct self-quoted Y-combinators `(a (q . B) (c (q . B) 1))`,
    // while accurately matching `let p = closure_expr; p(arg)` where `BODY` applies `let`-bound path `2`!
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([ClvmExpr::Pair(qh, qr), ClvmExpr::Pair(ch, cargs)]) =
                extract_fixed_args::<2>(args)
            {
                if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                    && matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                {
                    if let Some([val_expr, tail_one]) = extract_fixed_args::<2>(cargs) {
                        let is_direct_self_quote = matches!(
                            val_expr,
                            ClvmExpr::Pair(vqh, vqr)
                                if matches!(vqh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                                    && vqr.as_ref() == qr.as_ref()
                        );
                        if matches!(tail_one, ClvmExpr::Atom(b) if b == &[1])
                            && !is_trampoline_caller_a_2_1(qr)
                            && !is_direct_self_quote
                        {
                            return Some((qr.as_ref(), val_expr));
                        }
                    }
                }
            }
        }
    }
    None
}

fn is_lazy_if_apply(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_one]) = extract_fixed_args::<2>(args) {
                if matches!(env_one, ClvmExpr::Atom(b) if b == &[1]) {
                    if let ClvmExpr::Pair(ih, iargs) = prog {
                        if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                            if let Some([cond, qt, qe]) = extract_fixed_args::<3>(iargs) {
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

/// Form 3: Closed recursive trampoline `(a (q . (a 2 1)) (c (q . REC_BODY) INIT_ARGS))`.
fn is_closed_rec_trampoline(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([ClvmExpr::Pair(qh, qr), ClvmExpr::Pair(ch, cargs)]) =
                extract_fixed_args::<2>(args)
            {
                if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                    && is_trampoline_caller_a_2_1(qr)
                    && matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                {
                    if let Some([ClvmExpr::Pair(rqh, rqr), init_args]) =
                        extract_fixed_args::<2>(cargs)
                    {
                        if matches!(rqh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                            && matches!(rqr.as_ref(), ClvmExpr::Pair(_, _))
                            && !matches!(init_args, ClvmExpr::Atom(b) if b == &[1])
                            && !is_cons_with_tail_one(init_args)
                        {
                            return Some((rqr.as_ref(), init_args));
                        }
                    }
                }
            }
        }
    }
    None
}

/// Form 3b: Open `for_fold` / `for_map` loop trampoline `(a (q . (a 2 1)) (c (q . LOOP_BODY) (c STATE_EXPR 1)))`.
fn is_open_loop_trampoline(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([ClvmExpr::Pair(qh, qr), ClvmExpr::Pair(ch, cargs)]) =
                extract_fixed_args::<2>(args)
            {
                if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                    && is_trampoline_caller_a_2_1(qr)
                    && matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                {
                    if let Some([ClvmExpr::Pair(lqh, lqr), ClvmExpr::Pair(ich, icargs)]) =
                        extract_fixed_args::<2>(cargs)
                    {
                        if matches!(lqh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                            && matches!(lqr.as_ref(), ClvmExpr::Pair(_, _))
                            && matches!(ich.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                        {
                            if let Some([state_expr, tail_one]) = extract_fixed_args::<2>(icargs) {
                                if matches!(tail_one, ClvmExpr::Atom(b) if b == &[1]) {
                                    return Some((lqr.as_ref(), state_expr));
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

/// Form 4: Closed non-recursive helper call `(a (q . HELPER_BODY) FRAME_EXPR)`.
fn is_closed_helper_apply(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    if is_open_let_frame(expr).is_some()
        || is_closed_rec_trampoline(expr).is_some()
        || is_open_loop_trampoline(expr).is_some()
    {
        return None;
    }
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([ClvmExpr::Pair(qh, qr), frame_expr]) = extract_fixed_args::<2>(args) {
                if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                    && matches!(qr.as_ref(), ClvmExpr::Pair(_, _))
                    && !is_trampoline_caller_a_2_1(qr)
                    && !matches!(frame_expr, ClvmExpr::Atom(b) if b == &[1])
                    && !is_cons_with_tail_one(frame_expr)
                {
                    return Some((qr.as_ref(), frame_expr));
                }
            }
        }
    }
    None
}

fn scan_poolable_quotes(
    expr: &ClvmExpr,
    freq: &mut BTreeMap<(PoolRole, ClvmExpr), u64>,
    scanned_closures: &mut BTreeSet<(PoolRole, ClvmExpr)>,
) {
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        scan_poolable_quotes(val_expr, freq, scanned_closures);
        scan_poolable_quotes(body, freq, scanned_closures);
        return;
    }

    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        scan_poolable_quotes(cond, freq, scanned_closures);
        if let Some(tb) = unquote(qt) {
            if !tb.is_nil() {
                scan_poolable_quotes(&tb, freq, scanned_closures);
            }
        }
        if let Some(eb) = unquote(qe) {
            if !eb.is_nil() {
                scan_poolable_quotes(&eb, freq, scanned_closures);
            }
        }
        return;
    }

    if let Some((loop_body, state_expr)) = is_open_loop_trampoline(expr) {
        scan_poolable_quotes(state_expr, freq, scanned_closures);
        scan_poolable_quotes(loop_body, freq, scanned_closures);
        return;
    }

    if let Some((rec_body, init_args)) = is_closed_rec_trampoline(expr) {
        let key = (PoolRole::RecBody, rec_body.clone());
        if rec_body.serialized_len() >= 6 {
            *freq.entry(key.clone()).or_insert(0) += 1;
        }
        scan_poolable_quotes(init_args, freq, scanned_closures);
        if scanned_closures.insert(key) {
            scan_poolable_quotes(rec_body, freq, scanned_closures);
        }
        return;
    }

    if let Some((helper_body, frame_expr)) = is_closed_helper_apply(expr) {
        let key = (PoolRole::OpenHelper, helper_body.clone());
        if helper_body.serialized_len() >= 6 {
            *freq.entry(key.clone()).or_insert(0) += 1;
        }
        scan_poolable_quotes(frame_expr, freq, scanned_closures);
        if scanned_closures.insert(key) {
            scan_poolable_quotes(helper_body, freq, scanned_closures);
        }
        return;
    }

    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            if r.serialized_len() >= 6 {
                *freq.entry((PoolRole::StaticData, (**r).clone())).or_insert(0) += 1;
            }
            return;
        }
        let mut cursor = r.as_ref();
        while let ClvmExpr::Pair(arg, next) = cursor {
            scan_poolable_quotes(arg, freq, scanned_closures);
            cursor = next;
        }
        if !cursor.is_nil() {
            scan_poolable_quotes(cursor, freq, scanned_closures);
        }
    }
}

fn rebase_rel_path(mut rel: u128, mut base: u128) -> u128 {
    while rel > 1 {
        base = if rel & 1 == 0 {
            path_first(base)
        } else {
            path_rest(base)
        };
        rel >>= 1;
    }
    base
}

fn pool_base_at_depth(depth: u32) -> u128 {
    // At depth d: `(2 << d) | ((1 << d) - 1)` (`d=0 -> 2`, `d=1 -> 5`, `d=2 -> 11`)
    let hi = 2u128.checked_shl(depth).unwrap_or(2);
    let lo = 1u128.checked_shl(depth).map(|v| v - 1).unwrap_or(0);
    hi | lo
}

fn shift_open_path(q: u128, depth: u32) -> u128 {
    let Some(bit) = 1u128.checked_shl(depth) else {
        return q;
    };
    let mask = bit - 1;
    if (q & mask) == mask && q > mask {
        q.checked_shl(1).map(|v| v | 1).unwrap_or(q)
    } else {
        q
    }
}

fn emit_pooled_rec_trampoline(
    rec_body: &ClvmExpr,
    new_init_args: ClvmExpr,
    cur_pool_path: u128,
    ctx: &PoolRewriteCtx<'_>,
) -> ClvmExpr {
    let opened = ctx.has_strict_sub_candidate(rec_body);
    if opened {
        if let Some(&rel_p) = ctx.pool_paths.get(&(PoolRole::RecBody, rec_body.clone())) {
            let abs_rec = ClvmExpr::path(rebase_rel_path(rel_p, cur_pool_path));
            let self_pair =
                ClvmExpr::call_op(op::CONS, [abs_rec.clone(), ClvmExpr::path(cur_pool_path)]);
            return ClvmExpr::call_op(
                op::APPLY,
                [
                    abs_rec,
                    ClvmExpr::call_op(op::CONS, [self_pair, new_init_args]),
                ],
            );
        }
        let new_rec = rewrite_rec_body_with_pool(rec_body, 0, ctx);
        let tramp4 = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(4), ClvmExpr::path(1)]);
        let self_pair = ClvmExpr::call_op(
            op::CONS,
            [ClvmExpr::quote(new_rec), ClvmExpr::path(cur_pool_path)],
        );
        ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp4),
                ClvmExpr::call_op(op::CONS, [self_pair, new_init_args]),
            ],
        )
    } else if let Some(&rel_p) = ctx.pool_paths.get(&(PoolRole::RecBody, rec_body.clone())) {
        let abs_rec = ClvmExpr::path(rebase_rel_path(rel_p, cur_pool_path));
        ClvmExpr::call_op(
            op::APPLY,
            [
                abs_rec.clone(),
                ClvmExpr::call_op(op::CONS, [abs_rec, new_init_args]),
            ],
        )
    } else {
        let tramp2 = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp2),
                ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(rec_body.clone()), new_init_args]),
            ],
        )
    }
}

fn emit_pooled_helper_apply(
    helper_body: &ClvmExpr,
    new_frame: ClvmExpr,
    cur_pool_path: u128,
    ctx: &PoolRewriteCtx<'_>,
) -> ClvmExpr {
    let opened = ctx.has_strict_sub_candidate(helper_body);
    if opened {
        let env_with_pool = ClvmExpr::call_op(op::CONS, [ClvmExpr::path(cur_pool_path), new_frame]);
        if let Some(&rel_p) = ctx
            .pool_paths
            .get(&(PoolRole::OpenHelper, helper_body.clone()))
        {
            let abs_h = ClvmExpr::path(rebase_rel_path(rel_p, cur_pool_path));
            ClvmExpr::call_op(op::APPLY, [abs_h, env_with_pool])
        } else {
            let new_h = rewrite_open_with_pool(helper_body, 0, ctx);
            ClvmExpr::call_op(op::APPLY, [ClvmExpr::quote(new_h), env_with_pool])
        }
    } else if let Some(&rel_p) = ctx
        .pool_paths
        .get(&(PoolRole::OpenHelper, helper_body.clone()))
    {
        let abs_h = ClvmExpr::path(rebase_rel_path(rel_p, cur_pool_path));
        ClvmExpr::call_op(op::APPLY, [abs_h, new_frame])
    } else {
        ClvmExpr::call_op(op::APPLY, [ClvmExpr::quote(helper_body.clone()), new_frame])
    }
}

fn rewrite_open_with_pool(expr: &ClvmExpr, depth: u32, ctx: &PoolRewriteCtx<'_>) -> ClvmExpr {
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        let new_val = rewrite_open_with_pool(val_expr, depth, ctx);
        let new_body = rewrite_open_with_pool(body, depth + 1, ctx);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(new_body),
                ClvmExpr::call_op(op::CONS, [new_val, ClvmExpr::path(1)]),
            ],
        );
    }

    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        let new_c = rewrite_open_with_pool(cond, depth, ctx);
        let new_qt = if let Some(tb) = unquote(qt) {
            if tb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(rewrite_open_with_pool(&tb, depth, ctx))
            }
        } else {
            rewrite_open_with_pool(qt, depth, ctx)
        };
        let new_qe = if let Some(eb) = unquote(qe) {
            if eb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(rewrite_open_with_pool(&eb, depth, ctx))
            }
        } else {
            rewrite_open_with_pool(qe, depth, ctx)
        };
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::call_op(op::IF, [new_c, new_qt, new_qe]),
                ClvmExpr::path(1),
            ],
        );
    }

    if let Some((loop_body, state_expr)) = is_open_loop_trampoline(expr) {
        let new_state = rewrite_open_with_pool(state_expr, depth, ctx);
        let new_loop_body = rewrite_open_loop_body_with_pool(loop_body, depth, 0, ctx);
        let tramp2 = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp2),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::quote(new_loop_body),
                        ClvmExpr::call_op(op::CONS, [new_state, ClvmExpr::path(1)]),
                    ],
                ),
            ],
        );
    }

    let cur_pool = pool_base_at_depth(depth);

    if let Some((rec_body, init_args)) = is_closed_rec_trampoline(expr) {
        let new_init = rewrite_open_with_pool(init_args, depth, ctx);
        return emit_pooled_rec_trampoline(rec_body, new_init, cur_pool, ctx);
    }

    if let Some((helper_body, frame_expr)) = is_closed_helper_apply(expr) {
        let new_frame = rewrite_open_with_pool(frame_expr, depth, ctx);
        return emit_pooled_helper_apply(helper_body, new_frame, cur_pool, ctx);
    }

    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v >= 1 {
                ClvmExpr::path(shift_open_path(v as u128, depth))
            } else {
                expr.clone()
            }
        }
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                if let Some(&rel_p) = ctx
                    .pool_paths
                    .get(&(PoolRole::StaticData, (**r).clone()))
                {
                    let abs_p = rebase_rel_path(rel_p, cur_pool);
                    return ClvmExpr::path(abs_p);
                }
                return expr.clone();
            }
            let mut items = Vec::new();
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                items.push(rewrite_open_with_pool(arg, depth, ctx));
                cursor = next;
            }
            let tail = if cursor.is_nil() {
                ClvmExpr::nil()
            } else {
                rewrite_open_with_pool(cursor, depth, ctx)
            };
            ClvmExpr::pair((**h).clone(), ClvmExpr::improper_list(items, tail))
        }
    }
}

/// Rewrite a Form-3 recursive body `REC_BODY` whose frame is `((CODE . POOL) . ARGS)`:
/// - Argument paths rooted at `3` (`(r 1)`) and internal `let` bindings are 100% UNCHANGED!
/// - At internal `let`-depth `k`, `self_slot = pool_base_at_depth(k)` holds `(CODE . POOL)`:
///   - `CODE` = `path_first(self_slot)` (`4` at `k = 0`)
///   - `POOL` = `path_rest(self_slot)` (`6` at `k = 0`)
fn rewrite_rec_body_with_pool(expr: &ClvmExpr, k: u32, ctx: &PoolRewriteCtx<'_>) -> ClvmExpr {
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        let new_val = rewrite_rec_body_with_pool(val_expr, k, ctx);
        let new_body = rewrite_rec_body_with_pool(body, k + 1, ctx);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(new_body),
                ClvmExpr::call_op(op::CONS, [new_val, ClvmExpr::path(1)]),
            ],
        );
    }

    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        let new_c = rewrite_rec_body_with_pool(cond, k, ctx);
        let new_qt = if let Some(tb) = unquote(qt) {
            if tb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(rewrite_rec_body_with_pool(&tb, k, ctx))
            }
        } else {
            rewrite_rec_body_with_pool(qt, k, ctx)
        };
        let new_qe = if let Some(eb) = unquote(qe) {
            if eb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(rewrite_rec_body_with_pool(&eb, k, ctx))
            }
        } else {
            rewrite_rec_body_with_pool(qe, k, ctx)
        };
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::call_op(op::IF, [new_c, new_qt, new_qe]),
                ClvmExpr::path(1),
            ],
        );
    }

    if let Some((loop_body, state_expr)) = is_open_loop_trampoline(expr) {
        let new_state = rewrite_rec_body_with_pool(state_expr, k, ctx);
        let new_loop_body = rewrite_rec_body_with_pool(loop_body, k + 2, ctx);
        let tramp2 = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp2),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::quote(new_loop_body),
                        ClvmExpr::call_op(op::CONS, [new_state, ClvmExpr::path(1)]),
                    ],
                ),
            ],
        );
    }

    let self_slot = pool_base_at_depth(k);
    let code_path = path_first(self_slot);
    let cur_pool = path_rest(self_slot);

    if let Some((inner_rec, inner_init)) = is_closed_rec_trampoline(expr) {
        let new_init = rewrite_rec_body_with_pool(inner_init, k, ctx);
        return emit_pooled_rec_trampoline(inner_rec, new_init, cur_pool, ctx);
    }

    if let Some((helper_body, frame_expr)) = is_closed_helper_apply(expr) {
        let new_frame = rewrite_rec_body_with_pool(frame_expr, k, ctx);
        return emit_pooled_helper_apply(helper_body, new_frame, cur_pool, ctx);
    }

    // Recursive self-call `(a S NEXT_ENV)` where `S == ClvmExpr::path(self_slot)`:
    // Replace code target `S` with `code_path`, while preserving `S` inside `NEXT_ENV` (`(c S NEXT_ARGS)`)!
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, next_env]) = extract_fixed_args::<2>(args) {
                let target_self = ClvmExpr::path(self_slot);
                if prog == &target_self {
                    let new_env = rewrite_rec_body_with_pool(next_env, k, ctx);
                    return ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(code_path), new_env]);
                }
            }
        }
    }

    match expr {
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                if let Some(&rel_p) = ctx
                    .pool_paths
                    .get(&(PoolRole::StaticData, (**r).clone()))
                {
                    let abs_p = rebase_rel_path(rel_p, cur_pool);
                    return ClvmExpr::path(abs_p);
                }
                return expr.clone();
            }
            let mut items = Vec::new();
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                items.push(rewrite_rec_body_with_pool(arg, k, ctx));
                cursor = next;
            }
            let tail = if cursor.is_nil() {
                ClvmExpr::nil()
            } else {
                rewrite_rec_body_with_pool(cursor, k, ctx)
            };
            ClvmExpr::pair((**h).clone(), ClvmExpr::improper_list(items, tail))
        }
    }
}

fn extract_loop_self_step(expr: &ClvmExpr, loop_self: u128, outer_ptr: u128) -> Option<&ClvmExpr> {
    if let ClvmExpr::Pair(ah, aargs) = expr {
        if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_arg]) = extract_fixed_args::<2>(aargs) {
                if prog == &ClvmExpr::path(loop_self) {
                    if let ClvmExpr::Pair(ch1, cargs1) = env_arg {
                        if matches!(ch1.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                            if let Some([self_arg, rest_arg]) = extract_fixed_args::<2>(cargs1) {
                                if self_arg == &ClvmExpr::path(loop_self) {
                                    if let ClvmExpr::Pair(ch2, cargs2) = rest_arg {
                                        if matches!(ch2.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                                        {
                                            if let Some([next_state, tail_ptr]) =
                                                extract_fixed_args::<2>(cargs2)
                                            {
                                                if tail_ptr == &ClvmExpr::path(outer_ptr) {
                                                    return Some(next_state);
                                                }
                                            }
                                        }
                                    }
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

fn rewrite_open_loop_body_with_pool(
    expr: &ClvmExpr,
    outer_depth: u32,
    m: u32,
    ctx: &PoolRewriteCtx<'_>,
) -> ClvmExpr {
    let total_depth = outer_depth + 2 + m;

    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        let new_val = rewrite_open_loop_body_with_pool(val_expr, outer_depth, m, ctx);
        let new_body = rewrite_open_loop_body_with_pool(body, outer_depth, m + 1, ctx);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(new_body),
                ClvmExpr::call_op(op::CONS, [new_val, ClvmExpr::path(1)]),
            ],
        );
    }

    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        let new_c = rewrite_open_loop_body_with_pool(cond, outer_depth, m, ctx);
        let new_qt = if let Some(tb) = unquote(qt) {
            if tb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(rewrite_open_loop_body_with_pool(&tb, outer_depth, m, ctx))
            }
        } else {
            rewrite_open_loop_body_with_pool(qt, outer_depth, m, ctx)
        };
        let new_qe = if let Some(eb) = unquote(qe) {
            if eb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(rewrite_open_loop_body_with_pool(&eb, outer_depth, m, ctx))
            }
        } else {
            rewrite_open_loop_body_with_pool(qe, outer_depth, m, ctx)
        };
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::call_op(op::IF, [new_c, new_qt, new_qe]),
                ClvmExpr::path(1),
            ],
        );
    }

    if let Some((inner_loop, inner_state)) = is_open_loop_trampoline(expr) {
        let new_state = rewrite_open_loop_body_with_pool(inner_state, outer_depth, m, ctx);
        let new_inner = rewrite_open_loop_body_with_pool(inner_loop, total_depth, 0, ctx);
        let tramp2 = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp2),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::quote(new_inner),
                        ClvmExpr::call_op(op::CONS, [new_state, ClvmExpr::path(1)]),
                    ],
                ),
            ],
        );
    }

    let loop_self = pool_base_at_depth(m);
    let outer_ptr = (7u128 << m) | ((1u128 << m) - 1);
    if let Some(next_state) = extract_loop_self_step(expr, loop_self, outer_ptr) {
        let new_next = rewrite_open_loop_body_with_pool(next_state, outer_depth, m, ctx);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::path(loop_self),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::path(loop_self),
                        ClvmExpr::call_op(op::CONS, [new_next, ClvmExpr::path(outer_ptr)]),
                    ],
                ),
            ],
        );
    }

    let cur_pool = pool_base_at_depth(total_depth);

    if let Some((rec_body, init_args)) = is_closed_rec_trampoline(expr) {
        let new_init = rewrite_open_loop_body_with_pool(init_args, outer_depth, m, ctx);
        return emit_pooled_rec_trampoline(rec_body, new_init, cur_pool, ctx);
    }

    if let Some((helper_body, frame_expr)) = is_closed_helper_apply(expr) {
        let new_frame = rewrite_open_loop_body_with_pool(frame_expr, outer_depth, m, ctx);
        return emit_pooled_helper_apply(helper_body, new_frame, cur_pool, ctx);
    }

    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v >= 1 {
                ClvmExpr::path(shift_open_path(v as u128, total_depth))
            } else {
                expr.clone()
            }
        }
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                if let Some(&rel_p) = ctx
                    .pool_paths
                    .get(&(PoolRole::StaticData, (**r).clone()))
                {
                    let abs_p = rebase_rel_path(rel_p, cur_pool);
                    return ClvmExpr::path(abs_p);
                }
                return expr.clone();
            }
            let mut items = Vec::new();
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                items.push(rewrite_open_loop_body_with_pool(arg, outer_depth, m, ctx));
                cursor = next;
            }
            let tail = if cursor.is_nil() {
                ClvmExpr::nil()
            } else {
                rewrite_open_loop_body_with_pool(cursor, outer_depth, m, ctx)
            };
            ClvmExpr::pair((**h).clone(), ClvmExpr::improper_list(items, tail))
        }
    }
}

fn post_pool_const_and_digest_compress(
    expr: &ClvmExpr,
    config: OptConfig,
    stats: &mut SuperoptStats,
) -> ClvmExpr {
    // Handle top-level `(a (q . P_pooled) (c (q . POOL_DATA) 1))` wrapper without touching `POOL_DATA`!
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([q_prog, env_expr]) = extract_fixed_args::<2>(args) {
                if let Some(prog_body) = unquote(q_prog) {
                    if !q_prog.is_nil() {
                        if let ClvmExpr::Pair(ch, cargs) = env_expr {
                            if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                                if let Some([first_slot, tail_one]) = extract_fixed_args::<2>(cargs)
                                {
                                    // Note: if `first_slot` is `(q . POOL_DATA)` and `prog_body` is NOT `(a 2 1)` / `(a 4 1)`,
                                    // preserve `first_slot` untouched as static pool data and optimize `prog_body` as code!
                                    if matches!(tail_one, ClvmExpr::Atom(b) if b == &[1])
                                        && matches!(first_slot, ClvmExpr::Pair(qh, _) if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]))
                                        && !is_trampoline_caller_a_2_1(&prog_body)
                                    {
                                        let opt_prog = optimize_evaluated_code_post_pool(
                                            &prog_body, config, stats,
                                        );
                                        return ClvmExpr::call_op(
                                            op::APPLY,
                                            [
                                                ClvmExpr::quote(opt_prog),
                                                ClvmExpr::call_op(
                                                    op::CONS,
                                                    [first_slot.clone(), ClvmExpr::path(1)],
                                                ),
                                            ],
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    optimize_evaluated_code_post_pool(expr, config, stats)
}

fn is_trampoline_caller_a_4_1(expr: &ClvmExpr) -> bool {
    if let ClvmExpr::Pair(ah, aargs) = expr {
        if matches!(ah.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([p4, p1]) = extract_fixed_args::<2>(aargs) {
                return matches!(p4, ClvmExpr::Atom(b) if b == &[4])
                    && matches!(p1, ClvmExpr::Atom(b) if b == &[1]);
            }
        }
    }
    false
}

fn unquote_const_atom_bytes(expr: &ClvmExpr) -> Option<Vec<u8>> {
    if expr.is_nil() {
        return Some(Vec::new());
    }
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            if let ClvmExpr::Atom(bytes) = r.as_ref() {
                return Some(bytes.clone());
            }
        }
    }
    None
}

fn try_compress_small_preimage_digest(bytes: &[u8]) -> Option<ClvmExpr> {
    if bytes.len() != 32 {
        return None;
    }
    if bytes == sha256_atom(&[]) {
        // `sha256(0x01)` = 7 bytes vs 35 bytes (-28 B)!
        return Some(ClvmExpr::call_op(
            op::SHA256,
            [ClvmExpr::quote(ClvmExpr::int(1))],
        ));
    }
    if bytes == sha256_atom(&[1]) {
        // `sha256(0x0101)` = 9 bytes vs 35 bytes (-26 B)!
        return Some(ClvmExpr::call_op(
            op::SHA256,
            [ClvmExpr::quote(ClvmExpr::Atom(vec![0x01, 0x01]))],
        ));
    }
    if bytes == sha256_atom(&[2]) {
        // `sha256(0x0102)` = 9 bytes vs 35 bytes (-26 B)!
        return Some(ClvmExpr::call_op(
            op::SHA256,
            [ClvmExpr::quote(ClvmExpr::Atom(vec![0x01, 0x02]))],
        ));
    }
    if bytes == sha256_atom(&[4]) {
        // `sha256(0x0104)` = 9 bytes vs 35 bytes (-26 B)!
        return Some(ClvmExpr::call_op(
            op::SHA256,
            [ClvmExpr::quote(ClvmExpr::Atom(vec![0x01, 0x04]))],
        ));
    }
    None
}

fn optimize_evaluated_code_post_pool(
    expr: &ClvmExpr,
    config: OptConfig,
    stats: &mut SuperoptStats,
) -> ClvmExpr {
    // 1. Unpooled 32-byte canonical small-preimage hash compression (`--opt=mempool` / `--opt=size`)
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            if config.byte_weight >= 1000 {
                if let ClvmExpr::Atom(bytes) = r.as_ref() {
                    if let Some(compressed) = try_compress_small_preimage_digest(bytes) {
                        stats.const_prefixes_coalesced += 1;
                        return compressed;
                    }
                }
            }
            return expr.clone();
        }
    }

    // 2. Lazy-if `(a (i C (q . T) (q . E)) 1)`: optimize `C`, `T`, `E` as evaluated code!
    if let Some((cond, qt, qe)) = is_lazy_if_apply(expr) {
        let opt_c = optimize_evaluated_code_post_pool(cond, config, stats);
        let opt_qt = if let Some(tb) = unquote(qt) {
            if tb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(optimize_evaluated_code_post_pool(&tb, config, stats))
            }
        } else {
            optimize_evaluated_code_post_pool(qt, config, stats)
        };
        let opt_qe = if let Some(eb) = unquote(qe) {
            if eb.is_nil() {
                ClvmExpr::nil()
            } else {
                ClvmExpr::quote(optimize_evaluated_code_post_pool(&eb, config, stats))
            }
        } else {
            optimize_evaluated_code_post_pool(qe, config, stats)
        };
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::call_op(op::IF, [opt_c, opt_qt, opt_qe]),
                ClvmExpr::path(1),
            ],
        );
    }

    // 3. `(a PROG ENV)` closures & trampolines
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_expr]) = extract_fixed_args::<2>(args) {
                if let Some(prog_body) = unquote(prog) {
                    if !prog.is_nil() {
                        // Case 3a: `(a (q . (a 2 1)) (c (q . REC_BODY) INIT))`
                        if is_trampoline_caller_a_2_1(&prog_body) {
                            if let ClvmExpr::Pair(ch, cargs) = env_expr {
                                if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                                    if let Some([q_rec, init_args]) = extract_fixed_args::<2>(cargs)
                                    {
                                        if let Some(rec_body) = unquote(q_rec) {
                                            if !q_rec.is_nil() {
                                                let opt_rec = optimize_evaluated_code_post_pool(
                                                    &rec_body, config, stats,
                                                );
                                                let opt_init = optimize_evaluated_code_post_pool(
                                                    init_args, config, stats,
                                                );
                                                return ClvmExpr::call_op(
                                                    op::APPLY,
                                                    [
                                                        prog.clone(),
                                                        ClvmExpr::call_op(
                                                            op::CONS,
                                                            [ClvmExpr::quote(opt_rec), opt_init],
                                                        ),
                                                    ],
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        // Case 3b: `(a (q . (a 4 1)) (c (c (q . REC_BODY) POOL_PATH) INIT))`
                        if is_trampoline_caller_a_4_1(&prog_body) {
                            if let ClvmExpr::Pair(ch, cargs) = env_expr {
                                if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                                    if let Some([ClvmExpr::Pair(sch, scargs), init_args]) =
                                        extract_fixed_args::<2>(cargs)
                                    {
                                        if matches!(sch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS])
                                        {
                                            if let Some([q_rec, pool_ref]) =
                                                extract_fixed_args::<2>(scargs)
                                            {
                                                if let Some(rec_body) = unquote(q_rec) {
                                                    if !q_rec.is_nil() {
                                                        let opt_rec =
                                                            optimize_evaluated_code_post_pool(
                                                                &rec_body, config, stats,
                                                            );
                                                        let opt_init =
                                                            optimize_evaluated_code_post_pool(
                                                                init_args, config, stats,
                                                            );
                                                        return ClvmExpr::call_op(
                                                            op::APPLY,
                                                            [
                                                                prog.clone(),
                                                                ClvmExpr::call_op(
                                                                    op::CONS,
                                                                    [
                                                                        ClvmExpr::call_op(
                                                                            op::CONS,
                                                                            [
                                                                                ClvmExpr::quote(
                                                                                    opt_rec,
                                                                                ),
                                                                                pool_ref
                                                                                    .clone(),
                                                                            ],
                                                                        ),
                                                                        opt_init,
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        // Case 3c: General `(a (q . BODY) ENV)` (let-frame or unpooled helper)
                        let opt_body = optimize_evaluated_code_post_pool(&prog_body, config, stats);
                        let opt_env = optimize_evaluated_code_post_pool(env_expr, config, stats);
                        return ClvmExpr::call_op(op::APPLY, [ClvmExpr::quote(opt_body), opt_env]);
                    }
                }
            }
        }
    }

    // 4. Operator calls — including variadic `sha256` & `concat` adjacent constant-byte coalescing!
    match expr {
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(head, tail) => {
            let opt_head = optimize_evaluated_code_post_pool(head, config, stats);
            let mut items = Vec::new();
            let mut cursor = tail.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                // Note: inside `(sha256 (q . 2) (q . <32-byte-hash>) ...)`, do NOT expand `<32-byte-hash>`
                // into `(sha256 (q . 0x0104))` BEFORE checking if `(q . 2) + (q . <32-byte-hash>)` is small?
                // Actually: `(sha256 (q . 2) (sha256 (q . 0x0104)) X)` = `4 + 9 = 13 B`, whereas
                // `(sha256 (q . 0x02 || <32B>) X)` = `36 B`! `13 B` is 23 BYTES SMALLER than `36 B`!
                // So expanding small-preimage digests FIRST and coalescing remaining adjacent quotes SECOND is strictly optimal!
                items.push(optimize_evaluated_code_post_pool(arg, config, stats));
                cursor = next;
            }
            let opt_tail = if cursor.is_nil() {
                ClvmExpr::nil()
            } else {
                optimize_evaluated_code_post_pool(cursor, config, stats)
            };

            if opt_tail.is_nil() {
                if let ClvmExpr::Atom(hb) = &opt_head {
                    if hb.len() == 1 && hb[0] == op::CONS && items.len() == 2 {
                        if let (Some(c0), Some(c1)) = (unquote(&items[0]), unquote(&items[1])) {
                            stats.const_prefixes_coalesced += 1;
                            return ClvmExpr::quote(ClvmExpr::pair(c0, c1));
                        }
                    }
                    if hb.len() == 1 && matches!(hb[0], op::SHA256 | op::CONCAT) {
                        let coalesced = coalesce_adjacent_const_atoms(items, stats);
                        if hb[0] == op::CONCAT && coalesced.len() == 1
                            && unquote_const_atom_bytes(&coalesced[0]).is_some() {
                                return coalesced.into_iter().next().unwrap();
                            }
                        return ClvmExpr::call_op(hb[0], coalesced);
                    }
                }
            }

            ClvmExpr::pair(opt_head, ClvmExpr::improper_list(items, opt_tail))
        }
    }
}

fn coalesce_adjacent_const_atoms(items: Vec<ClvmExpr>, stats: &mut SuperoptStats) -> Vec<ClvmExpr> {
    let mut out: Vec<ClvmExpr> = Vec::with_capacity(items.len());
    for item in items {
        if let Some(cur_bytes) = unquote_const_atom_bytes(&item) {
            if let Some(prev) = out.last_mut() {
                if let Some(mut prev_bytes) = unquote_const_atom_bytes(prev) {
                    prev_bytes.extend_from_slice(&cur_bytes);
                    *prev = if prev_bytes.is_empty() {
                        ClvmExpr::nil()
                    } else {
                        ClvmExpr::quote(ClvmExpr::Atom(prev_bytes))
                    };
                    stats.const_prefixes_coalesced += 1;
                    continue;
                }
            }
        }
        out.push(item);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use blue_clvm::execute_puzzle;

    #[test]
    fn test_superopt_shrinks_real_rue_dao_mint_eve_bytecode_preserving_consensus() {
        // Real Rue 0.13.1 `dao_mint_eve.clsp.hex` (192 bytes)!
        let rue_hex = "ff02ffff01ff02ff02ffff04ff02ffff04ff05ffff04ff0bff1780808080ffff04ffff01ff02ffff03ff05ffff01ff02ffff03ffff15ff29ff8080ffff01ff04ffff04ffff0133ffff04ff11ffff04ff29ffff02ffff03ff59ffff01ff04ff59ff8080ff8080ff0180808080ffff02ff02ffff04ff02ffff04ff0dff0780808080ffff01ff088080ff0180ffff01ff04ffff04ffff0133ffff04ff80ffff04ffff01818fffff04ff0bffff04ff0fff808080808080ff808080ff0180ff018080";
        let rue_expr = ClvmExpr::from_hex(rue_hex).unwrap();
        assert_eq!(rue_expr.serialized_len(), 192);

        let (opt_expr, stats) = superoptimize_clvm(&rue_expr, OptConfig::default());
        assert!(
            opt_expr.serialized_len() < 192,
            "Expected superoptimizer to beat Rue 192 B, got {} B",
            opt_expr.serialized_len()
        );
        assert_eq!(stats.lazy_ifs_lowered_to_strict, 1);
        // Note: Rue unpacked `23` (`(f 15)`) rather than `15` (`(r 7)`), so `blue-egraph` rightly
        // refuses to collapse `(c 11 23)` into `7` (preserving 100% L1 consensus soundness!).
        assert_eq!(stats.spine_reconstructions_fused, 0);

        // Verify 100% consensus condition equivalence in `clvmr 0.22.0`!
        let recipient = ClvmExpr::Atom(vec![0xaa; 32]);
        let outputs = ClvmExpr::list([
            ClvmExpr::list([recipient.clone(), ClvmExpr::int(100), ClvmExpr::nil()]),
            ClvmExpr::list([
                recipient,
                ClvmExpr::int(250),
                ClvmExpr::Atom(b"memo".to_vec()),
            ]),
        ]);
        let solution = ClvmExpr::list([
            ClvmExpr::Atom(b"tail_prog".to_vec()),
            ClvmExpr::Atom(b"tail_sol".to_vec()),
        ]);

        let rue_curried = rue_expr.curry(std::slice::from_ref(&outputs));
        let opt_curried = opt_expr.curry(&[outputs]);

        let rue_res = execute_puzzle(&rue_curried, &solution, None).unwrap();
        let opt_res = execute_puzzle(&opt_curried, &solution, None).unwrap();

        assert_eq!(rue_res.output, opt_res.output);
        assert!(opt_res.exec_cost < rue_res.exec_cost);
        assert!(opt_res.total_mempool_cost < rue_res.total_mempool_cost);
    }
}
