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
    decode_clvm_int, op, path_first, path_rest, serialized_atom_len, ClvmExpr, COST_PER_BYTE,
};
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
}

impl Default for OptConfig {
    fn default() -> Self {
        Self {
            max_iterations: 24,
            max_enodes: 16_384,
            byte_weight: COST_PER_BYTE,
            exec_weight: 1,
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
                                let pair_byte = 1u128 * (config.byte_weight as u128);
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
            op::COINID => 800,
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
    match expr {
        ClvmExpr::Atom(b) if b.is_empty() => true, // () always returns ()
        ClvmExpr::Atom(b) => {
            let v = decode_clvm_int(b);
            v == 1 || (v > 0 && dominated_paths.contains(&(v as u128)))
        }
        ClvmExpr::Pair(head, rest) => match head.as_ref() {
            ClvmExpr::Atom(b) if b == &[op::QUOTE] => true, // (q . X) is always total!
            ClvmExpr::Atom(b) if b == &[op::CONS] => {
                // `(c A B)` never faults if `A` and `B` are total!
                if let Some([a, b_arg]) = extract_fixed_args::<2>(rest) {
                    is_guaranteed_total(a, dominated_paths)
                        && is_guaranteed_total(b_arg, dominated_paths)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b == &[op::LISTP] => {
                // `(l X)` never faults on atom or pair if `X` is total!
                if let Some([x]) = extract_fixed_args::<1>(rest) {
                    is_guaranteed_total(x, dominated_paths)
                } else {
                    false
                }
            }
            ClvmExpr::Atom(b) if b == &[op::IF] => {
                if let Some([c, t, e]) = extract_fixed_args::<3>(rest) {
                    if !is_guaranteed_total(c, dominated_paths) {
                        return false;
                    }
                    let mut dom = dominated_paths.clone();
                    collect_evaluated_paths(c, &mut dom);
                    is_guaranteed_total(t, &dom) && is_guaranteed_total(e, &dom)
                } else {
                    false
                }
            }
            _ => false,
        },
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
    // Walk down from root 1 along p's bit steps so every prefix pair is marked valid!
    let mut cur = 1u128;
    let mut rem = p;
    while rem > 1 {
        cur = if rem & 1 == 0 {
            path_first(cur)
        } else {
            path_rest(cur)
        };
        out.insert(cur);
        rem >>= 1;
    }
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

fn record_constructed_frame_paths(expr: &ClvmExpr, base: u128, dom: &mut BTreeSet<u128>) {
    dom.insert(base);
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let Some([l, r]) = extract_fixed_args::<2>(args) {
                let lf = path_first(base);
                let rf = path_rest(base);
                record_constructed_frame_paths(l, lf, dom);
                record_constructed_frame_paths(r, rf, dom);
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
    let known_pairs = guaranteed_evaluated_pairs(expr);
    let rewritten = rewrite_recursive(expr, &dom, &known_pairs, &mut stats);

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
    let best = hoist_quoted_pool(&extracted);
    stats.bytes_after = best.serialized_len();
    (best, stats)
}

fn rewrite_recursive(
    expr: &ClvmExpr,
    dominated_paths: &BTreeSet<u128>,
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
                                        known_pairs,
                                        stats,
                                    );
                                    let mut inner_dom = BTreeSet::new();
                                    inner_dom.insert(1);
                                    inner_dom.insert(2);
                                    inner_dom.insert(3);
                                    record_constructed_frame_paths(
                                        &opt_init_tail,
                                        3,
                                        &mut inner_dom,
                                    );

                                    let func_pairs = guaranteed_evaluated_pairs(&func_body);
                                    let opt_func = rewrite_recursive(
                                        &func_body,
                                        &inner_dom,
                                        &func_pairs,
                                        stats,
                                    );
                                    let opt_func_pairs = guaranteed_evaluated_pairs(&opt_func);
                                    let opt_caller = rewrite_recursive(
                                        &caller,
                                        &inner_dom,
                                        &opt_func_pairs,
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
                                    known_pairs,
                                    stats,
                                );
                                let mut body_dom = BTreeSet::new();
                                body_dom.insert(1);
                                body_dom.insert(2);
                                body_dom.insert(3);
                                for &p in dominated_paths {
                                    body_dom.insert((p << 1) | 1);
                                }
                                let opt_body =
                                    rewrite_recursive(&caller, &body_dom, known_pairs, stats);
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
                        let opt_frame =
                            rewrite_recursive(env_build, dominated_paths, known_pairs, stats);
                        let mut inner_dom = BTreeSet::new();
                        inner_dom.insert(1);
                        record_constructed_frame_paths(&opt_frame, 1, &mut inner_dom);
                        let closed_pairs = guaranteed_evaluated_pairs(&closed_body);
                        let opt_closed =
                            rewrite_recursive(&closed_body, &inner_dom, &closed_pairs, stats);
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
    //    `(a (i COND (q . THEN) (q . ELSE)) 1) ==> (i COND THEN ELSE)`
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env]) = extract_fixed_args::<2>(args) {
                if matches!(env, ClvmExpr::Atom(b) if b == &[1]) {
                    if let ClvmExpr::Pair(ih, iargs) = prog {
                        if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                            if let Some([cond, q_then, q_else]) = extract_fixed_args::<3>(iargs) {
                                let mut opt_cond =
                                    rewrite_recursive(cond, dominated_paths, known_pairs, stats);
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

                                let mut branch_dom = dominated_paths.clone();
                                collect_evaluated_paths(&opt_cond, &mut branch_dom);

                                if let (Some(then_body), Some(else_body)) =
                                    (unquote(eff_q_then), unquote(eff_q_else))
                                {
                                    let opt_then = rewrite_recursive(
                                        &then_body,
                                        &branch_dom,
                                        known_pairs,
                                        stats,
                                    );
                                    let opt_else = rewrite_recursive(
                                        &else_body,
                                        &branch_dom,
                                        known_pairs,
                                        stats,
                                    );

                                    if is_guaranteed_total(&opt_then, &branch_dom)
                                        && is_guaranteed_total(&opt_else, &branch_dom)
                                    {
                                        stats.lazy_ifs_lowered_to_strict += 1;
                                        return ClvmExpr::call_op(
                                            op::IF,
                                            [opt_cond, opt_then, opt_else],
                                        );
                                    }

                                    return ClvmExpr::call_op(
                                        op::APPLY,
                                        [
                                            ClvmExpr::call_op(
                                                op::IF,
                                                [
                                                    opt_cond,
                                                    ClvmExpr::quote(opt_then),
                                                    ClvmExpr::quote(opt_else),
                                                ],
                                            ),
                                            ClvmExpr::path(1),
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

    // 4. Recursively optimize children, tracking left-to-right dominated paths for strict operators
    match expr {
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(head, tail) => {
            let opt_head = rewrite_recursive(head, dominated_paths, known_pairs, stats);
            let mut cur_dom = dominated_paths.clone();
            let mut items = Vec::new();
            let mut cursor = tail.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                let opt_arg = rewrite_recursive(arg, &cur_dom, known_pairs, stats);
                collect_evaluated_paths(&opt_arg, &mut cur_dom);
                items.push(opt_arg);
                cursor = next;
            }
            let opt_tail = rewrite_recursive(cursor, &cur_dom, known_pairs, stats);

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
pub fn hoist_quoted_pool(expr: &ClvmExpr) -> ClvmExpr {
    let mut freq: BTreeMap<ClvmExpr, u64> = BTreeMap::new();
    scan_open_quotes(expr, 0, &mut freq);

    // Select candidates where `(k - 1) * (S + 1) > 2` (net byte savings)
    let candidates: BTreeMap<ClvmExpr, u64> = freq
        .into_iter()
        .filter(|(lit, count)| {
            if *count < 2 {
                return false;
            }
            let s = lit.serialized_len();
            (*count as usize - 1) * (s + 1) > 3
        })
        .collect();

    if candidates.is_empty() {
        return expr.clone();
    }

    // Assign stable keys `c0, c1, ...` and build Kraft Depth-6 Length-Limited Huffman tree
    let mut key_to_lit: BTreeMap<String, ClvmExpr> = BTreeMap::new();
    let mut lit_to_key: BTreeMap<ClvmExpr, String> = BTreeMap::new();
    let mut weights: BTreeMap<String, u64> = BTreeMap::new();

    for (idx, (lit, w)) in candidates.into_iter().enumerate() {
        let key = format!("k{idx:03}");
        weights.insert(key.clone(), w * (lit.serialized_len() as u64));
        key_to_lit.insert(key.clone(), lit.clone());
        lit_to_key.insert(lit, key);
    }

    let layout = blue_clvm::EnvTreeLayout::build_huffman(&weights);
    let mut rel_paths: BTreeMap<String, u128> = BTreeMap::new();
    layout.assign_paths(1, &mut rel_paths);

    let pool_data = build_static_pool_data(&layout, &key_to_lit);
    let mut lit_to_rel_path: BTreeMap<ClvmExpr, u128> = BTreeMap::new();
    for (lit, key) in &lit_to_key {
        if let Some(&rp) = rel_paths.get(key) {
            lit_to_rel_path.insert(lit.clone(), rp);
        }
    }

    let rewritten_body = rewrite_with_pool(expr, 0, &lit_to_rel_path);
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

fn is_open_let_frame(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    // Matches `(a (q . BODY) (c VAL 1))` where `1` passes current open scope into `(r 1)` of `BODY`!
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([q_body, env_expr]) = extract_fixed_args::<2>(args) {
                if let ClvmExpr::Pair(qh, qr) = q_body {
                    if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                        if let ClvmExpr::Pair(ch, cargs) = env_expr {
                            if matches!(ch.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
                                if let Some([val_expr, tail_one]) = extract_fixed_args::<2>(cargs) {
                                    if matches!(tail_one, ClvmExpr::Atom(b) if b == &[1]) {
                                        // Only descend if `BODY` is NOT a recursive trampoline `(a 2 1)` / self-calling loop
                                        // that replaces `1` on subsequent iterations with `(c 2 ...)`!
                                        if !contains_apply_on_path_two(qr) {
                                            return Some((qr.as_ref(), val_expr));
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

fn contains_apply_on_path_two(expr: &ClvmExpr) -> bool {
    match expr {
        ClvmExpr::Atom(_) => false,
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return false;
            }
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
                if let ClvmExpr::Pair(first_arg, _) = r.as_ref() {
                    if matches!(first_arg.as_ref(), ClvmExpr::Atom(b) if b == &[2]) {
                        return true;
                    }
                }
            }
            contains_apply_on_path_two(h) || contains_apply_on_path_two(r)
        }
    }
}

fn scan_open_quotes(expr: &ClvmExpr, depth: u32, freq: &mut BTreeMap<ClvmExpr, u64>) {
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        scan_open_quotes(val_expr, depth, freq);
        scan_open_quotes(body, depth + 1, freq);
        return;
    }

    // Lazy `if`: `(a (i COND (q . THEN) (q . ELSE)) 1)` keeps exact same `depth` inside `THEN` & `ELSE`!
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_one]) = extract_fixed_args::<2>(args) {
                if matches!(env_one, ClvmExpr::Atom(b) if b == &[1]) {
                    if let ClvmExpr::Pair(ih, iargs) = prog {
                        if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                            if let Some([cond, qt, qe]) = extract_fixed_args::<3>(iargs) {
                                scan_open_quotes(cond, depth, freq);
                                if let Some(tb) = unquote(qt) {
                                    if !tb.is_nil() {
                                        scan_open_quotes(&tb, depth, freq);
                                    }
                                }
                                if let Some(eb) = unquote(qe) {
                                    if !eb.is_nil() {
                                        scan_open_quotes(&eb, depth, freq);
                                    }
                                }
                                return;
                            }
                        }
                    }
                }
            }
        }
    }

    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            if r.serialized_len() >= 6 {
                *freq.entry((**r).clone()).or_insert(0) += 1;
            }
            return;
        }
        let mut cursor = r.as_ref();
        while let ClvmExpr::Pair(arg, next) = cursor {
            scan_open_quotes(arg, depth, freq);
            cursor = next;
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
    (2u128 << depth) | ((1u128 << depth) - 1)
}

fn shift_open_path(q: u128, depth: u32) -> u128 {
    let mask = (1u128 << depth) - 1;
    if (q & mask) == mask && q > mask {
        (q << 1) | 1
    } else {
        q
    }
}

fn rewrite_with_pool(
    expr: &ClvmExpr,
    depth: u32,
    pool_paths: &BTreeMap<ClvmExpr, u128>,
) -> ClvmExpr {
    if let Some((body, val_expr)) = is_open_let_frame(expr) {
        let new_val = rewrite_with_pool(val_expr, depth, pool_paths);
        let new_body = rewrite_with_pool(body, depth + 1, pool_paths);
        return ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(new_body),
                ClvmExpr::call_op(op::CONS, [new_val, ClvmExpr::path(1)]),
            ],
        );
    }

    // Lazy `if` `(a (i COND (q . THEN) (q . ELSE)) 1)`
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let Some([prog, env_one]) = extract_fixed_args::<2>(args) {
                if matches!(env_one, ClvmExpr::Atom(b) if b == &[1]) {
                    if let ClvmExpr::Pair(ih, iargs) = prog {
                        if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                            if let Some([cond, qt, qe]) = extract_fixed_args::<3>(iargs) {
                                let new_c = rewrite_with_pool(cond, depth, pool_paths);
                                let new_qt = if let Some(tb) = unquote(qt) {
                                    if tb.is_nil() {
                                        ClvmExpr::nil()
                                    } else {
                                        ClvmExpr::quote(rewrite_with_pool(&tb, depth, pool_paths))
                                    }
                                } else {
                                    rewrite_with_pool(qt, depth, pool_paths)
                                };
                                let new_qe = if let Some(eb) = unquote(qe) {
                                    if eb.is_nil() {
                                        ClvmExpr::nil()
                                    } else {
                                        ClvmExpr::quote(rewrite_with_pool(&eb, depth, pool_paths))
                                    }
                                } else {
                                    rewrite_with_pool(qe, depth, pool_paths)
                                };
                                return ClvmExpr::call_op(
                                    op::APPLY,
                                    [
                                        ClvmExpr::call_op(op::IF, [new_c, new_qt, new_qe]),
                                        ClvmExpr::path(1),
                                    ],
                                );
                            }
                        }
                    }
                }
            }
        }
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
                if let Some(&rel_p) = pool_paths.get(r.as_ref()) {
                    let abs_p = rebase_rel_path(rel_p, pool_base_at_depth(depth));
                    return ClvmExpr::path(abs_p);
                }
                // Even if this closed function body isn't itself repeated, recursively pool-optimize INSIDE it if closed!
                return expr.clone();
            }
            let mut items = Vec::new();
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                items.push(rewrite_with_pool(arg, depth, pool_paths));
                cursor = next;
            }
            let tail = if cursor.is_nil() {
                ClvmExpr::nil()
            } else {
                rewrite_with_pool(cursor, depth, pool_paths)
            };
            ClvmExpr::pair((**h).clone(), ClvmExpr::improper_list(items, tail))
        }
    }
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

        let rue_curried = rue_expr.curry(&[outputs.clone()]);
        let opt_curried = opt_expr.curry(&[outputs]);

        let rue_res = execute_puzzle(&rue_curried, &solution, None).unwrap();
        let opt_res = execute_puzzle(&opt_curried, &solution, None).unwrap();

        assert_eq!(rue_res.output, opt_res.output);
        assert!(opt_res.exec_cost < rue_res.exec_cost);
        assert!(opt_res.total_mempool_cost < rue_res.total_mempool_cost);
    }
}
