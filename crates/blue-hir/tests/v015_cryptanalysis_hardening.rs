//! Adversarial Cryptanalysis & Soundness Regression Suite for Blue `v0.15.0` (`19` Findings):
//! - `TH-01`: Unrolled `tree_hash` / `deep_equal` residual nil-tail verification
//! - `V-01` & `VC-01`: L1 `#[puzzle]` `solution` trust-boundary (`TrustOrigin`), helper forwarding, & `BLUE-S001`
//! - `V-02`: CLVM floored `/` & `%` with negative divisors + unsigned byte-shift `>>>` abstraction in Z3
//! - `V-03`: Canonical `Int` `==` / `!=` lowering against non-minimal atoms & smuggled pairs
//! - `V-04`: Fail-closed `verify_algebraic` linear/interval prover (no `Ge|Gt => true` bypass)
//! - `V-05`: Structural `IfExpr`, multi-path `Expr::Block`, and havoced `ForFold`/`ForMap` VCGen
//! - `V-06`: Runtime `is Signature` (96B), `is Bytes48` (48B), `is Int`, and `is Bool` lowering
//! - `D4-01` / `E-02`: Sound `D4` crash-subsumption (typed tuples, `&&`/`||`, dead `let`, shadowing, branches, lambdas)
//! - `E-01` & `E-03`: Open `let`-bound closure path shifting & `(PoolRole, ClvmExpr)` code-vs-data pool isolation
//! - `L-01` & `L-02`: Airtight `linear struct` single-spend across loops, `__tup_`, shadowing, spread, `&&`/`||`, `Invoke`, temporaries, & block exits
//! - `INT-01`: Exact arbitrary-precision `Int` constant folding, `1 << 119` overflow promotion, & `try_decode_clvm_int`
//! - `BLS-01`, `BLS-02`, & `PQC-01`: Commutative `Int * G1/G2`, point-at-infinity `0xc000..00` rejection, `bls_verify` arity/types, & `Bytes48`
//! - `CG-01` & `CG-02`: 5-tier `.driver.ts` CLVM serializer, keyword escaping, precondition validators, & `CHIP-0043` delegation disclosure
//! - `V-07` & `V-08`: `|shift| <= 65535` totality check, `#[max_cost]` unbounded loop rejection, & `sanitize_ident` injectivity
//! - `T-01`, `MOD-01`, & `T-02`: `0o700` `sha256tree`-verified cache store, `__priv_<stem>__` import isolation, & mutual-recursion / depth DoS caps

use blue_clvm::{
    execute_puzzle, op, set_active_target, try_decode_clvm_int, ClvmExpr, ClvmTarget,
};
use blue_codegen::{generate_chip0043_abi, generate_rust_driver, generate_ts_driver};
use blue_egraph::{hoist_quoted_pool, OptConfig};
use blue_hir::{
    compile_module, load_module_with_imports, synthesize_direct_trace_inputs, CompiledModule,
};
use blue_lint::lint_module;
use blue_store::{CachedArtifact, IncrementalStore};
use blue_syntax::Parser;
use blue_verify::{
    verify_algebraic, ProofObligation, SmtExpr, SmtSort, VerifyOutcome, Z3Solver,
};
use sha2::{Digest, Sha256};

fn run(puzzle: &ClvmExpr, solution: &ClvmExpr) -> Result<ClvmExpr, String> {
    execute_puzzle(puzzle, solution, None).map(|m| m.output)
}

fn compile_ok(name: &str, src: &str) -> CompiledModule {
    let module =
        Parser::parse_source(src).unwrap_or_else(|e| panic!("parse failed on '{name}': {e}"));
    compile_module(name, &module, OptConfig::default())
        .unwrap_or_else(|e| panic!("compile failed on '{name}': {e}"))
}

fn compile_err(name: &str, src: &str) -> String {
    let module = Parser::parse_source(src).expect("expected valid syntax");
    match compile_module(name, &module, OptConfig::default()) {
        Ok(_) => panic!("expected compile/verification failure on '{name}', but it succeeded"),
        Err(e) => e,
    }
}

#[test]
fn th01_unrolled_struct_tree_hash_rejects_trailing_smuggled_fields_and_matches_hf2() {
    let src = r#"
export struct State {
    a: Int,
    b: Int,
}

#[puzzle]
export fn hash_state(s: State) -> Bytes32 {
    return tree_hash(s);
}
"#;
    let m = Parser::parse_source(src).unwrap();
    let mainnet = compile_module("hash_state", &m, OptConfig::default()).unwrap();
    set_active_target(ClvmTarget::Hf2);
    let hf2 = compile_module(
        "hash_state",
        &m,
        OptConfig {
            target: ClvmTarget::Hf2,
            ..OptConfig::default()
        },
    )
    .unwrap();
    set_active_target(ClvmTarget::Mainnet);

    // 1. Valid 2-field proper struct `(10 20)` produces exact `sha256tree`
    let valid_s = ClvmExpr::list([ClvmExpr::int(10), ClvmExpr::int(20)]);
    let out_main = run(&mainnet.clvm_expr, &ClvmExpr::list([valid_s.clone()])).unwrap();
    assert_eq!(out_main, ClvmExpr::Atom(valid_s.sha256tree().to_vec()));

    // 2. Forged 3-element struct `(10 20 999999)` with smuggled trailing element MUST trap fail-closed!
    let forged_s = ClvmExpr::list([
        ClvmExpr::int(10),
        ClvmExpr::int(20),
        ClvmExpr::int(999_999),
    ]);
    assert!(
        run(&mainnet.clvm_expr, &ClvmExpr::list([forged_s])).is_err(),
        "TH-01: unrolled struct tree_hash must trap on smuggled trailing list elements!"
    );

    // 3. Improper dotted atom tail `(10 20 . 77)` matches `--target hf2` `(sha256tree s)` bit-for-bit!
    let dotted_s = ClvmExpr::improper_list(
        [ClvmExpr::int(10), ClvmExpr::int(20)],
        ClvmExpr::int(77),
    );
    let main_dotted = run(&mainnet.clvm_expr, &ClvmExpr::list([dotted_s.clone()])).unwrap();
    set_active_target(ClvmTarget::Hf2);
    let hf2_dotted = run(&hf2.clvm_expr, &ClvmExpr::list([dotted_s.clone()])).unwrap();
    set_active_target(ClvmTarget::Mainnet);
    assert_eq!(main_dotted, hf2_dotted);
    assert_eq!(main_dotted, ClvmExpr::Atom(dotted_s.sha256tree().to_vec()));
}

#[test]
fn v01_and_vc01_solution_params_do_not_fabricate_ghost_invariants_or_fixed_byte_lengths() {
    // 1. Direct uncurried `solution` struct with `ghost` invariant MUST NOT be assumed in Z3!
    let direct_ghost_err = compile_err(
        "untrusted_ghost_direct",
        r#"
struct CheckedAmt {
    val: Int,
    ghost positive: { val > 0 },
}

#[puzzle]
export fn untrusted_ghost_direct(s: CheckedAmt) -> Int
  ensures { result > 0 } {
    return s.val;
}
"#,
    );
    assert!(
        direct_ghost_err.contains("Z3 Formal Verification FAILED"),
        "got: {direct_ghost_err}"
    );

    // 2. Forwarding uncurried `solution` struct to a helper function MUST ALSO fail closed!
    let forwarded_ghost_err = compile_err(
        "untrusted_ghost_forwarded",
        r#"
struct CheckedAmt {
    val: Int,
    ghost positive: { val > 0 },
}

fn helper(c: CheckedAmt) -> Int
  ensures { result > 0 } {
    return c.val;
}

#[puzzle]
export fn untrusted_ghost_forwarded(s: CheckedAmt) -> Int
  ensures { result > 0 } {
    return helper(s);
}
"#,
    );
    assert!(
        forwarded_ghost_err.contains("ghost_positive"),
        "got: {forwarded_ghost_err}"
    );

    // 3. Zero-op `raw as Bytes32` cast does NOT fabricate `len == 32` under `#![total]`!
    let cast_slice_err = compile_err(
        "untrusted_cast_slice",
        r#"
#![total]

#[puzzle]
export fn untrusted_cast_slice(raw: Bytes) -> Bytes {
    let fake32 = raw as Bytes32;
    return fake32[0..16];
}
"#,
    );
    assert!(
        cast_slice_err.contains("slice_in_bounds"),
        "got: {cast_slice_err}"
    );

    // 4. Runtime `assert raw is Bytes32;` DOES verify 32-byte length on L1 and discharges `#![total]`!
    let guarded_ok = compile_ok(
        "guarded_is_bytes32",
        r#"
#![total]

#[puzzle]
export fn guarded_is_bytes32(raw: Bytes) -> Bytes
  fails { BadLen } {
    assert raw is Bytes32, BadLen;
    return raw[0..16];
}
"#,
    );
    assert!(run(
        &guarded_ok.clvm_expr,
        &ClvmExpr::list([ClvmExpr::Atom(vec![0xaa; 8])])
    )
    .is_err());
    assert_eq!(
        run(
            &guarded_ok.clvm_expr,
            &ClvmExpr::list([ClvmExpr::Atom(vec![0xbb; 32])])
        )
        .unwrap(),
        ClvmExpr::Atom(vec![0xbb; 16])
    );

    // 5. VC-01 (`BLUE-S001`): warns on unguarded `Bytes + Bytes` inside `sha256`
    let risky_ast = Parser::parse_source(
        r#"
#[puzzle]
export fn ambig(a: Bytes, b: Bytes) -> Bytes32 {
    return sha256(a + b);
}
"#,
    )
    .unwrap();
    let diags = lint_module(&risky_ast);
    assert!(
        diags.iter().any(|d| d.code == "BLUE-S001"),
        "expected BLUE-S001 on sha256(a + b), got: {diags:?}"
    );
}

#[test]
fn v02_floored_division_negative_divisors_and_unsigned_ushr_soundness() {
    // 1. In CLVM floored modulo, `7 % -3 == -2` (NOT Euclidean `+1`!). Z3 MUST refute `result >= 0` when `d < 0`!
    let euclid_false = compile_err(
        "euclid_mod_bug",
        r#"
#[puzzle]
export fn euclid_mod_bug(a: Int, d: Int) -> Int
  requires { d != 0 }
  ensures { result >= 0 } {
    return a % d;
}
"#,
    );
    assert!(
        euclid_false.contains("Z3 Formal Verification FAILED"),
        "got: {euclid_false}"
    );

    // 2. True CLVM floored identity `(a / d) * d + (a % d) == a` & negative-divisor sign `d < 0 => (a % d <= 0)` PROVES!
    let _floored_ok = compile_ok(
        "floored_neg_div",
        r#"
#[puzzle]
export fn floored_neg_div(a: Int, d: Int) -> Int
  requires { d == -3 }
  ensures { (a / d) * d + result == a && result <= 0 && result > -3 } {
    return a % d;
}
"#,
    );

    // 3. Unsigned byte-shift `(-1) >>> 1` in CLVM is `+63` (`0xff >> 1 = 0x7f`), NOT `-1`! Z3 MUST refute `result == -1`!
    let ushr_false = compile_err(
        "ushr_not_ash",
        r#"
#[puzzle]
export fn ushr_not_ash(x: Int) -> Int
  requires { x == -1 }
  ensures { result == -1 } {
    return x >>> 1;
}
"#,
    );
    assert!(
        ushr_false.contains("Z3 Formal Verification FAILED"),
        "got: {ushr_false}"
    );
}

#[test]
fn v03_int_equality_canonicalizes_nonminimal_atoms_and_traps_on_pairs() {
    let cm = compile_ok(
        "canon_int_eq",
        r#"
#[puzzle]
export fn canon_int_eq(x: Int, y: Int) -> (Bool, Bool, Bool) {
    return (x == 0, x != 0, y == 1);
}
"#,
    );
    // Non-minimal `0x00` (1-byte zero) and `0x0001` (2-byte one) canonicalize identically to mathematical `0` and `1`!
    let out = run(
        &cm.clvm_expr,
        &ClvmExpr::list([ClvmExpr::Atom(vec![0x00]), ClvmExpr::Atom(vec![0x00, 0x01])]),
    )
    .unwrap();
    assert_eq!(
        out,
        ClvmExpr::pair(
            ClvmExpr::int(1),
            ClvmExpr::pair(ClvmExpr::nil(), ClvmExpr::int(1))
        )
    );

    // Smuggled `Pair(1, 2)` in `x: Int` traps fail-closed at `(+ x)` instead of returning `(not pair) == ()`!
    let pair_sol = ClvmExpr::list([
        ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(2)),
        ClvmExpr::int(1),
    ]);
    assert!(run(&cm.clvm_expr, &pair_sol).is_err());
}

#[test]
fn v04_algebraic_prover_is_fail_closed_on_unproven_inequalities() {
    // `x < 99999` passes the 8-point boundary grid `[-5..10000]`, yet is FALSE at `x = 100000`!
    // `verify_algebraic` MUST return `Unknown`, NEVER `Proven`!
    let bogus_ob = ProofObligation {
        name: "bogus_lt_99999".into(),
        vars: vec![("x".into(), SmtSort::Int)],
        assumptions: vec![],
        goal: SmtExpr::Lt(
            Box::new(SmtExpr::Var("x".into())),
            Box::new(SmtExpr::IntLit(99_999)),
        ),
    };
    let out = verify_algebraic(&bogus_ob);
    assert!(
        matches!(out, VerifyOutcome::Unknown { .. }),
        "V-04: verify_algebraic must not return Proven on x < 99999! got: {out:?}"
    );

    // Violation inside grid (`x > 50` at `x = 0`) returns concrete `Counterexample`
    let grid_false = ProofObligation {
        name: "false_gt_50".into(),
        vars: vec![("x".into(), SmtSort::Int)],
        assumptions: vec![],
        goal: SmtExpr::Gt(
            Box::new(SmtExpr::Var("x".into())),
            Box::new(SmtExpr::IntLit(50)),
        ),
    };
    assert!(matches!(
        verify_algebraic(&grid_false),
        VerifyOutcome::Counterexample { .. }
    ));
}

#[test]
fn v05_if_expr_structs_blocks_and_for_fold_havoc_prevent_false_proofs() {
    // 1. `IfExpr` returning a struct with negative field in `else` branch MUST refute `result >= 0`!
    let if_struct_err = compile_err(
        "if_struct_drop",
        r#"
struct Boxed {
    v: Int,
}

#[puzzle]
export fn if_struct_drop(flag: Bool) -> Int
  ensures { result >= 0 } {
    let b = if flag { Boxed { v: 10 } } else { Boxed { v: -5 } };
    return b.v;
}
"#,
    );
    assert!(
        if_struct_err.contains("Z3 Formal Verification FAILED"),
        "got: {if_struct_err}"
    );

    // 2. `ForFold` mutating `acc` negative across iterations MUST refute `acc >= 0` inside loop!
    let fold_havoc_err = compile_err(
        "fold_init_bug",
        r#"
#[puzzle]
export fn fold_init_bug(xs: List<Int>) -> Int {
    return for x in xs fold acc = 0 {
        prove! { acc == 0 };
        acc + x
    };
}
"#,
    );
    assert!(
        fold_havoc_err.contains("prove_cut"),
        "got: {fold_havoc_err}"
    );

    // 3. `ForMap` / `ForFold` emitting conditions inside loop taints `emitted_unbounded` so `emitted.count == 0` is refuted!
    let loop_emit_err = compile_err(
        "loop_emit_count_bug",
        r#"
#[puzzle]
export fn loop_emit_count_bug(phs: List<Bytes32>) -> List<Condition>
  needs { Ledger.CreateCoin }
  ensures { emitted.count == 0 } {
    let _mapped = for ph in phs {
        emit CreateCoin { puzzle_hash: ph, amount: 1 };
        0
    };
    return nil;
}
"#,
    );
    assert!(
        loop_emit_err.contains("Z3 Formal Verification FAILED"),
        "got: {loop_emit_err}"
    );
}

#[test]
fn v06_runtime_is_signature_bytes48_int_and_bool_checks() {
    let cm = compile_ok(
        "is_types_v015",
        r#"
#[puzzle]
export fn is_types_v015(sig: Any, b48: Any, iv: Any, bv: Any) -> (Bool, Bool, Bool, Bool) {
    return (sig is Signature, b48 is Bytes48, iv is Int, bv is Bool);
}
"#,
    );
    let good = run(
        &cm.clvm_expr,
        &ClvmExpr::list([
            ClvmExpr::Atom(vec![0xaa; 96]),
            ClvmExpr::Atom(vec![0xbb; 48]),
            ClvmExpr::int(42),
            ClvmExpr::int(1),
        ]),
    )
    .unwrap();
    assert_eq!(
        good,
        ClvmExpr::pair(
            ClvmExpr::int(1),
            ClvmExpr::pair(
                ClvmExpr::int(1),
                ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(1))
            )
        )
    );

    let bad = run(
        &cm.clvm_expr,
        &ClvmExpr::list([
            ClvmExpr::Atom(vec![0xaa; 48]), // wrong len for Signature
            ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(2)), // pair, not Bytes48
            ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(2)), // pair, not Int
            ClvmExpr::int(5),               // 5 is not canonical Bool (0 or 1)
        ]),
    )
    .unwrap();
    assert_eq!(
        bad,
        ClvmExpr::pair(
            ClvmExpr::nil(),
            ClvmExpr::pair(
                ClvmExpr::nil(),
                ClvmExpr::pair(ClvmExpr::nil(), ClvmExpr::nil())
            )
        )
    );
}

#[test]
fn d4_01_and_e02_crash_subsumption_preserves_non_subsumed_guards() {
    // 1. Typed tuple `assert x is (Bytes32, Bytes32)` MUST NOT be erased by `x.first`!
    let typed_tup = compile_ok(
        "d4_typed_tuple",
        r#"
#[puzzle]
export fn d4_typed_tuple(x: Any) -> Any
  fails { BadTuple } {
    assert x is (Bytes32, Bytes32), BadTuple;
    return x.first;
}
"#,
    );
    assert!(typed_tup.crash_subsumed_guards.is_empty());
    assert!(
        run(
            &typed_tup.clvm_expr,
            &ClvmExpr::list([ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(2))])
        )
        .is_err(),
        "D4-01: (1 . 2) must fail (Bytes32, Bytes32) guard!"
    );

    // 2. Short-circuit `flag && x.first == 1`, dead `let unused = x.first;`, shadowed `x`, and conditional return MUST NOT erase `assert x is (Any, Any)`!
    for (name, body) in [
        (
            "short_circuit",
            "assert x is (Any, Any), Bad; if flag && x.first == 1 { return 1; } return 0;",
        ),
        (
            "dead_let",
            "assert x is (Any, Any), Bad; let _unused = x.first; let dead = x.rest; return 0;",
        ),
        (
            "shadowed",
            "assert x is (Any, Any), Bad; let x = (7, 8); return x.first;",
        ),
        (
            "early_return",
            "assert x is (Any, Any), Bad; if !flag { return 0; } return x.first;",
        ),
        (
            "lambda_def",
            "assert x is (Any, Any), Bad; let _f = fn() -> Any => x.first; return 0;",
        ),
    ] {
        let src = format!(
            "#[puzzle]\nexport fn {name}(flag: Bool, x: Any) -> Any\n  fails {{ Bad }} {{\n    {body}\n}}\n"
        );
        let cm = compile_ok(name, &src);
        assert!(
            cm.crash_subsumed_guards.is_empty(),
            "D4-01: guard falsely erased in '{name}': {:?}",
            cm.crash_subsumed_guards
        );
        // Atom `99` for `x` with `flag = false` MUST trap at `assert x is (Any, Any)`!
        assert!(
            run(
                &cm.clvm_expr,
                &ClvmExpr::list([ClvmExpr::nil(), ClvmExpr::int(99)])
            )
            .is_err(),
            "D4-01: atom x=99 slipped past guard in '{name}'!"
        );
    }
}

#[test]
fn e01_and_e03_constant_pool_preserves_open_let_closure_calls_and_code_vs_data_roles() {
    // E-01: `let p = delegated; p(sol)` alongside repeated 32-byte constants triggering `hoist_quoted_pool`
    let h1 = "0x1111111111111111111111111111111111111111111111111111111111111111";
    let h2 = "0x2222222222222222222222222222222222222222222222222222222222222222";
    let src = format!(
        r#"
#[puzzle]
export fn e01_let_closure(
    flag: Bool,
    delegated: fn(x: Int) -> Int,
    sol: Int,
) -> (Bytes32, Bytes32, Int) {{
    let p = if flag {{ delegated }} else {{ fn(x: Int) -> Int => x + 1 }};
    let tag_a = if flag {{ {h1} }} else {{ {h2} }};
    let tag_b = if !flag {{ {h1} }} else {{ {h2} }};
    return (tag_a, tag_b, p(sol) + p(sol + 1));
}}
"#
    );
    let cm = compile_ok("e01_let_closure", &src);
    // Identity program `(f 1)` = path `2` returns its first argument (`sol` + (`sol + 1`) = `2675`)!
    let identity_prog = ClvmExpr::path(2);
    let out = run(
        &cm.clvm_expr,
        &ClvmExpr::list([ClvmExpr::int(1), identity_prog, ClvmExpr::int(1337)]),
    )
    .unwrap();
    let expected = ClvmExpr::pair(
        ClvmExpr::Atom(vec![0x11; 32]),
        ClvmExpr::pair(ClvmExpr::Atom(vec![0x22; 32]), ClvmExpr::int(2675)),
    );
    assert_eq!(out, expected);

    // E-03: Static quoted data `(q . X)` and closed helper `(a (q . X) frame)` where `X` contains a pooled 32-byte subquote:
    // `(q . X)` as data MUST evaluate to the unmutated literal `X`, while `(a (q . X) frame)` evaluates `X`!
    let big_atom = ClvmExpr::Atom(vec![0x5a; 32]);
    let helper_body = ClvmExpr::call_op(
        op::CONS,
        [ClvmExpr::quote(big_atom.clone()), ClvmExpr::path(2)],
    );
    let raw = ClvmExpr::list([
        ClvmExpr::op(op::CONS),
        // 2 static data quotes of `helper_body` (must stay unmutated data!)
        ClvmExpr::call_op(
            op::CONS,
            [
                ClvmExpr::quote(helper_body.clone()),
                ClvmExpr::quote(helper_body.clone()),
            ],
        ),
        // 2 closed helper calls of `helper_body` + extra quotes of `big_atom`
        ClvmExpr::call_op(
            op::CONS,
            [
                ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::quote(helper_body.clone()),
                        ClvmExpr::list([ClvmExpr::op(op::CONS), ClvmExpr::quote(big_atom.clone()), ClvmExpr::nil()]),
                    ],
                ),
                ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::quote(helper_body.clone()),
                        ClvmExpr::list([ClvmExpr::op(op::CONS), ClvmExpr::quote(big_atom), ClvmExpr::nil()]),
                    ],
                ),
            ],
        ),
    ]);
    let pooled = hoist_quoted_pool(&raw);
    let env = ClvmExpr::list([ClvmExpr::int(9)]);
    assert_eq!(run(&raw, &env).unwrap(), run(&pooled, &env).unwrap());
}

#[test]
fn l01_and_l02_airtight_linear_capability_enforcement_across_all_8_vectors() {
    let cases: &[(&str, &str, &str)] = &[
        // L-01a: Consuming outer linear token inside `for..fold`
        (
            "loop_outer_consume",
            r#"
#[puzzle]
export fn p(tok: MojoBalance, xs: List<Int>, dest: Bytes32)
  needs { Ledger.CreateCoin } {
    let _s = for x in xs fold acc = 0 {
        consume(tok, pay_all, dest);
        acc + x
    };
}
"#,
            "LinearLoopConsumeError",
        ),
        // L-01b: Filtering a list of linear capabilities drops filtered-out elements
        (
            "filtered_linear_list",
            r#"
#[puzzle]
export fn p(toks: List<MojoBalance>, dest: Bytes32)
  needs { Ledger.CreateCoin } {
    let _m = for t in toks if t.amount > 10 {
        consume(t, pay_all, dest);
        1
    };
}
"#,
            "LinearLaunderingError",
        ),
        // L-02a: Direct `__tup_` prefix variable trying to drop a linear capability
        (
            "tup_prefix_bypass",
            r#"
#[puzzle]
export fn p(tok: MojoBalance) -> Int {
    let __tup_1_1 = tok;
    return 0;
}
"#,
            "LinearUnconsumedResourceError",
        ),
        // L-02b: Variable shadowing an unconsumed linear capability
        (
            "shadow_unconsumed",
            r#"
#[puzzle]
export fn p(tok: MojoBalance) -> Int {
    let tok = 42;
    return tok;
}
"#,
            "LinearUnconsumedResourceError",
        ),
        // L-02c: Struct spread `...base` overwriting a linear field
        (
            "linear_struct_spread",
            r#"
struct Vault {
    bal: MojoBalance,
    tag: Int,
}
#[puzzle]
export fn p(v1: Vault, b2: MojoBalance, dest: Bytes32)
  needs { Ledger.CreateCoin } {
    let v2 = Vault { ...v1, bal: b2 };
    let Vault { bal, .. } = v2;
    consume(bal, pay_all, dest);
}
"#,
            "LinearLaunderingError",
        ),
        // L-02d: Short-circuit `&&` consuming linear capability only on RHS
        (
            "short_circuit_rhs_consume",
            r#"
fn spend_it(tok: MojoBalance, dest: Bytes32) -> Bool
  needs { Ledger.CreateCoin } {
    consume(tok, pay_all, dest);
    return true;
}
#[puzzle]
export fn p(flag: Bool, tok: MojoBalance, dest: Bytes32) -> Bool
  needs { Ledger.CreateCoin } {
    return flag && spend_it(tok, dest);
}
"#,
            "LinearBranchMismatchError",
        ),
        // L-02e: Dynamic spread invocation `prog(...[tok])` laundering linear capability
        (
            "invoke_spread_launder",
            r#"
#[puzzle]
export fn p(prog: Program, tok: MojoBalance) -> Any {
    return prog(...[tok]);
}
"#,
            "LinearLaunderingError",
        ),
        // L-02f: Field projection `(make_vault(tok)).tag` dropping temporary linear struct
        (
            "temp_linear_projection",
            r#"
struct Vault {
    bal: MojoBalance,
    tag: Int,
}
fn make_vault(b: MojoBalance) -> Vault {
    return Vault { bal: b, tag: 7 };
}
#[puzzle]
export fn p(tok: MojoBalance) -> Int {
    return make_vault(tok).tag;
}
"#,
            "LinearLaunderingError",
        ),
        // L-02g: Block-local linear variable exiting `if` block unconsumed
        (
            "block_local_unconsumed",
            r#"
linear struct LocalTicket {
    id: Int,
}
#[puzzle]
export fn p(flag: Bool) -> Int {
    if flag {
        let t = LocalTicket { id: 1 };
    }
    return 0;
}
"#,
            "LinearUnconsumedResourceError",
        ),
    ];

    for (name, src, expected_err) in cases {
        let err = compile_err(name, src);
        assert!(
            err.contains(expected_err),
            "Linear vector '{name}' expected '{expected_err}', got:\n{err}"
        );
    }
}

#[test]
fn int01_arbitrary_precision_const_folding_and_shift_overflow_soundness() {
    // 1. Two 10-byte `Int` constants (`> 8` bytes!) MUST integer-add, NEVER byte-concatenate!
    //    And `1 << 119` MUST evaluate to positive `+2^119`, NEVER negative `-2^119`!
    let cm = compile_ok(
        "int01_big_consts",
        r#"
const TEN_BYTE_A: Int = 10000000000000000000000;
const TEN_BYTE_B: Int = 20000000000000000000000;
const SUM_AB: Int = TEN_BYTE_A + TEN_BYTE_B;
const EXPECTED_SUM: Int = 30000000000000000000000;
const SHIFT_119: Int = 1 << 119;

#[puzzle]
export fn int01_big_consts(x: Int) -> (Bool, Bool) {
    return (SUM_AB == EXPECTED_SUM, SHIFT_119 > 0);
}
"#,
    );
    let out = run(&cm.clvm_expr, &ClvmExpr::list([ClvmExpr::int(0)])).unwrap();
    assert_eq!(out, ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(1)));

    // 2. `try_decode_clvm_int` rejects 17-byte integers (`2^127`) instead of truncating!
    let mut two_pow_127 = vec![0x00, 0x80];
    two_pow_127.extend_from_slice(&[0x00; 15]);
    assert_eq!(try_decode_clvm_int(&two_pow_127), None);
    assert_eq!(
        try_decode_clvm_int(&blue_clvm::encode_clvm_int(i128::MIN)),
        Some(i128::MIN)
    );
    assert_eq!(
        try_decode_clvm_int(&blue_clvm::encode_clvm_int(i128::MAX)),
        Some(i128::MAX)
    );
}

#[test]
fn bls01_bls02_and_pqc01_commutative_mul_infinity_rejection_and_bytes48() {
    // 1. BLS-01: Commutative `3 * pk` lowers to `g1_multiply(pk, 3)` and matches `pk * 3`!
    let cm = compile_ok(
        "bls_comm_mul",
        r#"
#[puzzle]
export fn bls_comm_mul(pk: PublicKey, s: Int) -> (PublicKey, PublicKey) {
    return (s * pk, pk * s);
}
"#,
    );
    let (_, sol) = synthesize_direct_trace_inputs(
        &Parser::parse_source(
            "#[puzzle]\nexport fn bls_comm_mul(pk: PublicKey, s: Int) -> (PublicKey, PublicKey) { return (s * pk, pk * s); }",
        )
        .unwrap(),
        &cm,
    );
    let out = run(&cm.clvm_expr, &sol).unwrap();
    if let ClvmExpr::Pair(l, r) = out {
        assert_eq!(l, r);
    } else {
        panic!("expected pair of G1 points");
    }

    // 2. BLS-02: Compressed G1 (`48B` `0xc000..00`) and G2 (`96B` `0xc000..00`) points-at-infinity are REJECTED!
    let g1_inf = format!("0xc0{}", "00".repeat(47));
    let g1_inf_err = compile_err(
        "g1_infinity",
        &format!(
            "const INF: PublicKey = {g1_inf};\n#[puzzle]\nexport fn p(x: Int) -> PublicKey {{ return INF; }}"
        ),
    );
    assert!(
        g1_inf_err.contains("point-at-infinity"),
        "got: {g1_inf_err}"
    );

    let g2_inf = format!("0xc0{}", "00".repeat(95));
    let g2_inf_err = compile_err(
        "g2_infinity",
        &format!(
            "#[puzzle]\nexport fn p(pk: PublicKey, msg: Bytes) {{ bls_verify({g2_inf}, pk, msg); }}"
        ),
    );
    assert!(
        g2_inf_err.contains("point-at-infinity"),
        "got: {g2_inf_err}"
    );

    // 3. BLS-02: Odd-arity `bls_pairing_identity` and even-arity `bls_verify` are rejected by `blue-types`!
    let odd_pairing = compile_err(
        "odd_pairing",
        "#[puzzle]\nexport fn p(pk: PublicKey, sig: Signature) { bls_pairing_identity(pk, sig, pk); }",
    );
    assert!(odd_pairing.contains("ArityError"), "got: {odd_pairing}");

    let bad_verify = compile_err(
        "bad_bls_verify_types",
        "#[puzzle]\nexport fn p(pk: PublicKey, sig: Signature) { bls_verify(pk, sig, \"msg\"); }",
    );
    assert!(
        bad_verify.contains("TypeMismatchError"),
        "got: {bad_verify}"
    );

    // 4. PQC-01: `Bytes48` accepts non-curve 48-byte SHRINCS hash-root keys!
    let off_curve_48 = format!("0x{}", "ff".repeat(48));
    let pqc_ok = compile_ok(
        "pqc_bytes48",
        &format!(
            "const ROOT: Bytes48 = {off_curve_48};\n#[puzzle]\nexport fn p(pk: Bytes48) -> Bool {{ return pk == ROOT; }}"
        ),
    );
    assert_eq!(
        run(
            &pqc_ok.clvm_expr,
            &ClvmExpr::list([ClvmExpr::Atom(vec![0xff; 48])])
        )
        .unwrap(),
        ClvmExpr::int(1)
    );
}

#[test]
fn cg01_and_cg02_drivers_and_chip0043_clear_signing_manifest_integrity() {
    let cm = compile_ok(
        "delegated_driver_demo",
        r#"
#[puzzle]
export fn delegated_driver_demo(
    #[curried] mod: Int,
    #[curried] pk: Bytes48,
    inner_puzzle: fn(x: Int) -> List<Condition>,
    sig: Signature,
) -> List<Condition>
  requires { mod >= 1 && mod <= 10 } {
    let _s = sig;
    return inner_puzzle(mod);
}
"#,
    );
    let rs_drv = generate_rust_driver(&cm);
    assert!(rs_drv.contains("pub r#mod: ClvmExpr"));
    assert!(rs_drv.contains("validate_preconditions"));
    assert!(rs_drv.contains("v >= 1"));
    assert!(rs_drv.contains("b.len() == 48"));

    let ts_drv = generate_ts_driver(&cm);
    assert!(!ts_drv.contains("...b"), "TS serializer must not spread ...b onto call stack!");
    assert!(ts_drv.contains("0x100000"), "TS serializer must support >= 8192 B 3/4/5-byte lengths!");
    assert!(ts_drv.contains("validateCurriedParams"));
    assert!(ts_drv.contains("readonly sig: Uint8Array;"));

    let abi_json = generate_chip0043_abi(&cm).unwrap();
    let v: serde_json::Value = serde_json::from_str(&abi_json).unwrap();
    assert_eq!(v["target"], "mainnet");
    assert_eq!(
        v["chip0043_clear_signing"]["delegates_arbitrary_conditions"],
        true
    );
    let actions = v["chip0043_clear_signing"]["permitted_ledger_actions"]
        .as_array()
        .unwrap();
    assert!(actions
        .iter()
        .any(|a| a.as_str() == Some("Delegated.ArbitraryConditions")));
    assert_ne!(v["formal_verification"]["solver"], "z3-5.1.0");
}

#[test]
fn v07_and_v08_shift_totality_max_cost_loop_bounds_and_ident_injectivity() {
    // 1. V-08: Unbounded shift under `#[total]` fails (`|shift| <= 65535` required by `clvmr`)!
    let bad_shift = compile_err(
        "unbounded_shift",
        r#"
#![total]
#[puzzle]
export fn unbounded_shift(x: Int, k: Int) -> Int {
    return x << k;
}
"#,
    );
    assert!(
        bad_shift.contains("shift_in_clvm_bounds"),
        "got: {bad_shift}"
    );

    // 2. V-08: `#[max_cost]` rejects unbounded `for` loop without dominating `.length <= K` bound!
    let unbounded_loop = compile_err(
        "unbounded_cost_loop",
        r#"
#[puzzle]
#[max_cost(10000000)]
export fn unbounded_cost_loop(xs: List<Int>) -> Int {
    return for x in xs fold acc = 0 { acc + x };
}
"#,
    );
    assert!(
        unbounded_loop.contains("unbounded loop"),
        "got: {unbounded_loop}"
    );

    // 3. V-07: `a.b` and `a_b` produce distinct SMT-LIB2 identifiers in `Z3Solver::build_smtlib2_query`!
    let solver = Z3Solver::new();
    let ob = ProofObligation {
        name: "distinct_idents".into(),
        vars: vec![
            ("a.b".into(), SmtSort::Int),
            ("a_b".into(), SmtSort::Int),
        ],
        assumptions: vec![
            SmtExpr::Eq(
                Box::new(SmtExpr::Var("a.b".into())),
                Box::new(SmtExpr::IntLit(1)),
            ),
            SmtExpr::Eq(
                Box::new(SmtExpr::Var("a_b".into())),
                Box::new(SmtExpr::IntLit(2)),
            ),
        ],
        goal: SmtExpr::Eq(
            Box::new(SmtExpr::Var("a.b".into())),
            Box::new(SmtExpr::Var("a_b".into())),
        ),
    };
    let smt = solver.build_smtlib2_query(&ob);
    assert!(smt.contains("a_u2e_b") && smt.contains("a_b"), "smt: {smt}");
    assert!(matches!(
        solver.verify(&ob),
        VerifyOutcome::Counterexample { .. }
    ));
}

#[test]
fn t01_mod01_and_t02_cache_integrity_import_isolation_and_dos_caps() {
    // 1. T-01: `IncrementalStore` rejects poisoned `clvm_hex` whose `sha256tree != mod_hash`!
    let mut store = IncrementalStore::in_memory();
    let key = IncrementalStore::compute_key("blue-0.15.0", "mempool-mainnet-z3", b"demo");
    let true_nil_hash = hex::encode(Sha256::digest([0x01]));
    let mut poisoned = CachedArtifact {
        content_hash: key.clone(),
        module_name: "demo".into(),
        mod_hash: true_nil_hash,
        clvm_hex: "ff0880".into(), // `(x)` != `()`!
        puzzle_bytes: 3,
        verified_invariants: vec![],
        erased_guards: 0,
        compiled_json: None,
        hf2_bytes: None,
    };
    store.put(poisoned.clone()).unwrap();
    assert!(
        store.get(&key).is_none(),
        "T-01: poisoned cache entry with mismatched mod_hash must be rejected!"
    );
    poisoned.clvm_hex = "80".into();
    poisoned.puzzle_bytes = 1;
    store.put(poisoned).unwrap();
    assert!(store.get(&key).is_some());

    #[cfg(unix)]
    {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let base = std::env::temp_dir().join(format!(
            "blue-t01-test-{}-{}",
            std::process::id(),
            &key[..8]
        ));
        let _ = std::fs::remove_dir_all(&base);
        let real_dir = base.join("real_cache");
        let sym_dir = base.join("sym_cache");
        let _ = IncrementalStore::open(&real_dir).expect("real dir opens with 0700");
        let mode = std::fs::symlink_metadata(&real_dir)
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o700, "T-01: cache directory must enforce 0700!");
        symlink(&real_dir, &sym_dir).unwrap();
        assert!(
            IncrementalStore::open(&sym_dir).is_err(),
            "T-01: symlink cache directory must be rejected!"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    // 2. MOD-01: Private helpers across two imported modules never collide or leak!
    let mod_dir = std::env::temp_dir().join(format!("blue-mod01-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&mod_dir);
    std::fs::create_dir_all(&mod_dir).unwrap();
    std::fs::write(
        mod_dir.join("lib_a.blue"),
        "fn secret_val() -> Int { return 11; }\nexport fn pub_a() -> Int { return secret_val(); }\n",
    )
    .unwrap();
    std::fs::write(
        mod_dir.join("lib_b.blue"),
        "fn secret_val() -> Int { return 22; }\nexport fn pub_b() -> Int { return secret_val(); }\n",
    )
    .unwrap();
    std::fs::write(
        mod_dir.join("root_ok.blue"),
        "import lib_a::pub_a;\nimport lib_b::pub_b;\n#[puzzle]\nexport fn root_ok(x: Int) -> (Int, Int) { return (pub_a(), pub_b()); }\n",
    )
    .unwrap();
    let merged = load_module_with_imports(&mod_dir.join("root_ok.blue")).unwrap();
    let cm = compile_module("root_ok", &merged, OptConfig::default()).unwrap();
    assert_eq!(
        run(&cm.clvm_expr, &ClvmExpr::list([ClvmExpr::int(0)])).unwrap(),
        ClvmExpr::pair(ClvmExpr::int(11), ClvmExpr::int(22))
    );

    // Direct import of non-exported `secret_val` MUST fail!
    std::fs::write(
        mod_dir.join("root_leak.blue"),
        "import lib_a::secret_val;\n#[puzzle]\nexport fn root_leak() -> Int { return secret_val(); }\n",
    )
    .unwrap();
    assert!(load_module_with_imports(&mod_dir.join("root_leak.blue")).is_err());
    let _ = std::fs::remove_dir_all(&mod_dir);

    // 3. T-02: 3-hop mutual recursion (`a -> b -> c -> a`), deep parser parens, and deep CLVM pairs fail cleanly without stack overflow!
    let cycle_err = compile_err(
        "three_hop_cycle",
        r#"
fn a(x: Int) -> Int { return b(x); }
fn b(x: Int) -> Int { return c(x); }
fn c(x: Int) -> Int { return a(x); }
#[puzzle]
export fn three_hop_cycle(x: Int) -> Int { return a(x); }
"#,
    );
    assert!(
        cycle_err.contains("mutual recursion cycle"),
        "got: {cycle_err}"
    );

    let deep_parens = format!(
        "#[puzzle]\nexport fn p() -> Int {{ return {}0{}; }}",
        "(".repeat(64),
        ")".repeat(64)
    );
    assert!(Parser::parse_source(&deep_parens).is_err());

    // 600 nested CLVM pairs: `0xff` * 600 + `0x80` * 601
    let mut deep_clvm = vec![0xffu8; 600];
    deep_clvm.extend(std::iter::repeat_n(0x80u8, 601));
    assert!(ClvmExpr::from_bytes(&deep_clvm).is_err());
}

#[test]
fn chip0050_action_layer_relational_translation_validation_remains_clean() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/chips/blue/chip0050_action_layer.blue");
    let module = load_module_with_imports(&path).expect("load chip0050");
    let cm = compile_module("chip0050_action_layer", &module, OptConfig::default())
        .expect("chip0050 relational translation validation");
    assert!(cm.puzzle_bytes > 0);
}
