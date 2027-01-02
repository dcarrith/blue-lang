//! Acceptance test suite for Blue `v0.14.0`:
//! - Full bidirectional static type-checker & airtight transitive `linear struct` containment
//! - Inline `requires` / `ensures` contracts, `emitted.*` condition observers, & `spec fn` helpers
//! - L1 trust-boundary `#[puzzle]` `requires` partitioning (`#[curried]` off-chain vs `solution` on-chain)
//! - Zero-byte `ghost` struct invariant fields, `prove!` cut lemmas, & 256-bit `BigInt` SMT-LIB2 lowering
//! - `#[total]` / `#![total]` (`#[partial]` opt-out) trap-freedom, `decreases` termination, & `BLUE-V001` lint
//! - Target-aware symbolic worst-case `#[max_cost(N)]` mempool cost bounder
//! - Per-puzzle relational CLVM SMT translation validation & AnTT trust-tier accounting

use blue_clvm::{execute_puzzle, set_active_target, ClvmExpr, ClvmTarget};
use blue_codegen::{generate_chip0043_abi, generate_rust_driver, generate_ts_driver};
use blue_egraph::OptConfig;
use blue_hir::{compile_module, CompiledModule};
use blue_lint::lint_module;
use blue_syntax::Parser;

fn run(puzzle: &ClvmExpr, solution: &ClvmExpr) -> Result<ClvmExpr, String> {
    execute_puzzle(puzzle, solution, None).map(|m| m.output)
}

fn compile_ok(name: &str, src: &str) -> CompiledModule {
    let module =
        Parser::parse_source(src).unwrap_or_else(|e| panic!("parse failed on '{name}': {e}"));
    compile_module(name, &module, OptConfig::default())
        .unwrap_or_else(|e| panic!("compile failed on '{name}': {e}"))
}

fn compile_for_target(name: &str, src: &str, target: ClvmTarget) -> Result<CompiledModule, String> {
    let module = Parser::parse_source(src)?;
    set_active_target(target);
    let cfg = OptConfig {
        target,
        ..OptConfig::default()
    };
    let res = compile_module(name, &module, cfg);
    set_active_target(ClvmTarget::Mainnet);
    res
}

fn compile_err(name: &str, src: &str) -> String {
    let module = Parser::parse_source(src).expect("expected valid syntax");
    match compile_module(name, &module, OptConfig::default()) {
        Ok(_) => panic!("expected compile/verification failure on '{name}', but it succeeded"),
        Err(e) => e,
    }
}

// =============================================================================================
// 1. Bidirectional Type-Checker & Airtight Transitive Linearity
// =============================================================================================

#[test]
fn bidirectional_type_checker_catches_type_and_arity_errors() {
    let bad_eq = compile_err(
        "bad_eq",
        r#"
#[puzzle]
export fn bad(a: Int) -> Bytes32 {
    return a;
}
"#,
    );
    assert!(bad_eq.contains("TypeMismatchError"), "got: {bad_eq}");

    let err_ret = compile_err(
        "ret_mismatch",
        r#"
#[puzzle]
export fn ret_mismatch(x: Int) -> Bytes32 {
    return x + 1;
}
"#,
    );
    assert!(err_ret.contains("TypeMismatchError"), "got: {err_ret}");

    let err_arity = compile_err(
        "arity_mismatch",
        r#"
fn add2(a: Int, b: Int) -> Int { return a + b; }
#[puzzle]
export fn arity_mismatch(x: Int) -> Int {
    return add2(x);
}
"#,
    );
    assert!(err_arity.contains("ArityError"), "got: {err_arity}");
}

#[test]
fn transitive_linearity_and_anti_laundering_are_enforced() {
    // A plain struct wrapping a `linear struct` becomes transitively linear and cannot be laundered.
    let launder_wildcard = compile_err(
        "launder_wildcard",
        r#"
linear struct Permit { id: Bytes32 }
struct Envelope { owner: Bytes32, permit: Permit }

#[puzzle]
export fn launder_wildcard(env: Envelope) -> Int {
    let _ = env;
    return 1;
}
"#,
    );
    assert!(
        launder_wildcard.contains("LinearLaunderingError"),
        "got: {launder_wildcard}"
    );

    let launder_cast_any = compile_err(
        "launder_cast_any",
        r#"
linear struct Permit { id: Bytes32 }

#[puzzle]
export fn launder_cast_any(p: Permit) -> Any {
    return p as Any;
}
"#,
    );
    assert!(
        launder_cast_any.contains("LinearLaunderingError"),
        "got: {launder_cast_any}"
    );

    // Module-local explicit destructuring unpacks a linear struct cleanly when all linear fields are consumed.
    let valid_unpack = compile_ok(
        "valid_unpack",
        r#"
linear struct VaultCap { ph: Bytes32, amount: Int }
struct Bundle { tag: Int, cap: VaultCap }

#[puzzle]
export fn valid_unpack(b: Bundle) -> List<Condition>
  needs { Ledger.CreateCoin } {
    let Bundle { tag, cap } = b;
    let VaultCap { ph, amount } = cap;
    emit CreateCoin { puzzle_hash: ph, amount: amount + tag };
}
"#,
    );
    assert_eq!(valid_unpack.translation_receipt.verdict_tier, "verified_clean");
}

// =============================================================================================
// 2. Inline Contracts (`requires` / `ensures`), `spec fn`, `emitted.*`, & Trust Boundary
// =============================================================================================

#[test]
fn internal_fn_requires_and_ensures_with_spec_fn_are_zero_byte_and_enforced() {
    let ok_cm = compile_ok(
        "fee_verified",
        r#"
spec fn min_payout(gross: Int, fee: Int) -> Int {
    return gross - fee;
}

fn deduct_fee(gross: Int, fee: Int) -> Int
  requires { gross >= 100 && fee >= 0 && fee <= gross }
  ensures { result == min_payout(gross, fee) && result >= 0 } {
    return gross - fee;
}

#[puzzle]
export fn fee_verified(#[curried] dest: Bytes32, gross: Int) -> List<Condition>
  requires { gross >= 250 }
  ensures { emitted.created_mojos == gross - 25 && emitted.count(CreateCoin) == 1 && emitted.has(CreateCoin { puzzle_hash: dest, amount: gross - 25, .. }) }
  needs { Ledger.CreateCoin } {
    let net = deduct_fee(gross, 25);
    emit CreateCoin { puzzle_hash: dest, amount: net };
}
"#,
    );
    assert_eq!(ok_cm.translation_receipt.verdict_tier, "verified_clean");

    // Calling `deduct_fee` without satisfying `gross >= 100` must be rejected by Z3 at compile time!
    let bad_caller = compile_err(
        "bad_caller",
        r#"
fn deduct_fee(gross: Int, fee: Int) -> Int
  requires { gross >= 100 && fee >= 0 && fee <= gross }
  ensures { result == gross - fee } {
    return gross - fee;
}

#[puzzle]
export fn bad_caller(gross: Int) -> Int {
    return deduct_fee(gross, 25);
}
"#,
    );
    assert!(
        bad_caller.contains("call_deduct_fee_requires"),
        "expected caller precondition violation, got: {bad_caller}"
    );

    // Value-skimming bug violating `emitted.created_mojos` postcondition must fail with Z3 counterexample!
    let skimming_bug = compile_err(
        "skimming_bug",
        r#"
#[puzzle]
export fn skimming_bug(#[curried] dest: Bytes32, gross: Int) -> List<Condition>
  requires { gross >= 100 }
  ensures { emitted.created_mojos == gross }
  needs { Ledger.CreateCoin } {
    emit CreateCoin { puzzle_hash: dest, amount: gross - 1 };
}
"#,
    );
    assert!(
        skimming_bug.contains("skimming_bug::ensures"),
        "expected ensures failure, got: {skimming_bug}"
    );
}

#[test]
fn puzzle_trust_boundary_partitions_curried_vs_solution_requires() {
    let without_curried_req = compile_ok(
        "vault_plain",
        r#"
#[puzzle]
export fn vault(#[curried] min_withdraw: Int, #[curried] dest: Bytes32, amount: Int) -> List<Condition>
  requires { amount >= min_withdraw }
  ensures { emitted.created_mojos >= min_withdraw }
  needs { Ledger.CreateCoin } {
    emit CreateCoin { puzzle_hash: dest, amount };
}
"#,
    );

    let with_curried_req = compile_ok(
        "vault_curried_req",
        r#"
#[puzzle]
export fn vault(#[curried] min_withdraw: Int, #[curried] dest: Bytes32, amount: Int) -> List<Condition>
  requires { min_withdraw >= 1000 }
  requires { amount >= min_withdraw }
  ensures { emitted.created_mojos >= 1000 }
  needs { Ledger.CreateCoin } {
    emit CreateCoin { puzzle_hash: dest, amount };
}
"#,
    );

    // Curried-only `requires { min_withdraw >= 1000 }` adds ZERO on-chain CLVM bytes!
    assert_eq!(
        without_curried_req.puzzle_bytes, with_curried_req.puzzle_bytes,
        "curried-only requires must cost 0 on-chain bytes"
    );
    assert_eq!(
        with_curried_req.curried_preconditions,
        vec!["min_withdraw >= 1000".to_string()]
    );

    // Verify off-chain drivers & ABI JSON expose `curried_preconditions`
    let rs_driver = generate_rust_driver(&with_curried_req);
    let ts_driver = generate_ts_driver(&with_curried_req);
    let abi_json = generate_chip0043_abi(&with_curried_req).unwrap();
    assert!(rs_driver.contains("min_withdraw >= 1000"));
    assert!(ts_driver.contains("min_withdraw >= 1000"));
    assert!(abi_json.contains("min_withdraw >= 1000"));

    // Solution-dependent `requires { amount >= min_withdraw }` MUST trap at runtime on L1 when violated!
    let curried = with_curried_req
        .clvm_expr
        .curry(&[ClvmExpr::int(1000), ClvmExpr::Atom(vec![0xab; 32])]);
    assert!(
        run(&curried, &ClvmExpr::list([ClvmExpr::int(999)])).is_err(),
        "on-chain solution guard must reject amount=999 < 1000"
    );
    assert!(
        run(&curried, &ClvmExpr::list([ClvmExpr::int(1000)])).is_ok(),
        "on-chain solution guard must accept amount=1000"
    );
}

// =============================================================================================
// 3. Zero-Byte `ghost` Struct Invariants, `prove!` Cut Lemmas, & 256-Bit `BigInt` Proofs
// =============================================================================================

#[test]
fn ghost_struct_invariants_cost_zero_bytes_and_inject_assumptions() {
    let plain_cm = compile_ok(
        "odd_plain",
        r#"
struct SingletonOut {
    ph: Bytes32,
    amount: Int,
}

#[puzzle]
export fn odd_plain(ph: Bytes32, half: Int) -> SingletonOut {
    return SingletonOut { ph, amount: half * 2 + 1 };
}
"#,
    );

    let ghost_cm = compile_ok(
        "odd_ghost",
        r#"
struct SingletonOut {
    ph: Bytes32,
    amount: Int,
    ghost is_positive_odd: { amount > 0 && amount % 2 == 1 },
}

fn extract_amount(out: SingletonOut) -> Int
  ensures { result > 0 && result % 2 == 1 } {
    return out.amount;
}

#[puzzle]
export fn odd_ghost(ph: Bytes32, half: Int) -> SingletonOut
  requires { half >= 0 }
  ensures { extract_amount(result) == half * 2 + 1 } {
    return SingletonOut { ph, amount: half * 2 + 1 };
}
"#,
    );

    // Note: `odd_ghost` adds a runtime guard for `half >= 0`; verify struct representation itself has 0 ghost field bytes!
    let ghost_no_sol_guard = compile_ok(
        "odd_ghost_curried",
        r#"
struct SingletonOut {
    ph: Bytes32,
    amount: Int,
    ghost is_odd: { amount % 2 == 1 },
}

#[puzzle]
export fn odd_plain(ph: Bytes32, half: Int) -> SingletonOut {
    return SingletonOut { ph, amount: half * 2 + 1 };
}
"#,
    );
    assert_eq!(
        plain_cm.clvm_hex, ghost_no_sol_guard.clvm_hex,
        "ghost invariant field must compile to 0 runtime CLVM bytes (bit-for-bit identical hex)"
    );
    assert_eq!(ghost_cm.translation_receipt.verdict_tier, "verified_clean");

    // Constructing `SingletonOut` with an even amount must fail Z3 verification!
    let bad_ghost = compile_err(
        "bad_ghost",
        r#"
struct SingletonOut {
    ph: Bytes32,
    amount: Int,
    ghost is_odd: { amount % 2 == 1 },
}

#[puzzle]
export fn bad_ghost(ph: Bytes32, half: Int) -> SingletonOut {
    return SingletonOut { ph, amount: half * 2 };
}
"#,
    );
    assert!(
        bad_ghost.contains("SingletonOut_ghost_is_odd"),
        "expected ghost invariant failure, got: {bad_ghost}"
    );
}

#[test]
fn prove_cut_lemmas_and_256bit_bigint_contracts_verify_in_z3() {
    // BLS12-381 scalar field order `r` (255-bit decimal prime > i128::MAX) verified in Z3 without truncation!
    let cm = compile_ok(
        "bigint_prove",
        r#"
inline const BLS_R: Int = 52435875175126190479447740508185965837690552500527637822603658699938581184513;

#[puzzle]
export fn bigint_prove(#[curried] scalar: Int, x: Int) -> Int
  requires { scalar >= 1 && scalar < BLS_R }
  requires { x >= 0 && x <= 10 }
  ensures { result > x && result <= BLS_R + 10 } {
    prove! { scalar + x >= 1 && scalar + x <= 52435875175126190479447740508185965837690552500527637822603658699938581184523 };
    return scalar + x;
}
"#,
    );
    assert_eq!(cm.translation_receipt.verdict_tier, "verified_clean");
}

// =============================================================================================
// 4. `#[total]` / `#![total]`, `decreases`, `#[partial]`, `BLUE-V001`, & Symbolic `#[max_cost]`
// =============================================================================================

#[test]
fn total_enforces_div_zero_slice_bounds_and_decreases_termination() {
    // 1. Unguarded division in `#[total]` fn fails
    let div_zero = compile_err(
        "div_zero",
        r#"
#[total]
#[puzzle]
export fn div_zero(a: Int, b: Int) -> Int {
    return a / b;
}
"#,
    );
    assert!(div_zero.contains("div_divisor_nonzero"), "got: {div_zero}");

    // 2. Out-of-bounds byte slice on `Bytes32` in `#[total]` fn fails
    let bad_slice = compile_err(
        "bad_slice",
        r#"
#[total]
#[puzzle]
export fn bad_slice(h: Bytes32) -> Bytes {
    return h[16..33];
}
"#,
    );
    assert!(bad_slice.contains("slice_in_bounds"), "got: {bad_slice}");

    // 3. Recursive `#[total]` fn without `decreases` fails
    let missing_dec = compile_err(
        "missing_dec",
        r#"
#[total]
fn sum_down(n: Int) -> Int {
    if n <= 0 { return 0; }
    return n + sum_down(n - 1);
}
#[puzzle]
export fn main_p(n: Int) -> Int { return sum_down(n); }
"#,
    );
    assert!(missing_dec.contains("decreases"), "got: {missing_dec}");

    // 4. Non-decreasing recursive `#[total]` fn fails Z3 termination check
    let non_dec = compile_err(
        "non_dec",
        r#"
#[total]
fn loop_forever(n: Int) -> Int
  decreases { n } {
    if n <= 0 { return 0; }
    return loop_forever(n);
}
#[puzzle]
export fn main_p(n: Int) -> Int { return loop_forever(n); }
"#,
    );
    assert!(non_dec.contains("decreases_strict"), "got: {non_dec}");

    // 5. Valid `#![total]` module with `decreases`, safe division, safe slice, and `#[partial]` opt-out
    let clean_total = compile_ok(
        "clean_total",
        r#"
#![total]

fn sum_down(n: Int) -> Int
  requires { n >= 0 }
  decreases { n } {
    if n == 0 {
        return 0;
    }
    return n + sum_down(n - 1);
}

#[puzzle]
export fn clean_total(#[curried] h: Bytes32, denom: Int) -> Bytes
  requires { denom > 0 } {
    let _q = sum_down(4) / denom;
    return h[0..16];
}
"#,
    );
    assert_eq!(clean_total.translation_receipt.verdict_tier, "verified_clean");
    assert!(clean_total.translation_receipt.axioms.is_empty());

    // `#![total]` with explicit `#[partial]` helper records trust axiom -> `verified_with_axioms`!
    let with_partial_axiom = compile_ok(
        "partial_opt_out",
        r#"
#![total]

#[partial]
fn legacy_div(a: Int, b: Int) -> Int {
    return a / b;
}

#[puzzle]
export fn partial_opt_out(a: Int) -> Int {
    return legacy_div(a, 2);
}
"#,
    );
    assert_eq!(
        with_partial_axiom.translation_receipt.verdict_tier,
        "verified_with_axioms"
    );
    assert!(with_partial_axiom
        .translation_receipt
        .axioms
        .contains(&"totality:partial_opt_out(legacy_div)".to_string()));
}

#[test]
fn blue_v001_lint_warns_on_unverified_division_and_clears_under_total() {
    let unverified_m = Parser::parse_source(
        r#"
#[puzzle]
export fn unverified(a: Int, b: Int) -> Int {
    return a / b;
}
"#,
    )
    .unwrap();
    let diags = lint_module(&unverified_m);
    assert!(
        diags.iter().any(|d| d.code == "BLUE-V001"),
        "expected BLUE-V001 lint on unannotated dynamic division, got: {diags:?}"
    );

    let verified_m = Parser::parse_source(
        r#"
#[total]
#[puzzle]
export fn verified(a: Int, b: Int) -> Int
  requires { b != 0 } {
    return a / b;
}
"#,
    )
    .unwrap();
    let clean_diags = lint_module(&verified_m);
    assert!(
        !clean_diags.iter().any(|d| d.code == "BLUE-V001"),
        "#[total] must silence BLUE-V001 once verified, got: {clean_diags:?}"
    );
}

#[test]
fn symbolic_max_cost_bounds_crypto_ops_loops_and_hf2_targets() {
    // 1. Small bytecode (< 40 B -> < 480,000 byte cost) calling `secp256r1_verify` (1,850,000 exec cost)
    //    must fail `#[max_cost(1_000_000)]`!
    let r1_over_budget = compile_err(
        "r1_over_budget",
        r#"
#[max_cost(1_000_000)]
#[puzzle]
export fn r1_over_budget(pk: Bytes, msg: Bytes32, sig: Bytes) -> Int {
    secp256r1_verify(pk, msg, sig);
    return 1;
}
"#,
    );
    assert!(
        r1_over_budget.contains("#[max_cost(1000000)] violated"),
        "got: {r1_over_budget}"
    );

    // 2. `requires`-bounded `for..fold` scales symbolic cost proportionally to upper bound
    let loop_src_10 = r#"
#[total]
#[puzzle]
export fn bounded_fold(items: List<Int>) -> Int
  requires { items.length <= 10 } {
    return for x in items fold acc = 0 { acc + x };
}
"#;
    let loop_src_100 = r#"
#[total]
#[puzzle]
export fn bounded_fold(items: List<Int>) -> Int
  requires { items.length <= 100 } {
    return for x in items fold acc = 0 { acc + x };
}
"#;
    let cm_10 = compile_ok("bounded_10", loop_src_10);
    let cm_100 = compile_ok("bounded_100", loop_src_100);
    assert!(
        cm_100.symbolic_max_cost > cm_10.symbolic_max_cost + 40_000,
        "100-trip loop cost ({}) must exceed 10-trip loop cost ({})",
        cm_100.symbolic_max_cost,
        cm_10.symbolic_max_cost
    );

    // 3. `--target hf2` lowers `tree_hash` symbolic cost vs `--target mainnet`
    let th_src = r#"
#[puzzle]
export fn hash_tree(tree: Any) -> Bytes32 {
    return tree_hash(tree);
}
"#;
    let mainnet_cm = compile_for_target("hash_tree", th_src, ClvmTarget::Mainnet).unwrap();
    let hf2_cm = compile_for_target("hash_tree", th_src, ClvmTarget::Hf2).unwrap();
    assert!(
        hf2_cm.symbolic_max_cost < mainnet_cm.symbolic_max_cost,
        "HF2 native sha256tree cost ({}) must be strictly smaller than Mainnet combinator cost ({})",
        hf2_cm.symbolic_max_cost,
        mainnet_cm.symbolic_max_cost
    );
}
