//! Blue v0.13.0 acceptance tests: closures, bigint literals, BLS operators, native `%`,
//! the hard fork 2 target, the shared builtin registry, and behavioral parity of the Blue
//! standard wallet puzzle with the official `p2_delegated_puzzle_or_hidden_puzzle`.

use blue_clvm::{execute_puzzle, op, set_active_target, ClvmExpr, ClvmTarget};
use blue_egraph::OptConfig;
use blue_hir::{compile_module, CompiledModule};
use blue_syntax::{BuiltinAvailability, Parser, BUILTINS};

fn compile(name: &str, src: &str) -> Result<CompiledModule, String> {
    let ast = Parser::parse_source(src)?;
    compile_module(name, &ast, OptConfig::default())
}

fn compile_for(name: &str, src: &str, target: ClvmTarget) -> Result<CompiledModule, String> {
    set_active_target(target);
    let res = compile(name, src);
    set_active_target(ClvmTarget::Mainnet);
    res
}

fn list(items: Vec<ClvmExpr>) -> ClvmExpr {
    ClvmExpr::list(items)
}

fn run(puzzle: &ClvmExpr, solution: &ClvmExpr) -> Result<ClvmExpr, String> {
    execute_puzzle(puzzle, solution, None).map(|m| m.output)
}

fn int(v: i128) -> ClvmExpr {
    ClvmExpr::int(v)
}

// ---------------------------------------------------------------------------------------------
// Closures
// ---------------------------------------------------------------------------------------------

#[test]
fn direct_closure_call_is_inlined_and_uses_its_own_parameter() {
    let cm = compile(
        "clos",
        "#[puzzle]\nexport fn clos(x: Int, y: Int) -> Int {\n    let add_x = fn(a: Int) => a + x;\n    return add_x(y) * 2;\n}",
    )
    .unwrap();
    // Inlined: no closure program is built at runtime.
    assert!(cm.puzzle_bytes < 24, "expected inlined closure, got {} B", cm.puzzle_bytes);
    assert_eq!(run(&cm.clvm_expr, &list(vec![int(3), int(5)])).unwrap(), int(16));
}

#[test]
fn shadowing_parameter_never_reads_the_outer_variable() {
    // Before v0.13.0 the parser dropped lambda parameters, so `x` here silently meant the outer `x`.
    let cm = compile(
        "shadow",
        "#[puzzle]\nexport fn shadow(x: Int, y: Int) -> Int {\n    let add100 = fn(x: Int) => x + 100;\n    return add100(y);\n}",
    )
    .unwrap();
    assert_eq!(run(&cm.clvm_expr, &list(vec![int(1), int(5)])).unwrap(), int(105));
}

#[test]
fn escaping_closures_capture_by_curry_and_run_as_programs() {
    let cm = compile(
        "hof",
        "fn apply(f: fn(a: Int) -> Int, v: Int) -> Int {\n    return f(v);\n}\n#[puzzle]\nexport fn hof(x: Int, y: Int) -> Int {\n    return apply(fn(a: Int) => a * x + 1, y) + apply(fn(b: Int) => b - x, y);\n}",
    )
    .unwrap();
    // (5 * 3 + 1) + (5 - 3)
    assert_eq!(run(&cm.clvm_expr, &list(vec![int(3), int(5)])).unwrap(), int(18));
}

#[test]
fn non_capturing_closure_is_a_quoted_program() {
    let cm = compile(
        "prog",
        "#[puzzle]\nexport fn prog(v: Int) -> Any {\n    return fn(a: Int) => a + 1;\n}",
    )
    .unwrap();
    let program = run(&cm.clvm_expr, &list(vec![int(0)])).unwrap();
    assert_eq!(run(&program, &list(vec![int(41)])).unwrap(), int(42));
}

#[test]
fn closures_cannot_capture_linear_capabilities() {
    let err = compile(
        "lin",
        "#[puzzle]\nexport fn lin(lineage: SingletonLineage, ph: Bytes32) -> Any\n  needs { Ledger.CreateCoin } {\n    let f = fn(a: Int) -> Any { consume(lineage, advance, ph); a };\n    return f;\n}",
    )
    .unwrap_err();
    assert!(err.contains("LinearCaptureError"), "{err}");
}

// ---------------------------------------------------------------------------------------------
// Literals and arithmetic
// ---------------------------------------------------------------------------------------------

const BLS_R_DEC: &str =
    "52435875175126190479447740508185965837690552500527637822603658699938581184513";
const BLS_R_HEX: &str = "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001";

#[test]
fn bigint_literals_compile_to_exact_clvm_atoms() {
    let cm = compile(
        "big",
        &format!("const R: Int = {BLS_R_DEC};\n#[puzzle]\nexport fn big(x: Int) -> Int {{\n    return x % R;\n}}"),
    )
    .unwrap();
    let r = hex::decode(BLS_R_HEX).unwrap();
    let mut r_plus_5 = r.clone();
    *r_plus_5.last_mut().unwrap() += 5;
    let out = run(&cm.clvm_expr, &list(vec![ClvmExpr::Atom(r_plus_5)])).unwrap();
    assert_eq!(out, int(5));
    // Negative bigint literal round-trips through the two's-complement encoder.
    let neg = compile(
        "negbig",
        &format!("#[puzzle]\nexport fn negbig(x: Int) -> Int {{\n    return x + -{BLS_R_DEC};\n}}"),
    )
    .unwrap();
    assert_eq!(
        run(&neg.clvm_expr, &list(vec![ClvmExpr::Atom(r)])).unwrap(),
        ClvmExpr::nil()
    );
}

#[test]
fn modulus_uses_the_native_opcode_with_floor_semantics() {
    let cm = compile("modop", "#[puzzle]\nexport fn modop(x: Int, y: Int) -> Int {\n    return x % y;\n}").unwrap();
    assert_eq!(cm.clvm_hex, "ff3dff02ff0580");
    assert_eq!(run(&cm.clvm_expr, &list(vec![int(-7), int(2)])).unwrap(), int(1));
    assert_eq!(run(&cm.clvm_expr, &list(vec![int(7), int(-2)])).unwrap(), int(-1));
}

#[test]
fn constant_folding_matches_clvm_floor_division() {
    let cm = compile(
        "folding",
        "#[puzzle]\nexport fn folding(x: Int) -> (Int, Int) {\n    return (-7 / 2, 7 % -2);\n}",
    )
    .unwrap();
    let out = run(&cm.clvm_expr, &list(vec![int(0)])).unwrap();
    assert_eq!(out, ClvmExpr::pair(int(-4), int(-1)));
}

// ---------------------------------------------------------------------------------------------
// BLS operators
// ---------------------------------------------------------------------------------------------

fn g1_for_exp(e: i128) -> ClvmExpr {
    run(
        &ClvmExpr::call_op(op::PUBKEY_FOR_EXP, [ClvmExpr::quote(int(e))]),
        &ClvmExpr::nil(),
    )
    .unwrap()
}

#[test]
fn bls_point_arithmetic_and_operator_overloading() {
    let cm = compile(
        "bls",
        "#[puzzle]\nexport fn bls(a: PublicKey, b: PublicKey) -> (PublicKey, PublicKey) {\n    return (a + b - b, g1_multiply(a, 3) + -a);\n}",
    )
    .unwrap();
    let a = g1_for_exp(5);
    let b = g1_for_exp(9);
    let out = run(&cm.clvm_expr, &list(vec![a.clone(), b])).unwrap();
    assert_eq!(out, ClvmExpr::pair(a.clone(), g1_for_exp(10)));
}

#[test]
fn invalid_public_key_literals_are_rejected_at_compile_time() {
    let bad = format!("0x{}", "01".repeat(48));
    let err = compile(
        "badpk",
        &format!("const K: PublicKey = {bad};\n#[puzzle]\nexport fn badpk(x: Int) -> PublicKey {{\n    return K;\n}}"),
    )
    .unwrap_err();
    assert!(err.contains("not a valid PublicKey"), "{err}");
    let short = compile(
        "shortpk",
        "#[puzzle]\nexport fn shortpk(x: Int) -> PublicKey {\n    return 0x0102030405060708 as PublicKey;\n}",
    )
    .unwrap_err();
    assert!(short.contains("exactly 48 bytes"), "{short}");
}

// ---------------------------------------------------------------------------------------------
// Hard fork 2 target
// ---------------------------------------------------------------------------------------------

#[test]
fn hf2_target_uses_native_sha256tree_and_gates_hf2_builtins() {
    let src = "#[puzzle]\nexport fn th(v: Any) -> Bytes32 {\n    return tree_hash(v);\n}";
    let mainnet = compile_for("th", src, ClvmTarget::Mainnet).unwrap();
    let hf2 = compile_for("th", src, ClvmTarget::Hf2).unwrap();
    assert_eq!(hf2.clvm_hex, "ff3fff0280");
    assert!(mainnet.puzzle_bytes > hf2.puzzle_bytes * 4);

    // Same result on both targets for a nested value.
    let v = list(vec![int(1), list(vec![ClvmExpr::Atom(b"chia".to_vec()), int(300)])]);
    let expected = ClvmExpr::Atom(v.sha256tree().to_vec());
    assert_eq!(run(&mainnet.clvm_expr, &list(vec![v.clone()])).unwrap(), expected);
    set_active_target(ClvmTarget::Hf2);
    let hf2_out = run(&hf2.clvm_expr, &list(vec![v]));
    set_active_target(ClvmTarget::Mainnet);
    assert_eq!(hf2_out.unwrap(), expected);
    // Mainnet mempool rules reject the HF2 opcode.
    assert!(run(&hf2.clvm_expr, &list(vec![int(1)])).is_err());

    for (name, body) in [
        ("mp", "return modpow(x, 3, 7);"),
        ("kk", "return keccak256(x as Bytes);"),
    ] {
        let src = format!("#[puzzle]\nexport fn {name}(x: Int) -> Any {{\n    {body}\n}}");
        let err = compile_for(name, &src, ClvmTarget::Mainnet).unwrap_err();
        assert!(err.contains("--target hf2"), "{err}");
        compile_for(name, &src, ClvmTarget::Hf2).unwrap();
    }
}

// ---------------------------------------------------------------------------------------------
// Shared builtin registry (LSP completions == compiler)
// ---------------------------------------------------------------------------------------------

fn sample_arg(param: &str) -> &'static str {
    let ty = param.split(':').nth(1).unwrap_or("Any").trim();
    if ty.starts_with("PublicKey") {
        "g1"
    } else if ty.starts_with("Signature") {
        "g2"
    } else if ty.starts_with("Int") {
        "n"
    } else if ty.starts_with("List") {
        "[b]"
    } else {
        "b"
    }
}

#[test]
fn every_registry_builtin_compiles() {
    for spec in BUILTINS {
        let args: Vec<&str> = spec
            .params
            .iter()
            .take(spec.min_args)
            .map(|p| sample_arg(p))
            .collect();
        let src = format!(
            "#[puzzle]\nexport fn reg(g1: PublicKey, g2: Signature, n: Int, b: Bytes32, hashes: List<Bytes32>) -> Any {{\n    return {}({});\n}}",
            spec.name,
            args.join(", ")
        );
        let target = match spec.availability {
            BuiltinAvailability::Mainnet => ClvmTarget::Mainnet,
            BuiltinAvailability::Hf2Only => ClvmTarget::Hf2,
        };
        compile_for("reg", &src, target)
            .unwrap_or_else(|e| panic!("registry builtin '{}' failed to compile: {e}", spec.name));
    }
}

// ---------------------------------------------------------------------------------------------
// Standard wallet puzzle parity (p2_delegated_puzzle_or_hidden_puzzle)
// ---------------------------------------------------------------------------------------------

const P2_BLUE: &str = include_str!("../../../examples/standard/p2_delegated_puzzle_or_hidden_puzzle.blue");
const P2_OFFICIAL_HEX: &str =
    include_str!("../../../examples/standard/p2_delegated_puzzle_or_hidden_puzzle.clsp.hex");

fn synthetic_key(original: &ClvmExpr, hidden_puzzle: &ClvmExpr) -> ClvmExpr {
    let th = ClvmExpr::Atom(hidden_puzzle.sha256tree().to_vec());
    let prog = ClvmExpr::call_op(
        op::POINT_ADD,
        [
            ClvmExpr::quote(original.clone()),
            ClvmExpr::call_op(
                op::PUBKEY_FOR_EXP,
                [ClvmExpr::call_op(
                    op::SHA256,
                    [ClvmExpr::quote(original.clone()), ClvmExpr::quote(th)],
                )],
            ),
        ],
    );
    run(&prog, &ClvmExpr::nil()).unwrap()
}

#[test]
fn standard_wallet_port_matches_the_official_puzzle() {
    let official = ClvmExpr::from_hex(P2_OFFICIAL_HEX).unwrap();
    let blue = compile("p2_delegated_puzzle_or_hidden_puzzle", P2_BLUE).unwrap();
    assert!(blue.puzzle_bytes < official.serialized_len());

    let pk42 = g1_for_exp(42);
    let pk43 = g1_for_exp(43);
    // Hidden puzzle (q . ((52 1))): reserve a 1-mojo fee.
    let hidden = ClvmExpr::quote(list(vec![list(vec![int(52), int(1)])]));
    let syn_hidden = synthetic_key(&pk42, &hidden);
    let syn_plain = g1_for_exp(7);
    let create = |amt: i128| list(vec![int(51), ClvmExpr::Atom(vec![0xab; 32]), int(amt)]);
    let conds = list(vec![create(1), create(1_000_000)]);

    // (synthetic key, solution, expect success)
    let vectors: Vec<(ClvmExpr, ClvmExpr, bool)> = vec![
        // Delegated spend, quoted delegated puzzle.
        (syn_plain.clone(), list(vec![ClvmExpr::nil(), ClvmExpr::quote(conds.clone()), ClvmExpr::nil()]), true),
        // Delegated spend, identity delegated puzzle `1` with conditions in the solution.
        (syn_plain.clone(), list(vec![ClvmExpr::nil(), int(1), conds.clone()]), true),
        // Delegated spend with no conditions.
        (syn_plain.clone(), list(vec![ClvmExpr::nil(), int(1), ClvmExpr::nil()]), true),
        // Delegated spend using the hidden-key synthetic key (still valid: just signs).
        (syn_hidden.clone(), list(vec![ClvmExpr::nil(), ClvmExpr::quote(conds.clone()), ClvmExpr::nil()]), true),
        // Correct hidden-puzzle reveal.
        (syn_hidden.clone(), list(vec![pk42.clone(), hidden.clone(), ClvmExpr::nil()]), true),
        // Wrong hidden puzzle.
        (syn_hidden.clone(), list(vec![pk42.clone(), int(1), ClvmExpr::nil()]), false),
        // Wrong original key.
        (syn_hidden.clone(), list(vec![pk43.clone(), hidden.clone(), ClvmExpr::nil()]), false),
        // Original key that is not a valid G1 point.
        (syn_hidden.clone(), list(vec![ClvmExpr::Atom(vec![0x01; 48]), hidden.clone(), ClvmExpr::nil()]), false),
        // Hidden reveal against an unrelated synthetic key.
        (syn_plain.clone(), list(vec![pk42.clone(), hidden.clone(), ClvmExpr::nil()]), false),
    ];

    for (i, (syn, solution, should_pass)) in vectors.into_iter().enumerate() {
        let off_puz = official.curry(std::slice::from_ref(&syn));
        let blue_puz = blue.clvm_expr.curry(&[syn]);
        let off_res = run(&off_puz, &solution);
        let blue_res = run(&blue_puz, &solution);
        assert_eq!(off_res.is_ok(), should_pass, "vector {i}: official outcome {off_res:?}");
        assert_eq!(blue_res.is_ok(), should_pass, "vector {i}: Blue outcome {blue_res:?}");
        if let (Ok(a), Ok(b)) = (off_res, blue_res) {
            assert_eq!(a, b, "vector {i}: outputs differ");
        }
    }
}
