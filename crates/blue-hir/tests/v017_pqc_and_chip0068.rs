//! Acceptance & Consensus Verification Suite for `Blue v0.17.0`:
//! 1. `CHIP-0068` (`opcode 37` `verify`) consensus rules, canonical `u64` cost checks,
//!    mempool `NO_UNKNOWN_OPS` vs. soft-fork forward compatibility, and Time-Warp causal tracing.
//! 2. Contextual parser disambiguation (`verify theorem(...) { ... }` vs. expression `verify(cost, ...)` / `clvm_verify(...)`),
//!    Z3 `#![total]` `500 <= cost <= u64::MAX` obligations, `#[max_cost(N)]` symbolic cost bounds, and Chialisp `(verify ...)` migration.
//! 3. Built-in `import std::pqc::*;` (`SHRINCS` stateful `FXMSS/WOTS+C` + `precommit_spend_hash`) live execution on `clvmr 0.22.0`,
//!    `examples/pqc/pqc_hybrid_precommit_vault.blue` Z3 verification & end-to-end 2-phase spend execution,
//!    `.abi.json` `quantum_posture` + `.driver.rs` / `.driver.ts` `SHRINCS` codegen, and `blue lint --pqc` / `#![pqc_strict]` (`BLUE-PQC001..003`).

use blue_clvm::{
    execute_puzzle, execute_puzzle_with_target_and_flags, op, set_active_target, sha256_atom,
    shrincs, trace_puzzle_execution, ClvmExpr, ClvmFlags, ClvmTarget,
};
use blue_codegen::{generate_chip0043_abi, generate_rust_driver, generate_ts_driver};
use blue_egraph::OptConfig;
use blue_fmt::check_formatted;
use blue_hir::{compile_module, load_module_with_imports};
use blue_lint::{lint_module, lint_module_with_options};
use blue_syntax::Parser;
use sha2::{Digest, Sha256};
use std::path::PathBuf;

fn compile_for_target(name: &str, src: &str, target: ClvmTarget) -> Result<blue_hir::CompiledModule, String> {
    set_active_target(target);
    let ast = Parser::parse_source(src)?;
    let cfg = OptConfig {
        target,
        ..OptConfig::default()
    };
    let res = compile_module(name, &ast, cfg);
    set_active_target(ClvmTarget::Mainnet);
    res
}

#[test]
fn chip0068_opcode_37_consensus_and_mempool_vectors() {
    let preimage = b"chip-0068-leaf-verify";
    let digest = Sha256::digest(preimage).to_vec();

    // 1. Valid `(verify 500 "sha256" preimage digest)` on HF2 returns `nil` (`()`) and charges >= 500 cost.
    let valid_prog = ClvmExpr::call_op(
        op::VERIFY,
        [
            ClvmExpr::quote(ClvmExpr::int(500)),
            ClvmExpr::quote(ClvmExpr::Atom(b"sha256".to_vec())),
            ClvmExpr::quote(ClvmExpr::Atom(preimage.to_vec())),
            ClvmExpr::quote(ClvmExpr::Atom(digest.clone())),
        ],
    );
    assert_eq!(
        valid_prog.disassemble(),
        format!(
            "(verify (q . 500) (q . {}) (q . 0x{}) (q . 0x{}))",
            blue_clvm::decode_clvm_int(b"sha256"),
            hex::encode(preimage),
            hex::encode(&digest)
        )
    );

    // Must fail on Mainnet (`NO_UNKNOWN_OPS` pre-activation)
    assert!(
        execute_puzzle_with_target_and_flags(
            &valid_prog,
            &ClvmExpr::nil(),
            None,
            ClvmTarget::Mainnet,
            ClvmTarget::Mainnet.flags(),
            10_000_000,
        )
        .is_err(),
        "opcode 37 must be rejected on mainnet target"
    );

    // Succeeds on HF2 and charges declared cost + VM overhead
    let metrics = execute_puzzle_with_target_and_flags(
        &valid_prog,
        &ClvmExpr::nil(),
        None,
        ClvmTarget::Hf2,
        ClvmTarget::Hf2.flags(),
        10_000_000,
    )
    .expect("valid HF2 verify sha256");
    assert_eq!(metrics.output, ClvmExpr::nil());
    assert!(metrics.exec_cost >= 500);

    // 2. Cost below MIN_COST (499) must fault
    let sub_min_prog = ClvmExpr::call_op(
        op::VERIFY,
        [
            ClvmExpr::quote(ClvmExpr::int(499)),
            ClvmExpr::quote(ClvmExpr::Atom(b"sha256".to_vec())),
            ClvmExpr::quote(ClvmExpr::Atom(preimage.to_vec())),
            ClvmExpr::quote(ClvmExpr::Atom(digest.clone())),
        ],
    );
    assert!(execute_puzzle_with_target_and_flags(
        &sub_min_prog,
        &ClvmExpr::nil(),
        None,
        ClvmTarget::Hf2,
        ClvmTarget::Hf2.flags(),
        10_000_000,
    )
    .is_err());

    // 3. Negative cost, non-canonical leading-zero cost (`0x00, 0x02, 0x00`), > u64::MAX cost, and pair cost must fault
    for bad_cost_atom in [
        ClvmExpr::int(-500),
        ClvmExpr::Atom(vec![0x00]),
        ClvmExpr::Atom(vec![0x00, 0x02, 0x00]),
        ClvmExpr::Atom(vec![0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
        ClvmExpr::pair(ClvmExpr::int(500), ClvmExpr::nil()),
    ] {
        let bad_prog = ClvmExpr::call_op(
            op::VERIFY,
            [
                ClvmExpr::quote(bad_cost_atom),
                ClvmExpr::quote(ClvmExpr::Atom(b"sha256".to_vec())),
                ClvmExpr::quote(ClvmExpr::Atom(preimage.to_vec())),
                ClvmExpr::quote(ClvmExpr::Atom(digest.clone())),
            ],
        );
        assert!(
            execute_puzzle_with_target_and_flags(
                &bad_prog,
                &ClvmExpr::nil(),
                None,
                ClvmTarget::Hf2,
                ClvmTarget::Hf2.flags(),
                10_000_000,
            )
            .is_err(),
            "malformed CHIP-0068 cost atom must fault"
        );
    }

    // 4. Pair `index` must fault; unknown atom `index` faults in MEMPOOL (`NO_UNKNOWN_OPS`) but succeeds in consensus soft-fork mode!
    let pair_idx_prog = ClvmExpr::call_op(
        op::VERIFY,
        [
            ClvmExpr::quote(ClvmExpr::int(750)),
            ClvmExpr::quote(ClvmExpr::pair(ClvmExpr::int(1), ClvmExpr::int(2))),
        ],
    );
    assert!(execute_puzzle_with_target_and_flags(
        &pair_idx_prog,
        &ClvmExpr::nil(),
        None,
        ClvmTarget::Hf2,
        ClvmFlags::empty(),
        10_000_000,
    )
    .is_err());

    let future_idx_prog = ClvmExpr::call_op(
        op::VERIFY,
        [
            ClvmExpr::quote(ClvmExpr::int(750)),
            ClvmExpr::quote(ClvmExpr::Atom(b"future_zk_stark_v1".to_vec())),
            ClvmExpr::quote(ClvmExpr::pair(ClvmExpr::int(10), ClvmExpr::int(20))),
        ],
    );
    assert!(
        execute_puzzle_with_target_and_flags(
            &future_idx_prog,
            &ClvmExpr::nil(),
            None,
            ClvmTarget::Hf2,
            ClvmTarget::Hf2.flags(), // includes NO_UNKNOWN_OPS
            10_000_000,
        )
        .is_err(),
        "unknown index must fail in mempool NO_UNKNOWN_OPS mode"
    );
    let consensus_ok = execute_puzzle_with_target_and_flags(
        &future_idx_prog,
        &ClvmExpr::nil(),
        None,
        ClvmTarget::Hf2,
        ClvmFlags::empty(), // consensus soft-fork forward-compat mode
        10_000_000,
    )
    .expect("unknown index succeeds as charged no-op in consensus mode");
    assert_eq!(consensus_ok.output, ClvmExpr::nil());
    assert!(consensus_ok.exec_cost >= 750);

    // 5. Budget exceeded (`cost > max_cost`) faults
    assert!(execute_puzzle_with_target_and_flags(
        &valid_prog,
        &ClvmExpr::nil(),
        None,
        ClvmTarget::Hf2,
        ClvmTarget::Hf2.flags(),
        400,
    )
    .is_err());
}

#[test]
fn chip0068_contextual_verify_syntax_z3_totality_max_cost_and_migration() {
    // Coexistence of top-level 0-byte Z3 `verify` theorem AND expression-level `verify(...)` + `clvm_verify(...)`!
    let src = r#"#![total]

verify cost_floor_lemma(base: Int) {
    assume base >= 500 && base <= 10000;
    assert base + 250 >= 750;
}

#[puzzle]
#[max_cost(2000000)]
export fn hf2_pqc_guard(
    #[curried] shrincs_pk: Bytes48,
    #[curried] expected_hash: Bytes32,
    preimage: Bytes,
    msg_hash: Bytes32,
    shrincs_sig: Bytes,
) needs { Coin.AssertCoinId } {
    verify(650, "sha256", preimage, expected_hash);
    clvm_verify(45000, "shrincs", shrincs_pk, msg_hash, shrincs_sig);
    emit AssertMyCoinId { coin_id: msg_hash };
}
"#;

    // Must reject on Mainnet target because `clvm_verify` is `Hf2Only`
    let mainnet_err = compile_for_target("hf2_pqc_guard", src, ClvmTarget::Mainnet).unwrap_err();
    assert!(mainnet_err.contains("--target hf2"));

    // Compiles, proves Z3 `#![total]` + `#[max_cost]` + relational translation validation on HF2!
    let cm = compile_for_target("hf2_pqc_guard", src, ClvmTarget::Hf2)
        .expect("compile HF2 puzzle with contextual verify(...) and clvm_verify(...)");
    assert_eq!(cm.quantum_posture, "pqc_hash_only");
    assert!(cm.uses_shrincs);
    assert!(cm.symbolic_max_cost >= 45_650);

    // Execute live on HF2 `BlueChiaDialect` + Time-Warp tracer with a real stateful SHRINCS signature!
    let seed = [0x77u8; 32];
    let msg = [0x33u8; 32];
    let (pk48, sig_bytes) = shrincs::sign_stateful(&seed, 3, 2, &msg).expect("sign stateful");
    let preimage = b"hf2-preimage";
    let expected = Sha256::digest(preimage).to_vec();

    let curried = cm.clvm_expr.curry(&[
        ClvmExpr::Atom(pk48.to_vec()),
        ClvmExpr::Atom(expected),
    ]);
    let sol = ClvmExpr::list([
        ClvmExpr::Atom(preimage.to_vec()),
        ClvmExpr::Atom(msg.to_vec()),
        ClvmExpr::Atom(sig_bytes),
    ]);

    set_active_target(ClvmTarget::Hf2);
    let trace = trace_puzzle_execution(&curried, &sol, Some(cm.puzzle_bytes), 256)
        .expect("trace HF2 opcode 37 puzzle");
    set_active_target(ClvmTarget::Mainnet);

    assert!(
        trace.opcode_histogram.contains_key("verify"),
        "Time-Warp trace must record `verify` (opcode 37) steps"
    );
    assert_eq!(trace.opcode_histogram["verify"].count, 2);
    assert_eq!(trace.emitted_conditions.len(), 1);
    assert_eq!(trace.emitted_conditions[0].condition_name, "ASSERT_MY_COIN_ID");

    // `#![total]` must REJECT `clvm_verify` when `cost` can be < 500!
    let bad_total_src = r#"#![total]
#[puzzle]
export fn bad_cost(cost: Int, preimage: Bytes, expected: Bytes32) -> Any {
    clvm_verify(cost, "sha256", preimage, expected);
    return nil;
}
"#;
    let total_err = compile_for_target("bad_cost", bad_total_src, ClvmTarget::Hf2).unwrap_err();
    assert!(total_err.contains("chip0068_verify_cost_in_u64_range"));
}

#[test]
fn std_pqc_vault_compiles_verifies_executes_and_passes_strict_pqc_lints() {
    let vault_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/pqc/pqc_hybrid_precommit_vault.blue");
    let raw_src = std::fs::read_to_string(&vault_path).expect("read pqc_hybrid_precommit_vault.blue");
    assert!(
        check_formatted(&raw_src).expect("check formatting"),
        "pqc_hybrid_precommit_vault.blue must be canonically formatted (`blue fmt --check`)"
    );

    // Parse directly (WASM / LSP path with `import std::pqc::*;` resolved purely in-memory!)
    let ast = Parser::parse_source(&raw_src).expect("parse vault");
    assert!(ast.is_total);
    assert!(ast.is_pqc_strict);

    let diags = lint_module(&ast);
    assert!(
        diags.is_empty(),
        "pqc_hybrid_precommit_vault.blue must pass `#![pqc_strict]` with 0 warnings, got: {diags:?}"
    );

    let loaded = load_module_with_imports(&vault_path).expect("load_module_with_imports");
    let cm = compile_module("pqc_hybrid_precommit_vault", &loaded, OptConfig::default())
        .expect("compile & Z3-verify pqc_hybrid_precommit_vault");

    assert_eq!(cm.quantum_posture, "pqc_hybrid");
    assert!(cm.uses_shrincs);
    assert!(cm.translation_receipt.verified);
    assert!(
        cm.z3_outcomes.len() >= 100,
        "expected >= 100 Z3 obligations on pqc_hybrid_precommit_vault + std::pqc, got {}",
        cm.z3_outcomes.len()
    );
    assert!(
        cm.z3_outcomes
            .iter()
            .all(|o| matches!(o, blue_verify::VerifyOutcome::Proven { .. })),
        "every Z3 obligation in pqc_hybrid_precommit_vault must be Proven: {:?}",
        cm.z3_outcomes
    );
    assert!(
        cm.curried_preconditions
            .iter()
            .any(|c| c.contains("delay_blocks >= 6")),
        "curried delay_blocks precondition must lower to 0 on-chain bytes and export to ABI"
    );

    // Verify `.abi.json`, `.driver.rs`, and `.driver.ts` include `quantum_posture` and `SHRINCS` off-chain helpers
    let abi_json = generate_chip0043_abi(&cm).expect("generate ABI JSON");
    assert!(abi_json.contains("\"quantum_posture\": \"pqc_hybrid\""));
    let rs_driver = generate_rust_driver(&cm);
    assert!(rs_driver.contains("pub const QUANTUM_POSTURE: &str = \"pqc_hybrid\";"));
    assert!(rs_driver.contains("pub mod shrincs"));
    let ts_driver = generate_ts_driver(&cm);
    assert!(ts_driver.contains("export const QUANTUM_POSTURE = \"pqc_hybrid\" as const;"));
    assert!(ts_driver.contains("export function shrincsSignStateful("));

    // Execute end-to-end 2-Phase Spend (Stage Precommit -> Finalize Timelocked Withdrawal) on `clvmr 0.22.0`!
    let mod_hash_bytes = hex::decode(&cm.mod_hash).unwrap();
    // Valid BLS12-381 G1 generator point (48 bytes)
    let bls_g1 = hex::decode(
        "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb",
    )
    .unwrap();
    let master_seed_0 = [0x11u8; 32];
    let master_seed_1 = [0x22u8; 32];
    let shrincs_pk_0 = shrincs::derive_stateful_public_key(&master_seed_0, 3).unwrap();
    let shrincs_pk_1 = shrincs::derive_stateful_public_key(&master_seed_1, 3).unwrap();

    let recipient_ph = [0xabu8; 32];
    let payout: i128 = 750_000;
    let total_balance: i128 = 1_000_000;
    let salt = [0x5cu8; 32];
    let delay_blocks: i128 = 12;
    let zero_commit = [0u8; 32];

    // Compute `precommit_spend_hash(recipient_ph, payout, salt)` = `sha256("BLUE-PQC-PRECOMMIT-v1" || recipient_ph || tree_hash_atom(payout) || salt)`
    let payout_atom_hash = sha256_atom(&blue_clvm::encode_clvm_int(payout));
    let staged_commit: [u8; 32] = {
        let mut h = Sha256::new();
        h.update(b"BLUE-PQC-PRECOMMIT-v1");
        h.update(recipient_ph);
        h.update(payout_atom_hash);
        h.update(salt);
        h.finalize().into()
    };

    // Phase 1 (`mode == 1`): Stage `staged_commit` & rotate `shrincs_pk_0 -> shrincs_pk_1`
    let coin_id_1 = [0xd1u8; 32];
    let action_digest_1: [u8; 32] = {
        let mut h = Sha256::new();
        h.update(b"BLUE-PQC-VAULT-v1");
        h.update(coin_id_1);
        h.update(sha256_atom(&blue_clvm::encode_clvm_int(1)));
        h.update(staged_commit);
        h.update(sha256_atom(&blue_clvm::encode_clvm_int(0)));
        h.update(zero_commit);
        h.update(shrincs_pk_1);
        h.finalize().into()
    };
    let (_pk0_check, sig_1) =
        shrincs::sign_stateful(&master_seed_0, 3, 0, &action_digest_1).expect("sign phase 1");

    let curried_phase_1 = cm.clvm_expr.curry(&[
        ClvmExpr::Atom(mod_hash_bytes.clone()),
        ClvmExpr::Atom(bls_g1.clone()),
        ClvmExpr::Atom(shrincs_pk_0.to_vec()),
        ClvmExpr::int(delay_blocks),
        ClvmExpr::Atom(zero_commit.to_vec()),
    ]);
    let sol_phase_1 = ClvmExpr::list([
        ClvmExpr::int(1),
        ClvmExpr::Atom(coin_id_1.to_vec()),
        ClvmExpr::int(total_balance),
        ClvmExpr::Atom(staged_commit.to_vec()),
        ClvmExpr::int(0),
        ClvmExpr::Atom(zero_commit.to_vec()),
        ClvmExpr::Atom(shrincs_pk_1.to_vec()),
        ClvmExpr::Atom(sig_1),
    ]);
    let spend_1 =
        execute_puzzle(&curried_phase_1, &sol_phase_1, Some(cm.puzzle_bytes)).expect("Phase 1 spend");
    let dis_1 = ClvmExpr::quote(spend_1.output).disassemble();
    assert!(dis_1.contains("(51 "), "expected CREATE_COIN (51) in {dis_1}");

    // Phase 2 (`mode == 2`): Finalize Timelocked Withdrawal (`750_000` payout + `250_000` change)
    let coin_id_2 = [0xd2u8; 32];
    let action_digest_2: [u8; 32] = {
        let mut h = Sha256::new();
        h.update(b"BLUE-PQC-VAULT-v1");
        h.update(coin_id_2);
        h.update(sha256_atom(&blue_clvm::encode_clvm_int(2)));
        h.update(recipient_ph);
        h.update(payout_atom_hash);
        h.update(salt);
        h.update(shrincs_pk_0);
        h.finalize().into()
    };
    let (_pk1_check, sig_2) =
        shrincs::sign_stateful(&master_seed_1, 3, 1, &action_digest_2).expect("sign phase 2");

    let curried_phase_2 = cm.clvm_expr.curry(&[
        ClvmExpr::Atom(mod_hash_bytes),
        ClvmExpr::Atom(bls_g1),
        ClvmExpr::Atom(shrincs_pk_1.to_vec()),
        ClvmExpr::int(delay_blocks),
        ClvmExpr::Atom(staged_commit.to_vec()),
    ]);
    let sol_phase_2 = ClvmExpr::list([
        ClvmExpr::int(2),
        ClvmExpr::Atom(coin_id_2.to_vec()),
        ClvmExpr::int(total_balance),
        ClvmExpr::Atom(recipient_ph.to_vec()),
        ClvmExpr::int(payout),
        ClvmExpr::Atom(salt.to_vec()),
        ClvmExpr::Atom(shrincs_pk_0.to_vec()),
        ClvmExpr::Atom(sig_2.clone()),
    ]);
    let spend_2 =
        execute_puzzle(&curried_phase_2, &sol_phase_2, Some(cm.puzzle_bytes)).expect("Phase 2 spend");
    let dis_2 = ClvmExpr::quote(spend_2.output).disassemble();
    // Emits ASSERT_MY_COIN_ID (70), ASSERT_MY_AMOUNT (73), AGG_SIG_ME (50), ASSERT_HEIGHT_RELATIVE (82 12), and 2x CREATE_COIN (51)
    assert!(dis_2.contains("(82 12)"), "missing AssertHeightRelative 12 in {dis_2}");
    assert!(dis_2.contains("(50 "), "missing AggSigMe 50 in {dis_2}");
    assert!(dis_2.contains("(51 "), "missing CreateCoin 51 in {dis_2}");
    assert!(dis_2.contains("750000"), "missing 750000 payout in {dis_2}");
    assert!(dis_2.contains("250000"), "missing 250000 change in {dis_2}");

    // Tampering with `payout` (front-run attempt) must fail `PrecommitHashMismatch` / `SHRINCS`!
    let bad_sol_2 = ClvmExpr::list([
        ClvmExpr::int(2),
        ClvmExpr::Atom(coin_id_2.to_vec()),
        ClvmExpr::int(total_balance),
        ClvmExpr::Atom([0xeeu8; 32].to_vec()),
        ClvmExpr::int(payout),
        ClvmExpr::Atom(salt.to_vec()),
        ClvmExpr::Atom(shrincs_pk_0.to_vec()),
        ClvmExpr::Atom(sig_2),
    ]);
    assert!(execute_puzzle(&curried_phase_2, &bad_sol_2, Some(cm.puzzle_bytes)).is_err());
}

#[test]
fn pqc_linter_flags_pqc001_pqc002_and_pqc003_only_when_enabled() {
    let exposed_src = r#"
#[puzzle]
export fn exposed_r1_covenant(
    #[curried] passkey_pk: R1PublicKey,
    #[curried] self_ph: Bytes32,
    msg: Bytes32,
    sig: R1Signature,
    amt: Int,
) needs { Coin.AssertCoinId, Ledger.CreateCoin } {
    secp256r1_verify(passkey_pk, msg, sig);
    emit AssertMyCoinId { coin_id: msg };
    emit CreateCoin { puzzle_hash: self_ph, amount: amt, memos: nil };
}
"#;
    let ast = Parser::parse_source(exposed_src).unwrap();

    // Default `blue lint` (without `--pqc` or `#![pqc_strict]`) remains 0-warning clean!
    assert!(lint_module(&ast).is_empty());

    // Opt-in `--pqc` flags all 3 quantum exposure risks (`BLUE-PQC001`, `BLUE-PQC002`, `BLUE-PQC003`)!
    let pqc_diags = lint_module_with_options(&ast, None, true);
    let codes: Vec<&str> = pqc_diags.iter().map(|d| d.code).collect();
    assert!(codes.contains(&"BLUE-PQC001"), "expected BLUE-PQC001, got {codes:?}");
    assert!(codes.contains(&"BLUE-PQC002"), "expected BLUE-PQC002, got {codes:?}");
    assert!(codes.contains(&"BLUE-PQC003"), "expected BLUE-PQC003, got {codes:?}");
}
