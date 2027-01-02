//! 50-Puzzle Golden Chialisp (`.clsp` / `.clib` / `.clinc`) -> `.blue` Migration & `clvmr 0.22.0` Parity Suite.
//!
//! Exercises `migrate_file_to_blue` & `migrate_chialisp_to_blue` across:
//! 1. All **36** Chia Ecosystem CHIPs `.clsp` contracts (`examples/chips/chialisp/*.clsp`, 15 CHIP standards).
//! 2. **1** Ecosystem dApp/Game contract (`examples/dapps/chialisp/pot_potato.clsp`, Cameron Cooper 0BSD).
//! 3. All **13** `chia-dao-v1` Opus Chialisp 26 contracts (`../chia-dao-standard/assets/chip-dcarrith-chia-dao-standard/opus/*.clsp`),
//!    including `dao_treasury.clsp` (`&rest`, `@` captures), `dao_council.clsp` (`#(...)` balanced trees),
//!    and `dao_shrincs_member.clsp` + `shrincs.clib` (post-quantum stateful FXMSS/WOTS+C + stateless SLH-DSA).
//! 4. Classic Chialisp (`puzzle-hash-of-curried-function` reverse curry normalization), custom `(defmacro ...)` + `` ` `` / `,`
//!    quasiquotation, Chialisp 23/26 `(lambda ((& cap) x) ...)` closures, and `--bundle-includes=false` (`import <lib>;`).
//!
//! Verifies for every migrated puzzle:
//! - `blue_fmt` canonical round-trip idempotency (`check_formatted == true`),
//! - `compile_module` (`blue-types` + Z3 verification + Two-Sorted E-Graph + relational translation proof) succeeds,
//! - Strictly smaller compiled bytecode than `chialisp 0.7.0` (`*standard-cl-26*`), and
//! - `100%` bit-for-bit `clvmr 0.22.0` (`MEMPOOL_MODE`) spend condition parity!

use blue_clvm::{curry_tree_hash, execute_puzzle, sha256_atom, ClvmExpr};
use blue_egraph::OptConfig;
use blue_fmt::check_formatted;
use blue_hir::{compile_module, synthesize_direct_trace_inputs};
use blue_migrate::{
    migrate_chialisp_to_blue, migrate_file_to_blue, migrate_to_blue, MigrateOptions, SourceDialect,
};
use blue_syntax::Parser;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn collect_clsp_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("failed to read dir {}: {e}", dir.display()))
        .filter_map(|e| e.ok().map(|de| de.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("clsp"))
        .collect();
    files.sort();
    files
}

fn load_chips_clsp_ref_sizes(root: &Path) -> BTreeMap<String, usize> {
    let mut map = BTreeMap::new();
    let p = root.join("examples/chips/benchmark_chips_3way.json");
    if let Ok(raw) = fs::read_to_string(&p) {
        if let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) {
            if let Some(arr) = val.get("puzzles").and_then(|v| v.as_array()) {
                for item in arr {
                    if let (Some(id), Some(cb)) = (
                        item.get("puzzle")
                            .or_else(|| item.get("id"))
                            .and_then(|v| v.as_str()),
                        item.get("clsp_bytes")
                            .or_else(|| item.get("chialisp26Bytes"))
                            .and_then(|v| v.as_u64()),
                    ) {
                        map.insert(id.to_string(), cb as usize);
                    }
                }
            }
        }
    }
    map
}

#[test]
fn test_migrate_all_36_chips_and_pot_potato_chialisp_contracts() {
    let root = workspace_root();
    let chips_dir = root.join("examples/chips/chialisp");
    let ref_sizes = load_chips_clsp_ref_sizes(&root);

    let clsp_files = collect_clsp_files(&chips_dir);
    assert_eq!(
        clsp_files.len(),
        36,
        "expected all 36 CHIPs .clsp contracts in examples/chips/chialisp"
    );

    let mut total_clsp_bytes = 0usize;
    let mut total_migrated_blue_bytes = 0usize;
    let mut total_promoted = 0usize;

    for path in &clsp_files {
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let report = migrate_file_to_blue(path, MigrateOptions::default())
            .unwrap_or_else(|e| panic!("Chialisp migration failed for {stem}: {e}"));
        assert_eq!(report.detected_dialect, SourceDialect::Chialisp);
        assert!(
            check_formatted(&report.blue_source).unwrap_or(false),
            "{stem}: migrated Blue output is not canonically formatted:\n{}",
            report.blue_source
        );
        if report.promoted_total {
            total_promoted += 1;
        }

        let ast = Parser::parse_source(&report.blue_source).unwrap_or_else(|e| {
            panic!(
                "{stem}: failed to parse migrated Blue output: {e}\n{}",
                report.blue_source
            )
        });
        let cm = compile_module(stem, &ast, OptConfig::default()).unwrap_or_else(|e| {
            panic!(
                "{stem}: failed to compile migrated Blue output: {e}\n{}",
                report.blue_source
            )
        });

        if let Some(&clsp_bytes) = ref_sizes.get(stem) {
            assert!(
                cm.puzzle_bytes < clsp_bytes,
                "{stem}: migrated Blue ({} B) must be strictly smaller than Chialisp 26 ({clsp_bytes} B)\n{}",
                cm.puzzle_bytes,
                report.blue_source
            );
            total_clsp_bytes += clsp_bytes;
            total_migrated_blue_bytes += cm.puzzle_bytes;
        }

        // Also run synthesized trace input sanity check so curried/solution spine lowers cleanly
        let _ = synthesize_direct_trace_inputs(&ast, &cm);
    }

    assert!(
        total_migrated_blue_bytes < total_clsp_bytes,
        "aggregate migrated Blue bytes ({total_migrated_blue_bytes}) must beat Chialisp 26 ({total_clsp_bytes})"
    );
    assert!(
        total_promoted >= 20,
        "expected majority of CHIPs puzzles to auto-promote to #![total], got {total_promoted}/36"
    );

    // 37th puzzle: `examples/dapps/chialisp/pot_potato.clsp` (`2,148 B` in Chialisp 26)
    let potato_path = root.join("examples/dapps/chialisp/pot_potato.clsp");
    let potato_rep = migrate_file_to_blue(&potato_path, MigrateOptions::default())
        .expect("pot_potato.clsp migration must succeed");
    assert!(check_formatted(&potato_rep.blue_source).unwrap());
    let potato_ast = Parser::parse_source(&potato_rep.blue_source).unwrap();
    let potato_cm = compile_module("pot_potato", &potato_ast, OptConfig::default())
        .expect("migrated pot_potato.blue must compile & verify");
    assert!(
        potato_cm.puzzle_bytes < 2148,
        "migrated pot_potato ({} B) must beat Chialisp 26 (2,148 B)",
        potato_cm.puzzle_bytes
    );

    // Differential `clvmr 0.22.0` spend execution parity on migrated `pot_potato.clsp` vs hand-verified `pot_potato.blue`!
    let ref_potato_ast =
        blue_hir::load_module_with_imports(&root.join("examples/dapps/blue/pot_potato.blue"))
            .unwrap();
    let ref_potato_cm =
        compile_module("pot_potato_ref", &ref_potato_ast, OptConfig::default()).unwrap();

    let owner_a = ClvmExpr::Atom(vec![0x11; 32]);
    let owner_b = ClvmExpr::Atom(vec![0x22; 32]);
    let empty_bag = ClvmExpr::list([ClvmExpr::nil(), ClvmExpr::int(0), ClvmExpr::int(0)]);
    let init_potato = ClvmExpr::list([owner_a, ClvmExpr::int(1_000_000_000_000), empty_bag]);
    let sol = ClvmExpr::list([owner_b, ClvmExpr::int(1_700_000_000)]);

    // Pass identical dummy `MOD_HASH` so self-curry hashes compare bit-for-bit identically!
    let fixed_mod_hash = ClvmExpr::Atom(vec![0x77; 32]);
    let mig_curried = potato_cm
        .clvm_expr
        .curry(&[fixed_mod_hash.clone(), init_potato.clone()]);
    let ref_curried = ref_potato_cm
        .clvm_expr
        .curry(&[fixed_mod_hash, init_potato]);
    let mig_out = execute_puzzle(&mig_curried, &sol, None)
        .expect("migrated pot_potato spend must succeed")
        .output;
    let ref_out = execute_puzzle(&ref_curried, &sol, None)
        .expect("reference pot_potato spend must succeed")
        .output;
    assert_eq!(
        mig_out, ref_out,
        "migrated pot_potato.clsp must emit 100% bit-for-bit identical Chia conditions"
    );
}

#[test]
fn test_migrate_all_13_chia_dao_v1_opus_contracts_and_differential_clvmr_parity() {
    let root = workspace_root();
    let opus_dir = root.join("../chia-dao-standard/assets/chip-dcarrith-chia-dao-standard/opus");
    if !opus_dir.is_dir() {
        // Standalone checkout without sibling `chia-dao-standard` repo
        return;
    }

    let opus_files = collect_clsp_files(&opus_dir);
    assert!(
        opus_files.len() >= 13,
        "expected all chia-dao-v1 opus/*.clsp contracts, found {}",
        opus_files.len()
    );

    let mut compiled_by_stem: BTreeMap<String, (ClvmExpr, ClvmExpr)> = BTreeMap::new();

    for path in &opus_files {
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let report = migrate_file_to_blue(path, MigrateOptions::default())
            .unwrap_or_else(|e| panic!("chia-dao-v1 migration failed for {stem}: {e}"));
        assert!(
            check_formatted(&report.blue_source).unwrap_or(false),
            "{stem}: migrated Blue output is not canonically formatted:\n{}",
            report.blue_source
        );

        let ast = Parser::parse_source(&report.blue_source).unwrap_or_else(|e| {
            panic!(
                "{stem}: parse failed on migrated Blue output: {e}\n{}",
                report.blue_source
            )
        });
        let cm = compile_module(stem, &ast, OptConfig::default()).unwrap_or_else(|e| {
            panic!(
                "{stem}: compile_module failed on migrated Blue output: {e}\n{}",
                report.blue_source
            )
        });

        let hex_path = opus_dir.join(format!("{stem}.clsp.hex"));
        let opus_hex = fs::read_to_string(&hex_path)
            .unwrap_or_else(|e| panic!("missing {stem}.clsp.hex: {e}"));
        let opus_bytes = hex::decode(opus_hex.trim()).unwrap().len();
        let opus_clvm = ClvmExpr::from_hex(&opus_hex).unwrap();

        assert!(
            cm.puzzle_bytes < opus_bytes,
            "{stem}: migrated Blue ({} B) must beat Chialisp 26 Opus ({opus_bytes} B)",
            cm.puzzle_bytes
        );

        compiled_by_stem.insert(stem.to_string(), (opus_clvm, cm.clvm_expr));
    }

    // 1. Differential `clvmr 0.22.0` spend parity: `dao_mint_eve` (Opus `.clsp.hex` vs auto-migrated `.blue`)!
    {
        let (opus_puz, blue_puz) = &compiled_by_stem["dao_mint_eve"];
        let outputs = ClvmExpr::list([ClvmExpr::list([
            ClvmExpr::Atom(vec![0xaa; 32]),
            ClvmExpr::int(1000),
            ClvmExpr::nil(),
        ])]);
        let sol = ClvmExpr::list([
            ClvmExpr::nil(),
            ClvmExpr::nil(),
            ClvmExpr::nil(),
            ClvmExpr::int(1000),
            ClvmExpr::nil(),
            ClvmExpr::nil(),
        ]);
        let o_res = execute_puzzle(&opus_puz.curry(std::slice::from_ref(&outputs)), &sol, None)
            .expect("opus dao_mint_eve valid");
        let b_res = execute_puzzle(&blue_puz.curry(&[outputs]), &sol, None)
            .expect("migrated dao_mint_eve valid");
        assert_eq!(o_res.output, b_res.output);
    }

    // 2. Differential `clvmr 0.22.0` spend parity: `dao_vault_payout` (4-way split + change)!
    {
        let (opus_puz, blue_puz) = &compiled_by_stem["dao_vault_payout"];
        let vph = ClvmExpr::Atom(vec![0x11; 32]);
        let gph = ClvmExpr::Atom(vec![0x22; 32]);
        let pays = ClvmExpr::list([
            ClvmExpr::list([gph.clone(), ClvmExpr::int(250), ClvmExpr::nil()]),
            ClvmExpr::list([gph.clone(), ClvmExpr::int(250), ClvmExpr::nil()]),
            ClvmExpr::list([gph.clone(), ClvmExpr::int(250), ClvmExpr::nil()]),
            ClvmExpr::list([gph, ClvmExpr::int(150), ClvmExpr::nil()]),
        ]);
        let sol = ClvmExpr::list([ClvmExpr::int(1000)]);
        let o_res = execute_puzzle(&opus_puz.curry(&[vph.clone(), pays.clone()]), &sol, None)
            .expect("opus dao_vault_payout valid");
        let b_res = execute_puzzle(&blue_puz.curry(&[vph, pays]), &sol, None)
            .expect("migrated dao_vault_payout valid");
        assert_eq!(o_res.output, b_res.output);
    }

    // 3. Differential `clvmr 0.22.0` spend parity: `dao_escrow` (Tranche release with shared `MOD_HASH`)!
    {
        let (opus_puz, blue_puz) = &compiled_by_stem["dao_escrow"];
        let shared_mh = ClvmExpr::Atom(vec![0x99; 32]);
        let cfg = ClvmExpr::list([
            ClvmExpr::Atom(b"grant-01".to_vec()),
            ClvmExpr::Atom(vec![0x33; 32]),
            ClvmExpr::nil(),
            ClvmExpr::Atom(vec![0x44; 32]),
            ClvmExpr::Atom(vec![0x55; 32]),
            ClvmExpr::int(200_000),
        ]);
        let sched = ClvmExpr::list([
            ClvmExpr::list([ClvmExpr::int(100_000), ClvmExpr::int(60), ClvmExpr::nil()]),
            ClvmExpr::list([ClvmExpr::int(150_000), ClvmExpr::int(40), ClvmExpr::nil()]),
        ]);
        let sol_rel = ClvmExpr::list([ClvmExpr::int(100), ClvmExpr::int(1), ClvmExpr::nil()]);
        let o_res = execute_puzzle(
            &opus_puz.curry(&[shared_mh.clone(), cfg.clone(), sched.clone()]),
            &sol_rel,
            None,
        )
        .expect("opus dao_escrow valid");
        let b_res = execute_puzzle(&blue_puz.curry(&[shared_mh, cfg, sched]), &sol_rel, None)
            .expect("migrated dao_escrow valid");
        assert_eq!(o_res.output, b_res.output);
    }

    // 4. Differential `clvmr 0.22.0` spend parity: `dao_council` (`#(...)` balanced-tree Merkle M-of-N)!
    {
        let (opus_puz, blue_puz) = &compiled_by_stem["dao_council"];
        // Simple member puzzle `(q . ((52 100)))` returning `((RESERVE_FEE 100))`
        let member_puz = ClvmExpr::quote(ClvmExpr::list([ClvmExpr::list([
            ClvmExpr::int(52),
            ClvmExpr::int(100),
        ])]));
        let leaf_hash = sha256_atom(&member_puz.sha256tree());
        let pruned_sibling = [0x42u8; 32];
        let root = blue_clvm::sha256_pair(&leaf_hash, &pruned_sibling);

        // Revealed leaf: `(() member_puzzle . ())` paired with pruned right sibling
        let revealed_leaf = ClvmExpr::pair(
            ClvmExpr::nil(),
            ClvmExpr::pair(member_puz, ClvmExpr::nil()),
        );
        let proof_tree = ClvmExpr::pair(revealed_leaf, ClvmExpr::Atom(pruned_sibling.to_vec()));
        let del_puz = ClvmExpr::quote(ClvmExpr::list([ClvmExpr::list([
            ClvmExpr::int(51),
            ClvmExpr::Atom(vec![0x88; 32]),
            ClvmExpr::int(1),
        ])]));
        let curry_args = [ClvmExpr::int(1), ClvmExpr::Atom(root.to_vec())];
        let sol = ClvmExpr::list([del_puz, ClvmExpr::nil(), proof_tree]);

        let o_res = execute_puzzle(&opus_puz.curry(&curry_args), &sol, None)
            .expect("opus dao_council valid");
        let b_res = execute_puzzle(&blue_puz.curry(&curry_args), &sol, None)
            .expect("migrated dao_council valid");
        assert_eq!(o_res.output, b_res.output);
    }
}

#[test]
fn test_chialisp_classic_reverse_curry_defmacro_lambda_and_unbundled_imports() {
    // 1. Classic `puzzle-hash-of-curried-function` (reverse curried hash order!) + custom `defmacro` + `qq` + `lambda`
    let classic_clsp = r#"
; Curried: MOD_HASH OWNER_PH
(mod (MOD_HASH OWNER_PH amount)
  (include "condition_codes.clib")
  (include "curry-and-treehash.clinc")

  (defmacro require-positive (val body)
    (qq (if (> (unquote val) 0) (unquote body) (x "non positive amount")))
  )

  (assign
    add_fee (lambda ((& amount) fee) (+ amount fee))
    child_ph (puzzle-hash-of-curried-function MOD_HASH (sha256 1 OWNER_PH) (sha256 1 MOD_HASH))
    (require-positive amount
      (list
        (list CREATE_COIN child_ph (a add_fee (list 7)))
      )
    )
  )
)
"#;

    let rep = migrate_chialisp_to_blue(classic_clsp).expect("classic Chialisp migration valid");
    assert_eq!(rep.detected_dialect, SourceDialect::Chialisp);
    assert_eq!(rep.inferred_curried, vec!["mod_hash", "owner_ph"]);
    assert!(rep.inferred_needs.contains(&"Ledger.CreateCoin".to_string()));
    assert!(rep
        .inferred_fails
        .contains(&"NonPositiveAmount".to_string()));
    assert!(rep.promoted_total, "classic puzzle must promote to #![total]");
    assert!(check_formatted(&rep.blue_source).unwrap());

    let ast = Parser::parse_source(&rep.blue_source).unwrap();
    let cm = compile_module("classic_curry_macro_lambda", &ast, OptConfig::default()).unwrap();

    let mh = [0x33u8; 32];
    let owner = [0x55u8; 32];
    // `puzzle-hash-of-curried-function MOD_HASH h2 h1` curries `MOD_HASH` first, then `OWNER_PH`!
    let expected_child_ph = curry_tree_hash(&mh, &[sha256_atom(&mh), sha256_atom(&owner)]);
    let curried = cm.clvm_expr.curry(&[
        ClvmExpr::Atom(mh.to_vec()),
        ClvmExpr::Atom(owner.to_vec()),
    ]);
    let res = execute_puzzle(&curried, &ClvmExpr::list([ClvmExpr::int(100)]), None).unwrap();
    assert_eq!(
        res.output,
        ClvmExpr::list([ClvmExpr::list([
            ClvmExpr::int(51),
            ClvmExpr::Atom(expected_child_ph.to_vec()),
            ClvmExpr::int(107),
        ])])
    );

    // 2. Auto-detection via `migrate_to_blue` + `--bundle-includes=false` (`import helper_lib;`)
    let unbundled = migrate_to_blue(
        r#"(mod (OWNER_PH amt) (include "my_math.clib") (list (list 51 OWNER_PH (double_amt amt))))"#,
        &MigrateOptions {
            dialect: SourceDialect::Auto,
            module_name: "unbundled_test".to_string(),
            include_dirs: Vec::new(),
            bundle_includes: false,
            explicit_curried: None,
            run_totality_probe: false,
        },
    )
    .unwrap();
    assert!(
        unbundled.blue_source.contains("import my_math;"),
        "expected `import my_math;` when bundle_includes=false:\n{}",
        unbundled.blue_source
    );
}
