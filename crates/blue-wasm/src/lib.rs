//! WebAssembly (`wasm32-unknown-unknown`) & Embedded JSON Engine for Blue (`blue-wasm`, Decision D12).
//!
//! Exposes a zero-dependency C-ABI JSON request/response bridge (`blue_wasm_alloc`, `blue_wasm_free`,
//! `blue_wasm_execute_json`, `blue_wasm_result_ptr`, `blue_wasm_result_len`) so `verify.proven.blue`
//! runs the REAL Rust `Blue` compiler, `clvmr 0.22.0` consensus VM profiler, `blue-fmt`, `blue-lint`,
//! `blue test`, and `blue migrate` (Chialisp & Rue) natively in the browser with 0 `wasm-bindgen-cli` version lock!

use blue_clvm::{
    trace_puzzle_execution_resilient, ClvmExpr, COST_PER_BYTE, MAX_BLOCK_COST,
};
use blue_codegen::{generate_chip0043_abi, generate_rust_driver, generate_ts_driver};
use blue_egraph::OptConfig;
use blue_fmt::format_source;
use blue_hir::{
    compile_module, run_module_tests, synthesize_direct_trace_inputs, TestCaseResult,
};
use blue_lint::{lint_module, LintDiagnostic};
use blue_migrate::{migrate_to_blue, MigrateOptions, SourceDialect};
use blue_syntax::Parser;
use blue_verify::{TranslationProofReceipt, VerifyOutcome};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;

#[derive(Debug, Deserialize)]
#[serde(tag = "action", rename_all = "snake_case")]
pub enum WasmRequest {
    CompileAndProfile {
        module_name: Option<String>,
        source: String,
        opt_mode: Option<String>,
    },
    Format {
        source: String,
    },
    Lint {
        source: String,
    },
    RunTests {
        module_name: Option<String>,
        source: String,
    },
    MigrateRue {
        rue_source: String,
    },
    MigrateSource {
        source: String,
        dialect: Option<String>,
        module_name: Option<String>,
        curried_hints: Option<Vec<String>>,
    },
    TraceExecution {
        puzzle_hex: Option<String>,
        solution_hex: Option<String>,
        source: Option<String>,
        module_name: Option<String>,
        curried_args_hex: Option<Vec<String>>,
        opt_mode: Option<String>,
        max_steps: Option<usize>,
    },
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct WasmCompileResponse {
    pub ok: bool,
    pub compiler: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    pub module_name: String,
    pub entrypoint: String,
    pub mod_hash: String,
    pub clvm_hex: String,
    pub clvm_disassembly: String,
    pub puzzle_bytes: usize,
    pub generator_byte_cost: u64,
    pub block_spend_capacity: u64,
    pub atoms_count: usize,
    pub pairs_count: usize,
    pub strict_ifs_lowered: usize,
    pub const_prefixes_coalesced: usize,
    pub crash_subsumed_guards: Vec<String>,
    pub proven_invariants: Vec<String>,
    pub needs: Vec<String>,
    pub fails: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_receipt: Option<TranslationProofReceipt>,
    pub lints: Vec<LintDiagnostic>,
    pub tests: Vec<TestCaseResult>,
    pub rust_driver: String,
    pub ts_driver: String,
    pub abi_json: String,
}

pub fn handle_json_request(req_json: &str) -> String {
    let parsed: Result<WasmRequest, _> = serde_json::from_str(req_json);
    match parsed {
        Err(err) => serde_json::json!({
            "ok": false,
            "compiler": concat!("Blue/", env!("CARGO_PKG_VERSION")),
            "error": format!("invalid request JSON: {err}")
        })
        .to_string(),
        Ok(WasmRequest::CompileAndProfile {
            module_name,
            source,
            opt_mode,
        }) => {
            let mname = module_name.unwrap_or_else(|| "playground".to_string());
            let cfg = parse_opt_mode(opt_mode.as_deref());
            match compile_and_profile_source(&mname, &source, cfg) {
                Ok(resp) => serde_json::to_string(&resp).unwrap_or_default(),
                Err(err) => serde_json::json!({
                    "ok": false,
                    "compiler": concat!("Blue/", env!("CARGO_PKG_VERSION")),
                    "moduleName": mname,
                    "error": err
                })
                .to_string(),
            }
        }
        Ok(WasmRequest::Format { source }) => match format_source(&source) {
            Ok(formatted) => serde_json::json!({
                "ok": true,
                "formatted": formatted
            })
            .to_string(),
            Err(err) => serde_json::json!({
                "ok": false,
                "error": err
            })
            .to_string(),
        },
        Ok(WasmRequest::Lint { source }) => match Parser::parse_source(&source) {
            Ok(ast) => serde_json::json!({
                "ok": true,
                "diagnostics": lint_module(&ast)
            })
            .to_string(),
            Err(err) => serde_json::json!({
                "ok": false,
                "error": err
            })
            .to_string(),
        },
        Ok(WasmRequest::RunTests {
            module_name,
            source,
        }) => {
            let mname = module_name.unwrap_or_else(|| "playground".to_string());
            match Parser::parse_source(&source)
                .and_then(|ast| run_module_tests(&mname, &ast, OptConfig::default()))
            {
                Ok(results) => serde_json::json!({
                    "ok": true,
                    "results": results
                })
                .to_string(),
                Err(err) => serde_json::json!({
                    "ok": false,
                    "error": err
                })
                .to_string(),
            }
        }
        Ok(WasmRequest::MigrateRue { rue_source }) => {
            let opts = MigrateOptions::default();
            match migrate_to_blue(&rue_source, &opts) {
                Ok(rep) => serde_json::json!({
                    "ok": true,
                    "detectedDialect": rep.detected_dialect.label(),
                    "blueSource": rep.blue_source,
                    "inferredCurried": rep.inferred_curried,
                    "inferredNeeds": rep.inferred_needs,
                    "inferredFails": rep.inferred_fails,
                    "uncheckedCastsEliminated": rep.unchecked_casts_eliminated,
                    "promotedTotal": rep.promoted_total
                })
                .to_string(),
                Err(err) => serde_json::json!({
                    "ok": false,
                    "error": err
                })
                .to_string(),
            }
        }
        Ok(WasmRequest::MigrateSource {
            source,
            dialect,
            module_name,
            curried_hints,
        }) => {
            let parsed_dialect = match dialect.as_deref() {
                Some(d) => match SourceDialect::parse(d) {
                    Ok(sd) => sd,
                    Err(err) => {
                        return serde_json::json!({
                            "ok": false,
                            "error": err
                        })
                        .to_string();
                    }
                },
                None => SourceDialect::Auto,
            };
            let opts = MigrateOptions {
                dialect: parsed_dialect,
                module_name: module_name.unwrap_or_else(|| "migrated_puzzle".to_string()),
                include_dirs: Vec::new(),
                bundle_includes: true,
                explicit_curried: curried_hints,
                run_totality_probe: true,
            };
            match migrate_to_blue(&source, &opts) {
                Ok(rep) => serde_json::json!({
                    "ok": true,
                    "detectedDialect": rep.detected_dialect.label(),
                    "blueSource": rep.blue_source,
                    "inferredCurried": rep.inferred_curried,
                    "inferredNeeds": rep.inferred_needs,
                    "inferredFails": rep.inferred_fails,
                    "uncheckedCastsEliminated": rep.unchecked_casts_eliminated,
                    "promotedTotal": rep.promoted_total
                })
                .to_string(),
                Err(err) => serde_json::json!({
                    "ok": false,
                    "error": err
                })
                .to_string(),
            }
        }
        Ok(WasmRequest::TraceExecution {
            puzzle_hex,
            solution_hex,
            source,
            module_name,
            curried_args_hex,
            opt_mode,
            max_steps,
        }) => match handle_trace_execution(
            puzzle_hex.as_deref(),
            solution_hex.as_deref(),
            source.as_deref(),
            module_name.as_deref(),
            curried_args_hex.as_deref(),
            opt_mode.as_deref(),
            max_steps.unwrap_or(640),
        ) {
            Ok(val) => val.to_string(),
            Err(err) => serde_json::json!({
                "ok": false,
                "compiler": concat!("Blue/", env!("CARGO_PKG_VERSION")),
                "error": err
            })
            .to_string(),
        },
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct SourceLineAnchor {
    line: usize,
    tag: String,
    snippet: String,
}

fn extract_source_anchors(src: &str) -> Vec<SourceLineAnchor> {
    let mut out = Vec::new();
    for (idx, raw_line) in src.lines().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        let tag = if trimmed.contains("CreateCoin") || trimmed.contains("advance(") {
            Some("CREATE_COIN")
        } else if trimmed.contains("AggSigMe") {
            Some("AGG_SIG_ME")
        } else if trimmed.contains("AggSigUnsafe") {
            Some("AGG_SIG_UNSAFE")
        } else if trimmed.contains("ReserveFee") {
            Some("RESERVE_FEE")
        } else if trimmed.contains("CreateCoinAnnouncement") {
            Some("CREATE_COIN_ANNOUNCEMENT")
        } else if trimmed.contains("AssertCoinAnnouncement") {
            Some("ASSERT_COIN_ANNOUNCEMENT")
        } else if trimmed.contains("CreatePuzzleAnnouncement") {
            Some("CREATE_PUZZLE_ANNOUNCEMENT")
        } else if trimmed.contains("AssertPuzzleAnnouncement") {
            Some("ASSERT_PUZZLE_ANNOUNCEMENT")
        } else if trimmed.contains("AssertMyAmount") {
            Some("ASSERT_MY_AMOUNT")
        } else if trimmed.contains("AssertMyCoinId") {
            Some("ASSERT_MY_COIN_ID")
        } else if trimmed.contains("AssertMyPuzzlehash") {
            Some("ASSERT_MY_PUZZLEHASH")
        } else if trimmed.contains("AssertMyParentId") {
            Some("ASSERT_MY_PARENT_ID")
        } else if trimmed.contains("AssertSecondsRelative") {
            Some("ASSERT_SECONDS_RELATIVE")
        } else if trimmed.contains("AssertHeightRelative") {
            Some("ASSERT_HEIGHT_RELATIVE")
        } else if trimmed.contains("melt(") {
            Some("MELT_SINGLETON")
        } else if trimmed.starts_with("assert ") {
            Some("GUARD_ASSERT")
        } else if trimmed.starts_with("verify ") {
            Some("Z3_VERIFY")
        } else if trimmed.contains("sha256") || trimmed.contains("curry_tree_hash") {
            Some("HASH_COMMIT")
        } else if trimmed.starts_with("export fn ") || trimmed.starts_with("fn ") {
            Some("ENTRYPOINT")
        } else if trimmed.starts_with("let ") {
            Some("BINDING")
        } else {
            None
        };
        if let Some(t) = tag {
            out.push(SourceLineAnchor {
                line: idx + 1,
                tag: t.to_string(),
                snippet: trimmed.chars().take(120).collect(),
            });
        }
    }
    out
}

fn handle_trace_execution(
    puzzle_hex: Option<&str>,
    solution_hex: Option<&str>,
    source: Option<&str>,
    module_name: Option<&str>,
    curried_args_hex: Option<&[String]>,
    opt_mode: Option<&str>,
    max_steps: usize,
) -> Result<serde_json::Value, String> {
    let explicit_sol_hex = solution_hex
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.trim_start_matches("0x"));

    let (puzzle_expr, solution, base_bytes, mod_hash, anchors, synth_hex, synth_lisp) =
        if let Some(p_hex) = puzzle_hex.map(str::trim).filter(|s| !s.is_empty()) {
            let expr = ClvmExpr::from_hex(p_hex.trim_start_matches("0x"))?;
            let sol = ClvmExpr::from_hex(explicit_sol_hex.unwrap_or("80"))?;
            let mh = format!("0x{}", hex::encode(expr.sha256tree()));
            let anchors = source.map(extract_source_anchors).unwrap_or_default();
            (expr, sol, None, mh, anchors, None, None)
        } else if let Some(src) = source {
            let mname = module_name.unwrap_or("benchmark");
            let ast = Parser::parse_source(src)?;
            let cm = compile_module(mname, &ast, parse_opt_mode(opt_mode))?;
            let (synth_curried, synth_sol) = synthesize_direct_trace_inputs(&ast, &cm);
            let mut expr = cm.clvm_expr.clone();
            if let Some(c_args) = curried_args_hex {
                if !c_args.is_empty() {
                    let mut decoded_args = Vec::with_capacity(c_args.len());
                    for item in c_args {
                        decoded_args
                            .push(ClvmExpr::from_hex(item.trim().trim_start_matches("0x"))?);
                    }
                    expr = expr.curry(&decoded_args);
                }
            } else if !synth_curried.is_empty() {
                expr = expr.curry(&synth_curried);
            }
            let sol = if let Some(user_sol) = explicit_sol_hex {
                ClvmExpr::from_hex(user_sol)?
            } else {
                synth_sol.clone()
            };
            let s_hex = synth_sol.to_hex().ok();
            let s_lisp = Some(synth_sol.disassemble());
            let mh = format!("0x{}", cm.mod_hash);
            (
                expr,
                sol,
                Some(cm.puzzle_bytes),
                mh,
                extract_source_anchors(src),
                s_hex,
                s_lisp,
            )
        } else {
            return Err(
                "Either 'puzzle_hex' or 'source' must be supplied for trace_execution.".to_string(),
            );
        };

    let trace = trace_puzzle_execution_resilient(&puzzle_expr, &solution, base_bytes, max_steps)?;
    Ok(serde_json::json!({
        "ok": true,
        "compiler": concat!("Blue/", env!("CARGO_PKG_VERSION")),
        "modHash": mod_hash,
        "synthesizedSolutionHex": synth_hex,
        "synthesizedSolutionLisp": synth_lisp,
        "trace": trace,
        "sourceAnchors": anchors
    }))
}

pub fn compile_and_profile_source(
    module_name: &str,
    source: &str,
    opt_config: OptConfig,
) -> Result<WasmCompileResponse, String> {
    let ast = Parser::parse_source(source)?;
    let lints = lint_module(&ast);
    let cm = compile_module(module_name, &ast, opt_config)?;
    let tests = run_module_tests(module_name, &ast, opt_config).unwrap_or_default();

    let byte_cost = (cm.puzzle_bytes as u64) * COST_PER_BYTE;
    let block_cap = MAX_BLOCK_COST / byte_cost.max(1);
    let proven_invariants: Vec<String> = cm
        .z3_outcomes
        .iter()
        .filter_map(|o| match o {
            VerifyOutcome::Proven { obligation } => Some(obligation.clone()),
            _ => None,
        })
        .collect();

    let rust_driver = generate_rust_driver(&cm);
    let ts_driver = generate_ts_driver(&cm);
    let abi_json = generate_chip0043_abi(&cm)?;

    Ok(WasmCompileResponse {
        ok: true,
        compiler: concat!("Blue/", env!("CARGO_PKG_VERSION")),
        error: None,
        module_name: cm.module_name,
        entrypoint: cm.puzzle_fn_name,
        mod_hash: format!("0x{}", cm.mod_hash),
        clvm_hex: cm.clvm_hex,
        clvm_disassembly: cm.clvm_expr.disassemble(),
        puzzle_bytes: cm.puzzle_bytes,
        generator_byte_cost: byte_cost,
        block_spend_capacity: block_cap,
        atoms_count: cm.atoms_count,
        pairs_count: cm.pairs_count,
        strict_ifs_lowered: cm.lazy_ifs_lowered,
        const_prefixes_coalesced: cm.const_prefixes_coalesced,
        crash_subsumed_guards: cm.crash_subsumed_guards,
        proven_invariants,
        needs: cm.needs,
        fails: cm.fails,
        translation_receipt: Some(cm.translation_receipt),
        lints,
        tests,
        rust_driver,
        ts_driver,
        abi_json,
    })
}

fn parse_opt_mode(mode: Option<&str>) -> OptConfig {
    match mode {
        Some("size") => OptConfig {
            byte_weight: COST_PER_BYTE * 10,
            exec_weight: 0,
            ..Default::default()
        },
        Some("exec") => OptConfig {
            byte_weight: 100,
            exec_weight: 25,
            ..Default::default()
        },
        _ => OptConfig::default(),
    }
}

// ============================================================================
// Standalone `wasm32-unknown-unknown` Linear-Memory C-ABI Bridge
// ============================================================================

thread_local! {
    static LAST_RESULT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[no_mangle]
pub extern "C" fn blue_wasm_alloc(len: usize) -> *mut u8 {
    let mut buf = Vec::<u8>::with_capacity(len);
    let ptr = buf.as_mut_ptr();
    std::mem::forget(buf);
    ptr
}

/// # Safety
/// `ptr` and `cap` must come from a prior `blue_wasm_alloc(cap)` call.
#[no_mangle]
pub unsafe extern "C" fn blue_wasm_free(ptr: *mut u8, cap: usize) {
    if !ptr.is_null() && cap > 0 {
        drop(Vec::from_raw_parts(ptr, 0, cap));
    }
}

/// Execute a UTF-8 JSON `WasmRequest` at `(ptr, len)` and store the UTF-8 JSON result in `LAST_RESULT`.
/// Returns byte length of result buffer (read pointer via `blue_wasm_result_ptr()`).
///
/// # Safety
/// `(ptr, len)` must point to `len` valid initialized bytes in linear memory.
#[no_mangle]
pub unsafe extern "C" fn blue_wasm_execute_json(ptr: *const u8, len: usize) -> usize {
    let slice = if ptr.is_null() || len == 0 {
        &[]
    } else {
        std::slice::from_raw_parts(ptr, len)
    };
    let input = std::str::from_utf8(slice).unwrap_or("{}");
    let out_bytes = handle_json_request(input).into_bytes();
    let out_len = out_bytes.len();
    LAST_RESULT.with(|slot| {
        *slot.borrow_mut() = out_bytes;
    });
    out_len
}

#[no_mangle]
pub extern "C" fn blue_wasm_result_ptr() -> *const u8 {
    LAST_RESULT.with(|slot| slot.borrow().as_ptr())
}

#[no_mangle]
pub extern "C" fn blue_wasm_result_len() -> usize {
    LAST_RESULT.with(|slot| slot.borrow().len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_wasm_json_bridge_compiles_profiles_and_runs_inline_tests() {
        let req = serde_json::json!({
            "action": "compile_and_profile",
            "module_name": "demo_vault",
            "source": r#"
                #[puzzle]
                export fn demo_vault(#[curried] owner_ph: Bytes32, amount: Int)
                  needs { Ledger.CreateCoin }
                  fails { NonPositive } {
                    assert amount > 0, NonPositive;
                    emit CreateCoin { puzzle_hash: owner_ph, amount, memos: nil };
                }

                test valid_spend() {
                    let out = demo_vault(0x1111111111111111111111111111111111111111111111111111111111111111, 500);
                    assert !(out is nil);
                }

                #[should_fail]
                test zero_amount_rejected() {
                    let _out = demo_vault(0x1111111111111111111111111111111111111111111111111111111111111111, 0);
                }
            "#
        });
        let resp_str = handle_json_request(&req.to_string());
        let resp: serde_json::Value = serde_json::from_str(&resp_str).unwrap();
        assert_eq!(resp["ok"], true);
        assert_eq!(
            resp["compiler"],
            concat!("Blue/", env!("CARGO_PKG_VERSION"))
        );
        assert_eq!(resp["tests"].as_array().unwrap().len(), 2);
        assert_eq!(resp["tests"][0]["passed"], true);
        assert_eq!(resp["tests"][1]["passed"], true);

        let ph_hex = ClvmExpr::Atom(vec![0x11; 32]).to_hex().unwrap();
        let sol_hex = ClvmExpr::list([ClvmExpr::int(500)]).to_hex().unwrap();
        let trace_req = serde_json::json!({
            "action": "trace_execution",
            "module_name": "demo_vault",
            "source": req["source"],
            "curried_args_hex": [ph_hex],
            "solution_hex": sol_hex
        });
        let trace_resp: serde_json::Value =
            serde_json::from_str(&handle_json_request(&trace_req.to_string())).unwrap();
        assert_eq!(trace_resp["ok"], true);
        assert_eq!(
            trace_resp["trace"]["emittedConditions"][0]["conditionName"],
            "CREATE_COIN"
        );

        let mig_req = serde_json::json!({
            "action": "migrate_source",
            "module_name": "p2_delegated",
            "source": "(mod (PUBLIC_KEY conditions) (include *standard-cl-26*) (c (list 50 PUBLIC_KEY (sha256tree conditions)) conditions))"
        });
        let mig_resp: serde_json::Value =
            serde_json::from_str(&handle_json_request(&mig_req.to_string())).unwrap();
        assert_eq!(mig_resp["ok"], true);
        assert_eq!(mig_resp["detectedDialect"], "chialisp");
        assert_eq!(mig_resp["inferredCurried"][0], "public_key");
        assert!(mig_resp["blueSource"]
            .as_str()
            .unwrap()
            .contains("AggSigMe"));
    }
}
