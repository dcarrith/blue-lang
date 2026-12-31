//! WebAssembly (`wasm32-unknown-unknown`) & Embedded JSON Engine for Blue (`blue-wasm`, Decision D12).
//!
//! Exposes a zero-dependency C-ABI JSON request/response bridge (`blue_wasm_alloc`, `blue_wasm_free`,
//! `blue_wasm_execute_json`, `blue_wasm_result_ptr`, `blue_wasm_result_len`) so `verify.proven.blue`
//! runs the REAL Rust `Blue` compiler, `clvmr 0.22.0` consensus VM profiler, `blue-fmt`, `blue-lint`,
//! `blue test`, and `blue migrate` natively in the browser with 0 `wasm-bindgen-cli` version lock!

use blue_clvm::{COST_PER_BYTE, MAX_BLOCK_COST};
use blue_codegen::{generate_chip0043_abi, generate_rust_driver, generate_ts_driver};
use blue_egraph::OptConfig;
use blue_fmt::format_source;
use blue_hir::{compile_module, run_module_tests, TestCaseResult};
use blue_lint::{lint_module, LintDiagnostic};
use blue_migrate::migrate_rue_to_blue;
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
        Ok(WasmRequest::MigrateRue { rue_source }) => match migrate_rue_to_blue(&rue_source) {
            Ok(rep) => serde_json::json!({
                "ok": true,
                "blueSource": rep.blue_source,
                "inferredNeeds": rep.inferred_needs,
                "inferredFails": rep.inferred_fails,
                "uncheckedCastsEliminated": rep.unchecked_casts_eliminated
            })
            .to_string(),
            Err(err) => serde_json::json!({
                "ok": false,
                "error": err
            })
            .to_string(),
        },
    }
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
    }
}
