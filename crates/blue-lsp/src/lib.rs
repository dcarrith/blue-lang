//! Language Server Protocol (`LSP 3.17`) Implementation for Blue (`blue-lsp`, Decision D13).
//!
//! Zero-async-bloat, RFC-compliant `Content-Length` JSON-RPC 2.0 server over `stdio`
//! powering `oh-my-pi` (`omp`), `vi`/`Vim`/`Neovim`, `VS Code`, `Helix`, and `Zed`:
//! - Real-time `textDocument/publishDiagnostics` (syntax + `needs`/`fails` effects + `linear struct` + `blue-lint`)
//! - Context-aware `textDocument/completion` (auto-suggestions for `#[...]` attributes, `needs`/`fails`
//!   capabilities, `emit` Chia conditions with consensus costs, struct fields, types, & intrinsics)
//! - `textDocument/signatureHelp` (active parameter hints for user functions & Coin-Set intrinsics)
//! - `textDocument/codeAction` (quick-fixes for `BLUE-L001` 1-byte fail tags, missing `needs` headers, & `blue-fmt`)
//! - `textDocument/semanticTokens/full` (LSP 3.17 semantic highlighting for linear structs, curried params, & effects)
//! - `textDocument/hover` (compiled CLVM byte size, `12,000/B` mempool cost, Z3 proof summary, & intrinsic docs)
//! - `textDocument/formatting` (`blue-fmt` lossless comment-preserving formatter)
//! - `textDocument/documentSymbol` & `textDocument/definition`

use blue_clvm::COST_PER_BYTE;
use blue_egraph::OptConfig;
use blue_fmt::format_source;
use blue_hir::compile_module;
use blue_lint::{lint_module, LintSeverity};
use blue_syntax::{tokenize_with_comments, Item, Module, Parser, TokenKind};
use blue_types::check_module;
use blue_verify::VerifyOutcome;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Write};

const SEMANTIC_TOKEN_TYPES: &[&str] = &[
    "keyword",    // 0
    "function",   // 1
    "struct",     // 2
    "type",       // 3
    "parameter",  // 4
    "variable",   // 5
    "property",   // 6
    "decorator",  // 7
    "enumMember", // 8
    "string",     // 9
    "number",     // 10
    "comment",    // 11
    "operator",   // 12
];

const SEMANTIC_TOKEN_MODIFIERS: &[&str] = &[
    "declaration",  // bit 0 (1)
    "readonly",     // bit 1 (2) - linear struct / const
    "static",       // bit 2 (4) - #[curried]
    "modification", // bit 3 (8) - consume / emit
];

/// Builtins come from the shared registry in `blue-syntax`, so completions and hovers can
/// never offer an intrinsic that `blue build` rejects.
use blue_syntax::BUILTINS as BUILTIN_INTRINSICS;

struct ConditionSpec {
    name: &'static str,
    opcode: i32,
    cost: u64,
    needs_cap: &'static str,
    snippet: &'static str,
    summary: &'static str,
}

const CHIA_CONDITIONS: &[ConditionSpec] = &[
    ConditionSpec {
        name: "CreateCoin",
        opcode: 51,
        cost: 1_800_000,
        needs_cap: "Ledger.CreateCoin",
        snippet: "CreateCoin { puzzle_hash: ${1:recipient_ph}, amount: ${2:amount}, memos: ${3:nil} }",
        summary: "Opcode `51` (`CREATE_COIN`, `1,800,000` consensus cost). Requires `needs { Ledger.CreateCoin }`.",
    },
    ConditionSpec {
        name: "ReserveCreateCoin",
        opcode: -42,
        cost: 1_800_000,
        needs_cap: "Ledger.CreateCoin",
        snippet: "ReserveCreateCoin { puzzle_hash: ${1:reserve_ph}, amount: ${2:amount}, memos: ${3:nil} }",
        summary: "CHIP-0050 Action Layer Reserve Finalizer condition (`-42`). Requires `needs { Ledger.CreateCoin }`.",
    },
    ConditionSpec {
        name: "AggSigMe",
        opcode: 50,
        cost: 1_200_000,
        needs_cap: "Sig.AggSigMe",
        snippet: "AggSigMe { public_key: ${1:signer_pk}, message: ${2:msg} }",
        summary: "Opcode `50` (`AGG_SIG_ME`, `1,200,000` consensus cost). Domain-separated by coin ID + genesis challenge.",
    },
    ConditionSpec {
        name: "AggSigUnsafe",
        opcode: 49,
        cost: 1_200_000,
        needs_cap: "Sig.AggSigUnsafe",
        snippet: "AggSigUnsafe { public_key: ${1:signer_pk}, message: ${2:msg} }",
        summary: "Opcode `49` (`AGG_SIG_UNSAFE`, `1,200,000` consensus cost). Triggers `BLUE-L002` domain-separation lint.",
    },
    ConditionSpec {
        name: "AssertMyAmount",
        opcode: 73,
        cost: 0,
        needs_cap: "Coin.AssertAmount",
        snippet: "AssertMyAmount { amount: ${1:my_amount} }",
        summary: "Opcode `73` (`ASSERT_MY_AMOUNT`). Pins spent coin mojo value against value-skimming.",
    },
    ConditionSpec {
        name: "AssertMyCoinId",
        opcode: 70,
        cost: 0,
        needs_cap: "Coin.AssertCoinId",
        snippet: "AssertMyCoinId { coin_id: ${1:my_coin_id} }",
        summary: "Opcode `70` (`ASSERT_MY_COIN_ID`). Pins exact spent coin ID.",
    },
    ConditionSpec {
        name: "AssertMyPuzzleHash",
        opcode: 72,
        cost: 0,
        needs_cap: "Coin.AssertPuzzleHash",
        snippet: "AssertMyPuzzleHash { puzzle_hash: ${1:my_ph} }",
        summary: "Opcode `72` (`ASSERT_MY_PUZZLEHASH`). Pins spent coin outer puzzle hash.",
    },
    ConditionSpec {
        name: "AssertMyParentId",
        opcode: 71,
        cost: 0,
        needs_cap: "Coin.AssertParentId",
        snippet: "AssertMyParentId { parent_id: ${1:parent_coin_id} }",
        summary: "Opcode `71` (`ASSERT_MY_PARENT_ID`). Verifies singleton / escrow lineage parent coin.",
    },
    ConditionSpec {
        name: "AssertSecondsRelative",
        opcode: 80,
        cost: 0,
        needs_cap: "Time.Assert",
        snippet: "AssertSecondsRelative { seconds: ${1:timelock_sec} }",
        summary: "Opcode `80` (`ASSERT_SECONDS_RELATIVE`). Enforces relative timelock since coin creation.",
    },
    ConditionSpec {
        name: "AssertHeightRelative",
        opcode: 82,
        cost: 0,
        needs_cap: "Time.Assert",
        snippet: "AssertHeightRelative { height: ${1:blocks} }",
        summary: "Opcode `82` (`ASSERT_HEIGHT_RELATIVE`). Enforces relative block-height timelock.",
    },
    ConditionSpec {
        name: "SendMessage",
        opcode: 66,
        cost: 0,
        needs_cap: "Msg.Send",
        snippet: "SendMessage { mode: ${1:23}, message: ${2:payload}, receiver: ${3:target_coin_id} }",
        summary: "Opcode `66` (`SEND_MESSAGE`). Sends intra-SpendBundle coin-to-coin message (CHIP-0025 / Action Layer).",
    },
    ConditionSpec {
        name: "ReceiveMessage",
        opcode: 67,
        cost: 0,
        needs_cap: "Msg.Receive",
        snippet: "ReceiveMessage { mode: ${1:23}, message: ${2:payload}, sender: ${3:sender_coin_id} }",
        summary: "Opcode `67` (`RECEIVE_MESSAGE`). Receives intra-SpendBundle coin-to-coin message.",
    },
    ConditionSpec {
        name: "Remark",
        opcode: 1,
        cost: 0,
        needs_cap: "Ledger.Remark",
        snippet: "Remark { rest: ${1:memo} }",
        summary: "Opcode `1` (`REMARK`). Always-valid consensus no-op annotation.",
    },
];

const CANONICAL_CAPABILITIES: &[(&str, &str)] = &[
    (
        "Ledger.CreateCoin",
        "Permits `emit CreateCoin` (opcode 51, 1.8M cost), `ReserveCreateCoin`, and `consume(lineage, ...)`.",
    ),
    (
        "Ledger.ReserveFee",
        "Permits `emit ReserveFee` (opcode 52).",
    ),
    (
        "Sig.AggSigMe",
        "Permits domain-separated `emit AggSigMe` (opcode 50, 1.2M cost).",
    ),
    (
        "Sig.AggSigUnsafe",
        "Permits unprefixed `emit AggSigUnsafe` (opcode 49, audited by BLUE-L003).",
    ),
    (
        "Coin.AssertAmount",
        "Permits `emit AssertMyAmount` (opcode 73).",
    ),
    (
        "Coin.AssertCoinId",
        "Permits `emit AssertMyCoinId` (opcode 70).",
    ),
    (
        "Coin.AssertPuzzleHash",
        "Permits `emit AssertMyPuzzleHash` (opcode 72).",
    ),
    (
        "Coin.AssertParentId",
        "Permits `emit AssertMyParentId` (opcode 71).",
    ),
    (
        "Time.Assert",
        "Permits `emit AssertSeconds*` / `AssertHeight*` / `AssertBefore*` timelock conditions (opcodes 80..87).",
    ),
    (
        "Cat.RunTail",
        "Permits CAT2 `-113` `RunTailCondition` mint/melt execution.",
    ),
    (
        "Msg.Send",
        "Permits `emit SendMessage` (opcode 66) across coins in a SpendBundle.",
    ),
    (
        "Msg.Receive",
        "Permits `emit ReceiveMessage` (opcode 67) across coins in a SpendBundle.",
    ),
    (
        "Announce.Coin",
        "Permits `emit CreateCoinAnnouncement` (opcode 60).",
    ),
    (
        "Announce.AssertCoin",
        "Permits `emit AssertCoinAnnouncement` (opcode 61).",
    ),
    (
        "Announce.Puzzle",
        "Permits `emit CreatePuzzleAnnouncement` (opcode 62).",
    ),
    (
        "Announce.AssertPuzzle",
        "Permits `emit AssertPuzzleAnnouncement` (opcode 63).",
    ),
];

const BUILTIN_TYPES: &[(&str, &str)] = &[
    ("Int", "Arbitrary-precision signed CLVM integer atom."),
    ("Bool", "Boolean CLVM predicate (`()` = false, `1` = true)."),
    ("Bytes", "Arbitrary-length CLVM byte atom."),
    ("Bytes32", "32-byte Chia puzzle hash, coin ID, or SHA-256 tree digest."),
    ("Bytes48", "48-byte raw byte atom (e.g. post-quantum SHRINCS root public key)."),
    ("PublicKey", "48-byte BLS12-381 G1 curve point public key."),
    ("Signature", "96-byte BLS12-381 G2 curve point signature."),
    ("Any", "Untyped CLVM S-expression tree (`ClvmVal`)."),
    ("Condition", "Consensus Chia condition tuple emitted onto the tail-consed output spine."),
    ("List<Condition>", "Linked CLVM cons-list of consensus conditions (`nil`-terminated)."),
    ("SingletonLineage", "Built-in `linear struct` capability guaranteeing single-spend Chia singleton progression (`advance` or `melt`)."),
    ("MojoBalance", "Built-in `linear struct` conservation handle preventing unspent or duplicated mojo value."),
    ("TailMeltAuth", "Built-in `linear struct` CAT2 TAIL authorization handle."),
];

#[derive(Default)]
pub struct BlueLanguageServer {
    documents: BTreeMap<String, String>,
    shutdown_requested: bool,
}

impl BlueLanguageServer {
    pub fn new() -> Self {
        Self::default()
    }

    /// Run blocking LSP 3.17 JSON-RPC 2.0 message loop over `reader` and `writer`.
    pub fn run_stdio<R: BufRead, W: Write>(
        &mut self,
        mut reader: R,
        mut writer: W,
    ) -> Result<(), String> {
        while let Some(msg) = read_lsp_frame(&mut reader)? {
            let should_exit = self.handle_message(&msg, &mut writer)?;
            if should_exit {
                break;
            }
        }
        Ok(())
    }

    pub fn handle_message<W: Write>(
        &mut self,
        msg: &Value,
        writer: &mut W,
    ) -> Result<bool, String> {
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);

        match method {
            "initialize" => {
                let resp = json!({
                    "capabilities": {
                        "textDocumentSync": 1,
                        "hoverProvider": true,
                        "completionProvider": {
                            "resolveProvider": false,
                            "triggerCharacters": [".", ":", "#", "{", " "]
                        },
                        "signatureHelpProvider": {
                            "triggerCharacters": ["(", ","]
                        },
                        "codeActionProvider": {
                            "codeActionKinds": ["quickfix", "refactor.rewrite", "source.format"]
                        },
                        "semanticTokensProvider": {
                            "legend": {
                                "tokenTypes": SEMANTIC_TOKEN_TYPES,
                                "tokenModifiers": SEMANTIC_TOKEN_MODIFIERS
                            },
                            "full": true
                        },
                        "documentFormattingProvider": true,
                        "documentSymbolProvider": true,
                        "definitionProvider": true
                    },
                    "serverInfo": {
                        "name": "blue-lsp",
                        "version": env!("CARGO_PKG_VERSION")
                    }
                });
                if let Some(req_id) = id {
                    write_lsp_response(writer, req_id, resp)?;
                }
            }
            "initialized" | "$/cancelRequest" | "$/setTrace" => {}
            "shutdown" => {
                self.shutdown_requested = true;
                if let Some(req_id) = id {
                    write_lsp_response(writer, req_id, Value::Null)?;
                }
            }
            "exit" => {
                return Ok(true);
            }
            "textDocument/didOpen" => {
                if let Some(td) = params.get("textDocument") {
                    if let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(Value::as_str),
                        td.get("text").and_then(Value::as_str),
                    ) {
                        self.documents.insert(uri.to_string(), text.to_string());
                        self.publish_diagnostics(uri, text, writer)?;
                    }
                }
            }
            "textDocument/didChange" => {
                let uri_opt = params
                    .get("textDocument")
                    .and_then(|td| td.get("uri"))
                    .and_then(Value::as_str);
                let text_opt = params
                    .get("contentChanges")
                    .and_then(Value::as_array)
                    .and_then(|arr| arr.last())
                    .and_then(|c| c.get("text"))
                    .and_then(Value::as_str);
                if let (Some(uri), Some(text)) = (uri_opt, text_opt) {
                    self.documents.insert(uri.to_string(), text.to_string());
                    self.publish_diagnostics(uri, text, writer)?;
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|td| td.get("uri"))
                    .and_then(Value::as_str)
                {
                    if let Some(text) = self.documents.get(uri).cloned() {
                        self.publish_diagnostics(uri, &text, writer)?;
                    }
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|td| td.get("uri"))
                    .and_then(Value::as_str)
                {
                    self.documents.remove(uri);
                    write_lsp_notification(
                        writer,
                        "textDocument/publishDiagnostics",
                        json!({ "uri": uri, "diagnostics": [] }),
                    )?;
                }
            }
            "textDocument/completion" => {
                if let Some(req_id) = id {
                    let items = self.compute_completions(&params);
                    write_lsp_response(
                        writer,
                        req_id,
                        json!({
                            "isIncomplete": false,
                            "items": items
                        }),
                    )?;
                }
            }
            "textDocument/signatureHelp" => {
                if let Some(req_id) = id {
                    let sig = self.compute_signature_help(&params);
                    write_lsp_response(writer, req_id, sig)?;
                }
            }
            "textDocument/codeAction" => {
                if let Some(req_id) = id {
                    let actions = self.compute_code_actions(&params);
                    write_lsp_response(writer, req_id, actions)?;
                }
            }
            "textDocument/semanticTokens/full" => {
                if let Some(req_id) = id {
                    let toks = self.compute_semantic_tokens(&params);
                    write_lsp_response(writer, req_id, toks)?;
                }
            }
            "textDocument/formatting" => {
                if let Some(req_id) = id {
                    let uri = params
                        .get("textDocument")
                        .and_then(|td| td.get("uri"))
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    let edits = if let Some(src) = self.documents.get(uri) {
                        match format_source(src) {
                            Ok(formatted) if &formatted != src => {
                                let end_line = src.lines().count() + 1;
                                json!([{
                                    "range": {
                                        "start": { "line": 0, "character": 0 },
                                        "end": { "line": end_line, "character": 0 }
                                    },
                                    "newText": formatted
                                }])
                            }
                            _ => json!([]),
                        }
                    } else {
                        json!([])
                    };
                    write_lsp_response(writer, req_id, edits)?;
                }
            }
            "textDocument/hover" => {
                if let Some(req_id) = id {
                    let hover = self.compute_hover(&params);
                    write_lsp_response(writer, req_id, hover)?;
                }
            }
            "textDocument/documentSymbol" => {
                if let Some(req_id) = id {
                    let syms = self.compute_document_symbols(&params);
                    write_lsp_response(writer, req_id, syms)?;
                }
            }
            "textDocument/definition" => {
                if let Some(req_id) = id {
                    let loc = self.compute_definition(&params);
                    write_lsp_response(writer, req_id, loc)?;
                }
            }
            _ => {
                if let Some(req_id) = id {
                    write_lsp_error(
                        writer,
                        req_id,
                        -32601,
                        &format!("unsupported method '{method}'"),
                    )?;
                }
            }
        }
        Ok(false)
    }

    fn publish_diagnostics<W: Write>(
        &self,
        uri: &str,
        src: &str,
        writer: &mut W,
    ) -> Result<(), String> {
        let mut lsp_diags = Vec::new();
        match Parser::parse_source(src) {
            Err(parse_err) => {
                let (line0, col0) = extract_line_col(&parse_err);
                lsp_diags.push(make_lsp_diag(line0, col0, 1, "BLUE-SYNTAX", &parse_err));
            }
            Ok(ast) => {
                if let Err(type_errs) = check_module(&ast) {
                    for err in type_errs {
                        let (l, c) = extract_line_col(&err);
                        lsp_diags.push(make_lsp_diag(l, c, 1, "BLUE-TYPES", &err));
                    }
                }
                for ld in lint_module(&ast) {
                    let sev = match ld.severity {
                        LintSeverity::Warning => 2,
                        LintSeverity::Info => 3,
                    };
                    let l0 = ld.line.saturating_sub(1);
                    let c0 = ld.col.saturating_sub(1);
                    lsp_diags.push(make_lsp_diag(
                        l0,
                        c0,
                        sev,
                        ld.code,
                        &format!("{} ({})", ld.message, ld.help),
                    ));
                }
            }
        }
        write_lsp_notification(
            writer,
            "textDocument/publishDiagnostics",
            json!({
                "uri": uri,
                "diagnostics": lsp_diags
            }),
        )
    }

    fn compute_completions(&self, params: &Value) -> Vec<Value> {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let line0 = params
            .get("position")
            .and_then(|p| p.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let ch0 = params
            .get("position")
            .and_then(|p| p.get("character"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let src = self.documents.get(uri).map(String::as_str).unwrap_or("");
        let line_str = src.lines().nth(line0).unwrap_or("");
        let byte_col = ch0.min(line_str.len());
        let prefix = &line_str[..byte_col];
        let trimmed_prefix = prefix.trim_start();
        let ast_opt = Parser::parse_source(src).ok();

        let mut items = Vec::new();

        // 1. Attribute context: `#[...` or `#![...`
        if (trimmed_prefix.starts_with("#[") || trimmed_prefix.starts_with("#!["))
            && !trimmed_prefix.contains(']')
        {
            items.push(make_completion(
                "total",
                20,
                "#[total] / #![total] Z3 trap-freedom & termination",
                "total",
                1,
                "Enforces compile-time Z3 proofs of non-zero division/modulo, slice bounds, and `decreases` recursive termination.",
            ));
            items.push(make_completion(
                "pqc_strict",
                20,
                "#![pqc_strict] post-quantum hygiene enforcement",
                "pqc_strict",
                1,
                "Enables `BLUE-PQC001..003` static elliptic-curve key reuse, standalone P-256/secp256k1, and precommit timelock lints.",
            ));
            items.push(make_completion(
                "partial",
                20,
                "#[partial] opt-out from #![total]",
                "partial",
                1,
                "Opts a function out of module-wide `#![total]` trap-freedom and termination obligations.",
            ));
            items.push(make_completion(
                "puzzle",
                20,
                "#[puzzle] entrypoint",
                "puzzle",
                1,
                "Marks the exported Chia CLVM puzzle entrypoint.",
            ));
            items.push(make_completion(
                "curried",
                20,
                "#[curried] reveal parameter",
                "curried",
                1,
                "Binds parameter into the puzzle hash via Blue's 76-byte unified CURRY_STEP combinator.",
            ));
            items.push(make_completion(
                "max_cost",
                20,
                "#[max_cost(N)] mempool ceiling",
                "max_cost(${1:30000000})",
                2,
                "Fails compilation/test if total Chia mempool cost (12,000 * Bytes + Exec) exceeds N.",
            ));
            items.push(make_completion(
                "should_fail",
                20,
                "#[should_fail] negative clvmr test",
                "should_fail",
                1,
                "Asserts that an inline `test` block deterministically faults (`(x)`) on `clvmr 0.22.0`.",
            ));
            return items;
        }

        // 2. `needs { ... }` capability context
        if is_inside_header_brace(src, line0, byte_col, "needs") {
            for (cap, doc) in CANONICAL_CAPABILITIES {
                items.push(make_completion(
                    cap,
                    13,
                    "Blood capability effect",
                    cap,
                    1,
                    doc,
                ));
            }
            return items;
        }

        // 3. `fails { ... }` or `fail ` channel context
        if is_inside_header_brace(src, line0, byte_col, "fails")
            || trimmed_prefix.starts_with("fail ")
        {
            let mut seen = BTreeSet::new();
            if let Some(ast) = &ast_opt {
                for it in &ast.items {
                    if let Item::Fn(f) = it {
                        for fl in &f.fails {
                            if seen.insert(fl.clone()) {
                                items.push(make_completion(
                                    fl,
                                    20,
                                    "1-byte (x) fail channel",
                                    fl,
                                    1,
                                    "Typed failure tag erased to 1-byte CLVM `(x)` on-chain and recorded in `.abi.json`.",
                                ));
                            }
                        }
                    }
                }
            }
            for default_tag in [
                "NonPositiveAmount",
                "InsufficientFunds",
                "UnauthorizedSigner",
                "InvalidLineage",
                "ExpiredDeadline",
            ] {
                if seen.insert(default_tag.to_string()) {
                    items.push(make_completion(
                        default_tag,
                        20,
                        "1-byte (x) fail channel",
                        default_tag,
                        1,
                        "Typed failure tag compiled to 1-byte `(x)` (saves 12,000 mempool cost/byte vs string asserts).",
                    ));
                }
            }
            return items;
        }

        // 4. `emit ...` Chia consensus condition context
        if trimmed_prefix.starts_with("emit ") && !trimmed_prefix.contains('{') {
            for c in CHIA_CONDITIONS {
                let detail = if c.cost > 0 {
                    format!("opcode {} ({} cost) -> {}", c.opcode, c.cost, c.needs_cap)
                } else {
                    format!("opcode {} -> {}", c.opcode, c.needs_cap)
                };
                items.push(make_completion(
                    c.name, 22, &detail, c.snippet, 2, c.summary,
                ));
            }
            return items;
        }

        // 5. Dot field projection context: `expr.`
        if let Some(dot_idx) = prefix.rfind('.') {
            let before_dot = prefix[..dot_idx].trim_end();
            let after_dot = &prefix[dot_idx + 1..];
            if before_dot.ends_with("emitted") {
                items.push(make_completion(
                    "created_mojos",
                    5,
                    "Int: sum of positive CreateCoin amounts",
                    "created_mojos",
                    1,
                    "Total mojos created across emitted `CreateCoin` conditions on the verified execution path.",
                ));
                items.push(make_completion(
                    "count",
                    3,
                    "emitted.count(ConditionType) -> Int",
                    "count(${1:CreateCoin})",
                    2,
                    "Count of emitted consensus conditions (total or matching a specific condition type such as `CreateCoin`).",
                ));
                items.push(make_completion(
                    "has",
                    3,
                    "emitted.has(ConditionPattern) -> Bool",
                    "has(${1:CreateCoin { puzzle_hash: ph, amount: amt, .. }})",
                    2,
                    "True if an emitted consensus condition matches the given condition type or field pattern.",
                ));
                return items;
            }
            if after_dot
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                items.push(make_completion(
                    "first",
                    5,
                    "List<T> head element (CLVM `f`)",
                    "first",
                    1,
                    "Extracts the first element (`f`) of a non-nil `List<T>` cons cell.",
                ));
                items.push(make_completion(
                    "rest",
                    5,
                    "List<T> tail list (CLVM `r`)",
                    "rest",
                    1,
                    "Extracts the tail list (`r`) of a non-nil `List<T>` cons cell.",
                ));
                if let Some(ast) = &ast_opt {
                    let mut seen_fields = BTreeSet::new();
                    for it in &ast.items {
                        if let Item::Struct(s) = it {
                            for fl in &s.fields {
                                if seen_fields.insert((s.name.clone(), fl.name.clone())) {
                                    let ty_label = fl
                                        .ty
                                        .as_ref()
                                        .map(|t| t.display_name())
                                        .unwrap_or_else(|| "Const".into());
                                    items.push(make_completion(
                                        &fl.name,
                                        5,
                                        &format!("{}.{} : {}", s.name, fl.name, ty_label),
                                        &fl.name,
                                        1,
                                        &format!("Field `{}` of struct `{}`.", fl.name, s.name),
                                    ));
                                }
                            }
                        }
                    }
                }
                return items;
            }
        }

        // 6. Type annotation context (after `:` or `->`)
        let before_ident = prefix.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
        if before_ident.trim_end().ends_with(':') || before_ident.trim_end().ends_with("->") {
            for (ty, doc) in BUILTIN_TYPES {
                items.push(make_completion(ty, 25, "Blue Coin-Set type", ty, 1, doc));
            }
            if let Some(ast) = &ast_opt {
                for it in &ast.items {
                    match it {
                        Item::Struct(s) => {
                            let kind = if s.is_linear {
                                "linear struct"
                            } else {
                                "struct"
                            };
                            items.push(make_completion(
                                &s.name,
                                22,
                                kind,
                                &s.name,
                                1,
                                &format!("Module `{kind} {}`.", s.name),
                            ));
                        }
                        Item::TypeAlias(t) => {
                            items.push(make_completion(
                                &t.name,
                                25,
                                &format!("type = {}", t.target.display_name()),
                                &t.name,
                                1,
                                "Module type alias.",
                            ));
                        }
                        _ => {}
                    }
                }
            }
            return items;
        }

        // 7. General module symbols, intrinsics, conditions, and authoring snippets
        if let Some(ast) = &ast_opt {
            for it in &ast.items {
                match it {
                    Item::Fn(f) => {
                        let params_str = f
                            .params
                            .iter()
                            .map(|p| format!("{}: {}", p.name, p.ty.display_name()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        items.push(make_completion(
                            &f.name,
                            3,
                            &format!("fn({})", params_str),
                            &f.name,
                            1,
                            &describe_symbol_markdown(&f.name, ast).unwrap_or_default(),
                        ));
                        // Include parameters when cursor is inside this function's body range
                        if line0 + 1 >= f.span.line {
                            for p in &f.params {
                                let badge = if p.is_curried {
                                    "#[curried] param"
                                } else {
                                    "param"
                                };
                                items.push(make_completion(
                                    &p.name,
                                    6,
                                    &format!("{} : {}", badge, p.ty.display_name()),
                                    &p.name,
                                    1,
                                    &format!("Parameter `{}` of `{}`.", p.name, f.name),
                                ));
                            }
                        }
                    }
                    Item::Const(c) => {
                        items.push(make_completion(
                            &c.name,
                            21,
                            &format!("const : {}", c.ty.display_name()),
                            &c.name,
                            1,
                            "Compile-time constant pooled into Kraft-6 environment.",
                        ));
                    }
                    Item::Struct(s) => {
                        let kw = if s.is_linear {
                            "linear struct"
                        } else {
                            "struct"
                        };
                        items.push(make_completion(
                            &s.name,
                            22,
                            kw,
                            &s.name,
                            1,
                            &describe_symbol_markdown(&s.name, ast).unwrap_or_default(),
                        ));
                    }
                    _ => {}
                }
            }
        }

        for b in BUILTIN_INTRINSICS {
            items.push(make_completion(
                b.name,
                3,
                b.signature,
                b.name,
                1,
                b.summary,
            ));
        }

        for c in CHIA_CONDITIONS {
            items.push(make_completion(
                c.name,
                22,
                &format!("Condition (opcode {})", c.opcode),
                c.snippet,
                2,
                c.summary,
            ));
        }

        for (kw, snippet, doc) in [
            (
                "puzzle fn",
                "#[puzzle]\nexport fn ${1:smart_coin}(\n    #[curried] ${2:owner_ph}: Bytes32,\n    ${3:my_amount}: Int,\n) needs { ${4:Coin.AssertAmount, Ledger.CreateCoin} }\n  fails { ${5:InvalidSpend} } {\n    emit AssertMyAmount { amount: ${3:my_amount} };\n    $0\n}",
                "Scaffold a formally verified Blue `#[puzzle]` entrypoint with Blood `needs`/`fails` headers.",
            ),
            (
                "verify",
                "verify ${1:invariant_name}(${2:amount: Int}) {\n    assume ${3:amount > 0};\n    assert ${4:amount >= 1};\n}",
                "Declare a deterministic Z3 (`:rlimit 500000`) formal proof block.",
            ),
            (
                "linear struct",
                "export linear struct ${1:VaultHandle} {\n    ${2:launcher_id}: Bytes32,\n}",
                "Declare a lifetime-free single-spend linear UTXO capability struct.",
            ),
            (
                "test",
                "test ${1:spend_executes_cleanly} {\n    assert ${2:true};\n}",
                "Declare an inline `clvmr 0.22.0` consensus unit test (`blue test`).",
            ),
            ("needs", "needs { ${1:Ledger.CreateCoin} }", "Declare permitted Chia consensus capability effects."),
            ("fails", "fails { ${1:InvalidSpend} }", "Declare 1-byte `(x)` typed failure channels."),
            ("requires", "requires { ${1:amount > 0} }", "Declare Z3 preconditions (caller-proven at 0 bytes on helpers; trust-boundary aware on `#[puzzle]`)."),
            ("ensures", "ensures { ${1:emitted.created_mojos == amount} }", "Declare Z3 postconditions over `result` and `emitted.*` condition observers."),
            ("decreases", "decreases { ${1:n} }", "Declare a non-negative well-founded termination measure for recursive `#[total]` functions."),
            ("spec fn", "spec fn ${1:predicate}(${2:x: Int}) -> Bool {\n    return ${3:x > 0};\n}", "Declare a zero-byte pure specification helper unfolded in Z3 contracts."),
            ("ghost", "ghost ${1:inv}: { ${2:val > 0} },", "Declare a zero-byte Z3 struct invariant field proven at construction and assumed in scope."),
            ("prove!", "prove! { ${1:invariant_expr} };", "Assert an inline zero-byte Z3 cut lemma to guide downstream SMT obligations."),
            ("emit", "emit ${1:CreateCoin} { $0 };", "Append a Chia condition directly onto the tail-consed output spine."),
            ("consume", "consume(${1:lineage}, ${2:advance}, ${3:next_inner_ph});", "Consume a linear UTXO capability handle."),
        ] {
            items.push(make_completion(kw, 15, "Blue language construct", snippet, 2, doc));
        }

        items
    }

    fn compute_signature_help(&self, params: &Value) -> Value {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let line0 = params
            .get("position")
            .and_then(|p| p.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let ch0 = params
            .get("position")
            .and_then(|p| p.get("character"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let Some(src) = self.documents.get(uri) else {
            return Value::Null;
        };

        let Some((callee, active_param)) = find_enclosing_call(src, line0, ch0) else {
            return Value::Null;
        };

        // Check built-in intrinsics first
        for b in BUILTIN_INTRINSICS {
            if b.name == callee {
                let param_infos: Vec<Value> =
                    b.params.iter().map(|p| json!({ "label": p })).collect();
                let clamped = active_param.min(b.params.len().saturating_sub(1));
                return json!({
                    "signatures": [{
                        "label": b.signature,
                        "documentation": { "kind": "markdown", "value": b.summary },
                        "parameters": param_infos
                    }],
                    "activeSignature": 0,
                    "activeParameter": clamped
                });
            }
        }

        // Check module-defined functions
        if let Ok(ast) = Parser::parse_source(src) {
            for item in &ast.items {
                if let Item::Fn(f) = item {
                    if f.name == callee {
                        let param_labels: Vec<String> = f
                            .params
                            .iter()
                            .map(|p| {
                                if p.is_curried {
                                    format!("#[curried] {}: {}", p.name, p.ty.display_name())
                                } else {
                                    format!("{}: {}", p.name, p.ty.display_name())
                                }
                            })
                            .collect();
                        let ret = f
                            .ret_ty
                            .as_ref()
                            .map(|r| format!(" -> {}", r.display_name()))
                            .unwrap_or_default();
                        let sig_label =
                            format!("fn {}({}){}", f.name, param_labels.join(", "), ret);
                        let param_infos: Vec<Value> =
                            param_labels.iter().map(|p| json!({ "label": p })).collect();
                        let clamped = active_param.min(param_labels.len().saturating_sub(1));
                        let doc = describe_symbol_markdown(&f.name, &ast).unwrap_or_default();
                        return json!({
                            "signatures": [{
                                "label": sig_label,
                                "documentation": { "kind": "markdown", "value": doc },
                                "parameters": param_infos
                            }],
                            "activeSignature": 0,
                            "activeParameter": clamped
                        });
                    }
                }
            }
        }

        Value::Null
    }

    fn compute_code_actions(&self, params: &Value) -> Value {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let start_line = params
            .get("range")
            .and_then(|r| r.get("start"))
            .and_then(|s| s.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let Some(src) = self.documents.get(uri) else {
            return json!([]);
        };

        let mut actions = Vec::new();

        // 1. Quick-fix `BLUE-L001`: `assert cond, "string reason";` -> `assert cond, InvalidAssertion;`
        if let Some(line_text) = src.lines().nth(start_line) {
            let trimmed = line_text.trim();
            if trimmed.starts_with("assert ") && trimmed.contains('"') && trimmed.ends_with(';') {
                if let (Some(comma_idx), Some(q1)) = (line_text.find(','), line_text.find('"')) {
                    if q1 > comma_idx {
                        let rewritten = format!("{}, InvalidSpend;", &line_text[..comma_idx]);
                        actions.push(json!({
                            "title": "Replace string assert reason with 1-byte typed fail tag (saves 12,000 cost/B)",
                            "kind": "quickfix",
                            "isPreferred": true,
                            "edit": {
                                "changes": {
                                    uri: [{
                                        "range": {
                                            "start": { "line": start_line, "character": 0 },
                                            "end": { "line": start_line, "character": line_text.len() }
                                        },
                                        "newText": rewritten
                                    }]
                                }
                            }
                        }));
                    }
                }
            }

            // 2. Quick-fix missing `needs { ... }` capability when cursor is on an `emit <Condition>` line
            if let Some(emit_pos) = trimmed.find("emit ") {
                let after = trimmed[emit_pos + 5..].trim_start();
                let cond_ident: String = after
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if let Some(spec) = CHIA_CONDITIONS.iter().find(|c| c.name == cond_ident) {
                    if !src.contains(spec.needs_cap) {
                        if let Some(needs_pos) = src.find("needs {") {
                            let (nl0, nc0) = byte_offset_to_line_col(src, needs_pos + 7);
                            actions.push(json!({
                                "title": format!("Add `{}` to function `needs` capability header", spec.needs_cap),
                                "kind": "quickfix",
                                "edit": {
                                    "changes": {
                                        uri: [{
                                            "range": {
                                                "start": { "line": nl0, "character": nc0 },
                                                "end": { "line": nl0, "character": nc0 }
                                            },
                                            "newText": format!(" {},", spec.needs_cap)
                                        }]
                                    }
                                }
                            }));
                        }
                    }
                }
            }
        }

        // 3. Source formatting action (`blue-fmt`)
        if let Ok(formatted) = format_source(src) {
            if &formatted != src {
                let end_line = src.lines().count() + 1;
                actions.push(json!({
                    "title": "Format Blue module with blue-fmt",
                    "kind": "source.format",
                    "edit": {
                        "changes": {
                            uri: [{
                                "range": {
                                    "start": { "line": 0, "character": 0 },
                                    "end": { "line": end_line, "character": 0 }
                                },
                                "newText": formatted
                            }]
                        }
                    }
                }));
            }
        }

        Value::Array(actions)
    }

    fn compute_semantic_tokens(&self, params: &Value) -> Value {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let Some(src) = self.documents.get(uri) else {
            return json!({ "data": [] });
        };

        let Ok((tokens, comments)) = tokenize_with_comments(src) else {
            return json!({ "data": [] });
        };

        let mut fn_names = BTreeSet::new();
        let mut struct_names = BTreeSet::new();
        let mut linear_names = BTreeSet::new();
        let mut const_names = BTreeSet::new();
        let mut curried_params = BTreeSet::new();
        let mut runtime_params = BTreeSet::new();
        let mut cap_names = BTreeSet::new();

        for l in ["SingletonLineage", "MojoBalance", "TailMeltAuth"] {
            linear_names.insert(l.to_string());
        }
        for b in BUILTIN_INTRINSICS {
            fn_names.insert(b.name.to_string());
        }
        for c in CHIA_CONDITIONS {
            struct_names.insert(c.name.to_string());
        }

        if let Ok(ast) = Parser::parse_source(src) {
            for it in &ast.items {
                match it {
                    Item::Fn(f) => {
                        fn_names.insert(f.name.clone());
                        for p in &f.params {
                            if p.is_curried {
                                curried_params.insert(p.name.clone());
                            } else {
                                runtime_params.insert(p.name.clone());
                            }
                        }
                        for n in &f.needs {
                            for seg in n.split('.') {
                                cap_names.insert(seg.to_string());
                            }
                        }
                        for fl in &f.fails {
                            cap_names.insert(fl.clone());
                        }
                    }
                    Item::Struct(s) => {
                        if s.is_linear {
                            linear_names.insert(s.name.clone());
                        } else {
                            struct_names.insert(s.name.clone());
                        }
                    }
                    Item::Const(c) => {
                        const_names.insert(c.name.clone());
                    }
                    Item::TypeAlias(t) => {
                        struct_names.insert(t.name.clone());
                    }
                    Item::Verify(v) => {
                        fn_names.insert(v.name.clone());
                        for p in &v.params {
                            runtime_params.insert(p.name.clone());
                        }
                    }
                    Item::Test(t) => {
                        fn_names.insert(t.name.clone());
                    }
                }
            }
        }

        // Collect (line0, col0, len, token_type, modifiers)
        let mut raw_entries: Vec<(u32, u32, u32, u32, u32)> = Vec::new();

        for c in &comments {
            if !c.is_block {
                let l0 = c.span.line.saturating_sub(1) as u32;
                let c0 = c.span.col.saturating_sub(1) as u32;
                let len = (c.span.end.saturating_sub(c.span.start)) as u32;
                if len > 0 {
                    raw_entries.push((l0, c0, len, 11, 0));
                }
            }
        }

        let mut in_attr = false;
        for tok in &tokens {
            if matches!(tok.kind, TokenKind::Eof) {
                break;
            }
            let l0 = tok.span.line.saturating_sub(1) as u32;
            let c0 = tok.span.col.saturating_sub(1) as u32;
            let len = (tok.span.end.saturating_sub(tok.span.start)) as u32;
            if len == 0 {
                continue;
            }

            if matches!(tok.kind, TokenKind::HashBracket | TokenKind::HashBangBracket) {
                in_attr = true;
                raw_entries.push((l0, c0, len, 7, 0));
                continue;
            }
            if in_attr {
                if matches!(tok.kind, TokenKind::RBracket) {
                    in_attr = false;
                }
                raw_entries.push((l0, c0, len, 7, 0));
                continue;
            }

            let classified = match &tok.kind {
                TokenKind::Import
                | TokenKind::Export
                | TokenKind::Inline
                | TokenKind::Const
                | TokenKind::Struct
                | TokenKind::Linear
                | TokenKind::Type
                | TokenKind::Fn
                | TokenKind::Needs
                | TokenKind::Fails
                | TokenKind::Verify
                | TokenKind::Assume
                | TokenKind::Test
                | TokenKind::Let
                | TokenKind::Emit
                | TokenKind::Consume
                | TokenKind::Assert
                | TokenKind::Fail
                | TokenKind::Raise
                | TokenKind::If
                | TokenKind::Else
                | TokenKind::For
                | TokenKind::In
                | TokenKind::Fold
                | TokenKind::Return
                | TokenKind::Is
                | TokenKind::As
                | TokenKind::Nil
                | TokenKind::True
                | TokenKind::False => Some((0, 0)),
                TokenKind::IntLit(_) | TokenKind::HexBytes(_) => Some((10, 0)),
                TokenKind::StrLit(_) => Some((9, 0)),
                TokenKind::Ident(name) => {
                    if matches!(
                        name.as_str(),
                        "requires" | "ensures" | "decreases" | "ghost" | "spec" | "prove"
                    ) {
                        Some((0, 0))
                    } else if matches!(
                        name.as_str(),
                        "Int"
                            | "Bool"
                            | "Bytes"
                            | "Bytes32"
                            | "PublicKey"
                            | "Any"
                            | "Condition"
                            | "List"
                    ) {
                        Some((3, 0))
                    } else if linear_names.contains(name) {
                        Some((2, 2)) // struct + readonly (linear)
                    } else if struct_names.contains(name) {
                        Some((2, 0))
                    } else if fn_names.contains(name) {
                        Some((1, 0))
                    } else if const_names.contains(name) {
                        Some((5, 2)) // variable + readonly
                    } else if curried_params.contains(name) {
                        Some((4, 4)) // parameter + static (#[curried])
                    } else if runtime_params.contains(name) {
                        Some((4, 0))
                    } else if cap_names.contains(name) {
                        Some((8, 0)) // enumMember (capability / fail tag)
                    } else {
                        Some((5, 0))
                    }
                }
                _ => None,
            };

            if let Some((ty, mods)) = classified {
                raw_entries.push((l0, c0, len, ty, mods));
            }
        }

        raw_entries.sort_by_key(|e| (e.0, e.1));
        let mut encoded: Vec<u32> = Vec::with_capacity(raw_entries.len() * 5);
        let mut prev_line = 0u32;
        let mut prev_col = 0u32;
        for (line, col, len, ty, mods) in raw_entries {
            let d_line = line.saturating_sub(prev_line);
            let d_col = if d_line == 0 {
                col.saturating_sub(prev_col)
            } else {
                col
            };
            encoded.extend_from_slice(&[d_line, d_col, len, ty, mods]);
            prev_line = line;
            prev_col = col;
        }

        json!({ "data": encoded })
    }

    fn compute_hover(&self, params: &Value) -> Value {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let line0 = params
            .get("position")
            .and_then(|p| p.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let ch0 = params
            .get("position")
            .and_then(|p| p.get("character"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let Some(src) = self.documents.get(uri) else {
            return Value::Null;
        };
        let word = word_at_position(src, line0, ch0);
        if word.is_empty() {
            return Value::Null;
        }

        if let Ok(ast) = Parser::parse_source(src) {
            if let Some(md) = describe_symbol_markdown(&word, &ast) {
                return json!({
                    "contents": {
                        "kind": "markdown",
                        "value": md
                    }
                });
            }
        }

        if let Some(md) = describe_builtin_markdown(&word) {
            return json!({
                "contents": {
                    "kind": "markdown",
                    "value": md
                }
            });
        }

        Value::Null
    }

    fn compute_document_symbols(&self, params: &Value) -> Value {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let Some(src) = self.documents.get(uri) else {
            return json!([]);
        };
        let Ok(ast) = Parser::parse_source(src) else {
            return json!([]);
        };

        let mut syms = Vec::new();
        for item in &ast.items {
            let (name, kind, line) = match item {
                Item::Const(c) => (&c.name, 14, c.span.line),
                Item::Struct(s) => (&s.name, 23, s.span.line),
                Item::TypeAlias(t) => (&t.name, 26, t.span.line),
                Item::Fn(f) => (&f.name, 12, f.span.line),
                Item::Verify(v) => (&v.name, 6, v.span.line),
                Item::Test(t) => (&t.name, 6, t.span.line),
            };
            let l0 = line.saturating_sub(1);
            let r = json!({
                "start": { "line": l0, "character": 0 },
                "end": { "line": l0, "character": name.len() }
            });
            syms.push(json!({
                "name": name,
                "kind": kind,
                "range": r,
                "selectionRange": r
            }));
        }
        Value::Array(syms)
    }

    fn compute_definition(&self, params: &Value) -> Value {
        let uri = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let line0 = params
            .get("position")
            .and_then(|p| p.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let ch0 = params
            .get("position")
            .and_then(|p| p.get("character"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let Some(src) = self.documents.get(uri) else {
            return Value::Null;
        };
        let word = word_at_position(src, line0, ch0);
        let Ok(ast) = Parser::parse_source(src) else {
            return Value::Null;
        };

        for item in &ast.items {
            let (name, line) = match item {
                Item::Const(c) => (&c.name, c.span.line),
                Item::Struct(s) => (&s.name, s.span.line),
                Item::TypeAlias(t) => (&t.name, t.span.line),
                Item::Fn(f) => (&f.name, f.span.line),
                Item::Verify(v) => (&v.name, v.span.line),
                Item::Test(t) => (&t.name, t.span.line),
            };
            if name == &word {
                let l0 = line.saturating_sub(1);
                return json!({
                    "uri": uri,
                    "range": {
                        "start": { "line": l0, "character": 0 },
                        "end": { "line": l0, "character": name.len() }
                    }
                });
            }
        }
        Value::Null
    }
}

fn make_completion(
    label: &str,
    kind: u8,
    detail: &str,
    insert_text: &str,
    insert_text_format: u8,
    doc_md: &str,
) -> Value {
    json!({
        "label": label,
        "kind": kind,
        "detail": detail,
        "insertText": insert_text,
        "insertTextFormat": insert_text_format,
        "documentation": {
            "kind": "markdown",
            "value": doc_md
        }
    })
}

fn is_inside_header_brace(src: &str, line0: usize, byte_col: usize, keyword: &str) -> bool {
    let mut window = String::new();
    let start_line = line0.saturating_sub(3);
    for (idx, ln) in src.lines().enumerate().skip(start_line) {
        if idx < line0 {
            window.push_str(ln);
            window.push('\n');
        } else if idx == line0 {
            window.push_str(&ln[..byte_col.min(ln.len())]);
            break;
        }
    }
    let pattern = keyword.to_string();
    if let Some(pos) = window.rfind(&pattern) {
        let tail = &window[pos + pattern.len()..];
        let opens = tail.chars().filter(|c| *c == '{').count();
        let closes = tail.chars().filter(|c| *c == '}').count();
        return opens == 1 && closes == 0;
    }
    false
}

fn find_enclosing_call(src: &str, line0: usize, ch0: usize) -> Option<(String, usize)> {
    let mut prefix = String::new();
    let start_line = line0.saturating_sub(8);
    for (idx, ln) in src.lines().enumerate().skip(start_line) {
        if idx < line0 {
            prefix.push_str(ln);
            prefix.push('\n');
        } else if idx == line0 {
            prefix.push_str(&ln[..ch0.min(ln.len())]);
            break;
        }
    }
    let bytes = prefix.as_bytes();
    let mut depth = 0i32;
    let mut commas = 0usize;
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        match bytes[i] {
            b')' | b']' | b'}' => depth += 1,
            b'(' => {
                if depth == 0 {
                    let mut end = i;
                    while end > 0 && bytes[end - 1].is_ascii_whitespace() {
                        end -= 1;
                    }
                    let mut start = end;
                    while start > 0
                        && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_')
                    {
                        start -= 1;
                    }
                    if start < end {
                        let ident = &prefix[start..end];
                        if !matches!(ident, "if" | "for" | "fold" | "fn" | "verify") {
                            return Some((ident.to_string(), commas));
                        }
                    }
                    return None;
                }
                depth -= 1;
            }
            b',' if depth == 0 => commas += 1,
            _ => {}
        }
    }
    None
}

fn byte_offset_to_line_col(src: &str, byte_offset: usize) -> (usize, usize) {
    let clamped = byte_offset.min(src.len());
    let mut line0 = 0usize;
    let mut col0 = 0usize;
    for b in src.as_bytes()[..clamped].iter() {
        if *b == b'\n' {
            line0 += 1;
            col0 = 0;
        } else {
            col0 += 1;
        }
    }
    (line0, col0)
}

fn describe_builtin_markdown(word: &str) -> Option<String> {
    match word {
        "requires" => {
            return Some(
                "**Blue Function Precondition** `requires { ... }`\n\n- On internal `fn` helpers: `0`-byte compile-time Z3 obligation proven at every call site.\n- On `#[puzzle]` solution parameters: lowered to a runtime CLVM guard (auto-elided to `0` bytes when crash-subsumed).\n- On `#[puzzle]` `#[curried]` parameters: `0` on-chain bytes; enforced in generated `.driver.rs`/`.driver.ts` builders."
                    .to_string(),
            );
        }
        "ensures" => {
            return Some(
                "**Blue Function Postcondition** `ensures { ... }`\n\nDischarged at compile time by Z3 (`:rlimit 500000`) over parameters, `result`, `emitted.*` condition observers, and `spec fn` helpers (`0` CLVM bytes)."
                    .to_string(),
            );
        }
        "decreases" => {
            return Some(
                "**Blue Termination Measure** `decreases { expr }`\n\nProves recursive termination under `#[total]` / `#![total]` by showing `expr >= 0` and strictly decreases across every recursive call."
                    .to_string(),
            );
        }
        "ghost" => {
            return Some(
                "**Blue Zero-Byte Struct Invariant** `ghost name: { expr }`\n\nOccupies `0` runtime CLVM cons slots. Z3 proves `expr` at every struct construction site and assumes `expr` whenever a value of the struct is in scope."
                    .to_string(),
            );
        }
        "prove" => {
            return Some(
                "**Blue Inline Proof Cut** `prove! { expr };`\n\nProves `expr` at the current program point in Z3 and appends it to active path assumptions (`0` on-chain CLVM bytes)."
                    .to_string(),
            );
        }
        "emitted" => {
            return Some(
                "**Blue Postcondition Ledger Observer** `emitted`\n\nAvailable inside `ensures { ... }`:\n- `emitted.created_mojos`: sum of positive `CreateCoin` amounts\n- `emitted.count` / `emitted.count(CreateCoin)`: emitted condition count\n- `emitted.has(CreateCoin { puzzle_hash: ph, amount: amt, .. })`: structural condition witness"
                    .to_string(),
            );
        }
        _ => {}
    }
    for b in BUILTIN_INTRINSICS {
        if b.name == word {
            return Some(format!("```blue\n{}\n```\n\n{}", b.signature, b.summary));
        }
    }
    for c in CHIA_CONDITIONS {
        if c.name == word {
            return Some(format!(
                "```blue\nemit {}\n```\n\n- **CLVM Opcode:** `{}`\n- **Consensus Cost:** `{}`\n- **Required Effect:** `needs {{ {} }}`\n\n{}",
                c.name, c.opcode, c.cost, c.needs_cap, c.summary
            ));
        }
    }
    for (ty, doc) in BUILTIN_TYPES {
        if *ty == word {
            return Some(format!("**Blue Coin-Set Type** `{ty}`\n\n{doc}"));
        }
    }
    None
}

fn describe_symbol_markdown(word: &str, ast: &Module) -> Option<String> {
    for item in &ast.items {
        match item {
            Item::Fn(f) if f.name == word => {
                let params_str = f
                    .params
                    .iter()
                    .map(|p| {
                        if p.is_curried {
                            format!("#[curried] {}: {}", p.name, p.ty.display_name())
                        } else {
                            format!("{}: {}", p.name, p.ty.display_name())
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let prefix_kw = if f.is_spec { "spec fn" } else { "fn" };
                let mut md = format!("```blue\n{prefix_kw} {}({params_str})", f.name);
                if let Some(ret) = &f.ret_ty {
                    md.push_str(&format!(" -> {}", ret.display_name()));
                }
                if !f.needs.is_empty() {
                    md.push_str(&format!("\n  needs {{ {} }}", f.needs.join(", ")));
                }
                if !f.fails.is_empty() {
                    md.push_str(&format!("\n  fails {{ {} }}", f.fails.join(", ")));
                }
                if !f.requires.is_empty() {
                    md.push_str(&format!("\n  requires {{ /* {} clause(s) */ }}", f.requires.len()));
                }
                if !f.ensures.is_empty() {
                    md.push_str(&format!("\n  ensures {{ /* {} clause(s) */ }}", f.ensures.len()));
                }
                md.push_str("\n```\n");

                if f.is_puzzle {
                    if let Ok(cm) = compile_module(&f.name, ast, OptConfig::default()) {
                        let byte_cost = (cm.puzzle_bytes as u64) * COST_PER_BYTE;
                        let proven = cm
                            .z3_outcomes
                            .iter()
                            .filter(|o| matches!(o, VerifyOutcome::Proven { .. }))
                            .count();
                        md.push_str(&format!(
                            "\n**Blue Superoptimized Puzzle Telemetry:**\n- **Bytecode:** `{}` B (`{}` mempool byte cost)\n- **mod_hash:** `0x{}…`\n- **Z3 Proofs:** `{}` proven, `{}` L1 guards erased",
                            cm.puzzle_bytes,
                            byte_cost,
                            &cm.mod_hash[..16.min(cm.mod_hash.len())],
                            proven,
                            cm.crash_subsumed_guards.len()
                        ));
                    }
                }
                return Some(md);
            }
            Item::Struct(s) if s.name == word => {
                let kw = if s.is_linear {
                    "linear struct"
                } else {
                    "struct"
                };
                let fields: Vec<String> = s
                    .fields
                    .iter()
                    .map(|fl| {
                        let ty = fl
                            .ty
                            .as_ref()
                            .map(|t| t.display_name())
                            .unwrap_or_else(|| "Const".into());
                        format!("    {}: {},", fl.name, ty)
                    })
                    .collect();
                return Some(format!(
                    "```blue\n{kw} {} {{\n{}\n}}\n```",
                    s.name,
                    fields.join("\n")
                ));
            }
            Item::Verify(v) if v.name == word => {
                return Some(format!(
                    "**Z3 Formal Invariant Block** `verify {}` (`:rlimit 500000`)",
                    v.name
                ));
            }
            _ => {}
        }
    }
    None
}

fn word_at_position(src: &str, line0: usize, ch0: usize) -> String {
    let Some(line) = src.lines().nth(line0) else {
        return String::new();
    };
    let bytes = line.as_bytes();
    if bytes.is_empty() {
        return String::new();
    }
    let idx = ch0.min(bytes.len() - 1);
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    if !is_id(bytes[idx]) {
        return String::new();
    }
    let mut start = idx;
    while start > 0 && is_id(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = idx;
    while end < bytes.len() && is_id(bytes[end]) {
        end += 1;
    }
    line[start..end].to_string()
}

fn extract_line_col(err: &str) -> (usize, usize) {
    if let Some(at_pos) = err.rfind(" at ") {
        let tail = &err[at_pos + 4..];
        let mut parts = tail.split(|c: char| !c.is_ascii_digit());
        if let (Some(l), Some(c)) = (
            parts.next().and_then(|s| s.parse::<usize>().ok()),
            parts.next().and_then(|s| s.parse::<usize>().ok()),
        ) {
            return (l.saturating_sub(1), c.saturating_sub(1));
        }
    }
    if let Some(l_pos) = err.find("line ") {
        let tail = &err[l_pos + 5..];
        let digits: String = tail.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(l) = digits.parse::<usize>() {
            return (l.saturating_sub(1), 0);
        }
    }
    (0, 0)
}

fn make_lsp_diag(line0: usize, col0: usize, severity: u8, code: &str, message: &str) -> Value {
    json!({
        "range": {
            "start": { "line": line0, "character": col0 },
            "end": { "line": line0, "character": col0 + 12 }
        },
        "severity": severity,
        "code": code,
        "source": "Blue",
        "message": message
    })
}

const MAX_LSP_FRAME_BYTES: usize = 16 * 1024 * 1024;

pub fn read_lsp_frame<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut content_len: Option<usize> = None;
    let mut line = String::new();
    let mut header_lines = 0usize;
    loop {
        line.clear();
        let n = reader.read_line(&mut line).map_err(|e| e.to_string())?;
        if n == 0 {
            return Ok(None);
        }
        header_lines += 1;
        if header_lines > 64 {
            return Err("LSP header line limit (64) exceeded".to_string());
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed
            .strip_prefix("Content-Length:")
            .or_else(|| trimmed.strip_prefix("content-length:"))
        {
            let parsed = rest
                .trim()
                .parse::<usize>()
                .map_err(|e| format!("invalid Content-Length header: {e}"))?;
            content_len = Some(parsed);
        }
    }
    let len =
        content_len.ok_or_else(|| "missing Content-Length header in LSP frame".to_string())?;
    if len > MAX_LSP_FRAME_BYTES {
        return Err(format!(
            "LSP frame Content-Length ({len} bytes) exceeds 16 MiB maximum ({MAX_LSP_FRAME_BYTES} bytes)"
        ));
    }
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf).map_err(|e| e.to_string())?;
    serde_json::from_slice(&buf)
        .map(Some)
        .map_err(|e| format!("invalid LSP JSON payload: {e}"))
}

fn write_raw_lsp<W: Write>(writer: &mut W, payload: &Value) -> Result<(), String> {
    let body = serde_json::to_vec(payload).map_err(|e| e.to_string())?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len()).map_err(|e| e.to_string())?;
    writer.write_all(&body).map_err(|e| e.to_string())?;
    writer.flush().map_err(|e| e.to_string())
}

fn write_lsp_response<W: Write>(writer: &mut W, id: Value, result: Value) -> Result<(), String> {
    write_raw_lsp(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": result
        }),
    )
}

fn write_lsp_error<W: Write>(
    writer: &mut W,
    id: Value,
    code: i32,
    message: &str,
) -> Result<(), String> {
    write_raw_lsp(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": { "code": code, "message": message }
        }),
    )
}

fn write_lsp_notification<W: Write>(
    writer: &mut W,
    method: &str,
    params: Value,
) -> Result<(), String> {
    write_raw_lsp(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "method": method,
            "params": params
        }),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn encode_frame(v: &Value) -> Vec<u8> {
        let b = serde_json::to_vec(v).unwrap();
        let mut out = format!("Content-Length: {}\r\n\r\n", b.len()).into_bytes();
        out.extend_from_slice(&b);
        out
    }

    #[test]
    fn test_blue_lsp_initialize_diagnostics_and_hover_roundtrip() {
        let mut input = Vec::new();
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {}
        })));
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": "file:///demo.blue",
                    "text": "#[puzzle]\nexport fn demo(#[curried] ph: Bytes32, amt: Int)\n  needs { Ledger.CreateCoin } {\n    emit CreateCoin { puzzle_hash: ph, amount: amt, memos: nil };\n}\n"
                }
            }
        })));
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": "file:///demo.blue" },
                "position": { "line": 1, "character": 11 }
            }
        })));
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "method": "exit",
            "params": null
        })));

        let mut server = BlueLanguageServer::new();
        let mut out = Vec::new();
        server.run_stdio(Cursor::new(input), &mut out).unwrap();

        let mut reader = Cursor::new(out);
        let init_resp = read_lsp_frame(&mut reader).unwrap().unwrap();
        assert_eq!(init_resp["result"]["serverInfo"]["name"], "blue-lsp");
        assert!(init_resp["result"]["capabilities"]["completionProvider"].is_object());
        assert!(init_resp["result"]["capabilities"]["signatureHelpProvider"].is_object());
        assert!(init_resp["result"]["capabilities"]["codeActionProvider"].is_object());
        assert!(init_resp["result"]["capabilities"]["semanticTokensProvider"].is_object());

        let diag_notif = read_lsp_frame(&mut reader).unwrap().unwrap();
        assert_eq!(diag_notif["method"], "textDocument/publishDiagnostics");
        assert_eq!(diag_notif["params"]["diagnostics"], json!([]));

        let hover_resp = read_lsp_frame(&mut reader).unwrap().unwrap();
        let md = hover_resp["result"]["contents"]["value"].as_str().unwrap();
        assert!(md.contains("Blue Superoptimized Puzzle Telemetry"));
    }

    #[test]
    fn test_blue_lsp_completions_signature_help_code_actions_and_semantic_tokens() {
        let src = "#[puzzle]\nexport fn demo(#[curried] ph: Bytes32, amt: Int)\n  needs { Ledger.CreateCoin }\n  fails { BadAmt } {\n    assert amt > 0, \"expensive string\";\n    let id = coinid(ph, ph, amt);\n    emit CreateCoin { puzzle_hash: id, amount: amt, memos: nil };\n}\n";
        let mut input = Vec::new();
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": "file:///ide.blue", "text": src }
            }
        })));
        // 1. Completion inside `needs { `
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": "file:///ide.blue" },
                "position": { "line": 2, "character": 10 }
            }
        })));
        // 2. Signature help inside `coinid(ph, ph, ` (activeParameter = 2)
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "textDocument/signatureHelp",
            "params": {
                "textDocument": { "uri": "file:///ide.blue" },
                "position": { "line": 5, "character": 28 }
            }
        })));
        // 3. Code action on string assert line (line 4)
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": "file:///ide.blue" },
                "range": {
                    "start": { "line": 4, "character": 4 },
                    "end": { "line": 4, "character": 20 }
                }
            }
        })));
        // 4. Semantic tokens full
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "id": 13,
            "method": "textDocument/semanticTokens/full",
            "params": {
                "textDocument": { "uri": "file:///ide.blue" }
            }
        })));
        input.extend(encode_frame(&json!({
            "jsonrpc": "2.0",
            "method": "exit",
            "params": null
        })));

        let mut server = BlueLanguageServer::new();
        let mut out = Vec::new();
        server.run_stdio(Cursor::new(input), &mut out).unwrap();

        let mut reader = Cursor::new(out);
        let _diag = read_lsp_frame(&mut reader).unwrap().unwrap();

        let comp_resp = read_lsp_frame(&mut reader).unwrap().unwrap();
        let items = comp_resp["result"]["items"].as_array().unwrap();
        assert!(items.iter().any(|i| i["label"] == "Sig.AggSigMe"));

        let sig_resp = read_lsp_frame(&mut reader).unwrap().unwrap();
        assert_eq!(sig_resp["result"]["activeParameter"], 2);
        assert!(sig_resp["result"]["signatures"][0]["label"]
            .as_str()
            .unwrap()
            .contains("coinid"));

        let ca_resp = read_lsp_frame(&mut reader).unwrap().unwrap();
        let actions = ca_resp["result"].as_array().unwrap();
        assert!(actions.iter().any(|a| a["title"]
            .as_str()
            .unwrap()
            .contains("1-byte typed fail tag")));

        let sem_resp = read_lsp_frame(&mut reader).unwrap().unwrap();
        let sem_data = sem_resp["result"]["data"].as_array().unwrap();
        assert!(sem_data.len() >= 25);
        assert_eq!(sem_data.len() % 5, 0);
    }

    #[test]
    fn lsp01_rejects_oversized_content_length_without_oom() {
        let malicious = b"Content-Length: 99999999999\r\n\r\n{}";
        let mut reader = Cursor::new(&malicious[..]);
        let err = read_lsp_frame(&mut reader).unwrap_err();
        assert!(
            err.contains("exceeds 16 MiB maximum"),
            "LSP-01 expected 16 MiB frame cap error, got: {err}"
        );
    }
}
