# Blue for `oh-my-pi` (`omp`)

First-class **oh-my-pi (`omp`)** IDE and terminal coding-agent integration for **Blue** ([proven.blue](https://proven.blue)).

## Capabilities Included

1. **Native `blue-lsp` Auto-Suggestions, Semantic Highlighting & Hashline Auto-Diagnostics (`lsp.json`)**
   - Automatically launches `blue-lsp` when `omp` opens or edits any `.blue` file (`lsp_diagnostics`, `lsp_hover`, `lsp_definition`, `lsp_symbols`, `lsp_code_actions`, `textDocument/completion`, `textDocument/signatureHelp`, and `textDocument/semanticTokens/full`).
   - Context-aware auto-suggestions for `#[puzzle]` / `#[curried]` / `#[max_cost(N)]`, Blood `needs { ... }` & `fails { ... }` capabilities, `emit` Chia consensus conditions (with opcode & mempool cost previews), `linear struct` handles, struct field projections, and Coin-Set intrinsics.
   - Automatic compile, linear UTXO single-spend, and `BLUE-L001..L007` diagnostics piped directly back into `omp` after every hash-anchored edit.
2. **6 Native `oh-my-pi` Agent Tools (`src/index.ts`)**
   - `blue_check` — Sub-millisecond syntax, `needs`/`fails` capability, `linear struct`, and lint verification.
   - `blue_verify_z3` — Deterministic Z3 (`:rlimit 500000`) theorem proving, Layer-1 crash-subsumption guard erasure, and SHA-256 E-Graph Translation Validation receipts.
   - `blue_profile_mempool` — Chia `clvmr 0.22.0` mempool cost profiler (`12,000 * Bytes + Exec`) and Kraft-6 Huffman variable path audit.
   - `blue_test` — Executes inline `test` and `#[should_fail]` blocks on `clvmr 0.22.0`.
   - `blue_format` — Lossless comment-preserving canonical `blue-fmt` formatting.
   - `blue_migrate_rue` — Automated `.rue` to `.blue` AST migration with zero `unchecked_cast`.
3. **Tree-sitter Grammar, `highlights.scm` & `ast-grep` Structural Rules**
   - `tree-sitter-blue/grammar.js` & `queries/highlights.scm` for syntax-aware structural queries and TUI code rendering.
   - `ast-grep/rules/blue-optimizations.yml` structural lint & rewrite rules (`blue-no-string-assert-payload`, `blue-no-unchecked-cast`, `blue-audit-aggsig-unsafe`).
4. **`proven-blue` TUI Theme & Bundled `SEP-2640` Skills**
   - `themes/proven-blue.json` TUI theme + automatic sync of all 5 `SKILL.md` playbooks into `~/.omp/agent/skills/`.

## One-Command Installation

```bash
bash editors/oh-my-pi/install.sh
```

Or copy `editors/oh-my-pi/lsp.json` into your project's `.omp/lsp.json` and run `omp --extension ./editors/oh-my-pi/src/index.ts`.
