# Blue Extension for Antigravity, VS Code & Cursor

Provides `.blue` syntax highlighting, language configuration, and automatic `blue-lsp` Language Server Protocol integration (real-time type, `needs`/`fails` capability, `linear struct`, and `blue-lint` diagnostics, Z3 & CLVM mempool cost hovers, lossless `blue fmt` document formatting, and symbol navigation).

## Installation

1. Build and install `blue` and `blue-lsp`:
   ```bash
   cargo install --path crates/blue-cli
   cargo install --path crates/blue-lsp
   ```
2. Symlink or copy `editors/vscode` into your editor extensions directory (e.g. `~/.antigravity/extensions/blue-language` or `~/.vscode/extensions/blue-language`).
