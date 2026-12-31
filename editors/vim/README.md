# Blue for `vi`, `Vim`, and `Neovim`

Zero-dependency **`vi` / `Vim` 8 & 9** runtime package and native **`Neovim` 0.9–0.11+ `blue-lsp`** integration for **Blue** ([proven.blue](https://proven.blue)).

## Capabilities Included

- **Syntax Highlighting (`syntax/blue.vim` + `ftdetect/blue.vim`)**: Highlights `#[puzzle]`, `#[curried]`, `#[max_cost(N)]`, Blood `needs` / `fails` capability headers, `linear struct` single-spend types (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`), Z3 `verify` / `assume` / `assert` theorems, Chia consensus conditions (`CreateCoin`, `AggSigMe`, `ReserveCreateCoin`), and Coin-Set intrinsics.
- **Zero-Plugin Auto-Suggestions (`autoload/blue.vim`)**: Press `<C-x><C-o>` in plain `Vim` (with zero plugins installed) for instant omni-completion of attributes, `needs` capabilities, `emit` conditions with consensus costs, types, intrinsics, and buffer-local symbols.
- **Smart Indentation & Quickfix (`indent/blue.vim`, `compiler/blue.vim`, `ftplugin/blue.vim`)**: Automatic brace & capability-header indentation plus `:make` / `:BlueCheck`, `:BlueVerify`, `:BlueProfile`, `:BlueTest`, and `:BlueFormat` commands wired directly into Vim's Quickfix (`:copen`) list.
- **Classic `vi` Tag Navigation (`ctags/blue.ctags` & `.exrc`)**: Universal Ctags rules indexing `fn`, `linear struct`, `struct`, `verify`, `test`, `const`, and `type` declarations for `Ctrl-]` tag jumping in POSIX `vi` / `nvi`.
- **Full `blue-lsp` Intelligence (`lua/blue_nvim/init.lua`, `coc.nvim`, `vim-lsp`, `ALE`)**: Real-time LSP auto-suggestions (`textDocument/completion`), active parameter hints (`textDocument/signatureHelp`), CLVM mempool cost hovers (`K`), quick-fix code actions (`BLUE-L001` 1-byte fail tags & missing `needs` headers), semantic tokens, and format-on-save (`blue-fmt`).

## One-Command Installation

```bash
bash editors/vim/install.sh
```

### Enabling `blue-lsp` in Neovim (`init.lua`)

```lua
require("blue_nvim").setup({
  cmd = { "blue-lsp" },
  format_on_save = true,
})
```

### Enabling `blue-lsp` in Vim with `coc.nvim` (`:CocConfig`)

```json
{
  "languageserver": {
    "blue": {
      "command": "blue-lsp",
      "filetypes": ["blue"],
      "rootPatterns": ["Blue.toml", "Cargo.toml", ".blue-cache", ".git"]
    }
  }
}
```

### Classic `vi` (`~/.exrc` + `ctags -R .`)

```ex
set ai ts=4 sw=4
map <F5> :!blue check %<CR>
map <F6> :!blue verify %<CR>
```
