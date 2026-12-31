#!/usr/bin/env bash
# ==============================================================================
# editors/vim/install.sh — One-Command vi / Vim / Neovim Setup for Blue
# Installs native Vim 8/9 & Neovim pack plugin, Universal Ctags definitions for
# classic vi tag jumping (Ctrl-]), and links blue + blue-lsp binaries.
# ==============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

echo ">>> [1/4] Building and linking blue & blue-lsp binaries..."
if command -v cargo >/dev/null 2>&1 && [[ -f "${REPO_ROOT}/Cargo.toml" ]]; then
  cargo build --release --manifest-path "${REPO_ROOT}/Cargo.toml" -p blue-cli -p blue-lsp
  mkdir -p "${HOME}/.local/bin"
  ln -sf "${REPO_ROOT}/target/release/blue" "${HOME}/.local/bin/blue"
  ln -sf "${REPO_ROOT}/target/release/blue-lsp" "${HOME}/.local/bin/blue-lsp"
  echo "  ✓ Linked ~/.local/bin/blue and ~/.local/bin/blue-lsp"
fi

echo ">>> [2/4] Installing native Vim 8/9 package (~/.vim/pack/proven-blue/start/blue-vim)..."
VIM_PACK="${HOME}/.vim/pack/proven-blue/start/blue-vim"
mkdir -p "${VIM_PACK}"
cp -R "${SCRIPT_DIR}/ftdetect" "${SCRIPT_DIR}/syntax" "${SCRIPT_DIR}/indent" "${SCRIPT_DIR}/ftplugin" "${SCRIPT_DIR}/autoload" "${SCRIPT_DIR}/compiler" "${VIM_PACK}/"
echo "  ✓ Installed Vim runtime files at ${VIM_PACK}"

echo ">>> [3/4] Installing native Neovim package (~/.local/share/nvim/site/pack/proven-blue/start/blue-vim)..."
NVIM_PACK="${XDG_DATA_HOME:-${HOME}/.local/share}/nvim/site/pack/proven-blue/start/blue-vim"
mkdir -p "${NVIM_PACK}"
cp -R "${SCRIPT_DIR}/ftdetect" "${SCRIPT_DIR}/syntax" "${SCRIPT_DIR}/indent" "${SCRIPT_DIR}/ftplugin" "${SCRIPT_DIR}/autoload" "${SCRIPT_DIR}/compiler" "${SCRIPT_DIR}/lua" "${NVIM_PACK}/"
echo "  ✓ Installed Neovim runtime & blue_nvim Lua LSP module at ${NVIM_PACK}"

echo ">>> [4/4] Installing Universal Ctags rules (~/.ctags.d/blue.ctags) for classic vi Ctrl-] navigation..."
mkdir -p "${HOME}/.ctags.d"
cp "${SCRIPT_DIR}/ctags/blue.ctags" "${HOME}/.ctags.d/blue.ctags"
echo "  ✓ Installed ~/.ctags.d/blue.ctags"

echo "✓ vi, Vim, and Neovim support for Blue (proven.blue) is installed!"
