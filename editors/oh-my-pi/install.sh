#!/usr/bin/env bash
# ==============================================================================
# editors/oh-my-pi/install.sh — One-Command oh-my-pi (omp) Setup for Blue
# Configures blue-lsp, the @proven-blue/omp-extension tools, Tree-sitter/ast-grep
# grammars, the proven-blue TUI theme, and the 5 SEP-2640 Blue SKILL.md playbooks.
# ==============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
OMP_AGENT_DIR="${OMP_AGENT_DIR:-${HOME}/.omp/agent}"

echo ">>> [1/4] Ensuring blue & blue-lsp binaries are built and on PATH..."
if command -v cargo >/dev/null 2>&1 && [[ -f "${REPO_ROOT}/Cargo.toml" ]]; then
  cargo build --release --manifest-path "${REPO_ROOT}/Cargo.toml" -p blue-cli -p blue-lsp
  mkdir -p "${HOME}/.local/bin"
  ln -sf "${REPO_ROOT}/target/release/blue" "${HOME}/.local/bin/blue"
  ln -sf "${REPO_ROOT}/target/release/blue-lsp" "${HOME}/.local/bin/blue-lsp"
  echo "  ✓ Linked ~/.local/bin/blue and ~/.local/bin/blue-lsp"
fi

echo ">>> [2/4] Registering blue-lsp in ${OMP_AGENT_DIR}/lsp.json..."
mkdir -p "${OMP_AGENT_DIR}"
LSP_TARGET="${OMP_AGENT_DIR}/lsp.json"
if [[ ! -f "${LSP_TARGET}" ]]; then
  cp "${SCRIPT_DIR}/lsp.json" "${LSP_TARGET}"
elif command -v node >/dev/null 2>&1; then
  LSP_TARGET="${LSP_TARGET}" SRC_LSP="${SCRIPT_DIR}/lsp.json" node -e '
    const fs = require("node:fs");
    const target = process.env.LSP_TARGET;
    const incoming = JSON.parse(fs.readFileSync(process.env.SRC_LSP, "utf8"));
    const existing = JSON.parse(fs.readFileSync(target, "utf8"));
    existing.servers = Object.assign({}, existing.servers || {}, incoming.servers);
    fs.writeFileSync(target, JSON.stringify(existing, null, 2) + "\n");
  '
fi
echo "  ✓ Configured blue-lsp in ${LSP_TARGET}"

echo ">>> [3/4] Installing @proven-blue/omp-extension & proven-blue TUI theme..."
EXT_DIR="${OMP_AGENT_DIR}/extensions/proven-blue"
THEME_DIR="${OMP_AGENT_DIR}/themes"
mkdir -p "${EXT_DIR}/src" "${EXT_DIR}/tree-sitter-blue/queries" "${EXT_DIR}/ast-grep/rules" "${THEME_DIR}"
cp "${SCRIPT_DIR}/package.json" "${EXT_DIR}/package.json"
cp "${SCRIPT_DIR}/lsp.json" "${EXT_DIR}/lsp.json"
cp "${SCRIPT_DIR}/src/index.ts" "${EXT_DIR}/src/index.ts"
cp "${SCRIPT_DIR}/tree-sitter-blue/grammar.js" "${EXT_DIR}/tree-sitter-blue/grammar.js"
cp "${SCRIPT_DIR}/tree-sitter-blue/queries/highlights.scm" "${EXT_DIR}/tree-sitter-blue/queries/highlights.scm"
cp "${SCRIPT_DIR}/ast-grep/rules/blue-optimizations.yml" "${EXT_DIR}/ast-grep/rules/blue-optimizations.yml"
cp "${SCRIPT_DIR}/themes/proven-blue.json" "${THEME_DIR}/proven-blue.json"
echo "  ✓ Installed extension at ${EXT_DIR} and theme at ${THEME_DIR}/proven-blue.json"

echo ">>> [4/4] Syncing 5 SEP-2640 Blue SKILL.md playbooks into ${OMP_AGENT_DIR}/skills/..."
if [[ -d "${REPO_ROOT}/skills" ]]; then
  mkdir -p "${OMP_AGENT_DIR}/skills"
  cp -R "${REPO_ROOT}/skills/"* "${OMP_AGENT_DIR}/skills/"
  echo "  ✓ Synced 5 Blue smart-contract & Z3 verification skills"
fi

echo "✓ oh-my-pi (omp) integration for Blue (proven.blue) is ready!"
