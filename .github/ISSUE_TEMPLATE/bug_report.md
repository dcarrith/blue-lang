---
name: Bug Report
about: Report a non-security bug in the Blue compiler, Z3 verifier, driver codegen, or CLI
title: "[Bug] "
labels: ["bug"]
---

> **Security & Consensus Soundness Notice:** If this issue could allow unsound guard erasure, condition bypass, `mod_hash` non-determinism, or CLVM miscompilation affecting on-chain funds, **do NOT file a public issue** — please report it privately to `security@cerebreal.ai` per [`SECURITY.md`](../../SECURITY.md).

## Environment

- **Blue version (`blue --version` or commit SHA):**
- **Rust toolchain (`rustc --version`):**
- **Z3 version (`z3 --version`):**
- **OS & Architecture:**

## Minimal `.blue` Reproduction

```rust
// Paste minimal .blue program here
```

## Command Executed

```bash
cargo run -p blue-cli -- build repro.blue --out-dir dist
```

## Expected vs. Actual Behavior

- **Expected:**
- **Actual:**
