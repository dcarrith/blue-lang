# Security Policy

Because **Blue** (`blue-lang`) compiles smart-transaction puzzles directly into consensus-critical Chia Lisp Virtual Machine (CLVM) bytecode and SpendBundle drivers securing on-chain assets, compiler soundness and codegen integrity bugs are treated as critical security issues.

---

## Supported Versions

| Version | Supported |
| :--- | :---: |
| `0.5.x` | Yes |
| `< 0.5.0` | No (upgrade to `>= 0.5.5`) |

---

## In-Scope Compiler & Driver Vulnerability Classes

We treat the following classes of defects as high/critical severity:

1. **CLVM Codegen & Serialization Miscompilation (`blue-hir`, `blue-egraph`, `blue-clvm`):**
   - Any e-graph rewrite rule, strict-`i` lowering, path-arithmetic computation, or Huffman environment tree layout that alters observable Chia condition outputs or causes non-equivalent consensus execution under `clvmr` (`ChiaDialect`).
2. **Unsound Z3 Guard Erasure (`blue-verify`):**
   - Any case where adversarial Layer-1 `ClvmVal` crash-subsumption erases a runtime guard for an untrusted solution input without downstream strict CLVM operations provably faulting before condition emission.
3. **Capability & Linear Resource Bypass (`blue-types`):**
   - Any control-flow path that allows an undeclared Chia condition effect (`needs`) to emit or allows a `linear struct` capability handle (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`) to be duplicated or silently dropped without faulting (`(x)`).
4. **Cross-Machine `mod_hash` Non-Determinism:**
   - Any platform-dependent ordering or non-deterministic Z3 resource budget that causes identical `.blue` source files and flags to produce different `sha256tree` `mod_hash` digests across architectures.
5. **Off-Chain SpendBundle Driver & Clear-Signing ABI Desynchronization (`blue-codegen`):**
   - Any mismatch between curried puzzle parameter positions/hashes and generated `*.driver.rs`, `*.driver.ts`, or `SEP-2640` / `CHIP-0043` `*.abi.json` descriptors.

---

## Reporting a Vulnerability

**Please do NOT open a public GitHub issue or pull request for suspected consensus, verifier, or soundness vulnerabilities.**

Report security vulnerabilities privately via [GitHub Private Vulnerability Reporting](https://github.com/dcarrith/blue-lang/security/advisories/new):

- **Advisory Portal:** `https://github.com/dcarrith/blue-lang/security/advisories/new`
- **Summary Prefix:** `[SECURITY][Blue] <brief summary>`

Please include:
1. A minimal `.blue` reproduction program (and adversarial CLVM solution hex, if applicable).
2. The `blue --version`, `rustc --version`, and `z3 --version` used.
3. Expected vs. observed CLVM disassembly (`blue inspect`), `mod_hash`, or `clvmr` output.

### Coordinated Disclosure Timeline

- **Acknowledgment:** Within **48 hours** of receipt.
- **Triage & Soundness Reproduction:** Within **5 business days**.
- **Patch & Advisory Publication:** Coordinated release of a patched `blue-lang` version and regression test prior to public technical disclosure.
