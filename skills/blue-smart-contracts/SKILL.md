---
name: blue-smart-contracts
description: Author, format, lint, test, and compile Chia Blockchain smart coins in Blue (Blood and Rue) with static types, #[curried] puzzle reveals, capability effects, and dual-target Rust/TypeScript drivers.
version: 0.14.0
---

# Writing Chia Smart Contracts in Blue (`blue-smart-contracts`)

**Blue** (`[Bl]ood + R[ue] = Blue`) is the formally verified, Two-Sorted E-Graph superoptimizing smart-contract language for the **Chia Lisp Virtual Machine (`clvmr 0.22.0`)**. Use this skill whenever generating, editing, testing, or packaging `.blue` smart coins and SpendBundle drivers.

## 1. Canonical `.blue` Module Anatomy

Every deployable smart coin declares:
1. Optional `#![total]` module-level totality header, `import <lib>::*;`, `export const`, `export struct` (with optional zero-byte `ghost <name>: { <invariant_expr> },` refinement fields), `spec fn`, and `linear struct` definitions.
2. Compile-time `verify <theorem>(...) { assume ...; assert ...; }` invariants and inline function contracts (`requires { ... }`, `ensures { ... }` referencing `result`, `decreases { <expr> }`, and `prove! { <expr> };` cut lemmas) proven by Z3 (`:rlimit 500000`).
3. Exactly one `#[puzzle]` entrypoint (`export fn <name>(#[curried] ..., ...)`) annotated with:
   - `#[total]` (or module `#![total]`) so `blue lint` (`BLUE-V001`) and Z3 verify zero unguarded arithmetic/slice/projection traps.
   - `#[curried]` on parameters bound into the coin's `Q_CURRY` puzzle hash (`mod_hash`). Preconditions in `requires { ... }` referencing only `#[curried]` parameters cost `0` on-chain bytes (exported in `<name>.abi.json`), while preconditions on untrusted `solution` inputs automatically emit fail-closed L1 `(x)` guards.
   - `ensures { ... }` invariants (including `emitted.created_mojos`, `emitted.count`, and `emitted.has(...)` condition observers).
   - `needs { ... }` listing every consensus condition capability the puzzle (or its transitive callees) may emit.
   - `fails { ... }` listing PascalCase revert tags (compiled to 1-byte `(x)` on-chain, saving 12,000 mempool cost units per ASCII error byte).
   - Optional `#[max_cost(N)]` enforcing a target-aware symbolic worst-case and concrete mempool cost ceiling (`12,000 * puzzle_bytes + exec_cost`).
4. Inline `test <name>() { ... }` and `#[should_fail] test <name>() { ... }` blocks executed directly on `clvmr 0.22.0` (`ChiaDialect`).

```blue
verify conservation(my_amount: Int, payout: Int) {
    assume my_amount >= payout && payout > 0;
    assert (my_amount - payout) >= 0;
}

#[puzzle]
#[max_cost(4500000)]
export fn treasury_payout(
    #[curried] admin_pk: PublicKey,
    #[curried] change_ph: Bytes32,
    my_amount: Int,
    recipient_ph: Bytes32,
    payout: Int,
) needs { Sig.AggSigMe, Coin.AssertAmount, Ledger.CreateCoin }
  fails { NonPositivePayout, InsufficientBalance } {
    assert payout > 0, NonPositivePayout;
    assert my_amount >= payout, InsufficientBalance;

    emit AggSigMe {
        public_key: admin_pk,
        message: tree_hash([recipient_ph, payout]),
    };
    emit AssertMyAmount { amount: my_amount };
    emit CreateCoin { puzzle_hash: recipient_ph, amount: payout, memos: nil };
    let remainder = my_amount - payout;
    if remainder > 0 {
        emit CreateCoin { puzzle_hash: change_ph, amount: remainder, memos: nil };
    }
}
```

## 2. Built-In Types, Conditions & CLVM Intrinsics

- **Primitive Types:** `Int` (arbitrary-precision CLVM signed integer), `Bytes`, `Bytes32` (32-byte digest/puzzle hash), `PublicKey` (48-byte BLS12-381 G1 key), `String`, `Bool`, `nil`, `Any`, tuples `(A, B)`, lists `List<T>`, unions `T | nil`, and first-class closures `fn(A, ...rest: Any) -> R`.
- **Consensus Conditions & Required `needs` Capabilities:**
  - `CreateCoin { puzzle_hash, amount, memos }` / `ReserveCreateCoin { puzzle_hash, amount }` (`-42` reserve routing) -> `Ledger.CreateCoin`
  - `RunTailCondition { tail_reveal, tail_solution }` -> `Cat.RunTail`
  - `AggSigMe { public_key, message }` -> `Sig.AggSigMe` | `AggSigUnsafe { public_key, message }` -> `Sig.AggSigUnsafe`
  - `SendMessage { mode, message, receiver }` (`66`) -> `Msg.Send` | `ReceiveMessage { mode, message, sender }` (`67`) -> `Msg.Receive`
  - `CreateCoinAnnouncement { message }` (`60`) -> `Announce.Coin` | `AssertCoinAnnouncement { id }` (`61`) -> `Announce.AssertCoin`
  - `CreatePuzzleAnnouncement { message }` (`62`) -> `Announce.Puzzle` | `AssertPuzzleAnnouncement { id }` (`63`) -> `Announce.AssertPuzzle`
  - `AssertMyAmount` (`73`) -> `Coin.AssertAmount`, `AssertMyPuzzleHash` (`72`) -> `Coin.AssertPuzzleHash`, `AssertMyCoinId` (`70`) -> `Coin.AssertCoinId`, `AssertMyParentId` (`71`) -> `Coin.AssertParentId`
  - `AssertSecondsRelative` (`80`), `AssertSecondsAbsolute` (`81`), `AssertHeightRelative` (`82`), `AssertHeightAbsolute` (`83`), `AssertBeforeSecondsRelative` (`84`), `AssertBeforeSecondsAbsolute` (`85`), `AssertBeforeHeightRelative` (`86`), `AssertBeforeHeightAbsolute` (`87`) -> `Time.Assert`
- **Built-In Intrinsics:** `sha256(a, b, ...)`, `tree_hash(val)` (type-unrolled at compile time on known structs/tuples/atoms; native `sha256tree` opcode on `--target hf2`), `tree_hash_atom(x)`, `tree_hash_pair(l, r)`, `curry_tree_hash(mod_hash, [h1, h2, ...])`, runtime `curry(module, args...)`, `coinid(parent_id, puzzle_hash, amount)`, `divmod(a, b)` -> `(Int, Int)`, `gt_bytes(a, b)` -> `Bool` (CLVM `>s`), `strlen`, `concat`, `substr`, `keccak256_verify(data, hash)`, `secp256k1_verify` / `secp256r1_verify`, `bytes.length`, `bytes[i..j]`, and list `.first` / `.rest`. `blue-syntax::BUILTINS` is the single registry the compiler and the language server share.
- **BLS12-381 (live on mainnet):** `point_add` / `g1_add`, `pubkey_for_exp`, `g1_subtract`, `g1_multiply`, `g1_negate`, `g2_add`, `g2_subtract`, `g2_multiply`, `g2_negate`, `g1_map`, `g2_map`, `bls_pairing_identity`, `bls_verify`. `PublicKey` (G1, 48 B) and `Signature` (G2, 96 B) literals are length- and subgroup-checked at compile time, and `+`, `-`, unary `-` and `* Int` on points map to the G1/G2 opcodes (Rue-compatible).
- **Integers:** literals are arbitrary precision (for example the BLS group order), and `%` compiles to the native 1-byte modulus opcode with CLVM floor semantics.
- **Closures:** `fn(x: Int) => x + k` or `fn(x: Int) -> Int { ... }`. Direct calls of a `let`-bound closure are inlined; escaping closures become programs with only the referenced outer variables curried in. Closures cannot capture `linear` capabilities.
- **Consensus target:** `blue --target mainnet` (default, today's mempool rules) or `blue --target hf2` (hard fork 2: native `sha256tree`, `keccak256(x)` as a value, 1-byte secp opcodes, `modpow`). `blue build` on mainnet prints how many bytes `hf2` would save.

## 3. Mandatory Verification & Build Pipeline

Always run all five gates before shipping a `.blue` puzzle or SpendBundle protocol:

```bash
blue fmt --check path/to/puzzles
blue lint --deny-warnings path/to/puzzles
blue verify --no-cache path/to/puzzles
blue test path/to/puzzles
blue vp path/to/puzzles
blue build path/to/puzzle.blue --out-dir dist --opt mempool
```

`blue build` emits `<name>.clvm.hex`, `<name>.driver.rs`, zero-dependency `<name>.driver.ts`, `<name>.abi.json` (`blue-chip0043-abi/v2` with embedded Z3 per-puzzle relational translation proof receipts, `curriedPreconditions`, and AnTT `trustTier` / `axioms` metadata), and `mod_hashes.json`.
