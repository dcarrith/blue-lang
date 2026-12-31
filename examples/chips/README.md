# Chia Ecosystem CHIPs 3-Way Corpus (`CHIP-0050`, `CHIP-0051` & `CHIP-0054`)

Clean-room `MIT OR Apache-2.0` 3-way smart-contract implementations and `chia_rs` (`MEMPOOL_MODE`, `clvmr 0.22.0`) consensus benchmarks across **Chialisp 26** (`*standard-cl-26*`), **Rue `0.13.1`**, and **Blue `0.8.0`**, authored directly from the public-domain `CC0-1.0` Chia Improvement Proposals and `Apache-2.0` `chia-wallet-sdk` ABI specifications:

- **[CHIP-0050](https://github.com/Chia-Network/chips/pull/165) — Action Layer, Slots & Precommit Layer (`6` puzzles × `3` languages = `18` contracts):**
  - `chip0050_action_layer`: Multi-action singleton inner puzzle with Merkle action selector verification and `(ephemeral . persistent)` truth threading.
  - `chip0050_default_finalizer`: Default singleton self-recreation finalizer.
  - `chip0050_reserve_finalizer`: Reserve-backed `-42` `ReserveCreateCoin` (`CREATE_COIN`) + CHIP-0025 bidirectional reserve handshake finalizer.
  - `chip0050_p2_delegated_by_singleton`: Reserve CAT/XCH vault inner puzzle controlled by singleton `SendMessage` delegation.
  - `chip0050_slot`: 0-mojo doubly-linked neighbor/value storage slot (`Slot32`).
  - `chip0050_precommit_layer`: 2-phase front-running protection coin (`spend` to singleton vs. time-locked user `refund`).
- **[CHIP-0051](https://github.com/Chia-Network/chips/pull/165) — Reward Distributor (`6` puzzles × `3` languages = `18` contracts):**
  - `chip0051_rd_sync`: Continuous per-second reward accrual sync action.
  - `chip0051_rd_new_epoch`: Epoch rollover, clawback reserve accounting, and manager fee split.
  - `chip0051_rd_commit_incentives`: Precommit-anchored epoch reward injection.
  - `chip0051_rd_withdraw_incentives`: Pre-epoch incentive clawback with commitment fee retention.
  - `chip0051_rd_initiate_payout`: Reward-slot accumulator withdrawal and `-42` reserve payout trigger.
  - `chip0051_rd_stake`: NFT/DID custody lock and unstake share delta adjustment.
- **[CHIP-0054](https://github.com/Chia-Network/chips/pull/192) — XCHandles Decentralized Naming Registry (`6` puzzles × `3` languages = `18` contracts):**
  - `chip0054_xchandles_register`: Sorted doubly-linked `<s` (`>s`) slot uniqueness proof and precommit-settled handle registration.
  - `chip0054_xchandles_extend`: Multi-period active handle expiration extension.
  - `chip0054_xchandles_expire`: Post-expiry Dutch auction replacement and slot re-anchoring.
  - `chip0054_xchandles_update`: 2-phase relative-block-height time-locked owner/resolution update.
  - `chip0054_xchandles_oracle`: Non-mutating CHIP-0025 puzzle-to-puzzle handle resolution oracle.
  - `chip0054_xchandles_pricing`: Length/digit factor pricing and 28-halving exponential Dutch auction puzzle.

## Verified 3-Way Results (`18 / 18` Clean Sweep, `100%` Spend Output Equivalence)

| CHIP Standard | Puzzles | Chialisp 26 | Rue `0.13.1` | **Blue `0.8.0`** | Blue vs. Rue | Blue vs. Chialisp 26 | Blue Mempool vs. CL26 |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **CHIP-0050 (Action Layer & Slots)** | `6` | `3,642 B` | `2,975 B` | **`2,717 B`** | **`-8.67%`** | **`-25.40%`** | **`-25.27%`** |
| **CHIP-0051 (Reward Distributor)** | `6` | `5,395 B` | `4,348 B` | **`4,118 B`** | **`-5.29%`** | **`-23.67%`** | **`-23.57%`** |
| **CHIP-0054 (XCHandles)** | `6` | `6,844 B` | `5,645 B` | **`5,336 B`** | **`-5.47%`** | **`-22.03%`** | **`-21.88%`** |
| **Total (`18 / 18` Individual Wins)** | **`18`** | **`15,881 B`** | **`12,968 B`** | **`12,171 B`** | **`-6.15%`** | **`-23.36%`** | **`-23.23%`** |

## Running Verification & Benchmarks

```bash
# 1. Format, lint, execute inline clvmr tests, and verify SpendBundle protocol closure + Z3 proofs
cargo run --release -p blue-cli -- fmt --check examples/chips/blue
cargo run --release -p blue-cli -- lint --deny-warnings examples/chips/blue
cargo run --release -p blue-cli -- test examples/chips/blue
cargo run --release -p blue-cli -- vp examples/chips/blue

# 2. Run Blue CLI CHIP bytecode comparison table
cargo run --release -p blue-cli -- bench --chips

# 3. Re-compile all 54 puzzles from source & verify 18/18 live chia_rs MEMPOOL_MODE spend equivalence
python3 examples/chips/benchmark_chips_3way.py
```

See [`BENCHMARK_CHIPS_3WAY.md`](BENCHMARK_CHIPS_3WAY.md) and [`benchmark_chips_3way.json`](benchmark_chips_3way.json) for per-puzzle bytecode sizes, execution costs, and total mempool costs.
