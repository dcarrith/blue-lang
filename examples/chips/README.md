# Chia Ecosystem CHIPs 3-Way & Live `testnet11` Corpus (`36` Puzzles Across `15` CHIP Standards)

Clean-room `MIT OR Apache-2.0` 3-way smart-contract implementations (`108` contracts), `chia_rs` (`MEMPOOL_MODE`, `clvmr 0.22.0`) consensus benchmarks, `#![total]` + `v0.14.1` Z3 contract/termination/relational proofs (`36 / 36` `verified_clean`, `0` `BLUE-V001` warnings), automated `blue migrate` regression suites, and **live on-chain Chia `testnet11` SpendBundle confirmations** across **Chialisp 26** (`*standard-cl-26*`), **Rue `0.13.1`**, and **Blue `0.14.1`**:

1. **CHIP-0005 (`1` puzzle):** `chip0005_singleton_top_layer` — Singleton Top Layer v1.1 odd-output lineage & `-113` melt.
2. **CHIP-0008 (`1` puzzle):** `chip0008_royalty_split` — Proportional NFT royalty & treasury splitter with dust preservation.
3. **CHIP-0014 (`1` puzzle):** `chip0014_partial_offer` — Pro-rata partial offer settlement & residual balance recreation.
4. **CHIP-0021 (`1` puzzle):** `chip0021_nft_fusion` — Multi-component NFT1 burn & deterministic composite mint controller.
5. **CHIP-0037 (`3` puzzles):** `chip0037_cat_v2` (CAT2 Asset Token Ring), `chip0037_eip712_wallet` (EIP-712 Ethereum Typed-Data `keccak256` + `secp256k1` Wallet), `chip0037_multi_coin_controller` (Multi-Coin 1-Signature Delegated Batch Controller).
6. **CHIP-0038 (`1` puzzle):** `chip0038_revocable_cat` — Issuer-revocable CAT (`rCAT`) inner puzzle wrapper.
7. **CHIP-0041 (`1` puzzle):** `chip0041_streaming_payment` — Linear time-vesting XCH/CAT streaming vault with clawback.
8. **CHIP-0043 (`5` puzzles):** `chip0043_mips_1_of_n`, `chip0043_mips_m_of_n`, `chip0043_mips_passkey_member` (WebAuthn Hardware Passkey `secp256r1` Base64url Member), `chip0043_mips_timelock_guard`, `chip0043_p2_delegated_conditions`.
9. **CHIP-0044 (`1` puzzle):** `chip0044_clawback_v2` — Non-custodial sender clawback vs. time-locked recipient claim v2.
10. **CHIP-0045 (`1` puzzle):** `chip0045_option_contract` — American Put & Call Option Contract singleton inner puzzle.
11. **CHIP-0050 (`6` puzzles):** `chip0050_action_layer`, `chip0050_default_finalizer`, `chip0050_reserve_finalizer`, `chip0050_p2_delegated_by_singleton`, `chip0050_slot`, `chip0050_precommit_layer`.
12. **CHIP-0051 (`6` puzzles):** `chip0051_rd_sync`, `chip0051_rd_new_epoch`, `chip0051_rd_commit_incentives`, `chip0051_rd_withdraw_incentives`, `chip0051_rd_initiate_payout`, `chip0051_rd_stake`.
13. **CHIP-0054 (`6` puzzles):** `chip0054_xchandles_register`, `chip0054_xchandles_extend`, `chip0054_xchandles_expire`, `chip0054_xchandles_update`, `chip0054_xchandles_oracle`, `chip0054_xchandles_pricing`.
14. **CHIP-0065 (`1` puzzle):** `chip0065_nft_english_auction` — Anti-sniping NFT English auction bid & increment verifier.
15. **CHIP-0066 (`1` puzzle):** `chip0066_dog_transfer_fee` — Decentralized On-Chain Governance (`DOG`) token transfer-fee layer.

## Verified 3-Way Results (`36 / 36` Clean Sweep, `100%` Spend Output Equivalence)

| CHIP Standard | Puzzles | Chialisp 26 | Rue `0.13.1` | **Blue `0.14.1`** | Blue vs. Rue | Blue vs. Chialisp 26 | Blue Mempool vs. CL26 |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **CHIP-0005 (Singleton v1.1)** | `1` | `976 B` | `791 B` | **`724 B`** | **`-8.47%`** | **`-25.82%`** | **`-25.76%`** |
| **CHIP-0008 (Royalty Splitter)** | `1` | `325 B` | `283 B` | **`235 B`** | **`-16.96%`** | **`-27.69%`** | **`-27.63%`** |
| **CHIP-0014 (Partial Offers)** | `1` | `526 B` | `402 B` | **`392 B`** | **`-2.49%`** | **`-25.48%`** | **`-25.53%`** |
| **CHIP-0021 (NFT1 Fusion)** | `1` | `727 B` | `569 B` | **`529 B`** | **`-7.03%`** | **`-27.24%`** | **`-27.00%`** |
| **CHIP-0037 (CAT2 & EIP-712 Wallet)** | `3` | `2,013 B` | `1,746 B` | **`1,569 B`** | **`-10.14%`** | **`-22.06%`** | **`-20.88%`** |
| **CHIP-0038 (Revocable CATs / rCAT)** | `1` | `693 B` | `549 B` | **`523 B`** | **`-4.74%`** | **`-24.53%`** | **`-24.37%`** |
| **CHIP-0041 (Streaming Payments)** | `1` | `663 B` | `531 B` | **`509 B`** | **`-4.14%`** | **`-23.23%`** | **`-23.13%`** |
| **CHIP-0043 (MIPS Multisig & Passkeys)** | `5` | `2,412 B` | `2,024 B` | **`1,745 B`** | **`-13.78%`** | **`-27.65%`** | **`-25.71%`** |
| **CHIP-0044 (Clawback Standard v2)** | `1` | `401 B` | `367 B` | **`331 B`** | **`-9.81%`** | **`-17.46%`** | **`-17.38%`** |
| **CHIP-0045 (Option Contracts)** | `1` | `906 B` | `718 B` | **`604 B`** | **`-15.88%`** | **`-33.33%`** | **`-33.33%`** |
| **CHIP-0050 (Action Layer & Slots)** | `6` | `3,642 B` | `2,975 B` | **`2,699 B`** | **`-9.28%`** | **`-25.89%`** | **`-25.75%`** |
| **CHIP-0051 (Reward Distributor)** | `6` | `5,395 B` | `4,348 B` | **`4,118 B`** | **`-5.29%`** | **`-23.67%`** | **`-23.57%`** |
| **CHIP-0054 (XCHandles)** | `6` | `6,844 B` | `5,645 B` | **`5,336 B`** | **`-5.47%`** | **`-22.03%`** | **`-21.88%`** |
| **CHIP-0065 (NFT English Auctions)** | `1` | `745 B` | `488 B` | **`420 B`** | **`-13.93%`** | **`-43.62%`** | **`-43.55%`** |
| **CHIP-0066 (DOG Token Standard)** | `1` | `1,101 B` | `800 B` | **`797 B`** | **`-0.38%`** | **`-27.61%`** | **`-27.41%`** |
| **Total (`36 / 36` Individual Wins)** | **`36`** | **`27,369 B`** | **`22,236 B`** | **`20,531 B`** | **`-7.67%`** | **`-24.98%`** | **`-24.61%`** |

## Live Chia `testnet11` On-Chain Confirmation (`36 / 36` Confirmed)

All 36 `.blue` CHIP puzzles were compiled and executed live on Chia `testnet11` (`GENESIS_CHALLENGE = 0x37a90eb5185a9c4439a91ddc98bbadce7b4feba060d50116a067de66bf236615`):

- **Bundle 1 (`34` Blue CHIP puzzles + seed/companion spends):** `83` `CoinSpend`s, `946,498,767` total consensus CLVM + byte cost (`8.60%` of 11B block), confirmed at **`testnet11` block `5,168,498`** (`tx_id: 0x5db4c27792cad0785f7c6a4dedce61a6463c64bc5a05b2c70b1cbd510034c816`).
- **Bundle 2 (`2` relative-timelock Blue CHIP puzzles — `chip0043_mips_timelock_guard` & `chip0050_precommit_layer`):** `4` `CoinSpend`s, `26,102,512` total consensus CLVM + byte cost (`0.24%` of 11B block), confirmed at **`testnet11` block `5,168,505`** (`tx_id: 0xa8778793ca46dbe1187e25321b4af3303fe44e018700a148b62adbb093a6a96f`).

See [`TESTNET11_LIVE_BENCHMARK.md`](TESTNET11_LIVE_BENCHMARK.md) and [`testnet11_chips_live_report.json`](testnet11_chips_live_report.json) for all 36 confirmed on-chain `testnet11` coin IDs, block heights, and consensus costs, and [`BENCHMARK_CHIPS_3WAY.md`](BENCHMARK_CHIPS_3WAY.md) / [`benchmark_chips_3way.json`](benchmark_chips_3way.json) for full 3-way compiler comparisons.

## Running Verification, Migration & Benchmarks

```bash
# 1. Format, lint, execute upstream Rue -> Blue migration tests, and verify Z3 + protocol closure
cargo test -p blue-migrate
cargo run --release -p blue-cli -- fmt --check examples/chips/blue
cargo run --release -p blue-cli -- lint --deny-warnings examples/chips/blue
cargo run --release -p blue-cli -- vp examples/chips/blue

# 2. Run Blue CLI 36-puzzle / 15-CHIP bytecode comparison table
cargo run --release -p blue-cli -- bench --chips

# 3. Re-compile all 108 puzzles from source & verify 36/36 live chia_rs MEMPOOL_MODE spend equivalence
python3 examples/chips/benchmark_chips_3way.py

# 4. Prevalidate the 2-bundle live testnet11 SpendBundle harness locally against TESTNET11_CONSTANTS
PYTHONPATH=examples/chips python3 examples/chips/testnet11_chips_live_benchmark.py --mode prevalidate
```
