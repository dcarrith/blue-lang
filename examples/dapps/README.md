# Ecosystem dApps & Games 3-Way & Live `testnet11` Corpus (`Pot Potato`)

3-way smart-contract implementations, `chia_rs` (`MEMPOOL_MODE`, `clvmr 0.22.0`) consensus benchmarks across 5 game phases, zero-edit `blue migrate` unit-test suites, and **live multi-snatch, `ClawbackV2`, `10 -> 2` recursive bag-collapse, and 2-level keyless royalty fan-out confirmations on Chia `testnet11`**:

- **Original Protocol & `potato.rue` Attribution:** Cameron Cooper ([`cameroncooper/pot-potato`](https://github.com/cameroncooper/pot-potato), `0BSD` License).
- **Chialisp 26, Blue 1:1 Wire-Compatible & Blue v2 Protocol-Upgraded Implementations:** Dual-licensed `MIT OR Apache-2.0`.

## Contracts Included

1. **`rue/puzzles/pot_potato.rue` (`1,460 B` in Rue `0.13.1`):** Upstream `potato.rue` self-replicating `ClawbackV2` (`p2_1_of_n` + `augmented_condition`) + recursive `"secure the bag"` (`MAX_BAG_SIZE = 10`) hot-potato game covenant.
2. **`chialisp/pot_potato.clsp` (`2,148 B` in Chialisp 26):** Clean-room `*standard-cl-26*` implementation producing `100%` bit-for-bit identical spend outputs across all 5 game scenarios.
3. **`blue/pot_potato.blue` (`1,322 B` in Blue `0.14.1`, `-9.45%` vs. Rue, `-38.45%` vs. Chialisp 26):**
   - `100%` wire- and output-identical to `pot_potato.rue` across all 5 game phases (`0` `unchecked_cast`s — Z3 proves `#![total]` termination, zero-byte `ghost bag_invariants` on `struct Bag`, `add_to_bag` postconditions, and `add_to_bag::new_bag_conditions_is_Pair_crash_subsumption` across `14` Z3 obligations with `0` extra bytes, `verified_clean` relational translation proof, and `3/3` upstream inline `test` blocks passing on `clvmr 0.22.0`).
   - Short-circuits `increment_amount_if_found` in `O(1)` on recipient match, cutting runtime CLVM execution cost during top-of-bag ping-pong bidding duels by **`-3.77%`** (`407,194 -> 391,850`).
4. **`blue/pot_potato_v2.blue` (`1,346 B` in Blue `0.14.1` — Protocol-Upgraded Companion, `14` Z3 Proofs):**
   - Expands `MAX_BAG_SIZE` from `10` to **`14`** (`13` collapsed per nested child coin vs. `9` -> **`-30.77%` fewer keyless royalty-tree fan-out transactions** across long rounds) while its 14-holder collapse spend (`16,694,510` mempool cost) **still beats Rue `0.13.1`'s 10-holder collapse spend (`17,963,948`, `-7.07%`)**!
   - Elides the uncompensated 0-mojo dust royalty coin on launch (`royalties.amount == 0`), cutting bootstrap CLVM execution cost by **`-7.30%`**.

## Live Chia `testnet11` Multi-Phase Confirmation (`Block 5,168,651`)

Executed live via [`testnet11_dapps_live_benchmark.py`](testnet11_dapps_live_benchmark.py) and confirmed on-chain at **`testnet11` block `5,168,651`** (`tx_id: 0x09033a1b809f4290c94740dc545d591f3fd065d4ba9096aed72d78bba645e7ed`, `16` `CoinSpend`s, `256,387,087` total consensus cost = `2.33%` of an 11B block). See [`TESTNET11_LIVE_DAPPS_BENCHMARK.md`](TESTNET11_LIVE_DAPPS_BENCHMARK.md) and [`BENCHMARK_DAPPS_3WAY.md`](BENCHMARK_DAPPS_3WAY.md).

## Running Verification & Benchmarks

```bash
cargo test -p blue-migrate
cargo run --release -p blue-cli -- fmt --check examples/dapps/blue
cargo run --release -p blue-cli -- lint --deny-warnings examples/dapps/blue
cargo run --release -p blue-cli -- test examples/dapps/blue
cargo run --release -p blue-cli -- vp examples/dapps/blue
cargo run --release -p blue-cli -- bench --dapps
python3 examples/dapps/benchmark_dapps_3way.py
PYTHONPATH=examples/chips python3 examples/dapps/testnet11_dapps_live_benchmark.py --mode prevalidate
```
