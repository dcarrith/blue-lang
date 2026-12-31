# 3-Way Consensus CLVM Benchmark: CHIP-0050, CHIP-0051 & CHIP-0054

- **VM & Consensus Flags:** `chia_rs.run_chia_program` (`MEMPOOL_MODE`, `clvmr 0.22.0`, `12,000` cost/byte)
- **Compilers:** Chialisp 26 (`chialisp 0.7.0`, `*standard-cl-26*`) vs. Rue `0.13.1` vs. **Blue `0.8.0`** (`Z3 :rlimit 500000` + Two-Sorted E-Graph)
- **Condition & Output Equivalence:** `18/18` bit-for-bit identical CLVM spend outputs verified across all 3 compilers

## Suite Summary by CHIP

| CHIP Standard | Puzzles | Chialisp 26 | Rue 0.13.1 | Blue 0.8.0 | Blue vs. Rue | Blue vs. Chialisp 26 | Blue Mempool Delta vs. CL26 |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **CHIP-0050 (Action Layer & Slots)** | 6 | 3,642 B | 2,975 B | **2,717 B** | `-8.67%` | `-25.40%` | `-25.27%` |
| **CHIP-0051 (Reward Distributor)** | 6 | 5,395 B | 4,348 B | **4,118 B** | `-5.29%` | `-23.67%` | `-23.57%` |
| **CHIP-0054 (XCHandles)** | 6 | 6,844 B | 5,645 B | **5,336 B** | `-5.47%` | `-22.03%` | `-21.88%` |
| **Total (All 18 CHIP Puzzles)** | **18** | **15,881 B** | **12,968 B** | **12,171 B** | **`-6.15%`** | **`-23.36%`** | **`-23.23%`** |

## Per-Puzzle Bytecode & Consensus Mempool Cost Ledger (`Exec + 12,000 * Bytes`)

| Puzzle | CHIP | Chialisp 26 | Rue 0.13.1 | Blue 0.8.0 | Size vs. Rue | Size vs. CL26 | Blue Mempool Cost | Mempool vs. Rue | Mempool vs. CL26 |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `chip0050_action_layer` | CHIP-0050 | 923 B | 762 B | **698 B** | `-8.40%` | `-24.38%` | `8,417,548` | `-8.38%` | `-24.35%` |
| `chip0050_default_finalizer` | CHIP-0050 | 439 B | 366 B | **329 B** | `-10.11%` | `-25.06%` | `3,977,657` | `-10.03%` | `-24.89%` |
| `chip0050_reserve_finalizer` | CHIP-0050 | 885 B | 648 B | **615 B** | `-5.09%` | `-30.51%` | `7,451,026` | `-5.04%` | `-30.33%` |
| `chip0050_p2_delegated_by_singleton` | CHIP-0050 | 438 B | 365 B | **328 B** | `-10.14%` | `-25.11%` | `3,974,133` | `-10.04%` | `-24.93%` |
| `chip0050_slot` | CHIP-0050 | 432 B | 375 B | **336 B** | `-10.40%` | `-22.22%` | `4,076,781` | `-10.29%` | `-21.99%` |
| `chip0050_precommit_layer` | CHIP-0050 | 525 B | 459 B | **411 B** | `-10.46%` | `-21.71%` | `4,959,361` | `-10.40%` | `-21.62%` |
| `chip0051_rd_sync` | CHIP-0051 | 403 B | 272 B | **267 B** | `-1.84%` | `-33.75%` | `3,220,366` | `-1.81%` | `-33.67%` |
| `chip0051_rd_new_epoch` | CHIP-0051 | 941 B | 784 B | **729 B** | `-7.02%` | `-22.53%` | `8,819,074` | `-6.95%` | `-22.41%` |
| `chip0051_rd_commit_incentives` | CHIP-0051 | 883 B | 770 B | **725 B** | `-5.84%` | `-17.89%` | `8,790,259` | `-5.78%` | `-17.76%` |
| `chip0051_rd_withdraw_incentives` | CHIP-0051 | 1,054 B | 886 B | **858 B** | `-3.16%` | `-18.60%` | `10,391,402` | `-3.12%` | `-18.47%` |
| `chip0051_rd_initiate_payout` | CHIP-0051 | 940 B | 765 B | **706 B** | `-7.71%` | `-24.89%` | `8,528,371` | `-7.74%` | `-24.85%` |
| `chip0051_rd_stake` | CHIP-0051 | 1,174 B | 871 B | **833 B** | `-4.36%` | `-29.05%` | `10,054,879` | `-4.41%` | `-28.99%` |
| `chip0054_xchandles_register` | CHIP-0054 | 1,665 B | 1,402 B | **1,321 B** | `-5.78%` | `-20.66%` | `16,095,917` | `-5.69%` | `-20.45%` |
| `chip0054_xchandles_extend` | CHIP-0054 | 1,022 B | 829 B | **797 B** | `-3.86%` | `-22.02%` | `9,658,660` | `-3.81%` | `-21.88%` |
| `chip0054_xchandles_expire` | CHIP-0054 | 1,179 B | 971 B | **898 B** | `-7.52%` | `-23.83%` | `10,906,455` | `-7.42%` | `-23.64%` |
| `chip0054_xchandles_update` | CHIP-0054 | 1,487 B | 1,217 B | **1,191 B** | `-2.14%` | `-19.91%` | `14,401,916` | `-2.12%` | `-19.81%` |
| `chip0054_xchandles_oracle` | CHIP-0054 | 694 B | 606 B | **558 B** | `-7.92%` | `-19.60%` | `6,773,901` | `-7.83%` | `-19.44%` |
| `chip0054_xchandles_pricing` | CHIP-0054 | 797 B | 620 B | **571 B** | `-7.90%` | `-28.36%` | `6,891,786` | `-7.87%` | `-28.28%` |
