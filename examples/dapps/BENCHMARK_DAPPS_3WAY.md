# 3-Way Consensus CLVM Benchmark: Ecosystem dApps & Games (`Pot Potato` Covenant)

- **Original Protocol & `potato.rue` Attribution:** Cameron Cooper ([`cameroncooper/pot-potato`](https://github.com/cameroncooper/pot-potato), `0BSD` License)
- **VM & Consensus Flags:** `chia_rs.run_chia_program` (`MEMPOOL_MODE`, `clvmr 0.22.0`, `12,000` cost/byte)
- **Condition & Output Equivalence (`pot_potato` v1):** `5/5` game phases produce **100% bit-for-bit identical CLVM conditions** across Chialisp 26, Rue `0.13.1`, and **Blue** (`0` `unchecked_cast`s, `3/3` upstream unit tests passing)

## 1. Compiled Module Bytecode Size (`pot_potato` 1:1 Wire-Compatible Covenant)

| Covenant Module | Chialisp 26 | Rue `0.13.1` | **Blue** | Blue vs. Rue | Blue vs. Chialisp 26 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `pot_potato` (`MAX_BAG_SIZE = 10`) | `2,148 B` | `1,460 B` | **`1,322 B`** | **`-9.45%`** | **`-38.45%`** |
| `pot_potato_v2.blue` (`MAX_BAG_SIZE = 14`, 0-dust launch) | n/a | n/a | **`1,346 B`** | **`-7.81%`** *(vs Rue v1)* | **`-37.34%`** *(vs CL26 v1)* |

## 2. Per-Phase Runtime CLVM Execution & Mempool Cost (`Exec + 12,000 * Bytes`)

| Game Scenario | CL26 Exec | Rue Exec | **Blue Exec** | Exec vs. Rue | Rue Mempool Cost | **Blue Mempool Cost** | Mempool vs. Rue | Mempool vs. CL26 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Bootstrap / Snatch #1 (empty bag 0 -> 1) | `187,008` | `173,479` | **`173,480`** | `+0.00%` | `17,693,479` | **`16,037,480`** | **`-9.36%`** | **`-38.23%`** |
| Ping-Pong Bidding War (repeat top holder #1, bag = 10) | `451,013` | `407,194` | **`391,850`** | `-3.77%` | `17,927,194` | **`16,255,850`** | **`-9.32%`** | **`-38.02%`** |
| Mid-Bag Repeat Snatch (repeat holder #5, bag = 10) | `451,013` | `407,194` | **`398,414`** | `-2.16%` | `17,927,194` | **`16,262,414`** | **`-9.29%`** | **`-37.99%`** |
| New Player Snatch #10 (filling bag 9 -> 10) | `435,870` | `394,162` | **`394,091`** | `-0.02%` | `17,914,162` | **`16,258,091`** | **`-9.24%`** | **`-37.97%`** |
| Bag-Collapse Snatch #11 (collapsing 10 oldest -> nested child coin, size 10 -> 2) | `490,902` | `443,948` | **`443,608`** | `-0.08%` | `17,963,948` | **`16,307,608`** | **`-9.22%`** | **`-37.92%`** |

## 3. Gameplay & Economic Impact Summary

- **Higher Fee-Per-Cost Sniping Density:** Blue shrinks `pot_potato` from `1,460 B` (Rue `0.13.1`) and `2,148 B` (Chialisp 26) down to **`1,322 B` (`-9.45%` vs. Rue, `-38.45%` vs. CL26)**, saving **`1,656,340` mempool cost units** on every snatch.
- **Faster Head-to-Head Ping-Pong Bidding Duels:** Short-circuiting `increment_amount_if_found` on recipient match cuts runtime CLVM execution cost during top-of-bag repeat duels from `407,194` to **`391,850` (`-3.77%` exec cost)** while preserving 100% bit-for-bit output equivalence.
- **`pot_potato_v2.blue` (`MAX_BAG_SIZE = 14` + Zero-Dust Bootstrap):** Collapses `13` prior holders per nested child coin instead of `9` (**`-30.77%` fewer keyless royalty-tree fan-out transactions**) while its 14-holder collapse spend (`16,694,510` mempool cost) STILL beats Rue `0.13.1`'s 10-holder collapse spend (`17,963,948`, **`-7.07%`**), and cuts bootstrap CLVM execution cost by **`-7.30%`** by eliding the 0-mojo dust royalty coin.
