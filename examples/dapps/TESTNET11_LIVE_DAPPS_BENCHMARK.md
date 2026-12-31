# Live Chia `testnet11` On-Chain Benchmark: `Pot Potato` Multi-Snatch, `ClawbackV2`, `10 -> 2` Bag Collapse & Keyless Royalty Fan-Out

- **Network & Genesis Challenge:** Chia `testnet11` (`0x37a90eb5185a9c4439a91ddc98bbadce7b4feba060d50116a067de66bf236615`)
- **Original Protocol Attribution:** Cameron Cooper ([`cameroncooper/pot-potato`](https://github.com/cameroncooper/pot-potato), `0BSD`)
- **Confirmed On-Chain Block Height:** **`testnet11` block `5,168,651`** (`tx_id`: `0x09033a1b809f4290c94740dc545d591f3fd065d4ba9096aed72d78bba645e7ed`)
- **Atomic Lifecycle Bundle:** `16` `CoinSpend`s | Total Consensus CLVM + Byte Cost: `256,387,087` (`2.33%` of 11B block)
- **Compiled Modules Executed Live:** `pot_potato.blue` (**`1,322 B`**, `mod_hash = 0xd0443f0202d6333f402e116c180ab52e65a43ac91849779d17566d5754d68354`) + `pot_potato_v2.blue` (**`1,346 B`**, `MAX_BAG_SIZE = 14`, `mod_hash = 0xfce8786cd471b4dbdbc4b4012a569cd87717f8c051418f6adb1166c166c2b5bb`)
- **Final `ClawbackV2` Pot Coins Routed to Wallet (`0x8fbd05420f9e9d77894519a64f37e4924fdb2d5782c6e9c2d330a5d4ff6fac13`):**
  - `pot_potato.blue` (`3.0 tXCH` pot): `0x57e42a593545095c78fb1ac43ecfa4a937a2c35e683155deb62617f45955f3dd`
  - `pot_potato_v2.blue` (`1.0 tXCH` pot, `0` launch dust): `0x1db559e71132cb6d0aca07f8f9b15d6ed5677b74fb586c37fed9c85e41477292`
  - Collapsed 2-Level Nested Royalty Child Coin (spent keylessly in same block): `0x85c511e2c2ea70e86a9d31a10ce490133bd20c0ff8f22106ba45fb66b809a7e5`

## Confirmed On-Chain `testnet11` Game Lifecycle Spends

| Game Stage | Covenant / Puzzle | Confirmed Block | `testnet11` Coin ID | Reveal Bytes | CLVM Exec Cost | Full Reveal Mempool Cost |
| :--- | :--- | ---: | :--- | ---: | ---: | ---: |
| `hop1_ping_pong_repeat_duel` | `pot_potato.blue (direct covenant)` | `5,168,651` | `0x03675e674c62...e659c1bf` | `1,867 B` | `391,832` | `23,287,832` |
| `hop1_keyless_royalty_fanout` | `quoted_royalty_bag (10 payouts)` | `5,168,651` | `0x1dfb0367425d...db2f9134` | `449 B` | `20` | `5,400,020` |
| `hop2_clawback_v2_bag_collapse_10_to_2` | `ClawbackV2(p2_1_of_n -> pot_potato.blue)` | `5,168,651` | `0xeb02d7a13a2f...fd1b31e7` | `328 B` | `2,548,122` | `30,904,122` |
| `hop2_keyless_royalty_fanout` | `quoted_royalty_bag (10 payouts, repeat top holder 2x)` | `5,168,651` | `0xb7b507b5a7b1...6a6b9cd0` | `449 B` | `20` | `5,400,020` |
| `hop3_clawback_v2_post_collapse_snatch` | `ClawbackV2(p2_1_of_n -> pot_potato.blue)` | `5,168,651` | `0x8f295a70efa6...8ff025a6` | `328 B` | `2,228,600` | `26,372,600` |
| `hop3_keyless_collapsed_root_fanout` | `quoted_royalty_bag_root (size=2 -> direct + nested child)` | `5,168,651` | `0xfdb7f9e3cdde...316446d9` | `98 B` | `20` | `1,188,020` |
| `hop3_keyless_collapsed_nested_child_fanout` | `quoted_royalty_bag_nested_child (10 collapsed holders)` | `5,168,651` | `0x85c511e2c2ea...b809a7e5` | `449 B` | `20` | `5,400,020` |
| `v2_zero_dust_bootstrap_snatch` | `pot_potato_v2.blue (MAX_BAG_SIZE=14, 0-dust launch)` | `5,168,651` | `0xeca6af2a19e7...05a29169` | `1,446 B` | `160,813` | `18,004,813` |
