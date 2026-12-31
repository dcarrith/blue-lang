# Live Chia `testnet11` On-Chain Benchmark: 36 Blue CHIP Puzzles Across 15 CHIP Standards

- **Network & Genesis Challenge:** Chia `testnet11` (`0x37a90eb5185a9c4439a91ddc98bbadce7b4feba060d50116a067de66bf236615`)
- **Consensus Validation:** `chia_rs.validate_clvm_and_signature` + `check_time_locks` (`TESTNET11_CONSTANTS`, `MEMPOOL_MODE`, `clvmr 0.22.0`) + live on-chain block confirmation via `https://testnet11.api.coinset.org`
- **Puzzles Executed & Confirmed On-Chain:** **`36/36`** (`15` CHIP standards)
- **Bundle 1 (`34` Blue CHIP puzzles + seed/companion spends):** `83` CoinSpends, confirmed at **`testnet11` block `5,168,498`**, total bundle CLVM + byte cost `946,498,767` (`8.60%` of 11B block)
- **Bundle 2 (`2` relative-timelock Blue CHIP puzzles):** `4` CoinSpends, confirmed at **`testnet11` block `5,168,505`**, total bundle CLVM + byte cost `26,102,512` (`0.24%` of 11B block)
- **Wallet Funding Coin Spent:** `0x4458dcf17e6f913f4db614d133f1e01739a8fd00eb179ec737fe3ef41baa01f9` -> Change Coin `0x72007f7b12c3a07c4804d217e78e0995c7c9904a20c1a22b40862b349de312f3` (`57,500,001,635` mojos total seeded + priority fees)

## Confirmed On-Chain `testnet11` Coin Ledger (`36/36` Blue CHIP Puzzles)

| Puzzle | CHIP | Bundle | Confirmed Block | Spent Block | `testnet11` Coin ID | Blue Bytes | CLVM Exec Cost | Module Mempool Cost |
| :--- | :---: | :---: | ---: | ---: | :--- | ---: | ---: | ---: |
| `chip0005_singleton_top_layer` | CHIP-0005 | `b1` | `5,168,498` | `5,168,498` | `0x292e0ae59869...26275bf3` | **732 B** | `37,464` | `8,821,464` |
| `chip0008_royalty_split` | CHIP-0008 | `b1` | `5,168,498` | `5,168,498` | `0x5391b76601b0...80375559` | **235 B** | `19,390` | `2,839,390` |
| `chip0014_partial_offer` | CHIP-0014 | `b1` | `5,168,498` | `5,168,498` | `0x55528cc8d746...17ac686d` | **392 B** | `20,528` | `4,724,528` |
| `chip0021_nft_fusion` | CHIP-0021 | `b1` | `5,168,498` | `5,168,498` | `0x92bfdb1be636...33db27c6` | **529 B** | `76,007` | `6,424,007` |
| `chip0037_cat_v2` | CHIP-0037 | `b1` | `5,168,498` | `5,168,498` | `0x2d71fce6e835...5f0cef7d` | **1,221 B** | `123,318` | `14,775,318` |
| `chip0037_eip712_wallet` | CHIP-0037 | `b1` | `5,168,498` | `5,168,498` | `0x61611d207182...2869a3b1` | **295 B** | `1,326,204` | `4,866,204` |
| `chip0037_multi_coin_controller` | CHIP-0037 | `b1` | `5,168,498` | `5,168,498` | `0xbb65952f4285...6ef64fc2` | **127 B** | `16,542` | `1,540,542` |
| `chip0038_revocable_cat` | CHIP-0038 | `b1` | `5,168,498` | `5,168,498` | `0xc846bbf5e24e...94e1ae20` | **523 B** | `47,978` | `6,323,978` |
| `chip0041_streaming_payment` | CHIP-0041 | `b1` | `5,168,498` | `5,168,498` | `0x04cee324c41f...d70ce29e` | **509 B** | `31,514` | `6,139,514` |
| `chip0043_mips_1_of_n` | CHIP-0043 | `b1` | `5,168,498` | `5,168,498` | `0x5c25d6eea6e6...d88d9a9a` | **254 B** | `51,363` | `3,099,363` |
| `chip0043_mips_m_of_n` | CHIP-0043 | `b1` | `5,168,498` | `5,168,498` | `0xfc36d1a8345b...cf9e401c` | **439 B** | `92,945` | `5,360,945` |
| `chip0043_mips_passkey_member` | CHIP-0043 | `b1` | `5,168,498` | `5,168,498` | `0x5db59fa804b5...a4cd47fd` | **778 B** | `2,262,678` | `11,598,678` |
| `chip0043_mips_timelock_guard` | CHIP-0043 | `b2` | `5,168,498` | `5,168,505` | `0xe3da15c08c38...b1943622` | **185 B** | `5,749` | `2,225,749` |
| `chip0043_p2_delegated_conditions` | CHIP-0043 | `b1` | `5,168,498` | `5,168,498` | `0xbb33d0c999a4...9e50944d` | **113 B** | `13,462` | `1,369,462` |
| `chip0044_clawback_v2` | CHIP-0044 | `b1` | `5,168,498` | `5,168,498` | `0xefab77c47462...27d25858` | **331 B** | `19,669` | `3,991,669` |
| `chip0045_option_contract` | CHIP-0045 | `b1` | `5,168,498` | `5,168,498` | `0x6ad3f57acd18...1ad15b74` | **604 B** | `39,768` | `7,287,768` |
| `chip0050_action_layer` | CHIP-0050 | `b1` | `5,168,498` | `5,168,498` | `0x727c80d8bab8...7f7afaa7` | **688 B** | `430,817` | `8,686,817` |
| `chip0050_default_finalizer` | CHIP-0050 | `b1` | `5,168,498` | `5,168,498` | `0xf45452161b7b...96e68562` | **329 B** | `29,657` | `3,977,657` |
| `chip0050_p2_delegated_by_singleton` | CHIP-0050 | `b1` | `5,168,498` | `5,168,498` | `0xd7921ac3cf6a...5870f4f6` | **328 B** | `38,131` | `3,974,131` |
| `chip0050_precommit_layer` | CHIP-0050 | `b2` | `5,168,498` | `5,168,505` | `0xc53a5bbe7d3c...4fe5940a` | **411 B** | `27,357` | `4,959,357` |
| `chip0050_reserve_finalizer` | CHIP-0050 | `b1` | `5,168,498` | `5,168,498` | `0x52f60f7373c6...79444eaa` | **615 B** | `71,018` | `7,451,018` |
| `chip0050_slot` | CHIP-0050 | `b1` | `5,168,498` | `5,168,498` | `0x87ea47d27746...eb298318` | **328 B** | `44,591` | `3,980,591` |
| `chip0051_rd_commit_incentives` | CHIP-0051 | `b1` | `5,168,498` | `5,168,498` | `0xa3917ecdd85b...7a90c5cb` | **725 B** | `90,259` | `8,790,259` |
| `chip0051_rd_initiate_payout` | CHIP-0051 | `b1` | `5,168,498` | `5,168,498` | `0x2bdeb214f46d...4fa23809` | **706 B** | `56,371` | `8,528,371` |
| `chip0051_rd_new_epoch` | CHIP-0051 | `b1` | `5,168,498` | `5,168,498` | `0x905d01bd00cb...5aa9f6ea` | **729 B** | `70,974` | `8,818,974` |
| `chip0051_rd_stake` | CHIP-0051 | `b1` | `5,168,498` | `5,168,498` | `0x6ee123981892...12127a85` | **833 B** | `58,879` | `10,054,879` |
| `chip0051_rd_sync` | CHIP-0051 | `b1` | `5,168,498` | `5,168,498` | `0xa43b9f627c19...b517528f` | **267 B** | `16,366` | `3,220,366` |
| `chip0051_rd_withdraw_incentives` | CHIP-0051 | `b1` | `5,168,498` | `5,168,498` | `0x66ab86a42fae...ba3f7a2b` | **858 B** | `95,402` | `10,391,402` |
| `chip0054_xchandles_expire` | CHIP-0054 | `b1` | `5,168,498` | `5,168,498` | `0x6bdefdc021a7...64c15dca` | **898 B** | `130,455` | `10,906,455` |
| `chip0054_xchandles_extend` | CHIP-0054 | `b1` | `5,168,498` | `5,168,498` | `0x70c7875c97c5...c02dd212` | **797 B** | `94,660` | `9,658,660` |
| `chip0054_xchandles_oracle` | CHIP-0054 | `b1` | `5,168,498` | `5,168,498` | `0xa1486e6fb998...5436a39a` | **558 B** | `77,901` | `6,773,901` |
| `chip0054_xchandles_pricing` | CHIP-0054 | `b1` | `5,168,498` | `5,168,498` | `0xf9aefbfbb1dd...16e4911f` | **571 B** | `39,786` | `6,891,786` |
| `chip0054_xchandles_register` | CHIP-0054 | `b1` | `5,168,498` | `5,168,498` | `0x65e05ac36841...6c9a4755` | **1,321 B** | `243,917` | `16,095,917` |
| `chip0054_xchandles_update` | CHIP-0054 | `b1` | `5,168,498` | `5,168,498` | `0x5a2fa1224683...2bd675ca` | **1,191 B** | `109,916` | `14,401,916` |
| `chip0065_nft_english_auction` | CHIP-0065 | `b1` | `5,168,498` | `5,168,498` | `0x9d6532c90fd2...348f4756` | **420 B** | `24,223` | `5,064,223` |
| `chip0066_dog_transfer_fee` | CHIP-0066 | `b1` | `5,168,498` | `5,168,498` | `0xf1b2291296d3...ab0c9dfa` | **797 B** | `95,249` | `9,659,249` |
