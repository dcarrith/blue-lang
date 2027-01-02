//! Test `CHIP-0068` Chialisp `(verify cost index ...)` migration to `clvm_verify(...)`.

use blue_fmt::format_source;
use blue_migrate::{migrate_to_blue, MigrateOptions};

#[test]
fn chialisp_chip0068_verify_migrates_to_clvm_verify() {
    let clsp = r#"(mod (EXPECTED_HASH preimage)
        (if (not (verify 500 "sha256" preimage EXPECTED_HASH))
            (list (list 70 EXPECTED_HASH))
            (x)
        )
    )"#;
    let migrated =
        migrate_to_blue(clsp, &MigrateOptions::default()).expect("migrate chialisp verify");
    assert!(
        migrated.blue_source.contains("clvm_verify(500, \"sha256\""),
        "migrated source was:\n{}",
        migrated.blue_source
    );
    let formatted = format_source(&migrated.blue_source).expect("format migrated");
    assert_eq!(migrated.blue_source, formatted);
}
