pub mod ast;
pub mod bigint;
pub mod builtins;
pub mod lexer;
pub mod parser;
pub mod stdlib;
pub mod walk;

pub use ast::*;
pub use builtins::{lookup_builtin, BuiltinAvailability, BuiltinSpec, BUILTINS};
pub use lexer::{tokenize, tokenize_with_comments, Comment, Token, TokenKind};
pub use parser::Parser;
pub use stdlib::{expand_std_imports, parse_std_import_spec, STD_PQC_SOURCE};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_blood_style_puzzle_with_needs_fails_linear_and_verify() {
        let src = r#"
            export linear struct SingletonLineage {
                launcher_id: Bytes32,
            }

            verify conservation(my_amount: Int, payout: Int, change: Int) {
                assume payout > 0;
                assume change == my_amount - payout;
                assume change >= 0;
                assert payout + change == my_amount;
            }

            #[puzzle]
            pub_fn_test:
        "#;
        // Let's test a valid full `.blue` source module:
        let _ = src;
        let valid_src = r#"
            export linear struct SingletonLineage {
                launcher_id: Bytes32,
            }

            verify conservation(my_amount: Int, payout: Int, change: Int) {
                assume payout > 0;
                assume change == my_amount - payout;
                assume change >= 0;
                assert payout + change == my_amount;
            }

            #[puzzle]
            export fn pay_grant(
                #[curried] recipient_ph: Bytes32,
                #[curried] change_ph: Bytes32,
                my_amount: Int,
                payout: Int,
                lineage: SingletonLineage,
            ) needs { Coin.AssertAmount, Ledger.CreateCoin }
              fails { NonPositivePayout, InsufficientFunds } {
                assert payout > 0, NonPositivePayout;
                let change = my_amount - payout;
                assert change >= 0, InsufficientFunds;
                consume(lineage, advance, change_ph);
                emit AssertMyAmount { amount: my_amount };
                emit CreateCoin { puzzle_hash: recipient_ph, amount: payout, memos: nil };
            }
        "#;

        let module = Parser::parse_source(valid_src).expect("should parse valid .blue module");
        assert_eq!(module.items.len(), 3);
    }
}
