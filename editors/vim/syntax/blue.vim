" Vim / Neovim syntax file for Blue (*.blue)
" Language:    Blue (proven.blue — Daughter of Blood and Rue for Verified Chia Smart Coins)
" Maintainer:  Cerebreal Labs, Inc. & Blue Language Contributors
" License:     MIT OR Apache-2.0

if exists("b:current_syntax")
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

" Comments & security/invariant annotations
syn keyword blueTodo            contained TODO FIXME NOTE SAFETY INVARIANT Z3
syn match   blueLineComment     "//.*$" contains=blueTodo,@Spell
syn region  blueBlockComment    start="/\*" end="\*/" contains=blueTodo,@Spell

" Attributes: #[puzzle], #[curried], #[max_cost(N)], #[should_fail]
syn region  blueAttribute       start="#\[" end="\]" oneline

" Declarations, Effects & Control Flow
syn keyword blueDecl            import export inline const struct linear type fn verify test let
syn keyword blueEffectKw        needs fails
syn keyword blueControl         if else for in fold return emit consume assume assert fail is as
syn keyword blueBoolean         true false
syn keyword blueConstant        nil

" Built-in Coin-Set & Linear UTXO Types
syn keyword blueType            Int Bool Bytes Bytes32 PublicKey Any Condition List
syn keyword blueLinearType      SingletonLineage MojoBalance TailMeltAuth

" Canonical Chia Consensus Conditions & Opcodes
syn keyword blueCondition       CreateCoin ReserveCreateCoin AggSigMe AggSigUnsafe
syn keyword blueCondition       AssertMyAmount AssertMyCoinId AssertMyPuzzleHash AssertMyParentId
syn keyword blueCondition       AssertSecondsRelative AssertHeightRelative
syn keyword blueCondition       SendMessage ReceiveMessage Remark RunTailCondition Memos
syn keyword blueBuiltinConst    CREATE_COIN AGG_SIG_ME AGG_SIG_UNSAFE ASSERT_MY_AMOUNT

" Built-in Coin-Set Intrinsics
syn keyword blueIntrinsic       sha256 sha256tree coinid curry_tree_hash divmod gt_bytes
syn keyword blueIntrinsic       strlen concat pubkey_for_exp point_add advance melt

" Blood-in-Blue Capability Namespaces
syn match   blueCapability      "\<\(Ledger\|Sig\|Coin\|Time\|Cat\|Msg\)\.[A-Za-z_][A-Za-z0-9_]*\>"

" Function & Theorem Names
syn match   blueFuncDef         "\<\%(fn\|verify\|test\)\s\+\zs[A-Za-z_][A-Za-z0-9_]*\>"

" String & Numeric Literals
syn region  blueString          start=+"+ skip=+\\\\\|\\"+ end=+"+ contains=blueEscape
syn match   blueEscape          contained +\\[nrt\\"0]+
syn match   blueHexNumber       "\<0[xX][0-9a-fA-F_]\+\>"
syn match   blueDecNumber       "\<[0-9][0-9_]*\>"

" Operators
syn match   blueOperator        "->\|=>\|==\|!=\|>=\|<=\|&&\|||\|\.\.\.\|[+\-*/%=<>!|&]"

hi def link blueTodo            Todo
hi def link blueLineComment     Comment
hi def link blueBlockComment    Comment
hi def link blueAttribute       PreProc
hi def link blueDecl            Keyword
hi def link blueEffectKw        Special
hi def link blueControl         Statement
hi def link blueBoolean         Boolean
hi def link blueConstant        Constant
hi def link blueType            Type
hi def link blueLinearType      StorageClass
hi def link blueCondition       Structure
hi def link blueBuiltinConst    Constant
hi def link blueIntrinsic       Function
hi def link blueCapability      Identifier
hi def link blueFuncDef         Function
hi def link blueString          String
hi def link blueEscape          SpecialChar
hi def link blueHexNumber       Number
hi def link blueDecNumber       Number
hi def link blueOperator        Operator

let b:current_syntax = "blue"

let &cpo = s:cpo_save
unlet s:cpo_save
