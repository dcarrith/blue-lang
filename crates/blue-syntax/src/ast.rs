//! Abstract Syntax Tree (AST) for Blue (**Bl**ood + R**ue**).
//!
//! Captures Blood's capability effects (`needs` / `fails`), lifetime-free linear capabilities
//! (`linear struct`), first-class Z3 `verify` invariant blocks, inline `test` blocks,
//! parametric `#[max_cost(N)]` ceilings, and Chia CLVM `#[puzzle]` ABI layout.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Module {
    #[serde(default)]
    pub is_total: bool,
    #[serde(default)]
    pub is_pqc_strict: bool,
    pub imports: Vec<String>,
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Item {
    Const(ConstDecl),
    Struct(StructDecl),
    TypeAlias(TypeAliasDecl),
    Fn(FnDecl),
    Verify(VerifyDecl),
    Test(TestDecl),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstDecl {
    pub exported: bool,
    pub is_inline: bool,
    pub name: String,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructDecl {
    pub exported: bool,
    pub is_linear: bool,
    pub name: String,
    pub fields: Vec<StructField>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructField {
    pub name: String,
    pub ty: Option<TypeExpr>,
    pub fixed_value: Option<Expr>,
    /// Improper-tail spread field (`...rest: List<T>`), packed directly as the final cons pair's `rest`!
    pub is_rest_spread: bool,
    /// Zero-byte compile-time Z3 invariant field (`ghost odd: { val % 2 == 1 }`).
    #[serde(default)]
    pub is_ghost: bool,
    #[serde(default)]
    pub ghost_invariant: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeAliasDecl {
    pub exported: bool,
    pub name: String,
    pub target: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PuzzleAbi {
    /// Standard Chia right-leaning `curry` + `solution` list (`cat_v2` & `singleton_top_layer_v1_1` compatible).
    ChiaStandard,
    /// Frequency-weighted Huffman binary tree even at entrypoint.
    PackedHuffman,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub is_curried: bool,
    #[serde(default)]
    pub is_rest_spread: bool,
    pub name: String,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnDecl {
    pub exported: bool,
    pub is_inline: bool,
    pub is_puzzle: bool,
    /// Pure compile-time specification helper (`spec fn`) unfolded inside Z3 contracts (`0` CLVM bytes).
    #[serde(default)]
    pub is_spec: bool,
    /// Strict trap-freedom & termination mode (`#[total]` or module `#![total]`).
    #[serde(default)]
    pub is_total: bool,
    /// Explicit opt-out from module-wide `#![total]` (`#[partial]`).
    #[serde(default)]
    pub is_partial: bool,
    pub abi: PuzzleAbi,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Option<TypeExpr>,
    /// Blood-style typed capabilities (`needs { Ledger.CreateCoin, Coin.AssertAmount }`).
    pub needs: Vec<String>,
    /// Blood-style typed error channels (`fails { InsufficientFunds, NonPositiveAmount }`).
    pub fails: Vec<String>,
    /// Inline Z3 precondition clauses (`requires { ... }`).
    #[serde(default)]
    pub requires: Vec<Expr>,
    /// Inline Z3 postcondition clauses (`ensures { ... }`).
    #[serde(default)]
    pub ensures: Vec<Expr>,
    /// Well-founded non-negative termination measure for recursive `#[total]` functions (`decreases { ... }`).
    #[serde(default)]
    pub decreases: Option<Expr>,
    /// Optional compile-time & test-time mempool cost ceiling (`#[max_cost(30_000_000)]`).
    #[serde(default)]
    pub max_cost: Option<u64>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub body: Vec<VerifyStmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifyStmt {
    Assume(Expr),
    Assert(Expr),
    Let { name: String, value: Expr },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestDecl {
    pub name: String,
    #[serde(default)]
    pub should_fail: bool,
    #[serde(default)]
    pub max_cost: Option<u64>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeExpr {
    Named(String), // Int, Bool, Bytes, Bytes32, PublicKey, Any, Condition, MojoBalance, SingletonLineage, etc.
    Nil,
    Unit,
    List(Box<TypeExpr>),
    Tuple(Vec<TypeExpr>),
    Union(Vec<TypeExpr>),
    Fn {
        params: Vec<Param>,
        ret: Box<TypeExpr>,
    },
}

impl TypeExpr {
    pub fn display_name(&self) -> String {
        match self {
            Self::Named(n) => n.clone(),
            Self::Nil => "nil".to_string(),
            Self::Unit => "()".to_string(),
            Self::List(inner) => format!("List<{}>", inner.display_name()),
            Self::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(Self::display_name).collect();
                format!("({})", parts.join(", "))
            }
            Self::Union(parts) => parts
                .iter()
                .map(Self::display_name)
                .collect::<Vec<_>>()
                .join(" | "),
            Self::Fn { params, ret } => {
                let ps: Vec<String> = params
                    .iter()
                    .map(|p| {
                        let dots = if p.is_rest_spread { "..." } else { "" };
                        format!("{dots}{}: {}", p.name, p.ty.display_name())
                    })
                    .collect();
                format!("fn({}) -> {}", ps.join(", "), ret.display_name())
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stmt {
    Let {
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
        span: Span,
    },
    /// Module-local struct destructuring (`let MyLinear { field_a, field_b: alias, .. } = expr;`).
    LetStructDestructure {
        struct_name: String,
        bindings: Vec<(String, String)>,
        allow_omitted: bool,
        value: Expr,
        span: Span,
    },
    /// Zero-byte inline Z3 cut lemma (`prove! { expr };`).
    Prove {
        expr: Expr,
        span: Span,
    },
    /// `emit CreateCoin { puzzle_hash, amount, memos };` (Appends to destination-passing `needs` accumulator!)
    Emit {
        condition: Expr,
        span: Span,
    },
    /// `consume(token, sink_expr);` (Consumes a linear capability handle!)
    Consume {
        token: String,
        action: String,
        args: Vec<Expr>,
        span: Span,
    },
    /// `assert cond, FailureTag_or_Msg;`
    Assert {
        cond: Expr,
        fail_tag: Option<String>,
        span: Span,
    },
    /// `fail FailureTag;` -> compiles to 1-byte `(x)` on-chain, rich tag off-chain!
    Fail {
        tag: String,
        span: Span,
    },
    If {
        cond: Expr,
        then_branch: Vec<Stmt>,
        else_branch: Option<Vec<Stmt>>,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Expr(Expr),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
    UShr,
    Eq,
    Ne,
    Gt,
    Ge,
    Lt,
    Le,
    BitAnd,
    BitOr,
    BitXor,
    LogAnd,
    LogOr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ListItem {
    Elem(Expr),
    Spread(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Expr {
    Int(i128),
    /// Integer literal too large for `i128`, stored as its minimal CLVM atom bytes
    /// together with the source text (kept for `blue fmt`).
    BigInt {
        bytes: Vec<u8>,
        text: String,
    },
    Bytes(Vec<u8>),
    Str(String),
    Bool(bool),
    Nil,
    Ident(String),
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Field {
        base: Box<Expr>,
        field: String,
    },
    /// Byte indexing `s[i]` -> `(substr s i (+ i 1))`.
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    /// Byte slice `s[a..b]`, `s[..b]`, `s[a..]` -> `(substr s ...)`.
    Slice {
        base: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
    },
    /// Type test `x is nil` or `x is StructName` (eligible for Z3 crash-subsumption erasure!).
    IsType {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    Cast {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
    },
    /// First-class CLVM closure / delegated puzzle application `callee(a, ...rest)`.
    Invoke {
        callee: Box<Expr>,
        args: Vec<ListItem>,
    },
    StructInit {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    ListLit(Vec<ListItem>),
    Tuple(Vec<Expr>),
    Block {
        stmts: Vec<Stmt>,
        expr: Box<Expr>,
    },
    IfExpr {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    /// Closure literal `fn(x: Int) => x + 1` or `fn(x: Int) -> Int { ... }`. Captured outer
    /// variables are curried into the closure program; direct calls are inlined.
    Lambda {
        params: Vec<Param>,
        ret_ty: Option<TypeExpr>,
        body: Box<Expr>,
    },
    /// Functional list fold: `for item in list fold acc = init { stmts... final_expr }`
    ForFold {
        item_var: String,
        list_expr: Box<Expr>,
        acc_var: String,
        init_expr: Box<Expr>,
        body_stmts: Vec<Stmt>,
        result_expr: Box<Expr>,
    },
    /// List comprehension / filter-map: `for item in list [if cond] { stmts... elem_expr }`
    ForMap {
        item_var: String,
        list_expr: Box<Expr>,
        filter_cond: Option<Box<Expr>>,
        body_stmts: Vec<Stmt>,
        result_expr: Box<Expr>,
    },
}
