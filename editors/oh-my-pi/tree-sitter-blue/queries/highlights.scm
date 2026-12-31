; Tree-sitter syntax highlight queries for Blue (*.blue) in oh-my-pi (omp), Neovim, and Helix

[
  "import"
  "export"
  "inline"
  "const"
  "struct"
  "linear"
  "type"
  "fn"
  "needs"
  "fails"
  "verify"
  "test"
  "let"
  "is"
  "as"
] @keyword

[
  "if"
  "else"
  "return"
  "emit"
  "assume"
  "assert"
  "fail"
] @keyword.control

(attribute) @attribute
(builtin_type) @type.builtin
(struct_decl name: (identifier) @type.definition)
(type_alias_decl name: (identifier) @type.definition)
(fn_decl name: (identifier) @function)
(verify_decl name: (identifier) @function.macro)
(test_decl name: (identifier) @function.macro)
(call_expr function: (identifier) @function.call)
(param name: (identifier) @variable.parameter)
(struct_field name: (identifier) @property)
(field_expr field: (identifier) @property)
(capability_ref) @constant.builtin
(fails_clause (identifier) @constant.builtin)

[
  (boolean_literal)
  "nil"
] @constant.builtin

(hex_literal) @number
(int_literal) @number
(string_literal) @string
(line_comment) @comment
(block_comment) @comment
