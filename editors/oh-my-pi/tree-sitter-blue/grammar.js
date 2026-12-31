/**
 * Tree-sitter Grammar for Blue (`*.blue`, https://proven.blue)
 * Powers structural AST edits and syntax highlighting in `oh-my-pi` (`omp`), Neovim, and Helix.
 */
module.exports = grammar({
  name: 'blue',

  extras: ($) => [/\s/, $.line_comment, $.block_comment],

  word: ($) => $.identifier,

  rules: {
    source_file: ($) => repeat($._item),

    _item: ($) =>
      choice(
        $.import_decl,
        $.const_decl,
        $.struct_decl,
        $.type_alias_decl,
        $.fn_decl,
        $.verify_decl,
        $.test_decl
      ),

    attribute: ($) =>
      seq('#[', $.identifier, optional(seq('(', optional($._expr), ')')), ']'),

    import_decl: ($) => seq('import', $.string_literal, ';'),

    const_decl: ($) =>
      seq(
        optional('export'),
        optional('inline'),
        'const',
        field('name', $.identifier),
        ':',
        field('type', $.type_expr),
        '=',
        field('value', $._expr),
        ';'
      ),

    struct_decl: ($) =>
      seq(
        optional('export'),
        optional('linear'),
        'struct',
        field('name', $.identifier),
        '{',
        repeat($.struct_field),
        '}'
      ),

    struct_field: ($) =>
      seq(
        optional('...'),
        field('name', $.identifier),
        choice(seq(':', $.type_expr), seq('=', $._expr)),
        optional(',')
      ),

    type_alias_decl: ($) =>
      seq(optional('export'), 'type', field('name', $.identifier), '=', $.type_expr, ';'),

    fn_decl: ($) =>
      seq(
        repeat($.attribute),
        optional('export'),
        optional('inline'),
        'fn',
        field('name', $.identifier),
        '(',
        optional($.param_list),
        ')',
        optional(seq('->', $.type_expr)),
        optional($.needs_clause),
        optional($.fails_clause),
        $.block
      ),

    param_list: ($) => seq($.param, repeat(seq(',', $.param)), optional(',')),

    param: ($) =>
      seq(
        repeat($.attribute),
        optional('...'),
        field('name', $.identifier),
        ':',
        field('type', $.type_expr)
      ),

    needs_clause: ($) =>
      seq('needs', '{', $.capability_ref, repeat(seq(',', $.capability_ref)), optional(','), '}'),

    fails_clause: ($) =>
      seq('fails', '{', $.identifier, repeat(seq(',', $.identifier)), optional(','), '}'),

    capability_ref: ($) => seq($.identifier, optional(seq('.', $.identifier))),

    verify_decl: ($) =>
      seq('verify', field('name', $.identifier), '(', optional($.param_list), ')', $.block),

    test_decl: ($) => seq(repeat($.attribute), 'test', field('name', $.identifier), $.block),

    type_expr: ($) =>
      prec.left(
        choice(
          $.builtin_type,
          $.identifier,
          'nil',
          seq('List', '<', $.type_expr, '>'),
          seq($.type_expr, '|', $.type_expr)
        )
      ),

    builtin_type: () =>
      choice(
        'Int',
        'Bool',
        'Bytes',
        'Bytes32',
        'PublicKey',
        'Any',
        'Condition',
        'SingletonLineage',
        'MojoBalance',
        'TailMeltAuth'
      ),

    block: ($) => seq('{', repeat($._stmt), '}'),

    _stmt: ($) =>
      choice(
        $.let_stmt,
        $.emit_stmt,
        $.assert_stmt,
        $.assume_stmt,
        $.fail_stmt,
        $.return_stmt,
        $.if_expr,
        seq($._expr, ';')
      ),

    let_stmt: ($) => seq('let', field('name', $.identifier), '=', $._expr, ';'),
    emit_stmt: ($) => seq('emit', $._expr, ';'),
    assume_stmt: ($) => seq('assume', $._expr, ';'),
    assert_stmt: ($) => seq('assert', $._expr, optional(seq(',', $._expr)), ';'),
    fail_stmt: ($) => seq('fail', $.identifier, ';'),
    return_stmt: ($) => seq('return', $._expr, ';'),

    if_expr: ($) =>
      prec.right(seq('if', $._expr, $.block, optional(seq('else', choice($.if_expr, $.block))))),

    _expr: ($) =>
      choice(
        $.if_expr,
        $.call_expr,
        $.struct_init,
        $.field_expr,
        $.binary_expr,
        $.list_literal,
        $.hex_literal,
        $.int_literal,
        $.string_literal,
        $.boolean_literal,
        'nil',
        $.identifier,
        seq('(', $._expr, ')')
      ),

    call_expr: ($) =>
      prec(
        3,
        seq(
          field('function', $.identifier),
          '(',
          optional(seq($._expr, repeat(seq(',', $._expr)), optional(','))),
          ')'
        )
      ),

    struct_init: ($) =>
      prec(
        2,
        seq(
          field('type', $.identifier),
          '{',
          optional(seq($.field_init, repeat(seq(',', $.field_init)), optional(','))),
          '}'
        )
      ),

    field_init: ($) => seq($.identifier, optional(seq(':', $._expr))),

    field_expr: ($) => prec(4, seq($._expr, '.', field('field', $.identifier))),

    binary_expr: ($) =>
      prec.left(
        1,
        seq(
          $._expr,
          choice('+', '-', '*', '/', '%', '==', '!=', '<', '<=', '>', '>=', '&&', '||', 'is', 'as'),
          $._expr
        )
      ),

    list_literal: ($) =>
      seq('[', optional(seq($._expr, repeat(seq(',', $._expr)), optional(','))), ']'),

    boolean_literal: () => choice('true', 'false'),
    hex_literal: () => /0[xX][0-9a-fA-F_]+/,
    int_literal: () => /-?[0-9][0-9_]*/,
    string_literal: () => /"([^"\\]|\\.)*"/,
    identifier: () => /[A-Za-z_][A-Za-z0-9_]*/,
    line_comment: () => token(seq('//', /.*/)),
    block_comment: () => token(seq('/*', /[^*]*\*+([^/*][^*]*\*+)*/, '/'))
  }
});
