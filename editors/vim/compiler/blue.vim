" Vim :compiler integration for Blue (`:make` populates Quickfix `:copen`)
if exists("current_compiler")
  finish
endif
let current_compiler = "blue"

if exists(":CompilerSet") != 2
  command -nargs=* CompilerSet setlocal <args>
endif

CompilerSet makeprg=blue\ check\ %:S
CompilerSet errorformat=
  \%f:%l:%c:\ %trror:\ %m,
  \%f:%l:%c:\ %tarning:\ %m,
  \%Eerror:\ %m\ at\ %l:%c,
  \%-G%.%#
