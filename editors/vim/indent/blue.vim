" Vim / Neovim indentation rules for Blue (*.blue) — https://proven.blue
if exists("b:did_indent")
  finish
endif
let b:did_indent = 1

setlocal indentexpr=GetBlueIndent(v:lnum)
setlocal indentkeys=0{,0},0),0],!^F,o,O,e

if exists("*GetBlueIndent")
  finish
endif

function! GetBlueIndent(lnum) abort
  let l:prev_lnum = prevnonblank(a:lnum - 1)
  if l:prev_lnum == 0
    return 0
  endif

  let l:prev_line = substitute(getline(l:prev_lnum), '//.*$', '', '')
  let l:curr_line = substitute(getline(a:lnum), '//.*$', '', '')
  let l:ind = indent(l:prev_lnum)

  if l:prev_line =~# '[{(\[]\s*$'
    let l:ind += shiftwidth()
  elseif l:prev_line =~# '^\s*\%(needs\|fails\)\>.*$' && l:prev_line !~# '{\s*$' && l:prev_line !~# '}\s*$'
    let l:ind += shiftwidth()
  endif

  if l:curr_line =~# '^\s*[})\]]'
    let l:ind -= shiftwidth()
  endif

  return l:ind < 0 ? 0 : l:ind
endfunction
