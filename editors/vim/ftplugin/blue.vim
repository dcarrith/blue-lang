" Buffer-local settings, omnifunc auto-suggestions, and commands for Blue (*.blue)
if exists("b:did_ftplugin")
  finish
endif
let b:did_ftplugin = 1

setlocal commentstring=//\ %s
setlocal comments=sO:*\ -,mO:*\ \ ,exO:*/,s1:/*,mb:*,ex:*/,://
setlocal expandtab
setlocal shiftwidth=4
setlocal softtabstop=4
setlocal tabstop=4
setlocal suffixesadd=.blue
setlocal iskeyword=@,48-57,_
setlocal omnifunc=blue#Complete

if executable('blue')
  compiler blue
  command! -buffer BlueCheck execute 'make'
  command! -buffer BlueVerify execute '!blue verify ' . shellescape(expand('%:p'))
  command! -buffer BlueProfile execute '!blue profile ' . shellescape(expand('%:p')) . ' --opt mempool'
  command! -buffer BlueTest execute '!blue test ' . shellescape(expand('%:p'))
  command! -buffer BlueFormat call blue#FormatBuffer()
endif

let b:undo_ftplugin = "setlocal commentstring< comments< expandtab< shiftwidth< softtabstop< tabstop< suffixesadd< iskeyword< omnifunc<"
