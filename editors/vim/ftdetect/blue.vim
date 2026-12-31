" Filetype detection for Blue (*.blue) — https://proven.blue
augroup blue_ftdetect
  autocmd!
  autocmd BufRead,BufNewFile *.blue setfiletype blue
augroup END
