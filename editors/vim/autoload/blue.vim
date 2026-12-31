" Autoloaded omnifunc auto-suggestions (<C-x><C-o>) & formatter for vanilla Vim / vi-compatible setups
" Works with ZERO external plugins, complementing blue-lsp when running in terminal Vim.

let s:blue_candidates = [
  \ {'word': 'puzzle', 'kind': 'a', 'menu': '#[puzzle] Chia CLVM entrypoint'},
  \ {'word': 'curried', 'kind': 'a', 'menu': '#[curried] 76B CURRY_STEP reveal param'},
  \ {'word': 'max_cost', 'kind': 'a', 'menu': '#[max_cost(N)] mempool cost ceiling'},
  \ {'word': 'should_fail', 'kind': 'a', 'menu': '#[should_fail] negative clvmr test'},
  \ {'word': 'export', 'kind': 'k', 'menu': 'Blue visibility modifier'},
  \ {'word': 'linear', 'kind': 'k', 'menu': 'linear struct single-spend UTXO capability'},
  \ {'word': 'struct', 'kind': 'k', 'menu': 'Coin-Set record / condition struct'},
  \ {'word': 'fn', 'kind': 'k', 'menu': 'Function declaration'},
  \ {'word': 'needs', 'kind': 'k', 'menu': 'Blood permitted capability effects header'},
  \ {'word': 'fails', 'kind': 'k', 'menu': 'Blood 1-byte (x) typed failure channels'},
  \ {'word': 'verify', 'kind': 'k', 'menu': 'Deterministic Z3 (:rlimit 500000) theorem'},
  \ {'word': 'test', 'kind': 'k', 'menu': 'Inline clvmr 0.22.0 consensus unit test'},
  \ {'word': 'assume', 'kind': 'k', 'menu': 'Z3 precondition hypothesis'},
  \ {'word': 'assert', 'kind': 'k', 'menu': 'Runtime / Z3 invariant assertion'},
  \ {'word': 'emit', 'kind': 'k', 'menu': 'Append condition onto tail-consed spine'},
  \ {'word': 'consume', 'kind': 'f', 'menu': 'consume(handle, advance|melt, ...)'},
  \ {'word': 'fail', 'kind': 'k', 'menu': 'Fault with typed 1-byte (x) channel'},
  \ {'word': 'Int', 'kind': 't', 'menu': 'Arbitrary-precision signed CLVM integer'},
  \ {'word': 'Bool', 'kind': 't', 'menu': 'CLVM predicate (() or 1)'},
  \ {'word': 'Bytes', 'kind': 't', 'menu': 'CLVM byte atom'},
  \ {'word': 'Bytes32', 'kind': 't', 'menu': '32-byte Chia puzzle hash / coin ID'},
  \ {'word': 'PublicKey', 'kind': 't', 'menu': '48-byte BLS12-381 G1 public key'},
  \ {'word': 'Condition', 'kind': 't', 'menu': 'Chia consensus condition tuple'},
  \ {'word': 'List', 'kind': 't', 'menu': 'List<T> linked CLVM cons-list'},
  \ {'word': 'SingletonLineage', 'kind': 't', 'menu': 'Built-in linear singleton handle'},
  \ {'word': 'MojoBalance', 'kind': 't', 'menu': 'Built-in linear mojo conservation handle'},
  \ {'word': 'TailMeltAuth', 'kind': 't', 'menu': 'Built-in linear CAT2 melt handle'},
  \ {'word': 'Ledger.CreateCoin', 'kind': 'm', 'menu': 'needs capability -> opcode 51 (1.8M)'},
  \ {'word': 'Ledger.ReserveCreateCoin', 'kind': 'm', 'menu': 'needs capability -> CHIP-0050 (-42)'},
  \ {'word': 'Sig.AggSigMe', 'kind': 'm', 'menu': 'needs capability -> opcode 50 (1.2M)'},
  \ {'word': 'Sig.AggSigUnsafe', 'kind': 'm', 'menu': 'needs capability -> opcode 49 (1.2M)'},
  \ {'word': 'Coin.AssertAmount', 'kind': 'm', 'menu': 'needs capability -> opcode 73'},
  \ {'word': 'Coin.AssertMyId', 'kind': 'm', 'menu': 'needs capability -> opcode 70'},
  \ {'word': 'Coin.AssertPuzzleHash', 'kind': 'm', 'menu': 'needs capability -> opcode 72'},
  \ {'word': 'Coin.AssertParentId', 'kind': 'm', 'menu': 'needs capability -> opcode 71'},
  \ {'word': 'Time.AssertSecondsRelative', 'kind': 'm', 'menu': 'needs capability -> opcode 80'},
  \ {'word': 'Time.AssertHeightRelative', 'kind': 'm', 'menu': 'needs capability -> opcode 82'},
  \ {'word': 'Cat.RunTail', 'kind': 'm', 'menu': 'needs capability -> CAT2 -113 TAIL'},
  \ {'word': 'Msg.SendMessage', 'kind': 'm', 'menu': 'needs capability -> opcode 66'},
  \ {'word': 'Msg.ReceiveMessage', 'kind': 'm', 'menu': 'needs capability -> opcode 67'},
  \ {'word': 'CreateCoin', 'kind': 's', 'menu': 'Condition opcode 51 (1,800,000 cost)'},
  \ {'word': 'ReserveCreateCoin', 'kind': 's', 'menu': 'Condition opcode -42 (CHIP-0050)'},
  \ {'word': 'AggSigMe', 'kind': 's', 'menu': 'Condition opcode 50 (1,200,000 cost)'},
  \ {'word': 'AssertMyAmount', 'kind': 's', 'menu': 'Condition opcode 73'},
  \ {'word': 'AssertMyCoinId', 'kind': 's', 'menu': 'Condition opcode 70'},
  \ {'word': 'AssertMyPuzzleHash', 'kind': 's', 'menu': 'Condition opcode 72'},
  \ {'word': 'AssertMyParentId', 'kind': 's', 'menu': 'Condition opcode 71'},
  \ {'word': 'AssertSecondsRelative', 'kind': 's', 'menu': 'Condition opcode 80'},
  \ {'word': 'AssertHeightRelative', 'kind': 's', 'menu': 'Condition opcode 82'},
  \ {'word': 'SendMessage', 'kind': 's', 'menu': 'Condition opcode 66'},
  \ {'word': 'ReceiveMessage', 'kind': 's', 'menu': 'Condition opcode 67'},
  \ {'word': 'sha256', 'kind': 'f', 'menu': 'fn sha256(data: Bytes, ...) -> Bytes32'},
  \ {'word': 'sha256tree', 'kind': 'f', 'menu': 'fn sha256tree(val: Any) -> Bytes32'},
  \ {'word': 'coinid', 'kind': 'f', 'menu': 'fn coinid(parent, ph, amt) -> Bytes32'},
  \ {'word': 'curry_tree_hash', 'kind': 'f', 'menu': 'fn curry_tree_hash(mod, ...) -> Bytes32'},
  \ {'word': 'divmod', 'kind': 'f', 'menu': 'fn divmod(a: Int, b: Int) -> (Int, Int)'},
  \ {'word': 'gt_bytes', 'kind': 'f', 'menu': 'fn gt_bytes(a: Bytes, b: Bytes) -> Bool'},
  \ {'word': 'strlen', 'kind': 'f', 'menu': 'fn strlen(atom: Bytes) -> Int'},
  \ {'word': 'concat', 'kind': 'f', 'menu': 'fn concat(a: Bytes, ...) -> Bytes'},
  \ {'word': 'pubkey_for_exp', 'kind': 'f', 'menu': 'fn pubkey_for_exp(exp: Int) -> PublicKey'},
  \ {'word': 'point_add', 'kind': 'f', 'menu': 'fn point_add(p1: PublicKey, ...) -> PublicKey'}
  \ ]

function! blue#Complete(findstart, base) abort
  if a:findstart
    let l:line = getline('.')
    let l:start = col('.') - 1
    while l:start > 0 && l:line[l:start - 1] =~# '[A-Za-z0-9_.]'
      let l:start -= 1
    endwhile
    return l:start
  endif

  let l:res = []
  let l:seen = {}
  for l:item in s:blue_candidates
    if l:item.word =~# '^' . escape(a:base, '.\')
      call add(l:res, copy(l:item))
      let l:seen[l:item.word] = 1
    endif
  endfor

  " Also harvest buffer-local identifiers (functions, structs, parameters, locals)
  for l:ln in getline(1, '$')
    for l:tok in split(l:ln, '[^A-Za-z0-9_]\+')
      if len(l:tok) >= 2 && !has_key(l:seen, l:tok) && l:tok =~# '^' . escape(a:base, '.\')
        let l:seen[l:tok] = 1
        call add(l:res, {'word': l:tok, 'kind': 'v', 'menu': '[buffer symbol]'})
      endif
    endfor
  endfor

  return l:res
endfunction

function! blue#FormatBuffer() abort
  if !executable('blue')
    echoerr 'blue CLI not found on PATH'
    return
  endif
  let l:view = winsaveview()
  silent write
  silent execute '!blue fmt ' . shellescape(expand('%:p'))
  silent edit!
  call winrestview(l:view)
endfunction
