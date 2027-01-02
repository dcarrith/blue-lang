//! Embedded Standard Library Modules for Blue (`std::pqc`).
//!
//! Available identically across `blue-cli`, `blue-lsp`, and in-browser `blue-wasm`
//! without external files on disk.
//!
//! Attributions:
//! - `SHRINCS` (`FXMSS/WOTS+C` + `SLH-DSA` hybrid hash-based signature verifier):
//!   pinned to Bram Cohen's `bramcohen/chialisp-shrincs` (`verify.clsp`, Apache-2.0,
//!   commit `285fd6f`) and SHRINCS BIP draft `a5891ec5b360a732c097e1d6af1ae59515a2560a`.

use crate::ast::*;
use crate::parser::Parser;
use std::collections::{BTreeMap, BTreeSet};

/// Canonical `#![total]` `std::pqc` post-quantum standard library module.
pub const STD_PQC_SOURCE: &str = r#"#![total]

inline const SHRINCS_Z48: Bytes48 = 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;
inline const SHRINCS_Z12: Bytes = 0x000000000000000000000000;
export inline const PQC_PRECOMMIT_DOMAIN: Bytes = "BLUE-PQC-PRECOMMIT-v1";

inline fn shrincs_uint(bytes: Bytes) -> Int {
    return (0x00 + bytes) as Int + 0;
}

fn shrincs_be(n: Int, size: Int) -> Bytes
  requires { n >= 0 && size >= 0 && size <= 12 }
  ensures { result.length == size } {
    let pad = SHRINCS_Z12 + n as Bytes;
    return pad[pad.length - size..];
}

inline fn shrincs_byte_at(s: Bytes, i: Int) -> Int
  requires { i >= 0 && i < s.length }
  ensures { result >= 0 && result <= 255 } {
    return shrincs_uint(s[i]);
}

fn shrincs_prefix(height: Int, index: Int, addr_type: Int) -> Bytes
  requires { height >= 0 && index >= 0 && addr_type >= 0 }
  ensures { result.length == 10 } {
    return shrincs_be(height, 1) + shrincs_be(index, 8) + shrincs_be(addr_type, 1);
}

fn shrincs_address(
    prefix: Bytes,
    w1: Int,
    w2: Int,
    w3: Int,
) -> Bytes
  requires { prefix.length == 10 && w1 >= 0 && w2 >= 0 && w3 >= 0 }
  ensures { result.length == 22 } {
    return prefix + shrincs_be(w1, 4) + shrincs_be(w2, 4) + shrincs_be(w3, 4);
}

inline fn shrincs_thash(seed: Bytes, address: Bytes, data: Bytes) -> Bytes
  ensures { result.length == 16 } {
    return sha256(seed + SHRINCS_Z48 + address + data)[..16];
}

inline fn shrincs_nibble(data: Bytes, i: Int) -> Int
  requires { i >= 0 && i >> 1 < data.length }
  ensures { result >= 0 && result <= 15 } {
    return shrincs_byte_at(data, i >> 1) << (if (i & 1) != 0 { 0 } else { -4 }) & 15;
}

fn shrincs_nibble_sum(data: Bytes, i: Int, acc: Int) -> Int
  requires { data.length >= 16 && i >= 0 && i <= 32 }
  ensures { result >= acc && result <= acc + (32 - i) * 15 }
  decreases { 32 - i } {
    if i == 32 {
        return acc;
    }
    return shrincs_nibble_sum(data, i + 1, acc + shrincs_nibble(data, i));
}

fn shrincs_chain(
    seed: Bytes,
    prefix: Bytes,
    keypair: Int,
    chain_idx: Int,
    step: Int,
    node: Bytes,
) -> Bytes
  requires {
    prefix.length == 10 && keypair >= 0 && chain_idx >= 0 && node.length == 16 && step >= 0 && step <= 15;
  }
  ensures { result.length == 16 }
  decreases { 15 - step } {
    if step == 15 {
        return node;
    }
    return shrincs_chain(
        seed,
        prefix,
        keypair,
        chain_idx,
        step + 1,
        shrincs_thash(seed, shrincs_address(prefix, keypair, chain_idx, step), node),
    );
}

fn shrincs_wots(
    seed: Bytes,
    prefix: Bytes,
    keypair: Int,
    sig: Bytes,
    digits: Bytes,
    count: Int,
    i: Int,
    tips: Bytes,
) -> Bytes
  requires {
    prefix.length == 10 && keypair >= 0 && count >= 0 && i >= 0 && i <= count && digits.length * 2 >= count && sig.length >= count * 16;
  }
  decreases { count - i } {
    if i == count {
        return tips;
    }
    let tip = shrincs_chain(
        seed,
        prefix,
        keypair,
        i,
        shrincs_nibble(digits, i),
        sig[i * 16..(i + 1) * 16],
    );
    return shrincs_wots(
        seed,
        prefix,
        keypair,
        sig,
        digits,
        count,
        i + 1,
        tips + tip,
    );
}

fn shrincs_merkle(
    seed: Bytes,
    prefix: Bytes,
    keypair: Int,
    height: Int,
    limit: Int,
    index: Int,
    auth: Bytes,
    node: Bytes,
) -> Bytes
  requires {
    prefix.length == 10 && keypair >= 0 && index >= 0 && node.length == 16 && height >= 0 && height <= limit && auth.length >= limit * 16;
  }
  ensures { result.length == 16 }
  decreases { limit - height } {
    if height == limit {
        return node;
    }
    let sibling = auth[height * 16..(height + 1) * 16];
    let next_h = height + 1;
    let next_idx = index >> 1;
    let pair_bytes = if (index & 1) != 0 { sibling + node } else { node + sibling };
    return shrincs_merkle(
        seed,
        prefix,
        keypair,
        next_h,
        limit,
        next_idx,
        auth,
        shrincs_thash(seed, shrincs_address(prefix, keypair, next_h, next_idx), pair_bytes),
    );
}

fn shrincs_fxmss_path(
    seed: Bytes,
    height: Int,
    index: Int,
    auth: Bytes,
    offset: Int,
    node: Bytes,
) -> Bytes
  requires {
    height >= 0 && height <= 255 && index >= 0 && offset >= 0 && auth.length == offset + (255 - height) * 16 && node.length == 16;
  }
  ensures { result.length == 16 }
  decreases { 255 - height } {
    if height == 255 {
        return node;
    }
    let sibling = auth[offset..offset + 16];
    let next_h = height + 1;
    let next_idx = index >> 1;
    let pair_bytes = if (index & 1) != 0 { sibling + node } else { node + sibling };
    return shrincs_fxmss_path(
        seed,
        next_h,
        next_idx,
        auth,
        offset + 16,
        shrincs_thash(seed, shrincs_prefix(next_h, next_idx, 18) + SHRINCS_Z12, pair_bytes),
    );
}

fn shrincs_stateful(
    seed: Bytes,
    sl_root: Bytes,
    sf_root: Bytes,
    msg: Bytes32,
    sig: Bytes,
    height: Int,
) -> Bytes
  fails { BadStatefulSigLength, BadWotsChecksum }
  requires { sig.length > 25 && height >= 0 && height < 255 }
  ensures { result.length == 16 } {
    let depth = 255 - height;
    let index_size = if depth > 64 { 8 } else { depth + 7 >> 3 };
    let start = 17 + index_size;
    let index = shrincs_uint(sig[17..start]);
    let cap_bits = if depth > 64 { 64 } else { depth };
    assert sig.length == start + 514 + depth * 16 & 1 << cap_bits > index, BadStatefulSigLength;
    let r = sig[1..17];
    let leaf = shrincs_be(height, 1) + shrincs_be(index, 8);
    let inner = sha256(r + seed + sf_root + leaf + 0x0000 + sl_root + msg);
    let digest = sha256(r + seed + inner + leaf);
    let digits = sha256(
        seed + SHRINCS_Z48 + shrincs_prefix(height, index, 22) + digest + 0x00000000 + sig[start..start + 2],
    )[..16];
    assert shrincs_nibble_sum(digits, 0, 0) == 240, BadWotsChecksum;
    let tips = shrincs_wots(
        seed,
        shrincs_prefix(height, index, 16),
        0,
        sig[start + 2..start + 514],
        digits,
        32,
        0,
        "",
    );
    let node = shrincs_thash(seed, shrincs_prefix(height, index, 17) + SHRINCS_Z12, tips);
    return shrincs_fxmss_path(
        seed,
        height,
        index,
        sig[start + 514..],
        0,
        node,
    );
}

fn shrincs_fors(
    seed: Bytes,
    tree: Int,
    leaf: Int,
    sig: Bytes,
    digest: Int,
    i: Int,
    roots: Bytes,
) -> Bytes
  requires {
    tree >= 0 && leaf >= 0 && digest >= 0 && sig.length == 2240 && i >= 0 && i <= 10;
  }
  ensures { result.length == 16 }
  decreases { 10 - i } {
    if i == 10 {
        return shrincs_thash(seed, shrincs_address(shrincs_prefix(0, tree, 4), leaf, 0, 0), roots);
    }
    let index = i * 8192 + (digest >> 13 * (9 - i) & 8191);
    let start = i * 224;
    let node = shrincs_thash(
        seed,
        shrincs_address(shrincs_prefix(0, tree, 3), leaf, 0, index),
        sig[start..start + 16],
    );
    let root = shrincs_merkle(
        seed,
        shrincs_prefix(0, tree, 3),
        leaf,
        0,
        13,
        index,
        sig[start + 16..start + 224],
        node,
    );
    return shrincs_fors(
        seed,
        tree,
        leaf,
        sig,
        digest,
        i + 1,
        roots + root,
    );
}

fn shrincs_hypertree(
    seed: Bytes,
    sig: Bytes,
    layer: Int,
    tree: Int,
    leaf: Int,
    msg: Bytes,
) -> Bytes
  requires {
    tree >= 0 && leaf >= 0 && msg.length == 16 && sig.length >= 3520 && layer >= 0 && layer <= 5;
  }
  ensures { result.length == 16 }
  decreases { 5 - layer } {
    if layer == 5 {
        return msg;
    }
    let checksum = 480 - shrincs_nibble_sum(msg, 0, 0);
    let digits = msg + shrincs_be(checksum << 4, 2);
    let start = layer * 704;
    let tips = shrincs_wots(
        seed,
        shrincs_prefix(layer, tree, 0),
        leaf,
        sig[start..start + 560],
        digits,
        35,
        0,
        "",
    );
    let node = shrincs_thash(seed, shrincs_address(shrincs_prefix(layer, tree, 1), leaf, 0, 0), tips);
    let root = shrincs_merkle(
        seed,
        shrincs_prefix(layer, tree, 2),
        0,
        0,
        9,
        leaf,
        sig[start + 560..start + 704],
        node,
    );
    return shrincs_hypertree(
        seed,
        sig,
        layer + 1,
        tree >> 9,
        tree & 511,
        root,
    );
}

fn shrincs_stateless(
    seed: Bytes,
    sl_root: Bytes,
    sf_root: Bytes,
    msg: Bytes32,
    sig: Bytes,
) -> Bytes
  fails { BadStatelessSigLength }
  ensures { result.length == 16 } {
    assert sig.length == 5777, BadStatelessSigLength;
    let r = sig[1..17];
    let inner = sha256(r + seed + sl_root + 0x0000 + sf_root + msg);
    let digest = sha256(r + seed + inner + 0x00000000);
    let tree = shrincs_uint(digest[17..22]) & 68719476735;
    let leaf = shrincs_uint(digest[22..24]) & 511;
    let fors_digest = shrincs_uint(digest[..17]) >> 6;
    let root = shrincs_fors(
        seed,
        tree,
        leaf,
        sig[17..2257],
        fors_digest,
        0,
        "",
    );
    return shrincs_hypertree(
        seed,
        sig[2257..],
        0,
        tree,
        leaf,
        root,
    );
}

export fn shrincs_verify(public_key: Bytes48, message_hash: Bytes32, signature: Bytes) -> Any
  fails {
    BadShrincsInputs,
    BadStatefulSigLength,
    BadWotsChecksum,
    BadStatelessSigLength,
    RootMismatch
  }
  requires { (message_hash as Bytes).length == 32 } {
    let pk = public_key as Bytes;
    assert pk.length == 48 & signature.length > 25, BadShrincsInputs;
    let seed = pk[..16];
    let sl_root = pk[16..32];
    let sf_root = pk[32..48];
    let height = shrincs_byte_at(signature, 0);
    if height == 255 {
        assert shrincs_stateless(
            seed,
            sl_root,
            sf_root,
            message_hash,
            signature,
        ) == sl_root, RootMismatch;
        return nil;
    }
    assert shrincs_stateful(
        seed,
        sl_root,
        sf_root,
        message_hash,
        signature,
        height,
    ) == sf_root, RootMismatch;
    return nil;
}

export fn precommit_spend_hash(
    recipient_ph: Bytes32,
    amount: Int,
    salt: Bytes32,
) -> Bytes32 {
    return sha256(PQC_PRECOMMIT_DOMAIN + recipient_ph + tree_hash_atom(amount) + salt);
}
"#;

#[derive(Debug, Clone)]
enum StdSelector {
    AllExported,
    Symbols(BTreeSet<String>),
}

pub type StdImportSpec = (&'static str, &'static str, Option<BTreeSet<String>>);

/// Parse an `import std::...;` path into `(canonical_std_module_id, source, optional_symbol_selector)`.
pub fn parse_std_import_spec(imp: &str) -> Result<Option<StdImportSpec>, String> {
    let trimmed = imp.trim();
    if !trimmed.starts_with("std::") {
        return Ok(None);
    }
    let after_std = &trimmed[5..];
    let (mod_name, sel_opt) = match after_std.split_once("::") {
        Some((m, rest)) => (m.trim(), Some(rest.trim())),
        None => (after_std.trim(), None),
    };
    let (mangle_stem, source) = match mod_name {
        "pqc" => ("std_pqc", STD_PQC_SOURCE),
        other => {
            return Err(format!(
                "unknown standard library module 'std::{other}' (available: 'std::pqc')"
            ));
        }
    };

    let wanted = match sel_opt {
        None | Some("*") => None,
        Some(spec) => {
            let cleaned = spec.trim_matches(|c| c == '{' || c == '}');
            let mut set = BTreeSet::new();
            for tok in cleaned.split(',') {
                let sym = tok.trim();
                if sym.is_empty() {
                    continue;
                }
                if sym == "*" {
                    return Ok(Some((mangle_stem, source, None)));
                }
                set.insert(sym.to_string());
            }
            Some(set)
        }
    };

    Ok(Some((mangle_stem, source, wanted)))
}

/// Expand any `import std::...;` declarations in `module` in-memory (leaving non-`std::` relative
/// file imports untouched in `imports`). Returns `Ok(None)` in `O(1)` when `module` has no `std::` imports.
pub fn expand_std_imports(module: &Module) -> Result<Option<Module>, String> {
    if !module.imports.iter().any(|i| i.trim().starts_with("std::")) {
        return Ok(None);
    }

    let mut remaining_imports = Vec::new();
    let mut std_order: Vec<&'static str> = Vec::new();
    let mut std_sources: BTreeMap<&'static str, &'static str> = BTreeMap::new();
    let mut selectors: BTreeMap<&'static str, StdSelector> = BTreeMap::new();

    for imp in &module.imports {
        let Some((stem, src, wanted_opt)) = parse_std_import_spec(imp)? else {
            remaining_imports.push(imp.clone());
            continue;
        };
        if !selectors.contains_key(stem) {
            std_order.push(stem);
            std_sources.insert(stem, src);
        }
        match wanted_opt {
            None => {
                selectors.insert(stem, StdSelector::AllExported);
            }
            Some(syms) => match selectors.get_mut(stem) {
                Some(StdSelector::AllExported) => {}
                Some(StdSelector::Symbols(existing)) => existing.extend(syms),
                None => {
                    selectors.insert(stem, StdSelector::Symbols(syms));
                }
            },
        }
    }

    let mut dep_items = Vec::new();
    for stem in std_order {
        let parsed = Parser::parse_source(std_sources[stem])
            .map_err(|e| format!("internal stdlib parse error in {stem}: {e}"))?;
        let dep_is_total = parsed.is_total;
        let mut priv_rename = BTreeMap::new();
        let mut local_items = Vec::new();
        for mut item in parsed.items {
            let keep = match &mut item {
                Item::Const(_) | Item::Struct(_) | Item::TypeAlias(_) => true,
                Item::Fn(f) if !f.is_puzzle => {
                    if dep_is_total && !f.is_partial {
                        f.is_total = true;
                    }
                    true
                }
                _ => false,
            };
            if keep {
                if let Some(n) = std_item_name(&item) {
                    if !std_item_is_exported(&item) {
                        priv_rename.insert(n.to_string(), format!("__priv_{stem}__{n}"));
                    }
                }
                local_items.push(item);
            }
        }
        if !priv_rename.is_empty() {
            for it in &mut local_items {
                if let Some(old_n) = std_item_name(it).map(str::to_string) {
                    if let Some(new_n) = priv_rename.get(&old_n) {
                        set_std_item_name(it, new_n.clone());
                    }
                }
                rewrite_std_item_symbols(it, &priv_rename);
            }
        }

        if let Some(StdSelector::Symbols(wanted)) = selectors.get(stem) {
            for sym in wanted {
                let ok = local_items
                    .iter()
                    .any(|it| std_item_is_exported(it) && std_item_name(it) == Some(sym.as_str()));
                if !ok {
                    return Err(format!(
                        "cannot import '{sym}' from '{}': symbol does not exist or is not declared `export`",
                        stem.replacen('_', "::", 1)
                    ));
                }
            }
            let mut unsel_map = BTreeMap::new();
            for it in &local_items {
                if let Some(n) = std_item_name(it) {
                    if !n.starts_with("__priv_") && !wanted.contains(n) {
                        unsel_map.insert(n.to_string(), format!("__priv_{stem}__{n}"));
                    }
                }
            }
            if !unsel_map.is_empty() {
                for it in &mut local_items {
                    if let Some(old_n) = std_item_name(it).map(str::to_string) {
                        if let Some(new_n) = unsel_map.get(&old_n) {
                            set_std_item_name(it, new_n.clone());
                        }
                    }
                    rewrite_std_item_symbols(it, &unsel_map);
                }
            }
        }

        dep_items.extend(local_items);
    }

    let mut defined_names: BTreeSet<String> = module
        .items
        .iter()
        .filter_map(|it| std_item_name(it).map(str::to_string))
        .collect();

    let mut merged_items = Vec::new();
    for it in dep_items {
        if let Some(n) = std_item_name(&it) {
            if defined_names.insert(n.to_string()) {
                merged_items.push(it);
            }
        }
    }
    merged_items.extend(module.items.clone());

    Ok(Some(Module {
        is_total: module.is_total,
        is_pqc_strict: module.is_pqc_strict,
        imports: remaining_imports,
        items: merged_items,
    }))
}

fn std_item_name(item: &Item) -> Option<&str> {
    match item {
        Item::Const(c) => Some(&c.name),
        Item::Struct(s) => Some(&s.name),
        Item::TypeAlias(t) => Some(&t.name),
        Item::Fn(f) => Some(&f.name),
        Item::Verify(_) | Item::Test(_) => None,
    }
}

fn std_item_is_exported(item: &Item) -> bool {
    match item {
        Item::Const(c) => c.exported,
        Item::Struct(s) => s.exported,
        Item::TypeAlias(t) => t.exported,
        Item::Fn(f) => f.exported,
        Item::Verify(_) | Item::Test(_) => false,
    }
}

fn set_std_item_name(item: &mut Item, new_name: String) {
    match item {
        Item::Const(c) => c.name = new_name,
        Item::Struct(s) => s.name = new_name,
        Item::TypeAlias(t) => t.name = new_name,
        Item::Fn(f) => f.name = new_name,
        Item::Verify(_) | Item::Test(_) => {}
    }
}

fn rewrite_std_type_symbols(ty: &mut TypeExpr, map: &BTreeMap<String, String>) {
    match ty {
        TypeExpr::Named(n) => {
            if let Some(mapped) = map.get(n) {
                *n = mapped.clone();
            }
        }
        TypeExpr::List(inner) => rewrite_std_type_symbols(inner, map),
        TypeExpr::Tuple(elems) | TypeExpr::Union(elems) => {
            for e in elems {
                rewrite_std_type_symbols(e, map);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                rewrite_std_type_symbols(&mut p.ty, map);
            }
            rewrite_std_type_symbols(ret, map);
        }
        TypeExpr::Nil | TypeExpr::Unit => {}
    }
}

fn rewrite_std_expr_symbols(
    expr: &mut Expr,
    map: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
) {
    match expr {
        Expr::Ident(name) => {
            if !locals.contains(name) {
                if let Some(mapped) = map.get(name) {
                    *name = mapped.clone();
                }
            }
        }
        Expr::Field { base, .. } => rewrite_std_expr_symbols(base, map, locals),
        Expr::Index { base, index } => {
            rewrite_std_expr_symbols(base, map, locals);
            rewrite_std_expr_symbols(index, map, locals);
        }
        Expr::Slice { base, start, end } => {
            rewrite_std_expr_symbols(base, map, locals);
            if let Some(s) = start {
                rewrite_std_expr_symbols(s, map, locals);
            }
            if let Some(e) = end {
                rewrite_std_expr_symbols(e, map, locals);
            }
        }
        Expr::Unary { expr: inner, .. } => rewrite_std_expr_symbols(inner, map, locals),
        Expr::IsType { expr: inner, ty } | Expr::Cast { expr: inner, ty } => {
            rewrite_std_expr_symbols(inner, map, locals);
            rewrite_std_type_symbols(ty, map);
        }
        Expr::Binary { left, right, .. } => {
            rewrite_std_expr_symbols(left, map, locals);
            rewrite_std_expr_symbols(right, map, locals);
        }
        Expr::Call { callee, args } => {
            if !locals.contains(callee) {
                if let Some(mapped) = map.get(callee) {
                    *callee = mapped.clone();
                }
            }
            for a in args {
                rewrite_std_expr_symbols(a, map, locals);
            }
        }
        Expr::Invoke { callee, args } => {
            rewrite_std_expr_symbols(callee, map, locals);
            for it in args {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = it;
                rewrite_std_expr_symbols(e, map, locals);
            }
        }
        Expr::StructInit { name, fields } => {
            if let Some(mapped) = map.get(name) {
                *name = mapped.clone();
            }
            for (_, fe) in fields {
                rewrite_std_expr_symbols(fe, map, locals);
            }
        }
        Expr::ListLit(items) => {
            for it in items {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = it;
                rewrite_std_expr_symbols(e, map, locals);
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                rewrite_std_expr_symbols(e, map, locals);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            let mut sub_locals = locals.clone();
            rewrite_std_stmts_symbols(stmts, map, &mut sub_locals);
            rewrite_std_expr_symbols(tail, map, &sub_locals);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            rewrite_std_expr_symbols(cond, map, locals);
            rewrite_std_expr_symbols(then_expr, map, locals);
            rewrite_std_expr_symbols(else_expr, map, locals);
        }
        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            rewrite_std_expr_symbols(list_expr, map, locals);
            rewrite_std_expr_symbols(init_expr, map, locals);
            let mut sub_locals = locals.clone();
            sub_locals.insert(item_var.clone());
            sub_locals.insert(acc_var.clone());
            rewrite_std_stmts_symbols(body_stmts, map, &mut sub_locals);
            rewrite_std_expr_symbols(result_expr, map, &sub_locals);
        }
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            rewrite_std_expr_symbols(list_expr, map, locals);
            let mut sub_locals = locals.clone();
            sub_locals.insert(item_var.clone());
            if let Some(fc) = filter_cond {
                rewrite_std_expr_symbols(fc, map, &sub_locals);
            }
            rewrite_std_stmts_symbols(body_stmts, map, &mut sub_locals);
            rewrite_std_expr_symbols(result_expr, map, &sub_locals);
        }
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let mut sub_locals = locals.clone();
            for p in params {
                rewrite_std_type_symbols(&mut p.ty, map);
                sub_locals.insert(p.name.clone());
            }
            if let Some(rt) = ret_ty {
                rewrite_std_type_symbols(rt, map);
            }
            rewrite_std_expr_symbols(body, map, &sub_locals);
        }
        _ => {}
    }
}

fn rewrite_std_stmts_symbols(
    stmts: &mut [Stmt],
    map: &BTreeMap<String, String>,
    locals: &mut BTreeSet<String>,
) {
    for st in stmts {
        match st {
            Stmt::Let {
                name, ty, value, ..
            } => {
                rewrite_std_expr_symbols(value, map, locals);
                if let Some(t) = ty {
                    rewrite_std_type_symbols(t, map);
                }
                locals.insert(name.clone());
            }
            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                value,
                ..
            } => {
                rewrite_std_expr_symbols(value, map, locals);
                if let Some(mapped) = map.get(struct_name) {
                    *struct_name = mapped.clone();
                }
                for (_, alias) in bindings {
                    locals.insert(alias.clone());
                }
            }
            Stmt::Prove { expr, .. }
            | Stmt::Emit {
                condition: expr, ..
            }
            | Stmt::Assert { cond: expr, .. }
            | Stmt::Expr(expr) => rewrite_std_expr_symbols(expr, map, locals),
            Stmt::Consume { args, .. } => {
                for a in args {
                    rewrite_std_expr_symbols(a, map, locals);
                }
            }
            Stmt::Return {
                value: Some(expr), ..
            } => rewrite_std_expr_symbols(expr, map, locals),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                rewrite_std_expr_symbols(cond, map, locals);
                let mut t_loc = locals.clone();
                rewrite_std_stmts_symbols(then_branch, map, &mut t_loc);
                if let Some(eb) = else_branch {
                    let mut e_loc = locals.clone();
                    rewrite_std_stmts_symbols(eb, map, &mut e_loc);
                }
            }
            Stmt::Fail { .. } | Stmt::Return { value: None, .. } => {}
        }
    }
}

fn rewrite_std_item_symbols(item: &mut Item, map: &BTreeMap<String, String>) {
    match item {
        Item::Const(c) => {
            rewrite_std_type_symbols(&mut c.ty, map);
            rewrite_std_expr_symbols(&mut c.value, map, &BTreeSet::new());
        }
        Item::Struct(s) => {
            let mut field_locals = BTreeSet::new();
            for sf in &mut s.fields {
                if !sf.is_ghost {
                    field_locals.insert(sf.name.clone());
                }
                if let Some(t) = &mut sf.ty {
                    rewrite_std_type_symbols(t, map);
                }
                if let Some(fv) = &mut sf.fixed_value {
                    rewrite_std_expr_symbols(fv, map, &BTreeSet::new());
                }
            }
            for sf in &mut s.fields {
                if let Some(inv) = &mut sf.ghost_invariant {
                    rewrite_std_expr_symbols(inv, map, &field_locals);
                }
            }
        }
        Item::TypeAlias(ta) => rewrite_std_type_symbols(&mut ta.target, map),
        Item::Fn(f) => {
            let mut locals = BTreeSet::new();
            for p in &mut f.params {
                rewrite_std_type_symbols(&mut p.ty, map);
                locals.insert(p.name.clone());
            }
            if let Some(rt) = &mut f.ret_ty {
                rewrite_std_type_symbols(rt, map);
            }
            for req in &mut f.requires {
                rewrite_std_expr_symbols(req, map, &locals);
            }
            if let Some(dec) = &mut f.decreases {
                rewrite_std_expr_symbols(dec, map, &locals);
            }
            let mut ens_locals = locals.clone();
            ens_locals.insert("result".to_string());
            for ens in &mut f.ensures {
                rewrite_std_expr_symbols(ens, map, &ens_locals);
            }
            rewrite_std_stmts_symbols(&mut f.body, map, &mut locals);
        }
        Item::Verify(_) | Item::Test(_) => {}
    }
}
