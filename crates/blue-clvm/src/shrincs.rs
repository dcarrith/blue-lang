//! Native Rust `SHRINCS` (`FXMSS/WOTS+C` stateful + `SLH-DSA` stateless) post-quantum
//! hash-based signature verifier and deterministic stateful `FXMSS/WOTS+C` signer.
//!
//! Bit-for-bit compatible with Bram Cohen's `bramcohen/chialisp-shrincs` (`verify.clsp`,
//! Apache-2.0, commit `285fd6f`), SHRINCS BIP draft `a5891ec5b360a732c097e1d6af1ae59515a2560a`,
//! Blue's `std::pqc::shrincs_verify`, and `CHIP-0068` `--target hf2` `(verify cost "shrincs" pk msg sig)`.

use sha2::{Digest, Sha256};

const Z48: [u8; 48] = [0u8; 48];
const Z12: [u8; 12] = [0u8; 12];

fn be_bytes(n: u64, size: usize) -> Vec<u8> {
    let raw = n.to_be_bytes();
    if size <= 8 {
        raw[8 - size..].to_vec()
    } else {
        let mut out = vec![0u8; size - 8];
        out.extend_from_slice(&raw);
        out
    }
}

fn uint_from_be(bytes: &[u8]) -> u64 {
    let mut acc = 0u64;
    for &b in bytes {
        acc = (acc << 8) | (b as u64);
    }
    acc
}

fn shrincs_prefix(height: u8, index: u64, addr_type: u8) -> [u8; 10] {
    let mut out = [0u8; 10];
    out[0] = height;
    out[1..9].copy_from_slice(&index.to_be_bytes());
    out[9] = addr_type;
    out
}

fn shrincs_address(prefix: &[u8; 10], w1: u32, w2: u32, w3: u32) -> [u8; 22] {
    let mut out = [0u8; 22];
    out[0..10].copy_from_slice(prefix);
    out[10..14].copy_from_slice(&w1.to_be_bytes());
    out[14..18].copy_from_slice(&w2.to_be_bytes());
    out[18..22].copy_from_slice(&w3.to_be_bytes());
    out
}

fn thash(seed: &[u8], address: &[u8; 22], data: &[u8]) -> [u8; 16] {
    let mut h = Sha256::new();
    h.update(seed);
    h.update(Z48);
    h.update(address);
    h.update(data);
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[..16]);
    out
}

fn nibble_at(data: &[u8], i: usize) -> u8 {
    let b = data[i >> 1];
    if (i & 1) == 0 {
        (b >> 4) & 0x0f
    } else {
        b & 0x0f
    }
}

fn nibble_sum_32(data: &[u8]) -> u32 {
    (0..32).map(|i| nibble_at(data, i) as u32).sum()
}

fn wots_chain(
    seed: &[u8],
    prefix: &[u8; 10],
    keypair: u32,
    chain_idx: u32,
    start_step: u8,
    end_step: u8,
    mut node: [u8; 16],
) -> [u8; 16] {
    for step in start_step..end_step {
        let addr = shrincs_address(prefix, keypair, chain_idx, step as u32);
        node = thash(seed, &addr, &node);
    }
    node
}

fn wots_verify_tips(
    seed: &[u8],
    prefix: &[u8; 10],
    keypair: u32,
    sig: &[u8],
    digits: &[u8],
    count: usize,
) -> Vec<u8> {
    let mut tips = Vec::with_capacity(count * 16);
    for i in 0..count {
        let mut init = [0u8; 16];
        init.copy_from_slice(&sig[i * 16..(i + 1) * 16]);
        let step = nibble_at(digits, i);
        let tip = wots_chain(seed, prefix, keypair, i as u32, step, 15, init);
        tips.extend_from_slice(&tip);
    }
    tips
}

fn merkle_climb(
    seed: &[u8],
    prefix: &[u8; 10],
    keypair: u32,
    limit: usize,
    mut index: u64,
    auth: &[u8],
    mut node: [u8; 16],
) -> [u8; 16] {
    for h in 0..limit {
        let sibling = &auth[h * 16..(h + 1) * 16];
        let next_h = (h + 1) as u32;
        let next_idx = index >> 1;
        let mut pair = [0u8; 32];
        if (index & 1) != 0 {
            pair[..16].copy_from_slice(sibling);
            pair[16..].copy_from_slice(&node);
        } else {
            pair[..16].copy_from_slice(&node);
            pair[16..].copy_from_slice(sibling);
        }
        let addr = shrincs_address(prefix, keypair, next_h, next_idx as u32);
        node = thash(seed, &addr, &pair);
        index = next_idx;
    }
    node
}

fn fxmss_climb(
    seed: &[u8],
    height: u8,
    mut index: u64,
    auth: &[u8],
    mut node: [u8; 16],
) -> [u8; 16] {
    let depth = (255 - height) as usize;
    for d in 0..depth {
        let sibling = &auth[d * 16..(d + 1) * 16];
        let next_h = height.wrapping_add((d + 1) as u8);
        let next_idx = index >> 1;
        let mut pair = [0u8; 32];
        if (index & 1) != 0 {
            pair[..16].copy_from_slice(sibling);
            pair[16..].copy_from_slice(&node);
        } else {
            pair[..16].copy_from_slice(&node);
            pair[16..].copy_from_slice(sibling);
        }
        let mut addr = [0u8; 22];
        addr[..10].copy_from_slice(&shrincs_prefix(next_h, next_idx, 18));
        addr[10..].copy_from_slice(&Z12);
        node = thash(seed, &addr, &pair);
        index = next_idx;
    }
    node
}

fn verify_stateful(
    seed: &[u8],
    sl_root: &[u8],
    sf_root: &[u8],
    msg: &[u8],
    sig: &[u8],
    height: u8,
) -> Result<[u8; 16], &'static str> {
    if sig.len() <= 25 || height == 255 {
        return Err("invalid SHRINCS stateful signature header");
    }
    let depth = (255 - height) as usize;
    let index_size = if depth > 64 { 8 } else { (depth + 7) >> 3 };
    let start = 17 + index_size;
    if sig.len() != start + 514 + depth * 16 {
        return Err("bad SHRINCS stateful signature byte length");
    }
    let index = uint_from_be(&sig[17..start]);
    if depth < 64 && index >= (1u64 << depth) {
        return Err("SHRINCS stateful leaf index out of tree bounds");
    }

    let r = &sig[1..17];
    let mut leaf = [0u8; 9];
    leaf[0] = height;
    leaf[1..9].copy_from_slice(&index.to_be_bytes());

    let inner = {
        let mut h = Sha256::new();
        h.update(r);
        h.update(seed);
        h.update(sf_root);
        h.update(leaf);
        h.update([0x00, 0x00]);
        h.update(sl_root);
        h.update(msg);
        h.finalize()
    };
    let digest = {
        let mut h = Sha256::new();
        h.update(r);
        h.update(seed);
        h.update(inner);
        h.update(leaf);
        h.finalize()
    };
    let digits = {
        let mut h = Sha256::new();
        h.update(seed);
        h.update(Z48);
        h.update(shrincs_prefix(height, index, 22));
        h.update(digest);
        h.update([0x00, 0x00, 0x00, 0x00]);
        h.update(&sig[start..start + 2]);
        let d = h.finalize();
        let mut out = [0u8; 16];
        out.copy_from_slice(&d[..16]);
        out
    };
    if nibble_sum_32(&digits) != 240 {
        return Err("SHRINCS WOTS+C checksum sum != 240");
    }

    let tips = wots_verify_tips(
        seed,
        &shrincs_prefix(height, index, 16),
        0,
        &sig[start + 2..start + 514],
        &digits,
        32,
    );
    let mut leaf_addr = [0u8; 22];
    leaf_addr[..10].copy_from_slice(&shrincs_prefix(height, index, 17));
    leaf_addr[10..].copy_from_slice(&Z12);
    let node = thash(seed, &leaf_addr, &tips);
    Ok(fxmss_climb(seed, height, index, &sig[start + 514..], node))
}

fn verify_stateless(
    seed: &[u8],
    sl_root: &[u8],
    sf_root: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> Result<[u8; 16], &'static str> {
    if sig.len() != 5777 {
        return Err("bad SHRINCS stateless SLH-DSA signature length (expected 5777)");
    }
    let r = &sig[1..17];
    let inner = {
        let mut h = Sha256::new();
        h.update(r);
        h.update(seed);
        h.update(sl_root);
        h.update([0x00, 0x00]);
        h.update(sf_root);
        h.update(msg);
        h.finalize()
    };
    let digest = {
        let mut h = Sha256::new();
        h.update(r);
        h.update(seed);
        h.update(inner);
        h.update([0x00, 0x00, 0x00, 0x00]);
        h.finalize()
    };

    let mut tree = uint_from_be(&digest[17..22]) & 68_719_476_735;
    let mut leaf = (uint_from_be(&digest[22..24]) & 511) as u32;

    // 136-bit big-endian integer from digest[..17], shifted right by 6 -> 130 bits (10 * 13-bit FORS indices)
    let mut fors_bits = 0u128;
    for &b in &digest[..16] {
        fors_bits = (fors_bits << 8) | (b as u128);
    }
    let fors_low = digest[16] as u128;
    // Wait: 17 bytes = 136 bits; `>> 6` fits in 130 bits! Let's extract each 13-bit chunk cleanly:
    // High 128 bits = `fors_bits`, low 8 bits = `fors_low`.
    // `(136-bit >> 6)` = `(fors_bits << 2) | (fors_low >> 6)` for the low 128 bits, plus top 2 bits `fors_bits >> 126`!
    let fors_hi2 = (fors_bits >> 126) as u64;
    let fors_lo128 = (fors_bits << 2) | (fors_low >> 6);

    let fors_sig = &sig[17..2257];
    let mut fors_roots = Vec::with_capacity(160);
    for i in 0..10usize {
        let shift = 13 * (9 - i);
        let idx13 = if shift >= 128 {
            (fors_hi2 >> (shift - 128)) & 0x3
        } else if shift + 13 > 128 {
            let lo_part = (fors_lo128 >> shift) as u64;
            let hi_bits = 128 - shift;
            let hi_part = fors_hi2 << hi_bits;
            (hi_part | lo_part) & 8191
        } else {
            ((fors_lo128 >> shift) & 8191) as u64
        };
        let index = (i as u64) * 8192 + idx13;
        let start = i * 224;
        let p3 = shrincs_prefix(0, tree, 3);
        let node = thash(
            seed,
            &shrincs_address(&p3, leaf, 0, index as u32),
            &fors_sig[start..start + 16],
        );
        let r_i = merkle_climb(
            seed,
            &p3,
            leaf,
            13,
            index,
            &fors_sig[start + 16..start + 224],
            node,
        );
        fors_roots.extend_from_slice(&r_i);
    }
    let mut cur_root = thash(
        seed,
        &shrincs_address(&shrincs_prefix(0, tree, 4), leaf, 0, 0),
        &fors_roots,
    );

    let ht_sig = &sig[2257..];
    for layer in 0..5u8 {
        let checksum = 480u32 - nibble_sum_32(&cur_root);
        let mut digits = [0u8; 18];
        digits[..16].copy_from_slice(&cur_root);
        digits[16..18].copy_from_slice(&(((checksum << 4) as u16).to_be_bytes()));
        let start = (layer as usize) * 704;
        let tips = wots_verify_tips(
            seed,
            &shrincs_prefix(layer, tree, 0),
            leaf,
            &ht_sig[start..start + 560],
            &digits,
            35,
        );
        let node = thash(
            seed,
            &shrincs_address(&shrincs_prefix(layer, tree, 1), leaf, 0, 0),
            &tips,
        );
        cur_root = merkle_climb(
            seed,
            &shrincs_prefix(layer, tree, 2),
            0,
            9,
            leaf as u64,
            &ht_sig[start + 560..start + 704],
            node,
        );
        leaf = (tree & 511) as u32;
        tree >>= 9;
    }
    Ok(cur_root)
}

/// Verify a 48-byte `SHRINCS` public key and stateful (`height < 255`) or stateless (`height == 255`)
/// signature over a 32-byte `message_hash`.
pub fn verify_shrincs_raw(
    public_key: &[u8],
    message_hash: &[u8],
    signature: &[u8],
) -> Result<(), &'static str> {
    if public_key.len() != 48 || message_hash.len() != 32 || signature.len() <= 25 {
        return Err("invalid SHRINCS input lengths (expected 48B pk, 32B msg, >25B sig)");
    }
    let seed = &public_key[..16];
    let sl_root = &public_key[16..32];
    let sf_root = &public_key[32..48];
    let height = signature[0];
    if height == 255 {
        let computed = verify_stateless(seed, sl_root, sf_root, message_hash, signature)?;
        if computed.as_slice() == sl_root {
            Ok(())
        } else {
            Err("SHRINCS stateless SLH-DSA root mismatch")
        }
    } else {
        let computed = verify_stateful(seed, sl_root, sf_root, message_hash, signature, height)?;
        if computed.as_slice() == sf_root {
            Ok(())
        } else {
            Err("SHRINCS stateful FXMSS/WOTS+C root mismatch")
        }
    }
}

fn derive_wots_secret_chain_seed(
    secret_key: &[u8; 32],
    height: u8,
    leaf_index: u64,
    chain_idx: u32,
) -> [u8; 16] {
    let mut h = Sha256::new();
    h.update(b"BLUE-SHRINCS-FXMSS-SK-v1");
    h.update(secret_key);
    h.update([height]);
    h.update(leaf_index.to_be_bytes());
    h.update(chain_idx.to_be_bytes());
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[..16]);
    out
}

fn derive_fxmss_leaf_node(
    seed: &[u8; 16],
    secret_key: &[u8; 32],
    height: u8,
    leaf_index: u64,
) -> [u8; 16] {
    let p16 = shrincs_prefix(height, leaf_index, 16);
    let mut tips = Vec::with_capacity(32 * 16);
    for i in 0..32u32 {
        let sk_i = derive_wots_secret_chain_seed(secret_key, height, leaf_index, i);
        let tip = wots_chain(seed, &p16, 0, i, 0, 15, sk_i);
        tips.extend_from_slice(&tip);
    }
    let mut leaf_addr = [0u8; 22];
    leaf_addr[..10].copy_from_slice(&shrincs_prefix(height, leaf_index, 17));
    leaf_addr[10..].copy_from_slice(&Z12);
    thash(seed, &leaf_addr, &tips)
}

fn derive_seed_and_sl_root(master_seed: &[u8; 32]) -> ([u8; 16], [u8; 16]) {
    let d = Sha256::digest([b"BLUE-SHRINCS-PK-SEED-v1".as_slice(), master_seed].concat());
    let mut pub_seed = [0u8; 16];
    let mut sl_root = [0u8; 16];
    pub_seed.copy_from_slice(&d[..16]);
    sl_root.copy_from_slice(&d[16..32]);
    (pub_seed, sl_root)
}

/// Deterministically derive a 48-byte `SHRINCS` public key (`seed || sl_root || sf_root`) for a
/// stateful `FXMSS/WOTS+C` tree of `depth` (`1..=12`, `2^depth` one-time leaves).
pub fn derive_stateful_public_key(
    master_seed: &[u8; 32],
    depth: u8,
) -> Result<[u8; 48], &'static str> {
    if depth == 0 || depth > 12 {
        return Err("stateful SHRINCS keygen helper requires 1 <= depth <= 12");
    }
    let height = 255u8 - depth;
    let (pub_seed, sl_root) = derive_seed_and_sl_root(master_seed);
    let num_leaves = 1usize << (depth as usize);
    let mut level: Vec<[u8; 16]> = (0..num_leaves)
        .map(|idx| derive_fxmss_leaf_node(&pub_seed, master_seed, height, idx as u64))
        .collect();

    for d in 0..(depth as usize) {
        let next_h = height + (d as u8) + 1;
        let mut next_level = Vec::with_capacity(level.len() / 2);
        for pair_idx in 0..(level.len() / 2) {
            let mut pair = [0u8; 32];
            pair[..16].copy_from_slice(&level[pair_idx * 2]);
            pair[16..].copy_from_slice(&level[pair_idx * 2 + 1]);
            let mut addr = [0u8; 22];
            addr[..10].copy_from_slice(&shrincs_prefix(next_h, pair_idx as u64, 18));
            addr[10..].copy_from_slice(&Z12);
            next_level.push(thash(&pub_seed, &addr, &pair));
        }
        level = next_level;
    }

    let mut pk = [0u8; 48];
    pk[..16].copy_from_slice(&pub_seed);
    pk[16..32].copy_from_slice(&sl_root);
    pk[32..48].copy_from_slice(&level[0]);
    Ok(pk)
}

/// Produce a deterministic stateful `SHRINCS` (`FXMSS/WOTS+C`) signature over `message_hash`
/// at `leaf_index` (`0 <= leaf_index < 2^depth`), returning `(public_key_48, signature_bytes)`.
pub fn sign_stateful(
    master_seed: &[u8; 32],
    depth: u8,
    leaf_index: u32,
    message_hash: &[u8; 32],
) -> Result<([u8; 48], Vec<u8>), &'static str> {
    if depth == 0 || depth > 12 {
        return Err("stateful SHRINCS signer requires 1 <= depth <= 12");
    }
    let num_leaves = 1u32 << (depth as u32);
    if leaf_index >= num_leaves {
        return Err("SHRINCS stateful leaf_index exceeds 2^depth");
    }

    let height = 255u8 - depth;
    let (pub_seed, sl_root) = derive_seed_and_sl_root(master_seed);
    let mut levels: Vec<Vec<[u8; 16]>> = Vec::with_capacity((depth as usize) + 1);
    let leaves: Vec<[u8; 16]> = (0..num_leaves)
        .map(|idx| derive_fxmss_leaf_node(&pub_seed, master_seed, height, idx as u64))
        .collect();
    levels.push(leaves);

    for d in 0..(depth as usize) {
        let prev = &levels[d];
        let next_h = height + (d as u8) + 1;
        let mut next_level = Vec::with_capacity(prev.len() / 2);
        for pair_idx in 0..(prev.len() / 2) {
            let mut pair = [0u8; 32];
            pair[..16].copy_from_slice(&prev[pair_idx * 2]);
            pair[16..].copy_from_slice(&prev[pair_idx * 2 + 1]);
            let mut addr = [0u8; 22];
            addr[..10].copy_from_slice(&shrincs_prefix(next_h, pair_idx as u64, 18));
            addr[10..].copy_from_slice(&Z12);
            next_level.push(thash(&pub_seed, &addr, &pair));
        }
        levels.push(next_level);
    }

    let sf_root = levels[depth as usize][0];
    let mut pk = [0u8; 48];
    pk[..16].copy_from_slice(&pub_seed);
    pk[16..32].copy_from_slice(&sl_root);
    pk[32..48].copy_from_slice(&sf_root);

    let r_full = Sha256::digest(
        [
            b"BLUE-SHRINCS-RAND-v1".as_slice(),
            master_seed.as_slice(),
            &leaf_index.to_be_bytes(),
            message_hash.as_slice(),
        ]
        .concat(),
    );
    let r = &r_full[..16];

    let idx_u64 = leaf_index as u64;
    let mut leaf_bytes = [0u8; 9];
    leaf_bytes[0] = height;
    leaf_bytes[1..9].copy_from_slice(&idx_u64.to_be_bytes());

    let inner = {
        let mut h = Sha256::new();
        h.update(r);
        h.update(pub_seed);
        h.update(sf_root);
        h.update(leaf_bytes);
        h.update([0x00, 0x00]);
        h.update(sl_root);
        h.update(message_hash);
        h.finalize()
    };
    let digest = {
        let mut h = Sha256::new();
        h.update(r);
        h.update(pub_seed);
        h.update(inner);
        h.update(leaf_bytes);
        h.finalize()
    };

    // Mine 2-byte WOTS+C counter so nibble_sum(digits) == 240 (~150 SHA-256 hashes on average)
    let p22 = shrincs_prefix(height, idx_u64, 22);
    let mut found = None;
    for ctr in 0..=u16::MAX {
        let ctr_b = ctr.to_be_bytes();
        let mut h = Sha256::new();
        h.update(pub_seed);
        h.update(Z48);
        h.update(p22);
        h.update(digest);
        h.update([0x00, 0x00, 0x00, 0x00]);
        h.update(ctr_b);
        let d = h.finalize();
        let mut digits = [0u8; 16];
        digits.copy_from_slice(&d[..16]);
        if nibble_sum_32(&digits) == 240 {
            found = Some((ctr_b, digits));
            break;
        }
    }
    let (counter_bytes, digits) = found.ok_or("failed to locate WOTS+C counter within 65536 steps")?;

    let index_size = ((depth as usize) + 7) >> 3;
    let mut sig = Vec::with_capacity(17 + index_size + 514 + (depth as usize) * 16);
    sig.push(height);
    sig.extend_from_slice(r);
    sig.extend_from_slice(&be_bytes(idx_u64, index_size));
    sig.extend_from_slice(&counter_bytes);

    let p16 = shrincs_prefix(height, idx_u64, 16);
    for i in 0..32u32 {
        let sk_i = derive_wots_secret_chain_seed(master_seed, height, idx_u64, i);
        let d_i = nibble_at(&digits, i as usize);
        let partial = wots_chain(&pub_seed, &p16, 0, i, 0, d_i, sk_i);
        sig.extend_from_slice(&partial);
    }

    let mut cur_idx = leaf_index as usize;
    for level in levels.iter().take(depth as usize) {
        let sib_idx = cur_idx ^ 1;
        sig.extend_from_slice(&level[sib_idx]);
        cur_idx >>= 1;
    }

    Ok((pk, sig))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stateful_shrincs_sign_and_verify_roundtrip_and_tamper_rejection() {
        let seed = [0x42u8; 32];
        let msg = [0xa5u8; 32];
        let (pk, mut sig) = sign_stateful(&seed, 4, 5, &msg).expect("sign stateful depth 4");
        assert_eq!(pk.len(), 48);
        assert_eq!(sig.len(), 17 + 1 + 514 + 4 * 16);
        verify_shrincs_raw(&pk, &msg, &sig).expect("valid stateful SHRINCS signature");

        // Wrong message must fail
        let bad_msg = [0xa6u8; 32];
        assert!(verify_shrincs_raw(&pk, &bad_msg, &sig).is_err());

        // Flipped bit in signature must fail
        sig[40] ^= 0x01;
        assert!(verify_shrincs_raw(&pk, &msg, &sig).is_err());
    }
}
