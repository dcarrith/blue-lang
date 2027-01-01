//! Arbitrary-precision integer literal encoding for Blue.
//!
//! CLVM integers are unbounded big-endian two's-complement atoms, so literals that do not
//! fit in `i128` (for example the BLS12-381 group order) are encoded straight to atom bytes.

/// Encode the digits of an unsigned literal in `radix` (2, 10 or 16) as minimal CLVM
/// two's-complement bytes, negated when `negative` is set.
pub fn encode_int_literal(digits: &str, radix: u32, negative: bool) -> Result<Vec<u8>, String> {
    let mut mag: Vec<u8> = vec![0];
    for ch in digits.chars() {
        let d = ch
            .to_digit(radix)
            .ok_or_else(|| format!("invalid digit '{ch}' in base-{radix} literal"))?;
        let mut carry = d;
        for byte in mag.iter_mut().rev() {
            let v = (*byte as u32) * radix + carry;
            *byte = (v & 0xff) as u8;
            carry = v >> 8;
        }
        while carry > 0 {
            mag.insert(0, (carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    while mag.len() > 1 && mag[0] == 0 {
        mag.remove(0);
    }
    if mag == [0] {
        return Ok(Vec::new());
    }
    if mag[0] & 0x80 != 0 {
        mag.insert(0, 0);
    }
    Ok(if negative { negate_clvm_int(&mag) } else { mag })
}

/// Two's-complement negation of a minimal CLVM integer atom, returning a minimal atom.
pub fn negate_clvm_int(bytes: &[u8]) -> Vec<u8> {
    if bytes.is_empty() {
        return Vec::new();
    }
    // Sign-extend by one byte so negating the most negative value cannot overflow.
    let ext = if bytes[0] & 0x80 != 0 { 0xff } else { 0x00 };
    let mut out: Vec<u8> = std::iter::once(ext).chain(bytes.iter().copied()).collect();
    for b in out.iter_mut() {
        *b = !*b;
    }
    for b in out.iter_mut().rev() {
        let (v, overflow) = b.overflowing_add(1);
        *b = v;
        if !overflow {
            break;
        }
    }
    minimize_clvm_int(out)
}

/// Strip redundant sign-extension bytes from a two's-complement atom.
pub fn minimize_clvm_int(mut bytes: Vec<u8>) -> Vec<u8> {
    while bytes.len() > 1
        && ((bytes[0] == 0x00 && bytes[1] & 0x80 == 0) || (bytes[0] == 0xff && bytes[1] & 0x80 != 0))
    {
        bytes.remove(0);
    }
    if bytes == [0] {
        bytes.clear();
    }
    bytes
}

/// Decode minimal CLVM two's-complement integer bytes into `(is_negative, unsigned_decimal_digits)`.
/// Used by SMT-LIB2 lowering so unbounded `BigInt` literals participate in Z3 & algebraic proofs.
pub fn clvm_int_bytes_to_decimal(bytes: &[u8]) -> (bool, String) {
    let clean = minimize_clvm_int(bytes.to_vec());
    if clean.is_empty() {
        return (false, "0".to_string());
    }
    let is_neg = clean[0] & 0x80 != 0;
    let mag = if is_neg {
        negate_clvm_int(&clean)
    } else {
        clean
    };
    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u32> = vec![0];
    for &b in &mag {
        let mut carry = b as u64;
        for limb in &mut limbs {
            let v = (*limb as u64) * 256 + carry;
            *limb = (v % BASE) as u32;
            carry = v / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
    }
    while limbs.len() > 1 && *limbs.last().unwrap() == 0 {
        limbs.pop();
    }
    let mut out = String::new();
    if let Some((&top, rest)) = limbs.split_last() {
        out.push_str(&top.to_string());
        for &limb in rest.iter().rev() {
            out.push_str(&format!("{limb:09}"));
        }
    } else {
        out.push('0');
    }
    (is_neg, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encodes_small_and_large_literals_like_clvm() {
        assert_eq!(encode_int_literal("0", 10, false).unwrap(), Vec::<u8>::new());
        assert_eq!(encode_int_literal("127", 10, false).unwrap(), vec![0x7f]);
        assert_eq!(encode_int_literal("128", 10, false).unwrap(), vec![0x00, 0x80]);
        assert_eq!(encode_int_literal("1", 10, true).unwrap(), vec![0xff]);
        assert_eq!(encode_int_literal("128", 10, true).unwrap(), vec![0x80]);
        assert_eq!(encode_int_literal("129", 10, true).unwrap(), vec![0xff, 0x7f]);
        // BLS12-381 scalar field order r
        let r_dec = "52435875175126190479447740508185965837690552500527637822603658699938581184513";
        let r = encode_int_literal(r_dec, 10, false).unwrap();
        assert_eq!(
            hex::encode(&r),
            "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001"
        );
        assert_eq!(negate_clvm_int(&negate_clvm_int(&r)), r);
        assert_eq!(clvm_int_bytes_to_decimal(&[]), (false, "0".to_string()));
        assert_eq!(clvm_int_bytes_to_decimal(&[0xff]), (true, "1".to_string()));
        assert_eq!(clvm_int_bytes_to_decimal(&[0x80]), (true, "128".to_string()));
        assert_eq!(clvm_int_bytes_to_decimal(&r), (false, r_dec.to_string()));
        assert_eq!(
            clvm_int_bytes_to_decimal(&negate_clvm_int(&r)),
            (true, r_dec.to_string())
        );
    }
}
