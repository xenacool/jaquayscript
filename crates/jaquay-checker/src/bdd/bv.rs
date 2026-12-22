//! Two's-complement symbolic bit-vector arithmetic and `SymVal` equality / ITE combinators.

use super::{Bdd, BddManager, FALSE, SymbolicError, TRUE};
use jaquay_ir::IrType;

// --- Two's-complement symbolic bit-vector arithmetic ---

#[derive(Debug, Clone)]
pub(crate) struct SymInt {
    /// Two's-complement signed bits, LSB first (`bits.len() >= 1`).
    pub(super) bits: Vec<Bdd>,
}

#[derive(Debug, Clone)]
pub(crate) enum SymVal {
    Bool(Bdd),
    Int(SymInt),
    Enum { enum_id: u16, bits: Vec<Bdd> },
    Region { bits: Vec<Bdd> },
    Set { enum_id: u16, bits: Vec<Bdd> },
    Map {
        key_enum: u16,
        value_ty: IrType,
        entries: Vec<SymVal>,
    },
    List {
        elem_ty: IrType,
        max_len: u8,
        len: SymInt,
        elems: Vec<SymVal>,
    },
}

pub(super) fn bits_needed_unsigned(count: u128) -> u32 {
    if count <= 1 {
        return 0;
    }
    let max_val = count - 1;
    128 - max_val.leading_zeros()
}

pub(super) fn sym_int_const(val: i64) -> SymInt {
    if val == 0 {
        return SymInt { bits: vec![FALSE] };
    }
    if val == -1 {
        return SymInt { bits: vec![TRUE] };
    }
    let mut bits = Vec::new();
    let mut i = 0u32;
    loop {
        let bit = if ((val >> i) & 1) != 0 { TRUE } else { FALSE };
        bits.push(bit);
        let sign_bit = (val >> i) & 1;
        let rest = val >> (i + 1);
        if (sign_bit == 0 && rest == 0) || (sign_bit == 1 && rest == -1) {
            break;
        }
        i += 1;
        if i >= 63 {
            bits.push(if val < 0 { TRUE } else { FALSE });
            break;
        }
    }
    SymInt { bits }
}

pub(super) fn sym_int_from_unsigned(u_bits: &[Bdd]) -> SymInt {
    let mut bits = Vec::with_capacity(u_bits.len() + 1);
    bits.extend_from_slice(u_bits);
    bits.push(FALSE); // positive sign bit
    trim_sign_bits(SymInt { bits })
}

pub(super) fn trim_sign_bits(mut a: SymInt) -> SymInt {
    while a.bits.len() >= 2 && a.bits[a.bits.len() - 1] == a.bits[a.bits.len() - 2] {
        a.bits.pop();
    }
    a
}

pub(super) fn sym_int_as_const(a: &SymInt) -> Option<i64> {
    if a.bits.len() > 64 {
        return None;
    }
    let mut v: i64 = 0;
    for (i, &b) in a.bits.iter().enumerate() {
        match b {
            FALSE => {}
            TRUE => {
                if i == a.bits.len() - 1 {
                    v |= !0i64 << i;
                } else {
                    v |= 1i64 << i;
                }
            }
            _ => return None,
        }
    }
    Some(v)
}

pub(super) fn sym_sign_extend(a: &SymInt, width: usize) -> Vec<Bdd> {
    let sign = *a.bits.last().unwrap_or(&FALSE);
    let mut out = Vec::with_capacity(width);
    out.extend_from_slice(&a.bits);
    while out.len() < width {
        out.push(sign);
    }
    out
}

pub(super) fn sym_int_add(mgr: &mut BddManager, a: &SymInt, b: &SymInt) -> Result<SymInt, SymbolicError> {
    if let (Some(ca), Some(cb)) = (sym_int_as_const(a), sym_int_as_const(b))
        && let Some(sum) = ca.checked_add(cb)
    {
        return Ok(sym_int_const(sum));
    }
    let w = a.bits.len().max(b.bits.len()) + 1;
    let ab = sym_sign_extend(a, w);
    let bb = sym_sign_extend(b, w);
    let mut out = Vec::with_capacity(w);
    let mut carry = FALSE;
    for i in 0..w {
        let ax = ab[i];
        let bx = bb[i];
        let ax_xor_bx = mgr.xor(ax, bx)?;
        let sum = mgr.xor(ax_xor_bx, carry)?;
        let c1 = mgr.and(ax, bx)?;
        let c2 = mgr.and(carry, ax_xor_bx)?;
        carry = mgr.or(c1, c2)?;
        out.push(sum);
    }
    Ok(trim_sign_bits(SymInt { bits: out }))
}

pub(super) fn sym_int_sub(mgr: &mut BddManager, a: &SymInt, b: &SymInt) -> Result<SymInt, SymbolicError> {
    if let (Some(ca), Some(cb)) = (sym_int_as_const(a), sym_int_as_const(b))
        && let Some(diff) = ca.checked_sub(cb)
    {
        return Ok(sym_int_const(diff));
    }
    let w = a.bits.len().max(b.bits.len()) + 1;
    let ab = sym_sign_extend(a, w);
    let bb = sym_sign_extend(b, w);
    let mut out = Vec::with_capacity(w);
    let mut carry = TRUE; // a + ~b + 1
    for i in 0..w {
        let ax = ab[i];
        let nbx = mgr.not(bb[i])?;
        let ax_xor_nbx = mgr.xor(ax, nbx)?;
        let sum = mgr.xor(ax_xor_nbx, carry)?;
        let c1 = mgr.and(ax, nbx)?;
        let c2 = mgr.and(carry, ax_xor_nbx)?;
        carry = mgr.or(c1, c2)?;
        out.push(sum);
    }
    Ok(trim_sign_bits(SymInt { bits: out }))
}

pub(super) fn sym_int_neg(mgr: &mut BddManager, a: &SymInt) -> Result<SymInt, SymbolicError> {
    sym_int_sub(mgr, &sym_int_const(0), a)
}

pub(super) fn sym_int_eq(mgr: &mut BddManager, a: &SymInt, b: &SymInt) -> Result<Bdd, SymbolicError> {
    let w = a.bits.len().max(b.bits.len());
    let ab = sym_sign_extend(a, w);
    let bb = sym_sign_extend(b, w);
    let mut acc = TRUE;
    for i in 0..w {
        let eq_i = mgr.iff(ab[i], bb[i])?;
        acc = mgr.and(acc, eq_i)?;
        if acc == FALSE {
            return Ok(FALSE);
        }
    }
    Ok(acc)
}

pub(super) fn sym_int_lt(mgr: &mut BddManager, a: &SymInt, b: &SymInt) -> Result<Bdd, SymbolicError> {
    if let (Some(ca), Some(cb)) = (sym_int_as_const(a), sym_int_as_const(b)) {
        return Ok(if ca < cb { TRUE } else { FALSE });
    }
    let diff = sym_int_sub(mgr, a, b)?;
    Ok(*diff.bits.last().unwrap_or(&FALSE))
}

pub(super) fn sym_int_le(mgr: &mut BddManager, a: &SymInt, b: &SymInt) -> Result<Bdd, SymbolicError> {
    let gt = sym_int_lt(mgr, b, a)?;
    mgr.not(gt)
}

pub(super) fn sym_int_ite(
    mgr: &mut BddManager,
    cond: Bdd,
    a: &SymInt,
    b: &SymInt,
) -> Result<SymInt, SymbolicError> {
    if cond == TRUE {
        return Ok(a.clone());
    }
    if cond == FALSE {
        return Ok(b.clone());
    }
    let w = a.bits.len().max(b.bits.len());
    let ab = sym_sign_extend(a, w);
    let bb = sym_sign_extend(b, w);
    let mut out = Vec::with_capacity(w);
    for i in 0..w {
        out.push(mgr.ite(cond, ab[i], bb[i])?);
    }
    Ok(trim_sign_bits(SymInt { bits: out }))
}

pub(super) fn sym_int_mul(mgr: &mut BddManager, a: &SymInt, b: &SymInt) -> Result<SymInt, SymbolicError> {
    if let (Some(ca), Some(cb)) = (sym_int_as_const(a), sym_int_as_const(b))
        && let Some(prod) = ca.checked_mul(cb)
    {
        return Ok(sym_int_const(prod));
    }
    // Order so smaller-bit or constant operand is multiplier.
    let (lhs, rhs) = if sym_int_as_const(a).is_some() && sym_int_as_const(b).is_none() {
        (b, a)
    } else {
        (a, b)
    };
    if let Some(c) = sym_int_as_const(rhs) {
        if c == 0 {
            return Ok(sym_int_const(0));
        }
        if c == 1 {
            return Ok(lhs.clone());
        }
        if c == -1 {
            return sym_int_neg(mgr, lhs);
        }
        let neg = c < 0;
        let mag = c.unsigned_abs();
        let mut acc = sym_int_const(0);
        for bit_idx in 0..64 {
            if (mag >> bit_idx) & 1 != 0 {
                let mut shifted = vec![FALSE; bit_idx];
                shifted.extend_from_slice(&lhs.bits);
                acc = sym_int_add(mgr, &acc, &trim_sign_bits(SymInt { bits: shifted }))?;
            }
        }
        return if neg { sym_int_neg(mgr, &acc) } else { Ok(acc) };
    }
    if lhs.bits.len() + rhs.bits.len() > 24 {
        return Err(SymbolicError::Unsupported(
            "symbolic multiplication exceeds 24-bit width".into(),
        ));
    }
    let neg_a = *lhs.bits.last().unwrap_or(&FALSE);
    let neg_b = *rhs.bits.last().unwrap_or(&FALSE);
    let neg_lhs = sym_int_neg(mgr, lhs)?;
    let neg_rhs = sym_int_neg(mgr, rhs)?;
    let abs_a = sym_int_ite(mgr, neg_a, &neg_lhs, lhs)?;
    let abs_b = sym_int_ite(mgr, neg_b, &neg_rhs, rhs)?;
    let mut acc = sym_int_const(0);
    for (bit_idx, &bit_b) in abs_b.bits.iter().enumerate() {
        if bit_b == FALSE {
            continue;
        }
        let mut shifted = vec![FALSE; bit_idx];
        shifted.extend_from_slice(&abs_a.bits);
        let term = sym_int_ite(mgr, bit_b, &trim_sign_bits(SymInt { bits: shifted }), &sym_int_const(0))?;
        acc = sym_int_add(mgr, &acc, &term)?;
    }
    let neg_res = mgr.xor(neg_a, neg_b)?;
    let neg_acc = sym_int_neg(mgr, &acc)?;
    sym_int_ite(mgr, neg_res, &neg_acc, &acc)
}

/// Exact truncating-toward-zero signed division and remainder, returning `(quot, rem, div_by_zero)`.
pub(super) fn sym_int_divmod(
    mgr: &mut BddManager,
    a: &SymInt,
    b: &SymInt,
) -> Result<(SymInt, SymInt, Bdd), SymbolicError> {
    let div_zero = sym_int_eq(mgr, b, &sym_int_const(0))?;
    if let (Some(ca), Some(cb)) = (sym_int_as_const(a), sym_int_as_const(b)) {
        if cb == 0 {
            return Ok((sym_int_const(0), sym_int_const(0), TRUE));
        }
        return Ok((sym_int_const(ca / cb), sym_int_const(ca % cb), FALSE));
    }
    if a.bits.len().max(b.bits.len()) > 16 {
        return Err(SymbolicError::Unsupported(
            "symbolic division/modulo exceeds 16-bit width".into(),
        ));
    }
    let neg_a = *a.bits.last().unwrap_or(&FALSE);
    let neg_b = *b.bits.last().unwrap_or(&FALSE);
    let neg_a_val = sym_int_neg(mgr, a)?;
    let neg_b_val = sym_int_neg(mgr, b)?;
    let abs_a = sym_int_ite(mgr, neg_a, &neg_a_val, a)?;
    let abs_b = sym_int_ite(mgr, neg_b, &neg_b_val, b)?;
    // Unsigned restoring division on non-negative `abs_a`, `abs_b`.
    let n = abs_a.bits.len();
    let mut rem = sym_int_const(0);
    let mut q_bits = vec![FALSE; n];
    for i in (0..n).rev() {
        // rem = (rem << 1) | abs_a.bits[i]
        let mut shifted = Vec::with_capacity(rem.bits.len() + 1);
        shifted.push(abs_a.bits[i]);
        shifted.extend_from_slice(&rem.bits);
        rem = trim_sign_bits(SymInt { bits: shifted });
        let ge = sym_int_le(mgr, &abs_b, &rem)?;
        let diff = sym_int_sub(mgr, &rem, &abs_b)?;
        rem = sym_int_ite(mgr, ge, &diff, &rem)?;
        q_bits[i] = ge;
    }
    let uq = sym_int_from_unsigned(&q_bits);
    let neg_q = mgr.xor(neg_a, neg_b)?;
    let q_negated = sym_int_neg(mgr, &uq)?;
    let q = sym_int_ite(mgr, neg_q, &q_negated, &uq)?;
    let r_negated = sym_int_neg(mgr, &rem)?;
    let r = sym_int_ite(mgr, neg_a, &r_negated, &rem)?;
    Ok((q, r, div_zero))
}

pub(super) fn sym_unsigned_eq(mgr: &mut BddManager, a: &[Bdd], b: &[Bdd]) -> Result<Bdd, SymbolicError> {
    let w = a.len().max(b.len());
    let mut acc = TRUE;
    for i in 0..w {
        let ba = a.get(i).copied().unwrap_or(FALSE);
        let bb = b.get(i).copied().unwrap_or(FALSE);
        let eq = mgr.iff(ba, bb)?;
        acc = mgr.and(acc, eq)?;
        if acc == FALSE {
            return Ok(FALSE);
        }
    }
    Ok(acc)
}

pub(super) fn sym_unsigned_const(val: u64, width: usize) -> Vec<Bdd> {
    (0..width)
        .map(|i| if ((val >> i) & 1) != 0 { TRUE } else { FALSE })
        .collect()
}

pub(super) fn sym_unsigned_le_const(mgr: &mut BddManager, bits: &[Bdd], bound: u64) -> Result<Bdd, SymbolicError> {
    // Lexicographic MSB -> LSB comparison: `bits <= bound`.
    let mut acc = TRUE;
    for (i, &b) in bits.iter().enumerate() {
        let bound_bit = ((bound >> i) & 1) != 0;
        if bound_bit {
            // If b == 0 -> strictly less (TRUE); if b == 1 -> recurse on lower bits (acc).
            acc = mgr.ite(b, acc, TRUE)?;
        } else {
            // If b == 1 -> strictly greater (FALSE); if b == 0 -> recurse on lower bits (acc).
            acc = mgr.ite(b, FALSE, acc)?;
        }
    }
    Ok(acc)
}

pub(super) fn sym_val_eq(mgr: &mut BddManager, a: &SymVal, b: &SymVal) -> Result<Bdd, SymbolicError> {
    match (a, b) {
        (SymVal::Bool(x), SymVal::Bool(y)) => mgr.iff(*x, *y),
        (SymVal::Int(x), SymVal::Int(y)) => sym_int_eq(mgr, x, y),
        (SymVal::Enum { bits: x, .. }, SymVal::Enum { bits: y, .. })
        | (SymVal::Region { bits: x }, SymVal::Region { bits: y })
        | (SymVal::Set { bits: x, .. }, SymVal::Set { bits: y, .. }) => sym_unsigned_eq(mgr, x, y),
        (SymVal::Map { entries: x, .. }, SymVal::Map { entries: y, .. }) => {
            let mut acc = TRUE;
            for (ea, eb) in x.iter().zip(y.iter()) {
                let eq = sym_val_eq(mgr, ea, eb)?;
                acc = mgr.and(acc, eq)?;
                if acc == FALSE {
                    return Ok(FALSE);
                }
            }
            Ok(acc)
        }
        (
            SymVal::List {
                len: lx, elems: ex, ..
            },
            SymVal::List {
                len: ly, elems: ey, ..
            },
        ) => {
            let mut acc = sym_int_eq(mgr, lx, ly)?;
            if acc == FALSE {
                return Ok(FALSE);
            }
            let n = ex.len().min(ey.len());
            for i in 0..n {
                let in_len = sym_int_lt(mgr, &sym_int_const(i as i64), lx)?;
                let eq = sym_val_eq(mgr, &ex[i], &ey[i])?;
                let imp = mgr.implies(in_len, eq)?;
                acc = mgr.and(acc, imp)?;
                if acc == FALSE {
                    return Ok(FALSE);
                }
            }
            Ok(acc)
        }
        _ => Err(SymbolicError::Unsupported("mismatched symbolic value types in equality".into())),
    }
}

pub(super) fn sym_val_ite(
    mgr: &mut BddManager,
    cond: Bdd,
    a: &SymVal,
    b: &SymVal,
) -> Result<SymVal, SymbolicError> {
    if cond == TRUE {
        return Ok(a.clone());
    }
    if cond == FALSE {
        return Ok(b.clone());
    }
    match (a, b) {
        (SymVal::Bool(x), SymVal::Bool(y)) => Ok(SymVal::Bool(mgr.ite(cond, *x, *y)?)),
        (SymVal::Int(x), SymVal::Int(y)) => Ok(SymVal::Int(sym_int_ite(mgr, cond, x, y)?)),
        (SymVal::Enum { enum_id, bits: x }, SymVal::Enum { bits: y, .. }) => {
            let w = x.len().max(y.len());
            let mut bits = Vec::with_capacity(w);
            for i in 0..w {
                bits.push(mgr.ite(
                    cond,
                    x.get(i).copied().unwrap_or(FALSE),
                    y.get(i).copied().unwrap_or(FALSE),
                )?);
            }
            Ok(SymVal::Enum {
                enum_id: *enum_id,
                bits,
            })
        }
        (SymVal::Region { bits: x }, SymVal::Region { bits: y }) => {
            let w = x.len().max(y.len());
            let mut bits = Vec::with_capacity(w);
            for i in 0..w {
                bits.push(mgr.ite(
                    cond,
                    x.get(i).copied().unwrap_or(FALSE),
                    y.get(i).copied().unwrap_or(FALSE),
                )?);
            }
            Ok(SymVal::Region { bits })
        }
        (SymVal::Set { enum_id, bits: x }, SymVal::Set { bits: y, .. }) => {
            let mut bits = Vec::with_capacity(x.len());
            for (bx, by) in x.iter().zip(y.iter()) {
                bits.push(mgr.ite(cond, *bx, *by)?);
            }
            Ok(SymVal::Set {
                enum_id: *enum_id,
                bits,
            })
        }
        (
            SymVal::Map {
                key_enum,
                value_ty,
                entries: x,
            },
            SymVal::Map { entries: y, .. },
        ) => {
            let mut entries = Vec::with_capacity(x.len());
            for (ea, eb) in x.iter().zip(y.iter()) {
                entries.push(sym_val_ite(mgr, cond, ea, eb)?);
            }
            Ok(SymVal::Map {
                key_enum: *key_enum,
                value_ty: value_ty.clone(),
                entries,
            })
        }
        (
            SymVal::List {
                elem_ty,
                max_len: mx,
                len: lx,
                elems: ex,
            },
            SymVal::List {
                max_len: my,
                len: ly,
                elems: ey,
                ..
            },
        ) => {
            let max_len = (*mx).max(*my);
            let len = sym_int_ite(mgr, cond, lx, ly)?;
            let mut elems = Vec::with_capacity(max_len as usize);
            let zero = sym_zero_scalar(elem_ty);
            for i in 0..(max_len as usize) {
                let ea = ex.get(i).unwrap_or(&zero);
                let eb = ey.get(i).unwrap_or(&zero);
                elems.push(sym_val_ite(mgr, cond, ea, eb)?);
            }
            Ok(SymVal::List {
                elem_ty: elem_ty.clone(),
                max_len,
                len,
                elems,
            })
        }
        _ => Err(SymbolicError::Unsupported("mismatched symbolic value types in ite".into())),
    }
}

pub(super) fn sym_zero_scalar(ty: &IrType) -> SymVal {
    match ty {
        IrType::Bool => SymVal::Bool(FALSE),
        IrType::IntRange { lo, .. } => SymVal::Int(sym_int_const(*lo)),
        IrType::Enum(eid) => SymVal::Enum {
            enum_id: *eid,
            bits: Vec::new(),
        },
        IrType::Region => SymVal::Region { bits: Vec::new() },
        _ => SymVal::Bool(FALSE),
    }
}
