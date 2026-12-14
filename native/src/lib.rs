//! CPU-serial, exact-integer building blocks. Not a complete inference backend.
//! No unsafe, FFI, floating-point, PRNG independence or native L4 claim.
#![forbid(unsafe_code)]

pub fn add64(a: i64, b: i64) -> Option<i64> {
    a.checked_add(b)
}
pub fn sub64(a: i64, b: i64) -> Option<i64> {
    a.checked_sub(b)
}
pub fn mul64(a: i64, b: i64) -> Option<i64> {
    a.checked_mul(b)
}

/// Endpoints on the SAME fixed-point grid. Reversed inputs are invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Grid64 {
    pub lo: i64,
    pub hi: i64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MhResult {
    InvalidInterval,
    Overflow,
    Accept,
    Reject,
    Ambiguous,
}

/// Overflow and ambiguity are NOT rejection. Preserve the state and draw.
pub fn mh64(u: Grid64, old: Grid64, new: Grid64) -> MhResult {
    if u.lo > u.hi || old.lo > old.hi || new.lo > new.hi {
        return MhResult::InvalidInterval;
    }
    let (Some(lo), Some(hi)) = (sub64(old.lo, new.hi), sub64(old.hi, new.lo)) else {
        return MhResult::Overflow;
    };
    let lo = lo.min(0);
    let hi = hi.min(0);
    if u.hi <= lo {
        MhResult::Accept
    } else if hi < u.lo {
        MhResult::Reject
    } else {
        MhResult::Ambiguous
    }
}

/// Linear subtraction scan: no total-weight overflow, zero weight has no ranks.
pub fn select_rank(weights: &[u64], mut rank: u64) -> Option<usize> {
    for (i, &weight) in weights.iter().enumerate() {
        if rank < weight {
            return Some(i);
        }
        rank -= weight;
    }
    None
}

/// Full 2^64 capacity is representable (unlike in u64).
pub const CAPACITY: u128 = 1u128 << 64;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankResult {
    InvalidBound,
    Retry,
    Rank(u64),
}
/// A retry requests a new word at a new logical address. It is not an MH rejection.
/// The exact uniformity theorem assumes a uniform source word; this is not a PRNG.
pub fn bounded_rank(bound: u128, word: u64) -> RankResult {
    if bound == 0 || bound > CAPACITY {
        return RankResult::InvalidBound;
    }
    let w = u128::from(word);
    let cutoff = (CAPACITY / bound) * bound;
    if w >= cutoff {
        RankResult::Retry
    } else {
        // remainder <= word <= u64::MAX, even when bound == 2^64.
        RankResult::Rank((w % bound) as u64)
    }
}

pub fn pack_pair(radix: u64, high: u64, low: u64) -> Option<u64> {
    if low >= radix {
        return None;
    }
    high.checked_mul(radix)?.checked_add(low)
}

/// Fixed layout, no precision, worker or device ID in the draw address.
/// This is an injective address encoding, not an independence guarantee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DrawAddress {
    pub run: u64,
    pub chain: u32,
    pub transition: u64,
    pub purpose: u32,
    pub draw: u64,
}

pub fn encode_address(a: DrawAddress) -> [u64; 4] {
    [
        a.run,
        u64::from(a.chain) * (1u64 << 32) + u64::from(a.purpose),
        a.transition,
        a.draw,
    ]
}

pub fn decode_address(words: [u64; 4]) -> DrawAddress {
    DrawAddress {
        run: words[0],
        chain: (words[1] / (1u64 << 32)) as u32,
        transition: words[2],
        purpose: (words[1] % (1u64 << 32)) as u32,
        draw: words[3],
    }
}

/// Conditional exact integer-weight resampling from one supplied word.
/// No claim is made about a real PRNG or about continuous-valued weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResampleResult {
    ZeroTotal,
    WeightOverflow,
    Retry,
    Ancestor(usize),
    Inconsistent,
}

pub fn resample_one(weights: &[u64], word: u64) -> ResampleResult {
    let mut total = 0u128;
    for &w in weights {
        // Prior total <= 2^64, hence the intermediate sum is < 2^65.
        total += u128::from(w);
        if total > CAPACITY {
            return ResampleResult::WeightOverflow;
        }
    }
    if total == 0 {
        return ResampleResult::ZeroTotal;
    }
    match bounded_rank(total, word) {
        RankResult::Retry => ResampleResult::Retry,
        RankResult::Rank(rank) => match select_rank(weights, rank) {
            Some(i) => ResampleResult::Ancestor(i),
            None => ResampleResult::Inconsistent,
        },
        RankResult::InvalidBound => ResampleResult::Inconsistent,
    }
}
