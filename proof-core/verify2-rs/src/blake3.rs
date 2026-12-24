//! The name of a contract: `accord_` and the BLAKE3 hash of its text, in base 32. So a name says which text it stands for.

const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
const START: u32 = 1;
const END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;

fn compress(cv: &[u32; 8], block: &[u32; 16], counter: u64, len: usize, flags: u32) -> [u32; 8] {
    let mut v = [0; 16];
    v[..8].copy_from_slice(cv);
    v[8..12].copy_from_slice(&IV[..4]);
    v[12..].copy_from_slice(&[counter as u32, (counter >> 32) as u32, len as u32, flags]);
    let mut m = *block;
    for _ in 0..7 {
        for (k, [a, b, c, d]) in
            [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]].into_iter().enumerate()
        {
            for (x, by, then) in [(m[2 * k], 16, 12), (m[2 * k + 1], 8, 7)] {
                v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
                v[d] = (v[d] ^ v[a]).rotate_right(by);
                v[c] = v[c].wrapping_add(v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right(then);
            }
        }
        m = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].map(|i| m[i]);
    }
    std::array::from_fn(|i| v[i] ^ v[i + 8])
}

/// The value of the part of a text that starts at the 1,024-byte chunk `chunk`. `root`: ROOT for the whole text.
fn value(text: &[u8], chunk: u64, root: u32) -> [u32; 8] {
    if text.len() > 1024 {
        // on the left the largest power of two of whole chunks that leaves something on the right
        let left = 1 << ((text.len() - 1) / 1024).ilog2();
        let (l, r) = text.split_at(left * 1024);
        let (l, r) = (value(l, chunk, 0), value(r, chunk + left as u64, 0));
        return compress(&IV, &std::array::from_fn(|i| if i < 8 { l[i] } else { r[i - 8] }), 0, 64, PARENT | root);
    }
    let mut cv = IV;
    let mut start = START;
    let mut rest = text;
    loop {
        let (now, later) = rest.split_at(rest.len().min(64));
        let block = std::array::from_fn(|w| (0..4).rev().fold(0, |n, i| n << 8 | u32::from(*now.get(4 * w + i).unwrap_or(&0))));
        if later.is_empty() {
            return compress(&cv, &block, chunk, now.len(), start | END | root);
        }
        cv = compress(&cv, &block, chunk, 64, start);
        (start, rest) = (0, later);
    }
}

pub fn hash(text: &[u8]) -> [u8; 32] {
    let h = value(text, 0, ROOT);
    std::array::from_fn(|i| h[i / 4].to_le_bytes()[i % 4])
}

/// The name of a function that keeps the contract in this text.
pub fn contract_name(text: &[u8]) -> String {
    format!("accord_{}", contract_id(text))
}

/// The only name that a contract has.
pub fn contract_id(text: &[u8]) -> String {
    let h = hash(text);
    let bit = |k: usize| h.get(k / 8).map_or(0, |b| b >> (7 - k % 8) & 1);
    let digit = |k: usize| (0..5).fold(0, |n, i| n * 2 + bit(5 * k + i));
    let digits: String = (0..52).map(|k| char::from(b"abcdefghijklmnopqrstuvwxyz234567"[usize::from(digit(k))])).collect();
    digits
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The published test vectors: the text is 0, 1, 2 .. 250, 0, 1 ..
    #[test]
    fn hashes_what_blake3_hashes() {
        for (len, want) in [
            (0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
            (1, "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"),
            (1023, "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11"),
            (1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
            (1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
            (2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"),
            (2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"),
            (3072, "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2"),
            (3073, "7124b49501012f81cc7f11ca069ec9226cecb8a2c850cfe644e327d22d3e1cd3"),
            (31744, "62b6960e1a44bcc1eb1a611a8d6235b6b4b78f32e7abc4fb4c6cdcce94895c47"),
        ] {
            let text: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
            let got: String = hash(&text).iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(got, want, "{len} bytes");
        }
    }
}
