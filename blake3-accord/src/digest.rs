use crate::{OUT_LEN, Value};
use core::{fmt, hash};

/// A 32-byte BLAKE3 digest. Compare digests rather than their printed forms.
#[repr(transparent)]
#[derive(Clone, Copy, Eq)]
pub struct Hash([u8; OUT_LEN]);

/// An inline lowercase hexadecimal string.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct HexHash([u8; 2 * OUT_LEN]);

impl HexHash {
    pub fn as_bytes(&self) -> &[u8; 2 * OUT_LEN] {
        &self.0
    }
    pub fn as_str(&self) -> &str {
        // SAFETY: only to_hex creates the bytes, all in the ASCII alphabet.
        unsafe { core::str::from_utf8_unchecked(&self.0) }
    }
}

impl core::ops::Deref for HexHash {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl AsRef<str> for HexHash {
    fn as_ref(&self) -> &str {
        self
    }
}
impl AsRef<[u8]> for HexHash {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}
impl core::borrow::Borrow<str> for HexHash {
    fn borrow(&self) -> &str {
        self
    }
}
impl hash::Hash for HexHash {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.as_str().hash(state)
    }
}
impl fmt::Display for HexHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}
impl fmt::Debug for HexHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}
impl PartialEq<str> for HexHash {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}
impl PartialEq<&str> for HexHash {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

/// Decoding failed because of the input length or a byte outside the alphabet.
#[derive(Clone, Debug)]
pub struct HexError(Reason);
#[derive(Clone, Debug)]
enum Reason {
    InvalidByte(u8),
    InvalidLen(usize),
}
impl fmt::Display for HexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Reason::InvalidLen(n) => write!(f, "expected 64 hex bytes, received {n}"),
            Reason::InvalidByte(b) if b.is_ascii() => {
                write!(f, "invalid hex character: {:?}", char::from(b))
            }
            Reason::InvalidByte(b) => write!(f, "invalid hex character: {b:#x}"),
        }
    }
}
impl core::error::Error for HexError {}

impl Hash {
    pub const fn from_bytes(bytes: [u8; OUT_LEN]) -> Self {
        Self(bytes)
    }
    pub const fn as_bytes(&self) -> &[u8; OUT_LEN] {
        &self.0
    }
    pub const fn as_slice(&self) -> &[u8] {
        &self.0
    }
    pub fn from_slice(bytes: &[u8]) -> Result<Self, core::array::TryFromSliceError> {
        bytes.try_into().map(Self)
    }

    /// Encode every nibble without indexing a table by the digest.
    pub fn to_hex(&self) -> HexHash {
        fn digit(n: u8) -> u8 {
            b'0' + n + 39 * u8::from(n >= 10)
        }
        let mut text = [0; 2 * OUT_LEN];
        for (pair, &n) in text.as_chunks_mut::<2>().0.iter_mut().zip(&self.0) {
            pair[0] = digit(n >> 4);
            pair[1] = digit(n & 15);
        }
        HexHash(text)
    }

    /// Read exactly 64 ASCII digits in either case. For a malformed string
    /// of that length, locate the first error only after processing all pairs.
    pub fn from_hex(hex: impl AsRef<[u8]>) -> Result<Self, HexError> {
        fn nibble(c: u8) -> (u8, bool) {
            let d = c.wrapping_sub(b'0');
            let a = (c | 32).wrapping_sub(b'a');
            let mask = 0u8.wrapping_sub(u8::from(d < 10));
            (
                (d & mask) | (a.wrapping_add(10) & !mask),
                (d < 10) | (a < 6),
            )
        }
        let text = hex.as_ref();
        if text.len() != 2 * OUT_LEN {
            return Err(HexError(Reason::InvalidLen(text.len())));
        }
        let mut ok = true;
        let mut value = [0; OUT_LEN];
        for (dst, pair) in value.iter_mut().zip(text.as_chunks::<2>().0) {
            let (hi, h) = nibble(pair[0]);
            let (lo, l) = nibble(pair[1]);
            ok &= h & l;
            *dst = hi << 4 | lo;
        }
        if !ok {
            let first = text
                .iter()
                .find(|&&c| !c.is_ascii_hexdigit())
                .expect("invalid digit");
            return Err(HexError(Reason::InvalidByte(*first)));
        }
        Ok(Self(value))
    }
}

impl From<[u8; OUT_LEN]> for Hash {
    fn from(bytes: [u8; OUT_LEN]) -> Self {
        Self(bytes)
    }
}
impl From<Hash> for [u8; OUT_LEN] {
    fn from(hash: Hash) -> Self {
        hash.0
    }
}
impl core::str::FromStr for Hash {
    type Err = HexError;
    fn from_str(text: &str) -> Result<Self, HexError> {
        Self::from_hex(text)
    }
}

#[inline]
pub(crate) fn equal(x: &Value, y: &Value) -> bool {
    // Accumulate the full difference, including any bytes after a mismatch.
    let mut bits = 0u64;
    for i in 0..4 {
        let at = i * 8;
        let word = |v: &Value| u64::from_le_bytes(v[at..at + 8].try_into().unwrap());
        bits |= word(x) ^ word(y);
    }
    core::hint::black_box(bits) == 0
}

impl PartialEq for Hash {
    fn eq(&self, other: &Self) -> bool {
        equal(&self.0, &other.0)
    }
}
impl PartialEq<[u8; OUT_LEN]> for Hash {
    fn eq(&self, other: &Value) -> bool {
        equal(&self.0, other)
    }
}
impl PartialEq<[u8]> for Hash {
    fn eq(&self, other: &[u8]) -> bool {
        other.try_into().is_ok_and(|v| equal(&self.0, v))
    }
}
impl hash::Hash for Hash {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}
impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.to_hex().as_str())
    }
}
impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Hash")
            .field(&self.to_hex().as_str())
            .finish()
    }
}
