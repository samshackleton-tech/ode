//! Single-threaded BLAKE3. A [one-shot hash](convenience::hash_with) runs one
//! native Ode function whose proof covers the whole tree. For a fresh
//! derivation context it covers both trees and the key passed between them.
//! The Rust choice of arguments, foreign calls, streaming state and extended
//! output are outside those proofs.
//!
//! ```
//! use blake3_accord::{initialize, convenience::{Hasher, hash}, Mode};
//! initialize();
//! let mut h = Hasher::new(Mode::Plain, None);
//! h.update(b"a").update(b"bc");
//! assert_eq!(h.finalize(), hash(b"abc"));
//! let mut bytes = [0; 100];
//! h.finalize_xof().fill(&mut bytes);
//! assert_eq!(h.finalize(), bytes[..32]);
//! ```
#![no_std]

#[doc(hidden)]
pub mod __private;
mod batch;
pub mod convenience;
mod digest;
pub mod throughput;
mod tree;
#[cfg(target_arch = "x86_64")]
mod wide;

use core::fmt;
use core::sync::atomic::{AtomicU8, Ordering};
pub use digest::{Hash, HexError, HexHash};
use tree::Node;

/// The version of this implementation, not the version of a dependency.
pub const BUILD_VERSION: &str = env!("CARGO_PKG_VERSION");
pub const OUT_LEN: usize = 32;
pub const KEY_LEN: usize = 32;
pub const BLOCK_LEN: usize = 64;
pub const CHUNK_LEN: usize = 1024;

type Value = [u8; OUT_LEN];
type Message = [u8; BLOCK_LEN];

// Words in little-endian byte order, as at the kernel boundary.
const IV: Value = [
    0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5,
    0x7f, 0x52, 0x0e, 0x51, 0x8c, 0x68, 0x05, 0x9b, 0xab, 0xd9, 0x83, 0x1f, 0x19, 0xcd, 0xe0, 0x5b,
];
const START: u32 = 1;
const END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;
const KEYED: u32 = 16;
const CONTEXT: u32 = 32;
const MATERIAL: u32 = 64;

mod native {
    include!(concat!(env!("OUT_DIR"), "/bindings.rs"));
}

// Zero until the CPU, operating system and known answers have been checked.
static LANES: AtomicU8 = AtomicU8::new(0);

/// Run a known-answer test before allowing any hash operation. Concurrent
/// callers may test independently: no thread waits on another initializer.
/// The test compares both halves of the first output block for empty input.
pub fn initialize() {
    if LANES.load(Ordering::Acquire) != 0 {
        return;
    }
    #[cfg(target_arch = "x86_64")]
    let parallel = wide::Wide::detect();
    const EMPTY: &str = concat!(
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        "e00f03e7b69af26b7faaf09fcd333050338ddfe085b8cc869ca98b206c08243a"
    );
    // SAFETY: CPU feature checks precede this call. The wrapper supplies
    // fixed-size, disjoint regions, as it does for subsequent calls.
    let test = unsafe { invoke::<false>(&IV, &[0; 64], 0, 0, START | END | ROOT) };
    // SAFETY: the same CPU check covers the baseline digest.
    let empty = unsafe { digest::<false>(&[]) };
    if empty != test[..OUT_LEN] {
        __private::fail_stop("BLAKE3 digest startup test failed");
    }
    const { assert!(EMPTY.len() == 128) };
    for (bytes, digits) in test
        .as_chunks::<32>()
        .0
        .iter()
        .zip(EMPTY.as_bytes().as_chunks::<64>().0)
    {
        if Hash::from_hex(digits).expect("known answer") != *bytes {
            __private::fail_stop("BLAKE3 startup test failed");
        }
    }
    let keyed = Domain {
        key: *b"whats the Elvish word for friend",
        flags: KEYED,
    };
    let expected =
        Hash::from_hex("92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26")
            .expect("known keyed answer");
    // SAFETY: the baseline CPU check covers both types of digest.
    if unsafe { domain::<false>(&keyed, &[]) } != *expected.as_bytes() {
        __private::fail_stop("BLAKE3 keyed startup test failed");
    }
    let context = b"BLAKE3 2019-12-27 16:29:52 test vectors context";
    let derived =
        Hash::from_hex("2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d")
            .expect("known derivation answer");
    // SAFETY: the baseline CPU check covers both derivation phases.
    if unsafe { derive::<false>(context, &[]) } != *derived.as_bytes() {
        __private::fail_stop("BLAKE3 derivation startup test failed");
    }
    #[cfg(target_arch = "x86_64")]
    if let Some(wide) = parallel {
        // SAFETY: detect() checked AVX-512 and operating system support.
        if unsafe { domain::<true>(&keyed, &[]) } != *expected.as_bytes() {
            __private::fail_stop("BLAKE3 parallel keyed startup test failed");
        }
        // SAFETY: the same features suffice for the combined entry.
        if unsafe { derive::<true>(context, &[]) } != *derived.as_bytes() {
            __private::fail_stop("BLAKE3 parallel derivation startup test failed");
        }
        wide.check();
        LANES.store(16, Ordering::Release);
        return;
    }
    LANES.store(1, Ordering::Release);
}

#[inline]
fn lanes() -> usize {
    let n = LANES.load(Ordering::Acquire);
    assert!(n != 0, "call initialize() before hashing");
    n as usize
}

#[inline]
fn ready() {
    lanes();
}

/// Compute the entire plain digest, including padding, flags and tree
/// reduction, with no callbacks. The caller establishes the CPU features.
#[inline]
unsafe fn digest<const FAST: bool>(input: &[u8]) -> Value {
    let mut out = core::mem::MaybeUninit::<Value>::uninit();
    #[cfg(target_arch = "x86_64")]
    let hash = if FAST {
        native::digest16
    } else {
        native::digest
    };
    #[cfg(target_arch = "aarch64")]
    let hash = native::digest;
    // SAFETY: the C entry takes a fresh 32-byte destination, then the
    // slice pointer and its length in bytes. Both contracts accept any
    // byte alignment, initialize all of out, and retain no pointers.
    unsafe {
        hash(out.as_mut_ptr().cast(), input.as_ptr(), input.len());
        out.assume_init()
    }
}

/// One complete hash under a supplied key and mode. The caller establishes
/// CPU support before using either implementation.
#[inline]
unsafe fn domain<const FAST: bool>(params: &Domain, input: &[u8]) -> Value {
    assert!(params.flags <= MATERIAL);
    let mut out = core::mem::MaybeUninit::<Value>::uninit();
    #[cfg(target_arch = "x86_64")]
    let hash = if FAST {
        native::domain16
    } else {
        native::domain
    };
    #[cfg(target_arch = "aarch64")]
    let hash = native::domain;
    // SAFETY: the fresh output is separate from both readable inputs.
    // The entry reads a 32-byte key, allows any byte alignment, takes a
    // full argument register for the mode and initializes all 32 bytes.
    unsafe {
        hash(
            out.as_mut_ptr().cast(),
            params.key.as_ptr(),
            input.as_ptr(),
            input.len(),
            u64::from(params.flags),
        );
        out.assume_init()
    }
}

/// Hash the context and material in one native call. The caller establishes
/// CPU support. The intermediate key stays in the callee's own frame.
#[inline]
unsafe fn derive<const FAST: bool>(context: &[u8], material: &[u8]) -> Value {
    let mut out = core::mem::MaybeUninit::<Value>::uninit();
    #[cfg(target_arch = "x86_64")]
    let hash = if FAST {
        native::derive16
    } else {
        native::derive
    };
    #[cfg(target_arch = "aarch64")]
    let hash = native::derive;
    // SAFETY: the two read-only slices may overlap. Both are disjoint
    // from the fresh output. The entry initializes all 32 bytes.
    unsafe {
        hash(
            out.as_mut_ptr().cast(),
            context.as_ptr(),
            context.len(),
            material.as_ptr(),
            material.len(),
        );
        out.assume_init()
    }
}

/// The caller must have established CPU support. Neither input can
/// overlap the fresh output. All five arguments use the platform C ABI.
#[inline]
unsafe fn invoke<const FAST: bool>(
    cv: &Value,
    msg: &Message,
    counter: u64,
    len: u32,
    flags: u32,
) -> Message {
    let mut out = core::mem::MaybeUninit::<Message>::uninit();
    #[cfg(target_arch = "x86_64")]
    let block = if FAST { native::fast } else { native::block };
    #[cfg(target_arch = "aarch64")]
    let block = native::block;
    let control = u64::from(len) | (u64::from(flags) << 32);
    // SAFETY: the Ode object consumes 32 and 64 readable bytes respectively,
    // writes every byte of the 64-byte result, and retains no pointers.
    unsafe {
        block(
            out.as_mut_ptr().cast(),
            cv.as_ptr(),
            msg.as_ptr(),
            counter,
            control,
        );
        out.assume_init()
    }
}

/// A context prepared by [`throughput::context_key`].
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ContextKey([u8; KEY_LEN]);

impl ContextKey {
    pub const fn as_bytes(&self) -> &[u8; KEY_LEN] {
        &self.0
    }
}

impl fmt::Debug for ContextKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ContextKey([..])")
    }
}

/// `DeriveKeyWith` takes a context already hashed with the context flag.
#[derive(Clone, Copy)]
pub enum Mode<'a> {
    Plain,
    Keyed(&'a [u8; KEY_LEN]),
    DeriveKey(&'a str),
    DeriveKeyWith(&'a ContextKey),
}

#[derive(Clone, Copy)]
struct Domain {
    key: Value,
    flags: u32,
}

impl Domain {
    const PLAIN: Self = Self { key: IV, flags: 0 };

    #[inline]
    fn new(mode: Mode<'_>) -> Self {
        match mode {
            Mode::Plain => Self::PLAIN,
            Mode::Keyed(key) => Self {
                key: *key,
                flags: KEYED,
            },
            Mode::DeriveKey(context) => Self {
                key: throughput::context_key(context).0,
                flags: MATERIAL,
            },
            Mode::DeriveKeyWith(context) => Self {
                key: context.0,
                flags: MATERIAL,
            },
        }
    }
}

/// A seekable stream of BLAKE3 root bytes. Cloning copies the position.
#[derive(Clone)]
pub struct OutputReader {
    root: Node,
    offset: u64,
    cached: Message,
    cached_index: u64,
}

impl OutputReader {
    fn new(root: Node) -> Self {
        Self {
            root,
            offset: 0,
            cached: [0; BLOCK_LEN],
            cached_index: u64::MAX,
        }
    }

    /// Fill every byte or panic before writing if the request exceeds
    /// the 2^64 − 1 byte output limit.
    pub fn fill(&mut self, mut buf: &mut [u8]) {
        let end = self
            .offset
            .checked_add(buf.len() as u64)
            .expect("BLAKE3's output ends at 2^64 - 1 bytes");
        let mut pos = self.offset;
        while !buf.is_empty() {
            let index = pos / 64;
            let skip = (pos % 64) as usize;
            #[cfg(target_arch = "x86_64")]
            if skip == 0
                && buf.len() >= 16 * BLOCK_LEN
                && let Some(wide) = wide::Wide::get()
            {
                let n = self.root.output_groups(wide, index, buf);
                buf = &mut buf[n..];
                pos += n as u64;
                continue;
            }
            if skip == 0 && buf.len() >= BLOCK_LEN {
                let (dst, rest) = buf.split_at_mut(BLOCK_LEN);
                dst.copy_from_slice(&self.root.root_block(index));
                buf = rest;
                pos += 64;
            } else {
                if self.cached_index != index {
                    self.cached = self.root.root_block(index);
                    self.cached_index = index;
                }
                let n = (BLOCK_LEN - skip).min(buf.len());
                let (dst, rest) = buf.split_at_mut(n);
                dst.copy_from_slice(&self.cached[skip..skip + n]);
                buf = rest;
                pos += n as u64;
            }
        }
        self.offset = end;
    }

    pub fn position(&self) -> u64 {
        self.offset
    }
    pub fn set_position(&mut self, position: u64) {
        self.offset = position;
    }
}

impl fmt::Debug for OutputReader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutputReader")
            .field("position", &self.offset)
            .finish()
    }
}

#[cfg(test)]
#[test]
fn whole_digest_entries() {
    initialize();
    let src: [u8; 65568] = core::array::from_fn(|i| (i % 251) as u8);
    let edges = [8192, 16384, 32768, 65536];
    for n in (0..=4097).chain(edges.into_iter().flat_map(|n| n - 2..=n + 2)) {
        let input = &src[n % 23..][..n];
        let expected = blake3::hash(input);
        let check = |kernel: unsafe extern "C" fn(*mut u8, *const u8, usize)| {
            let mut out = [0x75; 64];
            let start = n % 31 + 1;
            // SAFETY: these disjoint byte regions satisfy the kernel's
            // input and output extents. initialize checked the ISA.
            unsafe { kernel(out[start..].as_mut_ptr(), input.as_ptr(), n) };
            assert_eq!(&out[start..start + OUT_LEN], expected.as_bytes(), "{n}");
            assert!(
                out[..start]
                    .iter()
                    .chain(&out[start + OUT_LEN..])
                    .all(|&x| x == 0x75)
            );
        };
        check(native::digest);
        #[cfg(target_arch = "x86_64")]
        if lanes() == 16 {
            check(native::digest16);
        }
        assert_eq!(convenience::hash(input).as_bytes(), expected.as_bytes());
    }
}

#[cfg(test)]
#[test]
fn whole_keyed_entries() {
    initialize();
    let bytes: [u8; 65664] = core::array::from_fn(|i| (i % 251) as u8);
    let edges = [64, 1024, 4096, 8192, 16384, 32768, 65536];
    for n in (0..=64).chain(edges.into_iter().flat_map(|n| n - 1..=n + 1)) {
        let src = &bytes[n % 64..][..n];
        // The two read-only arguments can overlap. Exercise both
        // orders of their starting addresses and every byte alignment.
        let key = bytes[63 - n % 64..].first_chunk::<32>().unwrap();
        let expected = blake3::keyed_hash(key, src);
        let check = |kernel: unsafe extern "C" fn(*mut u8, *const u8, *const u8, usize, u64)| {
            let mut dst = [0x73; 96];
            let start = n % 64;
            // SAFETY: initialization checked the processor. Both inputs
            // are disjoint from the 32-byte output and KEYED fits.
            unsafe {
                kernel(
                    dst[start..].as_mut_ptr(),
                    key.as_ptr(),
                    src.as_ptr(),
                    n,
                    u64::from(KEYED),
                );
            }
            assert_eq!(&dst[start..start + 32], expected.as_bytes(), "keyed {n}");
            assert!(
                dst[..start]
                    .iter()
                    .chain(&dst[start + 32..])
                    .all(|&b| b == 0x73)
            );
        };
        check(native::domain);
        #[cfg(target_arch = "x86_64")]
        if lanes() == 16 {
            check(native::domain16);
        }
    }
}

#[cfg(test)]
#[test]
fn every_byte_alignment_at_the_kernel_boundary() {
    initialize();
    let key = [92; 35];
    let msg = core::array::from_fn::<_, 67, _>(|i| (i * 3) as u8);
    for i in 0..4 {
        let cv = key[i..].first_chunk::<32>().unwrap();
        for j in 0..4 {
            let input = msg[j..].first_chunk::<64>().unwrap();
            let mut expected = [0; 64];
            blake3::Hasher::new_keyed(cv)
                .update(input)
                .finalize_xof()
                .fill(&mut expected);
            for k in 0..4 {
                let mut out = [83; 67];
                let mut check =
                    |kernel: unsafe extern "C" fn(*mut u8, *const u8, *const u8, u64, u64)| {
                        out.fill(83);
                        let flags = KEYED | START | END | ROOT;
                        // SAFETY: initialization checked the ISA. The regions
                        // have full length and the byte orders permit any offset.
                        unsafe {
                            kernel(
                                out[k..].as_mut_ptr(),
                                cv.as_ptr(),
                                input.as_ptr(),
                                0,
                                64 | (u64::from(flags) << 32),
                            );
                        }
                        assert_eq!(out[k..k + 64], expected);
                        assert!(out[..k].iter().chain(&out[k + 64..]).all(|&x| x == 83));
                    };
                check(native::block);
                #[cfg(target_arch = "x86_64")]
                if lanes() == 16 {
                    check(native::fast);
                }
            }
        }
    }
}
