//! Single messages and incremental input.
use crate::throughput::{Cv, TreeHasher};
use crate::tree::Node;
use crate::{CHUNK_LEN, Domain, Hash, Mode, OutputReader, Value};
use core::{fmt, mem::MaybeUninit};

/// Hash a byte slice. Call [`crate::initialize`] before hashing.
#[inline]
pub fn hash(input: &[u8]) -> Hash {
    Domain::PLAIN.hash(input)
}

/// Hash in the chosen domain, including keyed and key derivation modes.
#[inline]
pub fn hash_with(mode: Mode<'_>, input: &[u8]) -> Hash {
    if let Mode::DeriveKey(context) = mode {
        // SAFETY: lanes() requires initialization and selects the checked CPU path.
        return Hash::from_bytes(match crate::lanes() {
            #[cfg(target_arch = "x86_64")]
            16 => unsafe { crate::derive::<true>(context.as_bytes(), input) },
            _ => unsafe { crate::derive::<false>(context.as_bytes(), input) },
        });
    }
    Domain::new(mode).hash(input)
}

/// Read as many output bytes as needed, starting at byte zero.
pub fn hash_xof(mode: Mode<'_>, input: &[u8]) -> OutputReader {
    crate::ready();
    OutputReader::new(Domain::new(mode).node(input, 0))
}

// Short writes can fill one group of chunks without a copy of the
// whole group on each call. Touch only the bytes the caller supplies.
const CAPACITY: usize = CHUNK_LEN * if cfg!(target_arch = "x86_64") { 16 } else { 1 };

#[derive(Clone)]
struct Tail {
    bytes: [MaybeUninit<u8>; CAPACITY],
    len: usize,
}

impl Tail {
    #[inline]
    fn append(&mut self, input: &[u8]) {
        let end = self.len + input.len();
        self.bytes[self.len..end].write_copy_of_slice(input);
        self.len = end;
    }

    #[inline]
    fn input(&self) -> &[u8] {
        // SAFETY: append is the only operation that increases len. It
        // initializes the whole new range before recording the new length.
        unsafe { self.bytes[..self.len].assume_init_ref() }
    }
}

/// A stream of up to 2^64 − 1 bytes. Finalization borrows the state. An
/// update after finalization appends to the same message. Cloning forks it.
#[derive(Clone)]
pub struct Hasher {
    // The set bits of 'done' name the levels in the prefix. Its right
    // neighbor is either buffered bytes or a whole node and its length.
    levels: Option<[Value; 54]>,
    done: u64,
    tail: Tail,
    held: Option<(Node, usize)>,
    width: u64,
    mode: Domain,
    pub(crate) hint: Option<u64>,
    pub(crate) selected: bool,
    poisoned: bool,
}

type Halves<'a> = &'a dyn Fn(&TreeHasher, u32, u64, &[u8]) -> [Cv; 2];

impl Hasher {
    /// The hint affects scheduling only. It is not part of the hash.
    #[inline]
    pub fn new(mode: Mode<'_>, length_hint: Option<u64>) -> Self {
        let width = crate::lanes() as u64;
        let hint = length_hint.filter(|&n| n >= 8192).map(|n| {
            let pages = n / 4096 + 1;
            if pages >= 253 { 1 << 20 } else { pages * 4096 }
        });
        Self {
            levels: None,
            done: 0,
            tail: Tail {
                bytes: [MaybeUninit::uninit(); CAPACITY],
                len: 0,
            },
            held: None,
            width,
            mode: Domain::new(mode),
            hint,
            selected: false,
            poisoned: false,
        }
    }

    pub(crate) fn reset(&mut self) {
        self.done = 0;
        self.tail.len = 0;
        self.held = None;
        self.hint = None;
        self.selected = false;
    }

    pub(crate) fn check(&self) {
        assert!(!self.poisoned, "Hasher was poisoned during update");
    }

    #[inline]
    fn count(&self) -> u64 {
        let pending = self.held.as_ref().map_or(self.tail.len, |&(_, n)| n);
        self.done * CHUNK_LEN as u64 + pending as u64
    }

    /// Largest complete subtree aligned at done and no wider than the
    /// machine. Width is a power of two, so it caps the alignment at zero too.
    #[inline]
    fn capacity(&self) -> usize {
        CHUNK_LEN << (self.done | self.width).trailing_zeros()
    }

    /// The rightmost node covers an aligned power of two of whole chunks.
    /// Merge as many pairs as there are carries in the prefix counter.
    fn commit(&mut self, mut cv: Value, chunks: u64) {
        assert!(
            chunks.is_power_of_two() && self.done & (chunks - 1) == 0,
            "misaligned subtree"
        );
        let levels = self.levels.get_or_insert([[0; 32]; 54]);
        let mut level = chunks.trailing_zeros();
        while self.done & (1 << level) != 0 {
            cv = self.mode.parent(levels[level as usize], cv).value();
            level += 1;
        }
        levels[level as usize] = cv;
        self.done += chunks;
    }

    /// Add the next bytes. Panics before mutation if the length would overflow.
    #[inline]
    pub fn update(&mut self, input: &[u8]) -> &mut Self {
        self.feed(input, None)
    }

    #[inline]
    pub(crate) fn feed(&mut self, input: &[u8], pool: Option<(usize, Halves<'_>)>) -> &mut Self {
        self.check();
        assert!(
            input.len() as u64 <= u64::MAX - self.count(),
            "BLAKE3 messages contain at most 2^64 - 1 bytes"
        );
        if input.is_empty() {
            return self;
        }
        let cap = self.capacity();
        if pool.is_none()
            && self.held.is_none()
            && input.len() < cap
            && input.len() <= cap - self.tail.len
        {
            self.tail.append(input);
            return self;
        }
        // Only a fully successful update makes the state usable again if
        // a caller-supplied callback panics or gives the wrong coordinates.
        self.poisoned = true;
        self.absorb(input, pool);
        self.poisoned = false;
        self
    }

    fn absorb(&mut self, mut input: &[u8], pool: Option<(usize, Halves<'_>)>) {
        if let Some((node, n)) = self.held.take() {
            self.commit(node.value(), (n / CHUNK_LEN) as u64);
        }
        if self.tail.len != 0 {
            let cap = self.capacity();
            let n = (cap - self.tail.len).min(input.len());
            self.tail.append(&input[..n]);
            input = &input[n..];
            if input.is_empty() {
                return;
            }
            let cv = self.mode.node(self.tail.input(), self.done).value();
            self.commit(cv, (cap / CHUNK_LEN) as u64);
            self.tail.len = 0;
        }
        while input.len() > CHUNK_LEN {
            if input.len() < self.capacity()
                && pool.is_none_or(|(min_len, _)| input.len() < min_len)
            {
                break;
            }
            // Choose a whole subtree that fits both the input and our position.
            let level = (input.len() / CHUNK_LEN)
                .ilog2()
                .min(self.done.trailing_zeros());
            let chunks = 1u64 << level;
            let n = CHUNK_LEN << level;
            let (subtree, rest) = input.split_at(n);
            let node = match pool {
                Some((min_len, halves)) if level != 0 && n >= min_len => {
                    let index = self.done >> level;
                    let tree = TreeHasher { domain: self.mode };
                    let [a, b] = halves(&tree, level, index, subtree);
                    assert_eq!(
                        (a.level(), a.index()),
                        (level - 1, index * 2),
                        "wrong left subtree"
                    );
                    assert_eq!(
                        (b.level(), b.index()),
                        (level - 1, index * 2 + 1),
                        "wrong right subtree"
                    );
                    self.mode.parent(*a.as_bytes(), *b.as_bytes())
                }
                _ => self.mode.node(subtree, self.done),
            };
            input = rest;
            if input.is_empty() {
                self.held = Some((node, n));
            } else {
                self.commit(node.value(), chunks);
            }
        }
        self.tail.append(input);
    }

    fn root(&self) -> Node {
        self.check();
        let mut right = self.held.map_or_else(
            || self.mode.node(self.tail.input(), self.done),
            |(node, _)| node,
        );
        let mut mask = self.done;
        while mask != 0 {
            let level = mask.trailing_zeros() as usize;
            let left = self.levels.as_ref().expect("prefix missing")[level];
            right = self.mode.parent(left, right.value());
            mask &= mask - 1;
        }
        right
    }

    /// The digest of the message so far, without consuming the state.
    #[inline]
    pub fn finalize(&self) -> Hash {
        if self.done == 0 && self.held.is_none() {
            self.check();
            return self.mode.hash(self.tail.input());
        }
        self.root().hash()
    }
    /// A new output stream independent of later updates.
    pub fn finalize_xof(&self) -> OutputReader {
        OutputReader::new(self.root())
    }
}

impl fmt::Debug for Hasher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hasher")
            .field("flags", &self.mode.flags)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_writes_keep_independent_chunks_together() {
        crate::initialize();
        let mut h = Hasher::new(Mode::Plain, None);
        let span = crate::lanes() * CHUNK_LEN;
        let piece = [0x71; 128];
        for _ in 0..span / piece.len() {
            h.update(&piece);
        }
        assert_eq!(h.count(), span as u64);
        assert_eq!(h.done, 0);
        let copy = h.clone();
        h.update(b"!");
        assert_eq!(h.done, crate::lanes() as u64);
        assert_eq!(copy.count(), span as u64);
        assert_ne!(copy.finalize(), h.finalize());
    }

    #[test]
    #[should_panic(expected = "misaligned subtree")]
    fn two_chunks_cannot_start_at_chunk_one() {
        crate::initialize();
        let mut h = Hasher::new(Mode::Plain, None);
        h.commit([0; 32], 1);
        h.commit([0; 32], 2);
    }

    #[test]
    #[should_panic(expected = "BLAKE3 messages contain at most 2^64 - 1 bytes")]
    fn full_message_rejects_one_more_byte() {
        crate::initialize();
        let mut h = Hasher::new(Mode::Plain, None);
        // Exercise the counter boundary without hashing 2^64 bytes.
        h.done = u64::MAX / CHUNK_LEN as u64;
        h.levels = Some([[0; 32]; 54]);
        assert_eq!(h.capacity(), CHUNK_LEN);
        h.update(&[0; CHUNK_LEN - 1]);
        assert_eq!(h.count(), u64::MAX);
        h.update(&[1]);
    }
}
