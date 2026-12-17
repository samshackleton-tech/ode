//! Single messages and incremental input.
use crate::throughput::{Cv, TreeHasher};
use crate::tree::Node;
use crate::{CHUNK_LEN, Domain, Hash, Mode, OutputReader, Value};
use core::fmt;

/// Hash a byte slice. Call [`crate::initialize`] before hashing.
#[inline]
pub fn hash(input: &[u8]) -> Hash {
    Domain::PLAIN.hash(input)
}

/// Hash in the chosen domain, including keyed and key derivation modes.
#[inline]
pub fn hash_with(mode: Mode<'_>, input: &[u8]) -> Hash {
    Domain::new(mode).hash(input)
}

/// Read as many output bytes as needed, starting at byte zero.
pub fn hash_xof(mode: Mode<'_>, input: &[u8]) -> OutputReader {
    crate::ready();
    OutputReader::new(Domain::new(mode).node(input, 0))
}

/// A stream of up to 2^64 − 1 bytes. Finalization borrows the state. An
/// update after finalization appends to the same message. Cloning forks it.
#[derive(Clone)]
pub struct Hasher {
    // The set bits of 'done' name the levels in the prefix. One node
    // remains outside that prefix so it can still become the root.
    levels: [Value; 54],
    done: u64,
    tail: [u8; CHUNK_LEN],
    held: Option<Node>,
    pending: usize,
    mode: Domain,
    pub(crate) hint: Option<u64>,
    pub(crate) selected: bool,
    poisoned: bool,
}

type Halves<'a> = &'a dyn Fn(&TreeHasher, u32, u64, &[u8]) -> [Cv; 2];

impl Hasher {
    /// The hint affects scheduling only. It is not part of the hash.
    pub fn new(mode: Mode<'_>, length_hint: Option<u64>) -> Self {
        crate::ready();
        let hint = length_hint.filter(|&n| n >= 8192).map(|n| {
            let pages = n / 4096 + 1;
            if pages >= 253 { 1 << 20 } else { pages * 4096 }
        });
        Self {
            levels: [[0; 32]; 54],
            done: 0,
            tail: [0; CHUNK_LEN],
            held: None,
            pending: 0,
            mode: Domain::new(mode),
            hint,
            selected: false,
            poisoned: false,
        }
    }

    pub(crate) fn reset(&mut self) {
        self.done = 0;
        self.pending = 0;
        self.held = None;
        self.hint = None;
        self.selected = false;
    }

    pub(crate) fn check(&self) {
        assert!(!self.poisoned, "Hasher was poisoned during update");
    }

    fn count(&self) -> u64 {
        self.done * CHUNK_LEN as u64 + self.pending as u64
    }

    /// The rightmost node covers an aligned power of two of whole chunks.
    /// Merge as many pairs as there are carries in the prefix counter.
    fn commit(&mut self, mut cv: Value, chunks: u64) {
        let mut level = chunks.trailing_zeros();
        while self.done & (1 << level) != 0 {
            cv = self.mode.parent(self.levels[level as usize], cv).value();
            level += 1;
        }
        self.levels[level as usize] = cv;
        self.done += chunks;
    }

    /// Add the next bytes. Panics before mutation if the length would overflow.
    #[inline]
    pub fn update(&mut self, input: &[u8]) -> &mut Self {
        self.feed(input, None)
    }

    pub(crate) fn feed(
        &mut self,
        mut input: &[u8],
        pool: Option<(usize, Halves<'_>)>,
    ) -> &mut Self {
        self.check();
        assert!(
            input.len() as u64 <= u64::MAX - self.count(),
            "BLAKE3 messages contain at most 2^64 - 1 bytes"
        );
        if input.is_empty() {
            return self;
        }
        // Only a fully successful update makes the state usable again if
        // a caller-supplied callback panics or gives the wrong coordinates.
        self.poisoned = true;
        if let Some(node) = self.held.take() {
            self.commit(node.value(), (self.pending / CHUNK_LEN) as u64);
            self.pending = 0;
        }
        if self.pending != 0 {
            let n = (CHUNK_LEN - self.pending).min(input.len());
            self.tail[self.pending..self.pending + n].copy_from_slice(&input[..n]);
            self.pending += n;
            input = &input[n..];
            if !input.is_empty() {
                self.commit(self.mode.node(&self.tail, self.done).value(), 1);
                self.pending = 0;
            }
        }
        while input.len() > CHUNK_LEN {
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
                self.pending = n;
                self.held = Some(node);
            } else {
                self.commit(node.value(), chunks);
            }
        }
        if !input.is_empty() {
            self.tail[..input.len()].copy_from_slice(input);
            self.pending = input.len();
        }
        self.poisoned = false;
        self
    }

    fn root(&self) -> Node {
        self.check();
        let mut right = self
            .held
            .unwrap_or_else(|| self.mode.node(&self.tail[..self.pending], self.done));
        let mut mask = self.done;
        while mask != 0 {
            let level = mask.trailing_zeros() as usize;
            right = self.mode.parent(self.levels[level], right.value());
            mask &= mask - 1;
        }
        right
    }

    /// The digest of the message so far, without consuming the state.
    pub fn finalize(&self) -> Hash {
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
