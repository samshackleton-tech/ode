//! A non-root node contributes a chaining value. Retain the final block,
//! rather than that value, until the caller chooses root or continuation.
use crate::{BLOCK_LEN, CHUNK_LEN, Domain, END, Hash, Message, PARENT, ROOT, START, Value};

#[derive(Clone, Copy)]
pub(crate) struct Node {
    cv: Value,
    block: Message,
    counter: u64,
    len: u32,
    flags: u32,
}

#[inline(always)]
fn compress(cv: &Value, block: &Message, i: u64, len: u32, flags: u32) -> Message {
    // SAFETY: lanes() checks initialization. Sixteen lanes also authorize
    // the four-lane rotate instruction used for a single message.
    match crate::lanes() {
        #[cfg(target_arch = "x86_64")]
        16 => unsafe { crate::invoke::<true>(cv, block, i, len, flags) },
        _ => unsafe { crate::invoke::<false>(cv, block, i, len, flags) },
    }
}

#[inline(always)]
fn first(output: Message) -> Value {
    output[..32].try_into().unwrap()
}

#[inline]
pub(super) fn padded(bytes: &[u8]) -> Message {
    let mut block = [0; BLOCK_LEN];
    block[..bytes.len()].copy_from_slice(bytes);
    block
}

impl Node {
    #[inline]
    pub(crate) fn value(&self) -> Value {
        first(compress(
            &self.cv,
            &self.block,
            self.counter,
            self.len,
            self.flags,
        ))
    }

    #[inline]
    pub(crate) fn root_block(&self, index: u64) -> Message {
        compress(&self.cv, &self.block, index, self.len, self.flags | ROOT)
    }

    #[cfg(target_arch = "x86_64")]
    pub(crate) fn output_groups(
        &self,
        wide: crate::wide::Wide,
        first: u64,
        dst: &mut [u8],
    ) -> usize {
        wide.output(
            &self.cv,
            &self.block,
            self.len,
            self.flags | ROOT,
            first,
            dst.as_chunks_mut::<BLOCK_LEN>().0,
        ) * BLOCK_LEN
    }

    #[inline]
    pub(crate) fn hash(&self) -> Hash {
        Hash::from_bytes(first(self.root_block(0)))
    }
}

impl Domain {
    /// Compress a message that fits in one block, at an arbitrary XOF counter.
    #[inline]
    pub(crate) fn single(&self, bytes: &[u8], index: u64) -> Value {
        let flags = self.flags | START | END | ROOT;
        if let Ok(full) = bytes.try_into() {
            first(compress(&self.key, full, index, BLOCK_LEN as u32, flags))
        } else {
            first(compress(
                &self.key,
                &padded(bytes),
                index,
                bytes.len() as u32,
                flags,
            ))
        }
    }

    #[inline]
    pub(crate) fn hash(&self, bytes: &[u8]) -> Hash {
        // Only the plain domain has no mode flags. SAFETY: lanes()
        // requires initialization and selects the checked CPU path.
        let width = crate::lanes();
        let value = unsafe {
            match (self.flags, width) {
                #[cfg(target_arch = "x86_64")]
                (0, 16) => crate::digest::<true>(bytes),
                (0, _) => crate::digest::<false>(bytes),
                #[cfg(target_arch = "x86_64")]
                (_, 16) => crate::domain::<true>(self, bytes),
                _ => crate::domain::<false>(self, bytes),
            }
        };
        Hash::from_bytes(value)
    }

    #[inline]
    pub(crate) fn parent(&self, left: Value, right: Value) -> Node {
        let mut block = [0; BLOCK_LEN];
        block[..32].copy_from_slice(&left);
        block[32..].copy_from_slice(&right);
        Node {
            cv: self.key,
            block,
            counter: 0,
            len: BLOCK_LEN as u32,
            flags: self.flags | PARENT,
        }
    }

    /// The chunk counter belongs to the chunk, not to an individual block.
    /// The empty input has one zero-length block with both boundary flags.
    #[inline]
    fn chunk(&self, mut bytes: &[u8], counter: u64) -> Node {
        let mut cv = self.key;
        let mut flags = self.flags | START;
        while bytes.len() > BLOCK_LEN {
            let (block, next) = bytes.split_first_chunk::<BLOCK_LEN>().unwrap();
            cv = first(compress(&cv, block, counter, BLOCK_LEN as u32, flags));
            flags = self.flags;
            bytes = next;
        }
        let block = if bytes.len() == BLOCK_LEN {
            bytes.try_into().unwrap()
        } else {
            padded(bytes)
        };
        Node {
            cv,
            block,
            counter,
            len: bytes.len() as u32,
            flags: flags | END,
        }
    }

    /// Split at the largest power of two of chunks strictly before the end.
    /// The depth is bounded by the 54 bits of a BLAKE3 chunk counter.
    pub(crate) fn node(&self, bytes: &[u8], first: u64) -> Node {
        if bytes.len() <= CHUNK_LEN {
            return self.chunk(bytes, first);
        }
        #[cfg(target_arch = "x86_64")]
        if bytes.len().is_power_of_two()
            && (4 * CHUNK_LEN..=crate::wide::GROUP_BYTES).contains(&bytes.len())
            && let Some(wide) = crate::wide::Wide::get()
        {
            return wide.subtree(self, bytes, first);
        }
        let mid = crate::throughput::left_len(bytes.len() as u64) as usize;
        let (left, right) = bytes.split_at(mid);
        let x = self.node(left, first).value();
        let y = self.node(right, first + (mid / CHUNK_LEN) as u64).value();
        self.parent(x, y)
    }
}
