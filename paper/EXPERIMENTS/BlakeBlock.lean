import BlakeTree

/-! Keep the inputs to the last compression of a chunk. A full block
is still the last block until another byte arrives. -/
namespace BlakeBlock
open Blake3
open BlakeTree (CV)

structure Pending where
  done : Nat
  h : CV
  bytes : ByteArray

def prior (n : Nat) := (n - 1) / 64

def block (x : ByteArray) (j : Nat) := x.extract (64*j) (64*(j+1))

private def flags (mode : Word) (j : Nat) : Word :=
  mode ||| if j = 0 then CHUNK_START else 0

/-- The block is full and there is a byte after it in this chunk. -/
def advance (mode : Word) (i j : Nat) (h : CV) (x : ByteArray) : CV :=
  first8 (BLAKE3_COMPRESS h (wordsLE x 0 16) i.toUInt64 64 (flags mode j))

def chain (key : CV) (mode : Word) (i : Nat) (x : ByteArray) : Nat → CV
  | 0 => key
  | j+1 => advance mode i j (chain key mode i x j) (block x j)

def keep (key : CV) (mode : Word) (i : Nat) (x : ByteArray) : Pending :=
  let j := prior x.size
  ⟨j, chain key mode i x j, block x j⟩

def node (mode : Word) (i : Nat) (s : Pending) : Node :=
  ⟨s.h, wordsLE s.bytes 0 16, i.toUInt64, s.bytes.size.toUInt32, flags mode s.done ||| CHUNK_END⟩

def push (mode : Word) (i : Nat) (s : Pending) (b : UInt8) : Pending :=
  if s.bytes.size = 64 then
    ⟨s.done + 1, advance mode i s.done s.h s.bytes, ByteArray.empty.push b⟩
  else { s with bytes := s.bytes.push b }

variable {x : ByteArray} {j : Nat}

private theorem data (x : ByteArray) (k : Nat) : x.get! k = x.data[k]! := by
  cases x; rfl

private theorem byte (x : ByteArray) (j k : Nat) (h : k < 64) :
    (block x j).get! k = x.get! (64*j + k) := by
  simp only [data, block, ByteArray.data_extract]
  have atByte : k < (x.data.extract (64*j) (64*(j+1))).size ↔ 64*j+k < x.data.size := by
    rw [Array.size_extract]; omega
  by_cases ok : 64*j+k < x.data.size
  · rw [getElem!_pos (x.data.extract _ _) k (atByte.mpr ok), Array.getElem_extract,
      getElem!_pos x.data _ ok]
  · rw [getElem!_neg (x.data.extract _ _) k (mt atByte.mp ok), getElem!_neg x.data _ ok]

/-- Taking a block first gives the same words, including the zero padding. -/
theorem words (x : ByteArray) (j : Nat) : wordsLE (block x j) 0 16 = wordsLE x (64*j) 16 := by
  apply Vector.ext
  intro i h
  simp only [wordsLE, Vector.getElem_ofFn, Nat.zero_add, Nat.add_assoc,
    byte x j (4*i+0) (by omega), byte x j (4*i+1) (by omega),
    byte x j (4*i+2) (by omega), byte x j (4*i+3) (by omega)]

/-- The selected loop never sets CHUNK_END on an earlier block. -/
private theorem loop (key : CV) (mode : Word) (i : Nat) (x : ByteArray)
    (count n : Nat) (lt : n < count) :
    (List.range n).foldl (fun h j => first8 (BLAKE3_COMPRESS h (wordsLE x (64*j) 16)
      i.toUInt64 64 ((mode ||| if j = 0 then CHUNK_START else 0) |||
        if j+1 = count then CHUNK_END else 0))) key = chain key mode i x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, chain, advance, words, flags,
      ite_eq_right (Nat.ne_of_lt lt), UInt32.or_zero]

theorem size (x : ByteArray) : (block x (prior x.size)).size = x.size - 64*prior x.size := by
  rw [block, ByteArray.size_extract]; unfold prior; omega

/-- Equality of all five inputs to the last compression. -/
theorem chunk (key : CV) (mode : Word) (i : Nat) (x : ByteArray) :
    node mode i (keep key mode i x) = chunkNode key mode x i := by
  have count : blockCount x.size = prior x.size + 1 := by unfold blockCount prior; omega
  simp only [chunkNode, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, count, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', ite_true, node, keep, flags, words, size]
  simp only [loop key mode i x _ (prior x.size) (Nat.lt_succ_self _), Node.mk.injEq, true_and]
  by_cases h : prior x.size = 0 <;> simp only [h, ite_true, ite_false]

theorem small (key : CV) (mode : Word) (i : Nat) (h : x.size ≤ 64) :
    keep key mode i x = ⟨0, key, x⟩ := by
  have complete : block x 0 = x := by
    apply ByteArray.ext
    rw [block, ByteArray.data_extract, Array.extract_eq_self_iff, ByteArray.size_data]
    exact .inr ⟨rfl, h⟩
  simp only [keep, show prior x.size = 0 by unfold prior; omega, chain, complete]

/-- Appending a byte does not affect any full preceding block. -/
private theorem stable (key : CV) (mode : Word) (i : Nat) (b : UInt8) (done : 64*j ≤ x.size) :
    chain key mode i (x.push b) j = chain key mode i x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have same : block (x.push b) j = block x j := by
      apply ByteArray.ext
      simp only [block, ByteArray.data_extract, ByteArray.data_push,
        Array.extract_push_of_le (by rwa [ByteArray.size_data] : 64*(j+1) ≤ x.data.size)]
    simp only [chain, same, ih (by omega)]

private theorem append (b : UInt8) (low : 64*j ≤ x.size) (high : x.size < 64*(j+1)) :
    block (x.push b) j = (block x j).push b := by
  apply ByteArray.ext
  simp only [block, ByteArray.data_extract, ByteArray.data_push, Array.extract_push]
  rw [ite_eq_right (by rw [ByteArray.size_data]; omega), ite_eq_left (by rwa [ByteArray.size_data]),
    Array.extract_of_size_lt (j := 64*(j+1)) (by rwa [ByteArray.size_data])]

/-- Compress exactly when the arrival of this byte makes another block necessary. -/
theorem extend (key : CV) (mode : Word) (i : Nat) (x : ByteArray) (b : UInt8) :
    push mode i (keep key mode i x) b = keep key mode i (x.push b) := by
  have lo : 64 * prior x.size ≤ x.size := by unfold prior; omega
  have hi : x.size ≤ 64 * (prior x.size + 1) := by unfold prior; omega
  by_cases full : (block x (prior x.size)).size = 64
  · have upto : 64 * (prior x.size + 1) ≤ x.size := by rw [size] at full; omega
    have step : prior (x.push b).size = prior x.size + 1 := by
      rw [ByteArray.size_push]; unfold prior at *; omega
    have empty : block x (prior x.size + 1) = .empty :=
      ByteArray.extract_eq_empty_iff.mpr (by omega)
    simp only [keep, push, full, ite_true, step, stable key mode i b upto, chain,
      append b upto (by omega), empty]
  · have room : x.size < 64 * (prior x.size + 1) := by rw [size] at full; omega
    have step : prior (x.push b).size = prior x.size := by
      rw [ByteArray.size_push]; unfold prior at *; omega
    simp only [keep, push, full, ite_false, step, stable key mode i b lo, append b lo room]

end BlakeBlock

#print axioms BlakeBlock.words
#print axioms BlakeBlock.size
#print axioms BlakeBlock.chunk
#print axioms BlakeBlock.small
#print axioms BlakeBlock.extend
