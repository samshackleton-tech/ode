import BlakeClient
import BlakeTree

/-! Keep a chunk, even a full chunk, until the next byte arrives. Only then
can we put its chaining value on the stack and discard its bytes. -/
namespace BlakeFeed
open Blake3 BlakeClient BlakeTree

structure Stream where
  count : Nat
  stack : List CV
  pending : ByteArray

def start : Stream := ⟨0, [], .empty⟩

def put (key : CV) (mode : Word) (s : Stream) (b : UInt8) : Stream :=
  if s.pending.size = 1024 then
    let leaf := chunkNode key mode s.pending s.count
    ⟨s.count+1, carry key mode s.count s.stack leaf.cv, ByteArray.empty.push b⟩
  else { s with pending := s.pending.push b }

def feed (key : CV) (mode : Word) (s : Stream) (bytes : ByteArray) : Stream :=
  bytes.data.foldl (put key mode) s

def root (key : CV) (mode : Word) (s : Stream) : Node :=
  finish key mode s.stack (chunkNode key mode s.pending s.count)

def stream (key : CV) (mode : Word) : Ops Stream :=
  ⟨start, feed key mode, fun s n => (output (root key mode s) n, s)⟩

/-- The same ranges, bytes and absolute indices as in the one-shot definition. -/
def part (x : ByteArray) (i : Nat) := x.extract (1024*i) (1024*(i+1))

def chunks (key : CV) (mode : Word) (x : ByteArray) (n : Nat) : Array Node :=
  (Array.range n).map fun i => chunkNode key mode (part x i) i

structure Represents (key : CV) (mode : Word) (s : Stream) (x : ByteArray) : Prop where
  index : s.count = (x.size - 1) / 1024
  current : s.pending = part x s.count
  previous : Stores key mode 0 s.count (chunks key mode x s.count) s.stack

variable {key : CV} {mode : Word} {s : Stream} {x : ByteArray} {i n : Nat}

private theorem nextChunk (key : CV) (mode : Word) (x : ByteArray) (n : Nat) :
    chunks key mode x (n+1) = (chunks key mode x n).push (chunkNode key mode (part x n) n) := by
  unfold chunks
  rw [Array.range_succ, ← Array.push_eq_append, Array.map_push]

private theorem earlier (key : CV) (mode : Word) (b : UInt8) (done : 1024*n ≤ x.size) :
    chunks key mode (x.push b) n = chunks key mode x n := by
  apply Array.map_congr_left
  intro i hi
  have prev := Array.mem_range.mp hi
  have stable : part (x.push b) i = part x i := by
    apply ByteArray.ext
    rw [part, part, ByteArray.data_extract, ByteArray.data_extract, ByteArray.data_push,
      Array.extract_push_of_le (by rw [ByteArray.size_data]; omega)]
  rw [stable]

private theorem extend (b : UInt8) (low : 1024*i ≤ x.size) (high : x.size < 1024*(i+1)) :
    part (x.push b) i = (part x i).push b := by
  apply ByteArray.ext
  simp only [part, ByteArray.data_extract, ByteArray.data_push, Array.extract_push]
  rw [ite_eq_right (by rw [ByteArray.size_data]; omega), ite_eq_left (by rwa [ByteArray.size_data]),
    Array.extract_of_size_lt (j := 1024*(i+1)) (by rw [ByteArray.size_data]; exact high)]

theorem initial (key : CV) (mode : Word) : Represents key mode start .empty := by
  refine ⟨rfl, ?_, ?_⟩
  · exact (ByteArray.extract_eq_empty_iff.mpr (by simp [start])).symm
  · have none : chunks key mode .empty start.count = #[] := by
      apply Array.ext <;> simp [chunks, start]
    rw [none]; exact Stores.empty 0

theorem Represents.length (ok : Represents key mode s x) :
    1024*s.count + s.pending.size = x.size ∧ s.pending.size ≤ 1024 ∧
    (s.pending.size = 0 ↔ x.size = 0) := by
  rw [ok.current, part, ByteArray.size_extract, ok.index]; omega

/-- A full pending chunk still belongs to the input. At a boundary the
next byte starts a new chunk; it never belongs to the previous one. -/
theorem Represents.byte (ok : Represents key mode s x) (b : UInt8) :
    Represents key mode (put key mode s b) (x.push b) := by
  obtain ⟨total, le, _⟩ := ok.length
  have count := ok.index
  unfold put
  split
  next full =>
    have endAt : 1024*(s.count+1) ≤ x.size := by omega
    have empty : part x (s.count+1) = .empty :=
      ByteArray.extract_eq_empty_iff.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [ByteArray.size_push]; omega
    · simp only [extend b endAt (by omega), empty]
    · simp only [earlier key mode b endAt, nextChunk, ← ok.current, ok.previous.push]
  next room =>
    have low : 1024*s.count ≤ x.size := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [ByteArray.size_push]; omega
    · simp only [extend b low (by omega), ok.current]
    · simpa only [earlier key mode b low] using ok.previous

/-- No special case for the size of an update, even zero. -/
theorem Represents.update (ok : Represents key mode s x) (b : ByteArray) :
    Represents key mode (feed key mode s b) (x ++ b) := by
  let ready := fun i t => Represents key mode t (x ++ b.extract 0 i)
  have first : ready 0 s := by simpa [ready] using ok
  have step (i : Fin b.data.size) (t : Stream) (old : ready i t) :
      ready (i.val+1) (put key mode t b.data[i]) := by
    have eq : x ++ b.extract 0 (i.val+1) = (x ++ b.extract 0 i).push b.data[i] := by
      apply ByteArray.ext
      simp only [ByteArray.data_append, ByteArray.data_extract, ByteArray.data_push,
        Array.extract_succ_right (Nat.zero_lt_succ _) i.isLt, Array.append_push]
      rfl
    unfold ready at old ⊢
    rw [eq]; exact old.byte _
  have all := Array.foldl_induction (as := b.data) (f := put key mode) ready first step
  simpa only [ready, ByteArray.size_data, ByteArray.extract_zero_size, feed] using all

theorem Represents.root (ok : Represents key mode s x) :
    BlakeFeed.root key mode s = tree key mode (chunks key mode x (max 1 ((x.size+1023)/1024))) := by
  have count : max 1 ((x.size+1023)/1024) = s.count+1 := by rw [ok.index]; omega
  simp only [count, nextChunk, ← ok.current, BlakeFeed.root, ok.previous.root]

theorem Represents.answer (ok : Represents key mode s x) (n : Nat) :
    output (BlakeFeed.root key mode s) n = blake3 key mode x n := by
  simp only [ok.root, blake3, chunks, part]

theorem laws (key : CV) (mode : Word) : Laws (stream key mode) (blake3 key mode) (Represents key mode) where
  init := initial key mode
  update := fun _ _ ok bytes _ => ok.update bytes
  query := fun _ _ ok n _ => ⟨ok.answer n, ok⟩

theorem supplies (key : CV) (mode : Word) : Supplies (stream key mode) (blake3 key mode) :=
  ⟨_, laws key mode⟩

/-! Count the input bytes and chaining values retained by a session. This
is the logical payload. It excludes the chunk counter, key, mode, allocation
overheads, capacity and temporary space during calls. -/

def payload (s : Stream) := s.pending.size + 32*s.stack.length

theorem Represents.space (ok : Represents key mode s x) (small : x.size < limit) :
    s.count < 2^54 ∧ s.pending.size ≤ 1024 ∧ s.stack.length ≤ 54 ∧
    payload s ≤ 2751 ∧ (payload s = 2751 ↔ x.size = limit-1) := by
  obtain ⟨total, size, _⟩ := ok.length
  unfold limit at small ⊢
  have n : s.count < 2^54 := by omega
  obtain ⟨bound, full⟩ := ok.previous.bound n
  refine ⟨n, size, bound, ?_⟩
  unfold payload
  omega

private theorem sized (n : Nat) : ∃ bytes : ByteArray, bytes.size = n := by
  refine ⟨⟨Array.replicate n 0⟩, ?_⟩
  exact Array.size_replicate

/-- An admitted history reaches the limit. No large array is evaluated. -/
theorem tight (key : CV) (mode : Word) :
    ∃ x : ByteArray, x.size < limit ∧
      let s := feed key mode start x
      Represents key mode s x ∧ s.stack.length = 54 ∧ s.pending.size = 1023 ∧ payload s = 2751 := by
  obtain ⟨x, size⟩ := sized (limit-1)
  have ok := (initial key mode).update x
  rw [ByteArray.empty_append] at ok
  have fits : x.size < limit := by rw [size]; decide
  have full := (ok.space fits).2.2.2.2.mpr size
  refine ⟨x, fits, ok, ?_, ?_, full⟩
  all_goals
    have room := ok.length.2.1
    unfold payload at full
    have stack := (ok.space fits).2.2.1
    omega

/-! Another supplier, with a different state type. Buffer the fragments
newest first. On a query keep the assembled string instead of the fragments. -/

def assemble (parts : List ByteArray) : ByteArray :=
  parts.reverse.foldl (· ++ ·) .empty

def buffer (key : CV) (mode : Word) : Ops (List ByteArray) :=
  ⟨[], fun parts b => b :: parts, fun parts n =>
    let bytes := assemble parts
    (blake3 key mode bytes n, [bytes])⟩

theorem buffered (key : CV) (mode : Word) : Supplies (buffer key mode) (blake3 key mode) := by
  refine ⟨fun parts bytes => assemble parts = bytes, ?_⟩
  constructor
  · rfl
  · intro parts x h b _
    change assemble (b :: parts) = x ++ b
    simp [assemble, List.foldl_append] at h ⊢
    rw [h]
  · intro parts x h n _
    change blake3 key mode (assemble parts) n = blake3 key mode x n ∧ assemble [assemble parts] = x
    rw [h]
    simp [assemble]

theorem change (key : CV) (mode : Word) (n : Nat) :
    let p := buffer key mode
    (p.query p.init n).2 ≠ p.init := by simp [buffer]

theorem interchangeable {A : Type} (plan : Plan A) (ok : plan.legal (blake3 key mode) .empty) :
    plan.run (buffer key mode) [] = plan.run (stream key mode) start :=
  substitute (buffered key mode) (supplies key mode) plan ok

theorem feedback {k : Nat} (fits : x.size + k < limit) (last : n < limit) :
    (BlakeClient.feedback x k n).run (stream key mode) (stream key mode).init =
      let y := blake3 key mode x k
      (y, blake3 key mode (x ++ y) n) := by
  simp only [client (supplies key mode) fits last]

/-- A second use of the agreement. Initialize a material session with the
answer from a context session. The two suppliers can use different states. -/
def derived {S T : Type} (first : Ops S) (second : CV → Ops T) (context : ByteArray) : Ops T :=
  let keyBytes := (first.query (first.update first.init context) 32).1
  second (wordsLE keyBytes 0 8)

theorem phases {S T : Type} {first : Ops S} {second : CV → Ops T}
    (context : ByteArray) (room : context.size < limit)
    (one : Supplies first (blake3 IV DERIVE_KEY_CONTEXT))
    (two : ∀ k, Supplies (second k) (blake3 k DERIVE_KEY_MATERIAL)) :
    Supplies (derived first second context) (fun bytes n => derive_key context bytes n) := by
  let read : Plan ByteArray := .update context (.query 32 .done)
  have answer := correct one read (by simp [read, Plan.legal, room, show 32 < limit by decide])
  simp only [read, Plan.run, Plan.expect, ByteArray.empty_append] at answer
  simp only [derived, derive_key]
  rw [← answer]
  simp only [two]

end BlakeFeed

#print axioms BlakeFeed.initial
#print axioms BlakeFeed.Represents.length
#print axioms BlakeFeed.Represents.byte
#print axioms BlakeFeed.Represents.update
#print axioms BlakeFeed.Represents.root
#print axioms BlakeFeed.Represents.answer
#print axioms BlakeFeed.laws
#print axioms BlakeFeed.supplies
#print axioms BlakeFeed.Represents.space
#print axioms BlakeFeed.tight
#print axioms BlakeFeed.buffered
#print axioms BlakeFeed.change
#print axioms BlakeFeed.interchangeable
#print axioms BlakeFeed.feedback
#print axioms BlakeFeed.phases
