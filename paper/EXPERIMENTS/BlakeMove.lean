import BlakeCompact

/-! Hand a running BLAKE3 session back to the whole-chunk supplier.
If the current chunk no longer fits in the saved block, keep processing
bytes in the compact representation until the first byte of a new chunk. -/
namespace BlakeMove
open Blake3 BlakeClient
open BlakeTree (CV)
open BlakeFeed (Stream)
open BlakeCompact (pack)

def partSize (n : Nat) := n - 1024 * ((n-1)/1024)

def wait (r : Nat) := if r ≤ 64 then 0 else 1025-r

def delay (n : Nat) := wait (partSize n)

theorem part (n : Nat) : partSize n ≤ 1024 ∧ (partSize n = 0 ↔ n = 0) ∧
    (0 < n → partSize n = 1 + (n-1)%1024) := by
  unfold partSize; omega

/-- In the last possible chunk the legal input may end before the
handover can finish. -/
theorem room (n : Nat) : n + delay n < limit ↔ n ≤ limit-960 := by
  unfold delay wait partSize limit; split <;> omega

/-- A full last chunk would take the length to the limit. Restoring the
whole state this way would require the byte after that. -/
theorem missed {n : Nat} (late : limit-960 < n) (legal : n < limit) :
    n + delay n = limit+1 := by
  unfold delay wait partSize; unfold limit at *; split <;> omega

inductive Session where
  | block (t : BlakeCompact.State)
  | chunk (s : Stream)

def request (t : BlakeCompact.State) : Session :=
  if BlakeCompact.pending t ≤ 64 then .chunk ⟨t.count, t.stack, t.last.bytes⟩ else .block t

def put (key : CV) (mode : Word) : Session → UInt8 → Session
  | .block t, b => request (BlakeCompact.put key mode t b)
  | .chunk s, b => .chunk (BlakeFeed.put key mode s b)

def feed (key : CV) (mode : Word) (u : Session) (b : ByteArray) :=
  b.data.foldl (put key mode) u

def root (key : CV) (mode : Word) : Session → Node
  | .block t => BlakeCompact.root key mode t
  | .chunk s => BlakeFeed.root key mode s

def ops (key : CV) (mode : Word) : Ops Session :=
  ⟨.chunk BlakeFeed.start, feed key mode, fun u n => (output (root key mode u) n, u)⟩

/-- The whole-chunk state and the remaining delay are witnesses in the
proof. While waiting the executable session contains only a block state. -/
inductive Tracks (key : CV) (mode : Word) : Session → Stream → Nat → Prop where
  | back (s : Stream) : Tracks key mode (.chunk s) s 0
  | waiting (s : Stream) (large : 64 < s.pending.size) (bound : s.pending.size ≤ 1024) :
      Tracks key mode (.block (pack key mode s)) s (1025 - s.pending.size)

variable {key : CV} {mode : Word} {u : Session} {s : Stream} {k : Nat}

theorem beginMove (key : CV) (mode : Word) (bound : s.pending.size ≤ 1024) :
    Tracks key mode (request (pack key mode s)) s (wait s.pending.size) := by
  rw [request, BlakeCompact.amount, wait]
  split
  next small =>
    simp only [pack, BlakeBlock.small key mode s.count small]
    exact .back s
  next long => exact .waiting s (by omega) bound

theorem Tracks.byte (ok : Tracks key mode u s k) (b : UInt8) :
    Tracks key mode (put key mode u b) (BlakeFeed.put key mode s b) (k-1) := by
  cases ok with
  | back s => exact .back _
  | waiting s large bound =>
    have size : (BlakeFeed.put key mode s b).pending.size =
        if s.pending.size = 1024 then 1 else s.pending.size+1 := by
      unfold BlakeFeed.put; split <;> simp
    have short : (BlakeFeed.put key mode s b).pending.size ≤ 1024 := by
      rw [size]; split <;> omega
    have less : wait (BlakeFeed.put key mode s b).pending.size = 1025 - s.pending.size - 1 := by
      rw [size]; unfold wait; split <;> split <;> omega
    have go := beginMove key mode short
    rw [less] at go
    rw [put, BlakeCompact.byte]
    exact go

theorem Tracks.update (ok : Tracks key mode u s k) (b : ByteArray) :
    Tracks key mode (feed key mode u b) (BlakeFeed.feed key mode s b) (k-b.size) := by
  unfold feed BlakeFeed.feed
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← ByteArray.size_data, ← Array.length_toList]
  generalize b.data.toList = xs
  induction xs generalizing u s k with
  | nil => exact ok
  | cons b xs ih =>
    rw [List.foldl_cons, List.foldl_cons, List.length_cons,
      show k - (xs.length+1) = k-1-xs.length by omega]
    exact ih (ok.byte b)

theorem Tracks.form (ok : Tracks key mode u s k) :
    u = if k = 0 then .chunk s else .block (pack key mode s) := by
  cases ok with
  | back => rfl
  | waiting => rw [ite_eq_right (by omega)]

theorem Tracks.root (ok : Tracks key mode u s k) :
    BlakeMove.root key mode u = BlakeFeed.root key mode s := by
  cases ok with
  | back => rfl
  | waiting s _ _ => exact BlakeCompact.sameRoot key mode s

/-- Queries do not advance the handover. They can still choose all the
bytes of the next update, including an empty one. -/
theorem Tracks.live {A : Type} (ok : Tracks key mode u s k) (p : Plan A) :
    p.run (ops key mode) u = p.run (BlakeFeed.stream key mode) s := by
  induction p generalizing u s k with
  | done => rfl
  | update b next ih => exact ih (ok.update b)
  | query n next ih =>
    have step := ih (output (BlakeFeed.root key mode s) n) ok
    simp only [ops, BlakeFeed.stream] at step
    simp only [Plan.run, ops, BlakeFeed.stream, ok.root, step]

/-- Canonical states after input x. Splitting the updates differently
has no effect, since both updates are folds over the input bytes. -/
def whole (key : CV) (mode : Word) (x : ByteArray) :=
  BlakeFeed.feed key mode BlakeFeed.start x

def compact (key : CV) (mode : Word) (x : ByteArray) :=
  BlakeCompact.feed key mode (BlakeCompact.start key) x

theorem packed (key : CV) (mode : Word) (x : ByteArray) :
    pack key mode (whole key mode x) = compact key mode x := by
  rw [whole, compact, ← BlakeCompact.update, BlakeCompact.initial]

theorem whole_append (key : CV) (mode : Word) (x b : ByteArray) :
    whole key mode (x ++ b) = BlakeFeed.feed key mode (whole key mode x) b := by
  simp only [whole, BlakeFeed.feed, ByteArray.data_append, Array.foldl_append]

theorem compact_append (key : CV) (mode : Word) (x b : ByteArray) :
    compact key mode (x ++ b) = BlakeCompact.feed key mode (compact key mode x) b := by
  simp only [compact, BlakeCompact.feed, ByteArray.data_append, Array.foldl_append]

theorem valid (key : CV) (mode : Word) (x : ByteArray) :
    BlakeFeed.Represents key mode (whole key mode x) x := by
  have ok := (BlakeFeed.initial key mode).update x
  rwa [ByteArray.empty_append] at ok

theorem amount (key : CV) (mode : Word) (x : ByteArray) :
    (whole key mode x).pending.size = partSize x.size := by
  have ok := valid key mode x
  have n := ok.length.1
  rw [partSize, ← ok.index]; omega

/-- The handover needs more bytes exactly when the compact format saves space. -/
theorem saving (key : CV) (mode : Word) (x : ByteArray) :
    BlakeCompact.payload (compact key mode x) < BlakeFeed.payload (whole key mode x) ↔
      0 < delay x.size := by
  rw [← packed, (BlakeCompact.gain key mode (whole key mode x)).2, amount]
  have bound := (part x.size).1
  unfold delay wait; split <;> omega

theorem tracking (key : CV) (mode : Word) (x : ByteArray) :
    Tracks key mode (request (compact key mode x)) (whole key mode x) (delay x.size) := by
  rw [← packed, delay, ← amount key mode]
  exact beginMove key mode (valid key mode x).length.2.1

/-- The exact state on either side of the first possible changeover. -/
theorem after (key : CV) (mode : Word) (x b : ByteArray) :
    feed key mode (request (compact key mode x)) b =
      if delay x.size ≤ b.size then .chunk (whole key mode (x ++ b))
      else .block (compact key mode (x ++ b)) := by
  have eq := ((tracking key mode x).update b).form
  simpa only [← whole_append, Nat.sub_eq_zero_iff_le, packed] using eq

/-- The conversion may depend on the length and even on every byte to
be appended, but the same function must work for every history of that
length. Returning a chunk means restoring the actual whole state. -/
def Recoverable (key : CV) (mode : Word) (n : Nat) (b : ByteArray) : Prop :=
  ∃ f : BlakeCompact.State → Session, ∀ x : ByteArray, x.size = n →
    f (compact key mode x) = .chunk (whole key mode (x ++ b))

theorem enough (key : CV) (mode : Word) {n : Nat} {b : ByteArray}
    (room : delay n ≤ b.size) : Recoverable key mode n b := by
  refine ⟨fun t => feed key mode (request t) b, ?_⟩
  intro x size
  simp only [after, size, room, ite_true]

end BlakeMove

#print axioms BlakeMove.part
#print axioms BlakeMove.room
#print axioms BlakeMove.missed
#print axioms BlakeMove.beginMove
#print axioms BlakeMove.Tracks.byte
#print axioms BlakeMove.Tracks.update
#print axioms BlakeMove.Tracks.form
#print axioms BlakeMove.Tracks.root
#print axioms BlakeMove.Tracks.live
#print axioms BlakeMove.packed
#print axioms BlakeMove.whole_append
#print axioms BlakeMove.compact_append
#print axioms BlakeMove.valid
#print axioms BlakeMove.amount
#print axioms BlakeMove.saving
#print axioms BlakeMove.tracking
#print axioms BlakeMove.after
#print axioms BlakeMove.enough
