import BlakeFeed
import BlakeBlock

/-! Replace the pending chunk by its last block and the chaining input
for that block. The stack of earlier chunks has the same meaning. -/
namespace BlakeCompact
open Blake3 BlakeClient
open BlakeTree (CV carry finish)
open BlakeBlock (Pending keep)
open BlakeFeed (Stream)

structure State where
  count : Nat
  stack : List CV
  last : Pending

def pending (s : State) := 64 * s.last.done + s.last.bytes.size

def start (key : CV) : State := ⟨0, [], ⟨0, key, .empty⟩⟩

def put (key : CV) (mode : Word) (s : State) (b : UInt8) : State :=
  if pending s = 1024 then
    let leaf := BlakeBlock.node mode s.count s.last
    ⟨s.count+1, carry key mode s.count s.stack leaf.cv, ⟨0, key, ByteArray.empty.push b⟩⟩
  else { s with last := BlakeBlock.push mode s.count s.last b }

def feed (key : CV) (mode : Word) (s : State) (x : ByteArray) : State :=
  x.data.foldl (put key mode) s

def root (key : CV) (mode : Word) (s : State) : Node :=
  finish key mode s.stack (BlakeBlock.node mode s.count s.last)

def ops (key : CV) (mode : Word) : Ops State :=
  ⟨start key, feed key mode, fun s n => (output (root key mode s) n, s)⟩

/-- Bob can apply this map to a live stream without the earlier input. -/
def pack (key : CV) (mode : Word) (s : Stream) : State :=
  ⟨s.count, s.stack, keep key mode s.count s.pending⟩

theorem initial (key : CV) (mode : Word) : pack key mode BlakeFeed.start = start key := by
  have zero : ByteArray.empty.size ≤ 64 := by decide
  simp only [pack, BlakeFeed.start, start, BlakeBlock.small key mode _ zero]

theorem amount (key : CV) (mode : Word) (s : Stream) :
    pending (pack key mode s) = s.pending.size := by
  simp only [pending, pack, keep, BlakeBlock.size]
  unfold BlakeBlock.prior; omega

theorem byte (key : CV) (mode : Word) (s : Stream) (b : UInt8) :
    put key mode (pack key mode s) b = pack key mode (BlakeFeed.put key mode s b) := by
  rw [put, amount, BlakeFeed.put]
  split
  · have one : (ByteArray.empty.push b).size ≤ 64 := by simp
    simp only [pack, BlakeBlock.chunk, BlakeBlock.small key mode _ one]
  · simp only [pack, BlakeBlock.extend]

theorem update (key : CV) (mode : Word) (s : Stream) (x : ByteArray) :
    feed key mode (pack key mode s) x = pack key mode (BlakeFeed.feed key mode s x) :=
  Array.foldl_hom (pack key mode) (byte key mode)

theorem sameRoot (key : CV) (mode : Word) (s : Stream) :
    root key mode (pack key mode s) = BlakeFeed.root key mode s := by
  simp only [root, pack, BlakeBlock.chunk, BlakeFeed.root]

/-- The two states give the same replies to every adaptive continuation,
not just to one immediate query. -/
theorem live {A : Type} (key : CV) (mode : Word) (s : Stream) (plan : Plan A) :
    plan.run (ops key mode) (pack key mode s) = plan.run (BlakeFeed.stream key mode) s := by
  induction plan generalizing s with
  | done => rfl
  | update b next ih =>
    have step := ih (BlakeFeed.feed key mode s b)
    simp only [ops, BlakeFeed.stream] at step
    simp only [Plan.run, ops, BlakeFeed.stream, update, step]
  | query n next ih =>
    have step := ih (output (BlakeFeed.root key mode s) n) s
    simp only [ops, BlakeFeed.stream] at step
    simp only [Plan.run, ops, BlakeFeed.stream, sameRoot, step]

def Represents (key : CV) (mode : Word) (t : State) (x : ByteArray) :=
  ∃ s, BlakeFeed.Represents key mode s x ∧ pack key mode s = t

variable {key : CV} {mode : Word} {t : State} {x : ByteArray}

theorem Represents.root (ok : Represents key mode t x) :
    BlakeCompact.root key mode t =
      tree key mode (BlakeFeed.chunks key mode x (max 1 ((x.size+1023)/1024))) := by
  obtain ⟨s, old, rfl⟩ := ok
  exact (sameRoot key mode s).trans old.root

theorem laws (key : CV) (mode : Word) : Laws (ops key mode) (blake3 key mode) (Represents key mode) where
  init := ⟨_, BlakeFeed.initial key mode, initial key mode⟩
  update := by
    rintro _ _ ⟨s, ok, rfl⟩ b _
    exact ⟨_, ok.update b, (update key mode s b).symm⟩
  query := by
    rintro _ _ ⟨s, ok, rfl⟩ n _
    refine ⟨?_, s, ok, rfl⟩
    simp only [ops, sameRoot, ok.answer]

theorem supplies (key : CV) (mode : Word) : Supplies (ops key mode) (blake3 key mode) := by
  refine ⟨Represents key mode, ?_⟩
  simp only [laws]

/-- Count the chaining input even when it still equals the starting key.
This excludes counters, fixed parameters and space used during a call. -/
def payload (t : State) := t.last.bytes.size + 32 * (1 + t.stack.length)

/-- Each block already compressed saves 64 bytes of input. The chaining
input costs 32 bytes, even if no block has been compressed. -/
theorem gain (key : CV) (mode : Word) (s : Stream) :
    let t := pack key mode s
    payload t + 64*t.last.done = BlakeFeed.payload s + 32 ∧
      (payload t < BlakeFeed.payload s ↔ 64 < s.pending.size) := by
  simp only [payload, BlakeFeed.payload, pack, keep, BlakeBlock.size]
  unfold BlakeBlock.prior; omega

def peak (n : Nat) := ∃ j, 1 ≤ j ∧ j ≤ 15 ∧ n = limit-1024 + 64*j

theorem Represents.space (ok : Represents key mode t x) (small : x.size < limit) :
    t.last.done ≤ 15 ∧ t.last.bytes.size ≤ 64 ∧ t.stack.length ≤ 54 ∧ payload t ≤ 1824 ∧
    (payload t = 1824 ↔ peak x.size) ∧ (x.size = limit-1 → payload t = 1823) := by
  obtain ⟨s, old, rfl⟩ := ok
  obtain ⟨total, chunk, _⟩ := old.length
  obtain ⟨bound, full⟩ := old.previous.bound (old.space small).1
  simp only [payload, pack, keep, BlakeBlock.size, peak]
  unfold limit at small ⊢
  unfold BlakeBlock.prior
  refine ⟨by omega, by omega, bound, by omega, ⟨?_, ?_⟩, by omega⟩
  · intro reached
    exact ⟨s.pending.size/64, by omega, by omega, by omega⟩
  · rintro ⟨j, low, high, size⟩; omega

/-- Every one of the predicted lengths can occur. No large array is
evaluated by the proof. -/
theorem tight (key : CV) (mode : Word) {n : Nat} (h : peak n) :
    ∃ x : ByteArray, x.size = n ∧ x.size < limit ∧ payload (feed key mode (start key) x) = 1824 := by
  let x : ByteArray := ⟨Array.replicate n 0⟩
  have size : x.size = n := Array.size_replicate
  have small : x.size < limit := by obtain ⟨j, _, _, _⟩ := h; unfold limit at *; omega
  have active := laws key mode
  have ok := active.update _ _ active.init x (by simpa using small)
  rw [ByteArray.empty_append] at ok
  exact ⟨x, size, small, (ok.space small).2.2.2.2.1.mpr (size.symm ▸ h)⟩

end BlakeCompact

#print axioms BlakeCompact.initial
#print axioms BlakeCompact.amount
#print axioms BlakeCompact.byte
#print axioms BlakeCompact.update
#print axioms BlakeCompact.sameRoot
#print axioms BlakeCompact.live
#print axioms BlakeCompact.Represents.root
#print axioms BlakeCompact.laws
#print axioms BlakeCompact.supplies
#print axioms BlakeCompact.gain
#print axioms BlakeCompact.Represents.space
#print axioms BlakeCompact.tight
