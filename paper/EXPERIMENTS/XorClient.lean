import Std

/-! One question about a collection of operations, before choosing any
implementation. The client supplies a fresh session, one input byte at
a time, and sees the answers. No one else changes the state between
calls. This is a sequential mathematical model, not an instruction set. -/
namespace Checksum

abbrev Byte := BitVec 8

structure Ops (S : Type) where
  init : S
  update : S → Byte → S
  finish : S → Byte

variable {S T : Type} {p : Ops S} {q : Ops T} {R : S → Byte → Prop}

def checksum (xs : List Byte) : Byte := xs.foldl (· ^^^ ·) 0

def state (p : Ops S) (xs : List Byte) := xs.foldl p.update p.init

def answer (p : Ops S) (xs : List Byte) := p.finish (state p xs)

/-- The whole promise, phrased solely in terms of call histories. -/
def Correct (p : Ops S) : Prop := ∀ xs, answer p xs = checksum xs

/-- A convenient proof method. One R occurs in all three clauses. -/
structure Laws (p : Ops S) (R : S → Byte → Prop) : Prop where
  start : R p.init 0
  step : ∀ s x b, R s x → R (p.update s b) (x ^^^ b)
  observe : ∀ s x, R s x → p.finish s = x

/-- The client can reason locally, even with a partial relation. -/
theorem Laws.feed (h : Laws p R) (xs : List Byte) (s : S) (x : Byte) (hx : R s x) :
    R (xs.foldl p.update s) (xs.foldl (· ^^^ ·) x) := by
  induction xs generalizing s x with
  | nil => exact hx
  | cons b bs ih => exact ih _ _ (h.step s x b hx)

theorem Laws.correct (h : Laws p R) : Correct p :=
  fun xs => h.observe _ _ (h.feed xs _ _ h.start)

/-- Every input history tells us one pair that must be related. -/
def Reached (p : Ops S) (s : S) (x : Byte) : Prop :=
  ∃ xs, state p xs = s ∧ checksum xs = x

theorem Correct.reached (h : Correct p) : Laws p (Reached p) where
  start := ⟨[], rfl, rfl⟩
  step := by
    rintro _ _ b ⟨xs, rfl, rfl⟩
    exact ⟨xs ++ [b], by simp [state], by simp [checksum]⟩
  observe := by
    rintro _ _ ⟨xs, rfl, rfl⟩
    exact h xs

theorem history_iff : Correct p ↔ ∃ r, Laws p r :=
  ⟨fun h => ⟨_, h.reached⟩, fun ⟨_, h⟩ => h.correct⟩

/-- Every witness agrees on every reachable pair. -/
theorem sandwich (h : Laws p R) (s : S) (x : Byte) :
    (Reached p s x → R s x) ∧ (R s x → p.finish s = x) := by
  refine ⟨?_, h.observe s x⟩
  rintro ⟨xs, rfl, rfl⟩
  exact h.feed xs _ _ h.start

/-- Query now, then choose each further byte from the last answer and
number of remaining steps. The client never inspects the stored state. -/
def client (p : Ops S) (choose : Nat → Byte → Byte) : Nat → S → List Byte
  | 0, s => [p.finish s]
  | k+1, s =>
    let a := p.finish s
    a :: client p choose k (p.update s (choose k a))

/-- Related sessions give the same entire sequence of answers. The two
states need not even belong to the same set. -/
theorem related {U : T → Byte → Prop} (a : Laws p R) (b : Laws q U)
    (choose : Nat → Byte → Byte) (k : Nat) (s : S) (t : T) (x : Byte)
    (h : R s x) (g : U t x) : client p choose k s = client q choose k t := by
  induction k generalizing s t x with
  | zero => simp only [client, a.observe s x h, b.observe t x g]
  | succ k ih =>
    simp only [client, a.observe s x h, b.observe t x g]
    rw [ih _ _ _ (a.step _ _ (choose k x) h) (b.step _ _ (choose k x) g)]

theorem substitute (a : Correct p) (b : Correct q) (choose : Nat → Byte → Byte) (k : Nat) :
    client p choose k p.init = client q choose k q.init :=
  related a.reached b.reached choose k _ _ 0 a.reached.start b.reached.start

/-- This stronger-looking condition speaks even about states no caller
can construct. It is always sufficient. When is it necessary? -/
def Everywhere (p : Ops S) : Prop :=
  p.finish p.init = 0 ∧ ∀ s b, p.finish (p.update s b) = p.finish s ^^^ b

theorem Everywhere.correct (h : Everywhere p) : Correct p := by
  apply history_iff.mpr
  exact ⟨fun s x => p.finish s = x, h.1, fun s x b eq => by rw [h.2, eq], fun _ _ eq => eq⟩

def Short (p : Ops S) : Prop :=
  answer p [] = 0 ∧ (∀ x, answer p [x] = x) ∧ ∀ x y, answer p [x,y] = x ^^^ y

theorem Correct.short (h : Correct p) : Short p := by
  unfold Correct at h
  simp [Short, h, checksum]

/-! Tight storage. There are as many one-byte inputs as storage values. -/
section Tight
variable {m : Ops Byte}

/-- The image contains 256 distinct bytes. A missing byte would give a
list of 257 distinct bytes, each in the list of all 256. -/
private theorem inverse (enc dec : Byte → Byte) (left : ∀ b, dec (enc b) = b) :
    ∀ s, enc (dec s) = s := by
  let xs : List Byte := (List.finRange (2^8)).map BitVec.ofFin
  have all (s : Byte) : s ∈ xs :=
    List.mem_map.mpr ⟨s.toFin, List.mem_finRange _, rfl⟩
  have nd : (xs.map enc).Nodup := by
    unfold xs
    rw [List.map_map, List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b ne eq
    change enc (BitVec.ofFin a) = enc (BitVec.ofFin b) at eq
    have same := congrArg dec eq
    rw [left, left] at same
    exact ne (congrArg BitVec.toFin same)
  intro s
  by_cases found : s ∈ xs.map enc
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp found
    rw [left]
  · have longer := List.nodup_cons.mpr ⟨found, nd⟩
    have absurd := longer.length_le_of_subset (l₂ := xs) (fun {a} _ => all a)
    simp only [List.length_cons, List.length_map] at absurd
    exact False.elim (Nat.not_succ_le_self _ absurd)

/-- One update from the initial state encodes a byte. The query is
its inverse, even on an arbitrary storage value. -/
theorem Short.encode (h : Short m) (s : Byte) : m.update m.init (m.finish s) = s :=
  inverse (m.update m.init) m.finish h.2.1 s

theorem Short.everywhere (h : Short m) : Everywhere m := by
  refine ⟨h.1, ?_⟩
  intro s b
  have atTwo : m.finish (m.update (m.update m.init (m.finish s)) b) = m.finish s ^^^ b :=
    h.2.2 _ _
  rw [h.encode] at atTwo
  exact atTwo

theorem tight : Correct m ↔ Short m :=
  ⟨Correct.short, fun h => h.everywhere.correct⟩

theorem every_iff : Correct m ↔ Everywhere m :=
  ⟨fun h => h.short.everywhere, Everywhere.correct⟩

theorem unique {r : Byte → Byte → Prop} (h : Laws m r) (s x : Byte) :
    r s x ↔ m.finish s = x := by
  refine ⟨h.observe s x, ?_⟩
  rintro rfl
  have one := h.step _ _ (m.finish s) h.start
  rw [h.correct.short.encode] at one
  simpa using one

end Tight
end Checksum

#print axioms Checksum.Laws.feed
#print axioms Checksum.Laws.correct
#print axioms Checksum.Correct.reached
#print axioms Checksum.history_iff
#print axioms Checksum.sandwich
#print axioms Checksum.related
#print axioms Checksum.substitute
#print axioms Checksum.Everywhere.correct
#print axioms Checksum.Correct.short
#print axioms Checksum.Short.encode
#print axioms Checksum.Short.everywhere
#print axioms Checksum.tight
#print axioms Checksum.every_iff
#print axioms Checksum.unique
