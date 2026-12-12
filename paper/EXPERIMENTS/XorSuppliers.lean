import XorClient

/-! Three representations behind the same history law. Test the limit
of substituting less than the contract, then the limit of a one-byte
bound. No compiler or language feature of Ode is involved. -/
namespace Checksum

inductive Form where
  | direct | inverted | rotated
  deriving Repr, DecidableEq
open Form

def service : Form → Ops Byte
  | direct => ⟨0, (· ^^^ ·), id⟩
  | inverted => ⟨255, (· ^^^ ·), (~~~·)⟩
  | rotated => ⟨0, fun s b => s ^^^ b.rotateLeft 1, (·.rotateRight 1)⟩

theorem undo (x : Byte) : (x.rotateLeft 1).rotateRight 1 = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_rotateRight]
  split <;> rw [BitVec.getElem_rotateLeft] <;> split
  all_goals first | omega | congr 1 <;> omega

theorem rotate_xor (x y : Byte) :
    (x ^^^ y).rotateRight 1 = x.rotateRight 1 ^^^ y.rotateRight 1 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

theorem supplied (i : Form) : Correct (service i) := by
  apply Everywhere.correct
  cases i with
  | direct => exact ⟨rfl, fun _ _ => rfl⟩
  | inverted => exact ⟨by decide, fun _ _ => BitVec.not_xor_left⟩
  | rotated =>
    refine ⟨by decide, ?_⟩
    intro s b
    change (s ^^^ b.rotateLeft 1).rotateRight 1 = s.rotateRight 1 ^^^ b
    rw [rotate_xor, undo]

/-- Any number of later inputs chosen from the answers so far, using the
frozen client. No equality of the two state bytes is needed. -/
theorem replace (i j : Form) (choose : Nat → Byte → Byte) (k : Nat) :
    client (service i) choose k (service i).init = client (service j) choose k (service j).init :=
  substitute (supplied i) (supplied j) choose k

def mix (i u f : Form) : Ops Byte :=
  ⟨(service i).init, (service u).update, (service f).finish⟩

/-- Every part is taken from some fully correct service. -/
def Parts (m : Ops Byte) : Prop :=
  (∃ p, Correct p ∧ m.init = p.init) ∧
  (∃ p, Correct p ∧ m.update = p.update) ∧
  (∃ p, Correct p ∧ m.finish = p.finish)

theorem parts (i u f : Form) : Parts (mix i u f) :=
  ⟨⟨_, supplied i, rfl⟩, ⟨_, supplied u, rfl⟩, ⟨_, supplied f, rfl⟩⟩

/-- For these particular candidates, the empty input and [1] distinguish
all failures. Every survivor is equal as a triple of operations to the
whole implementation selected by its query. No search over relations. -/
theorem classify (i u f : Form) : Correct (mix i u f) ↔
    answer (mix i u f) [] = 0 ∧ answer (mix i u f) [1] = 1 := by
  constructor
  · intro h
    exact ⟨h.short.1, h.short.2.1 1⟩
  · intro h
    have same : mix i u f = service f := by
      cases i <;> cases u <;> cases f <;> first | rfl | (exfalso; revert h; decide)
    rw [same]
    exact supplied f

theorem no_rule : ¬ (∀ m, Parts m → Correct m) := by
  intro rule
  have h := rule _ (parts direct rotated direct) [1]
  exact (by decide : answer (mix direct rotated direct) [1] ≠ checksum [1]) h

/-- This proof covers the full triple. A different author of an identical
operation does not change its meaning. -/
theorem mixed : Correct (mix direct inverted direct) :=
  (classify _ _ _).mpr ⟨rfl, by decide⟩

/-- These clients rely on something absent from the agreement: raw
representation equality, a second writer, or transfer of live storage. -/
theorem peek : (service direct).init ≠ (service inverted).init := by decide

theorem interference :
    let p := service direct
    p.finish (p.update (state p [1]) 1) ≠ checksum [1] := by decide

theorem migration : (service inverted).finish (state (service direct) [1]) ≠ checksum [1] := by
  decide

/-- No input and a single input do not suffice, even at one byte. -/
def lastOnly : Ops Byte := ⟨0, fun _ b => b, id⟩

theorem one_is_short :
    answer lastOnly [] = 0 ∧ (∀ b, answer lastOnly [b] = b) ∧ ¬ Correct lastOnly := by
  refine ⟨rfl, fun _ => rfl, fun h => ?_⟩
  exact (by decide : answer lastOnly [1,0] ≠ checksum [1,0]) (h _)

/-! One extra storage bit suffices to separate the three descriptions. -/
abbrev Wide := Bool × Byte

/-- Initialization and ordinary updates never set the bit. In the other
half of the storage space, an update has no effect. -/
def spare : Ops Wide :=
  ⟨(false, 0), fun s b => if s.1 then s else (false, s.2 ^^^ b), Prod.snd⟩

theorem reachable_only : Correct spare ∧ ¬ Everywhere spare := by
  constructor
  · apply history_iff.mpr
    refine ⟨fun s x => s = (false, x), rfl, ?_, ?_⟩
    · rintro _ x b rfl; rfl
    · rintro _ x rfl; rfl
  · intro h
    exact (by decide : spare.finish (spare.update (true, 0) 1) ≠ spare.finish (true, 0) ^^^ 1)
      (h.2 _ _)

/-- The first update sees zero, so the bit stays clear. The second can
set it. The third may then fail to change the checksum. -/
def delay : Ops Wide :=
  ⟨(false, 0), fun s b => if s.1 then s else (s.2 != 0, s.2 ^^^ b), Prod.snd⟩

theorem short_is_not_enough : Short delay ∧ ¬ Correct delay := by
  constructor
  · simp [Short, answer, state, delay]
  · intro h
    exact (by decide : answer delay [1,0,1] ≠ checksum [1,0,1]) (h _)

/-- Even uniqueness of the relation can fail. Here the same step works
on both halves of storage, but only the first is reachable. -/
def spareCopy : Ops Wide := ⟨(false, 0), fun s b => (s.1, s.2 ^^^ b), Prod.snd⟩

theorem two_relations : ∃ r u, Laws spareCopy r ∧ Laws spareCopy u ∧
    ¬ r (true, 0) 0 ∧ u (true, 0) 0 := by
  refine ⟨fun s x => s = (false, x), fun s x => s.2 = x, ?_, ?_, by decide, rfl⟩
  · refine ⟨rfl, ?_, ?_⟩
    · rintro _ x b rfl; rfl
    · rintro _ x rfl; rfl
  · exact ⟨rfl, fun s x b h => congrArg (· ^^^ b) h, fun _ _ h => h⟩

end Checksum

#print axioms Checksum.undo
#print axioms Checksum.rotate_xor
#print axioms Checksum.supplied
#print axioms Checksum.replace
#print axioms Checksum.parts
#print axioms Checksum.classify
#print axioms Checksum.no_rule
#print axioms Checksum.mixed
#print axioms Checksum.peek
#print axioms Checksum.interference
#print axioms Checksum.migration
#print axioms Checksum.one_is_short
#print axioms Checksum.reachable_only
#print axioms Checksum.short_is_not_enough
#print axioms Checksum.two_relations

/-! Executable cross-checks of the frozen client, outside the proofs. -/
open Checksum Checksum.Form

private def sample (p : Ops Byte) : Nat × Nat := Id.run do
  let mut one := 0
  let mut two := 0
  for i in [0:256] do
    let x := BitVec.ofNat 8 i
    if answer p [x] != x then one := one + 1
    for j in [0:256] do
      let y := BitVec.ofNat 8 j
      if answer p [x,y] != x ^^^ y then two := two + 1
  return (one, two)

private def feedback (n : Nat) (last : Byte) := last + BitVec.ofNat 8 (n+1)

def main : IO Unit := do
  let forms := [direct, inverted, rotated]
  for i in forms do
    for u in forms do
      for f in forms do
        let p := mix i u f
        let (one, two) := sample p
        let seen := client p feedback 8 p.init
        let row := [reprStr i, reprStr u, reprStr f] ++
          [toString (answer p []).toNat, toString (answer p [1]).toNat, toString one, toString two] ++
          seen.map (fun b => toString b.toNat)
        IO.println (String.intercalate " " row)
