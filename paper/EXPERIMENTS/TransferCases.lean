import Transfer
import XorSuppliers

/-! Compare particular transfers with the two tests in Transfer. -/
namespace Checksum

/-- The weaker question for a *particular* pair: both handovers must work
separately and together, with any ordinary inputs in the middle. -/
def Together {S T V : Type} (p : Ops S) (m : Ops T) (q : Ops V) (f : S → T) (g : T → V) : Prop :=
  Once p m f ∧ Once m q g ∧ ∀ xs ys zs,
    q.finish (List.foldl q.update (g (List.foldl m.update (f (state p xs)) ys)) zs) =
      checksum (xs ++ ys ++ zs)

/-- One *common* witness suffices and one must exist. Include in it
the consequences of both possible next actions:
keep using the middle service, or transfer again after more inputs. -/
theorem common {S T V : Type} {p : Ops S} {m : Ops T} {q : Ops V} {f : S → T} {g : T → V}
    (ok : Correct m) : Together p m q f g ↔
    ∃ R, Laws m R ∧ Carries (Reached p) R f ∧ Carries R (Future q) g := by
  constructor
  · rintro ⟨first, last, both⟩
    let R := fun s x => Future m s x ∧ ∀ ys : List Byte,
      Future q (g (ys.foldl m.update s)) (ys.foldl (· ^^^ ·) x)
    refine ⟨R, ⟨⟨ok.future.start, ?_⟩, ?_, fun _ _ h => h.1.now⟩, ?_, fun _ _ h => h.2 []⟩
    · intro ys
      exact once_iff.mp last _ _ ⟨ys, rfl, rfl⟩
    · intro s x b h
      exact ⟨ok.future.step s x b h.1, fun ys => h.2 (b :: ys)⟩
    · intro s x reached
      refine ⟨once_iff.mp first s x reached, ?_⟩
      obtain ⟨xs, rfl, rfl⟩ := reached
      intro ys zs
      simpa only [checksum, List.foldl_append] using both xs ys zs
  · rintro ⟨R, laws, first, last⟩
    refine ⟨once_iff.mpr fun s x h => (extremes laws _ _).2 (first s x h),
      once_iff.mpr fun t x h => last t x ((extremes laws t x).1 h), ?_⟩
    intro xs ys zs
    have entry := first (state p xs) (checksum xs) ⟨xs, rfl, rfl⟩
    simpa only [checksum, List.foldl_append] using last _ _ (laws.feed ys _ _ entry) zs

/-- A move safe between arbitrary neighbors can repair a pair at either
end of the middle stretch of inputs. The two proofs use different
relations for that stretch. -/
theorem bridge {S T V : Type} {p : Ops S} {m : Ops T} {q : Ops V}
    {f : S → T} {g : T → V} {r : T → T} (ok : Correct m) (middle : Between m m r)
    (first : Once p m f) (last : Once m q g) :
    Together p m q (r ∘ f) g ∧ Together p m q f (g ∘ r) := by
  have mid := (between_iff ok ok).mp middle
  have into := once_iff.mp first
  have out := once_iff.mp last
  exact ⟨(common ok).mpr ⟨_, ok.reached, fun s x h => mid _ x (into s x h), out⟩,
         (common ok).mpr ⟨_, ok.future, into, fun s x h => out _ x (mid s x h)⟩⟩

open Form

/-- Among functions on exactly one byte there is no other correct map.
There may be many programs computing it. -/
theorem only_map (i j : Form) (f : Byte → Byte) :
    Once (service i) (service j) f ↔ f = relay (service i) (service j) := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ (relay_safe (supplied i) (supplied j)).1⟩
  funext s
  have read := (bytes (supplied i) (supplied j) f).1.mp h s
  unfold relay
  rw [← read, (supplied j).short.encode]

/-- A single byte of storage, 1, distinguishes these three decoders. -/
theorem copies (i j : Form) :
    (Once (service i) (service j) id ↔ i = j) ∧
    (Between (service i) (service j) id ↔ i = j) := by
  have test : (∀ s, (service j).finish (id s) = (service i).finish s) ↔ i = j := by
    constructor
    · intro h
      have atOne := h 1
      cases i <;> cases j <;> first | rfl | (exfalso; revert atOne; decide)
    · rintro rfl s; rfl
  have h := bytes (supplied i) (supplied j) id
  exact ⟨h.1.trans test, h.2.trans test⟩

/-! Set the spare bit when moving to a larger representation. Nothing
in the old service tells a client what this bit will do. -/
def tag (x : Byte) : Wide := (true, x)

/-- The service is correct from initialization. Every first answer
after this transfer is right. An update can expose the mistake. -/
theorem now_only : Correct spare ∧
    (∀ xs, spare.finish (tag (state (service direct) xs)) = checksum xs) ∧
    ¬ Once (service direct) spare tag := by
  refine ⟨reachable_only.1, supplied direct, fun h => ?_⟩
  have bad := h [] [1]
  revert bad; decide

/-- In the other service, the same bit can persist forever with no
effect on an ordinary query or update. -/
theorem ordinary : Laws spareCopy (fun s x => s = (false, x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro _ _ b rfl; rfl
  · rintro _ _ rfl; rfl

theorem either : Laws spareCopy (fun s x => s.2 = x) :=
  ⟨rfl, fun _ _ b h => congrArg (· ^^^ b) h, fun _ _ h => h⟩

theorem outside (x : Byte) : Future spareCopy (tag x) x ∧ ¬ Reached spareCopy (tag x) x := by
  refine ⟨(extremes either (tag x) x).2 rfl, fun reached => ?_⟩
  have impossible := (extremes ordinary _ _).1 reached
  simp [tag] at impossible

theorem first_move : Once (service direct) spareCopy tag :=
  once_iff.mpr fun s x h => (extremes either _ _).2 ((supplied direct).reached.observe s x h)

/-- This exporter is right on every ordinary state. -/
def exportByte (s : Wide) : Byte := if s.1 then s.2 ^^^ 1 else s.2

theorem second_move : Once spareCopy (service direct) exportByte := by
  apply once_iff.mpr
  intro s x reached
  have eq := (extremes ordinary s x).1 reached
  rw [eq]
  exact (unique (supplied direct).future _ x).mpr rfl

/-- The two individually correct moves fail together on empty input. -/
theorem broken : ¬ Once (service direct) (service direct) (exportByte ∘ tag) := by
  intro h
  have bad := h [] []
  revert bad; decide

theorem no_common : ¬ ∃ R, Laws spareCopy R ∧
    Carries (Reached (service direct)) R tag ∧ Carries R (Future (service direct)) exportByte := by
  intro h
  have whole := (common ordinary.correct).mpr h
  exact broken fun xs zs => by simpa using whole.2.2 xs [] zs

/-- Neither move meets the stronger test. Even inserting the identity
between them does not fix the chain. -/
theorem boundaries :
    ¬ Between (service direct) spareCopy tag ∧
    ¬ Between spareCopy (service direct) exportByte ∧
    ¬ Between spareCopy spareCopy id := by
  have a := supplied direct
  have keep := (copies direct direct).1.mpr rfl
  exact ⟨fun h => broken (h _ _ _ _ id exportByte a a keep second_move),
         fun h => broken (h _ _ _ _ tag id a a first_move keep),
         fun h => broken (h _ _ _ _ tag exportByte a a first_move second_move)⟩

/-- First repair: use the three ordinary calls in the middle. This
works without changing either transfer. -/
theorem reset_between :
    Together (service direct) spareCopy (service direct) (relay spareCopy spareCopy ∘ tag) exportByte ∧
    Together (service direct) spareCopy (service direct) tag (exportByte ∘ relay spareCopy spareCopy) :=
  bridge ordinary.correct (relay_safe ordinary.correct ordinary.correct).2 first_move second_move

/-- Second repair: prove an exporter that accepts both values of the bit.
The first transfer still does not have to work with every exporter. -/
theorem specific_pair : Together (service direct) spareCopy (service direct) tag Prod.snd := by
  apply (common ordinary.correct).mpr
  exact ⟨_, either, fun s x h => (supplied direct).reached.observe s x h,
    fun s x h => (unique (supplied direct).future _ x).mpr h⟩

/-- Even one fewer possible message is insufficient. -/
theorem too_small {S T : Type} (p : Ops S) (q : Ops T) (send : S → Fin 255) (receive : Fin 255 → T) :
    ¬ Once p q (receive ∘ send) := by
  intro h
  have size := capacity send receive h (List.finRange 255) (fun _ => List.mem_finRange _)
  simp at size

end Checksum

#print axioms Checksum.common
#print axioms Checksum.bridge
#print axioms Checksum.only_map
#print axioms Checksum.copies
#print axioms Checksum.now_only
#print axioms Checksum.ordinary
#print axioms Checksum.either
#print axioms Checksum.outside
#print axioms Checksum.first_move
#print axioms Checksum.second_move
#print axioms Checksum.broken
#print axioms Checksum.no_common
#print axioms Checksum.boundaries
#print axioms Checksum.reset_between
#print axioms Checksum.specific_pair
#print axioms Checksum.too_small

/-! Finite observations, outside the proofs. For each ordered pair count
correct queries immediately after the switch and after one more input,
first by copying storage, then by asking, starting and feeding. -/
open Checksum Checksum.Form

private def counts (p q : Ops Byte) (move : Byte → Byte) : Nat × Nat := Id.run do
  let mut first := 0
  let mut next := 0
  for i in [0:256] do
    let x := BitVec.ofNat 8 i
    let t := move (p.update p.init x)
    if q.finish t == x then first := first + 1
    for j in [0:256] do
      let b := BitVec.ofNat 8 j
      if q.finish (q.update t b) == (x ^^^ b) then next := next + 1
  return (first, next)

#eval show IO Unit from do
  let forms := [direct, inverted, rotated]
  for i in forms do
    for j in forms do
      let p := service i
      let q := service j
      let (a,b) := counts p q id
      let (c,d) := counts p q (relay p q)
      IO.println s!"{repr i} {repr j} {a} {b} {c} {d}"
