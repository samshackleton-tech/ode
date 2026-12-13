import XorClient

/-! Bob keeps the storage. A choice is an index, not the result of
comparing two functions. Calls are sequential. A query has no effect,
and changing indices does not convert the state. -/
namespace LibraryChoice
open Checksum

variable {I S : Type} {lib : I → Ops S} {A B : I → Prop}
  {s : S} {x : Byte} {i j : I}

/-- Pairs of storage and checksum reached using any of the allowed indices. -/
inductive Live (lib : I → Ops S) (A : I → Prop) : S → Byte → Prop where
  | start (i : I) : A i → Live lib A (lib i).init 0
  | feed {s : S} {x : Byte} (h : Live lib A s x) (i : I) (b : Byte) :
      A i → Live lib A ((lib i).update s b) (x ^^^ b)

def Portable (lib : I → Ops S) (A : I → Prop) : Prop :=
  ∀ ⦃s x⦄, Live lib A s x → ∀ ⦃i⦄, A i → (lib i).finish s = x

/-- What each library promises when the choice at initialization is kept. -/
def Separate (lib : I → Ops S) (A : I → Prop) : Prop :=
  ∀ i, A i → Portable lib (· = i)

theorem Live.grow (inc : ∀ i, A i → B i) (h : Live lib A s x) : Live lib B s x := by
  induction h with
  | start i hi => exact .start i (inc _ hi)
  | feed _ i b hi ih => exact .feed ih i b (inc _ hi)

theorem Live.used (h : Live lib A s x) : ∃ i, A i := by
  cases h with
  | start i hi | feed _ i _ hi => exact ⟨i, hi⟩

theorem Portable.restrict (ok : Portable lib B) (inc : ∀ i, A i → B i) : Portable lib A :=
  fun _ _ h _ hi => ok (h.grow inc) (inc _ hi)

theorem Portable.laws (ok : Portable lib A) (use : A i) : Laws (lib i) (Live lib A) :=
  ⟨.start i use, fun _ _ b h => .feed h i b use, fun _ _ h => ok h use⟩

/-- A single relation must work for the entire family. The least such
relation, if any, consists of the reachable pairs themselves. -/
theorem Live.least {R : S → Byte → Prop} (h : Live lib A s x)
    (all : ∀ i, A i → Laws (lib i) R) : R s x := by
  induction h with
  | start i hi => exact (all i hi).start
  | feed _ i b hi ih => exact (all i hi).step _ _ b ih

theorem common : Portable lib A ↔ ∃ R, ∀ i, A i → Laws (lib i) R := by
  constructor
  · exact fun ok => ⟨Live lib A, fun _ hi => ok.laws hi⟩
  · rintro ⟨r, all⟩ s x h i hi
    exact (all i hi).observe s x (h.least all)

theorem individual : Separate lib A ↔ ∀ i, A i → ∃ R, Laws (lib i) R := by
  constructor
  · exact fun h i hi => ⟨_, (h i hi).laws rfl⟩
  · intro h i hi
    obtain ⟨r, law⟩ := h i hi
    exact common.mpr ⟨r, by rintro _ rfl; exact law⟩

theorem fixed : Separate lib A ↔ ∀ i, A i → Correct (lib i) := by
  simp only [individual, history_iff]

theorem Portable.separate (ok : Portable lib A) : Separate lib A :=
  fun _ hi => ok.restrict (by rintro _ rfl; exact hi)

/-- A finite experiment. A reply can determine the next library, the
next byte, or whether to ask another question. -/
inductive Plan (I : Type) where
  | stop
  | feed (i : I) (b : Byte) (rest : Plan I)
  | ask (i : I) (rest : Byte → Plan I)

/-- Tag each call with its selected library and its input (left) or
answer (right). This is a conversation, not a machine address trace. -/
abbrev Log (I : Type) := List (I × Sum Byte Byte)

def play (lib : I → Ops S) : Plan I → S → Log I
  | .stop, _ => []
  | .feed i b rest, s => (i,.inl b) :: play lib rest ((lib i).update s b)
  | .ask i rest, s =>
    let x := (lib i).finish s
    (i,.inr x) :: play lib (rest x) s

def ideal (_ : I) : Ops Byte := ⟨0, (· ^^^ ·), id⟩

def Uses (A : I → Prop) (log : Log I) := ∀ e ∈ log, A e.1

private theorem used {b : Sum Byte Byte} {l : Log I} :
    Uses A ((i,b) :: l) ↔ A i ∧ Uses A l := by simp [Uses]

/-- Require the choice policy on the ideal conversation. Under this
premise the actual one must agree, including the choices made. -/
def Answers (lib : I → Ops S) (A : I → Prop) : Prop :=
  ∀ i, A i → ∀ p, Uses A (play ideal p 0) → play lib p (lib i).init = play ideal p 0

private theorem future (ok : Portable lib A) (h : Live lib A s x) (p : Plan I)
    (legal : Uses A (play ideal p x)) : play lib p s = play ideal p x := by
  induction p generalizing s x with
  | stop => rfl
  | feed i b rest ih =>
    rw [play] at legal
    obtain ⟨allowed,more⟩ := used.mp legal
    exact congrArg (List.cons (i, .inl b)) (ih (h.feed i b allowed) more)
  | ask i rest ih =>
    rw [play] at legal
    obtain ⟨allowed,more⟩ := used.mp legal
    simp only [play, ok h allowed, ideal, id_eq]
    exact congrArg (List.cons _) (ih x h more)

theorem adaptive : Answers lib A ↔ Portable lib A := by
  refine ⟨fun h => ?_, fun ok i allow p => future ok (.start i allow) p⟩
  have suffix : ∀ s x, Live lib A s x → ∀ p, Uses A (play ideal p x) →
      play lib p s = play ideal p x := by
    intro t y live
    induction live with
    | start i allow => exact h i allow
    | feed _ i b allow ih =>
      intro p legal
      have agree := ih (.feed i b p) (used.mpr ⟨allow,legal⟩)
      exact (List.cons.inj agree).2
  intro t y live i allow
  have agree := suffix t y live (.ask i fun _ => .stop) (used.mpr ⟨allow, by simp [play, Uses]⟩)
  simpa only [play, ideal, id_eq, List.cons.injEq, Prod.mk.injEq, Sum.inr.injEq,
    true_and, and_true] using agree

/-- With one choice, a proof about the client's selections and the
ordinary guarantee together justify both obligations. -/
theorem exclusive (good : Correct (lib i)) (p : Plan I) (select : Uses (· = i) (play ideal p 0)) :
    Uses (· = i) (play lib p (lib i).init) ∧ play lib p (lib i).init = play ideal p 0 := by
  obtain ⟨R,law⟩ := history_iff.mp good
  have fixed : Portable lib (· = i) := common.mpr ⟨R, by rintro _ rfl; exact law⟩
  have eq := adaptive.mpr fixed i rfl p select
  exact ⟨eq.symm ▸ select, eq⟩

/-- Identical updates need not mean identical choices. Even a complete
log of the inputs and answers cannot prove a promise about these labels. -/
theorem switch (different : j ≠ i) (same : (lib i).update = (lib j).update)
    (b : Byte) (rest : Plan I) (s : S)
    (keep : Uses (· = i) (play lib rest ((lib i).update s b))) :
    Uses (· = i) (play lib (.feed i b rest) s) ∧
    ¬ Uses (· = i) (play lib (.feed j b rest) s) ∧
    (play lib (.feed j b rest) s).map Prod.snd = (play lib (.feed i b rest) s).map Prod.snd := by
  refine ⟨used.mpr ⟨rfl, keep⟩, fun h => different (used.mp h).1, ?_⟩
  simp [play, same]

end LibraryChoice

#print axioms LibraryChoice.Live.grow
#print axioms LibraryChoice.Live.used
#print axioms LibraryChoice.Portable.restrict
#print axioms LibraryChoice.Portable.laws
#print axioms LibraryChoice.Live.least
#print axioms LibraryChoice.common
#print axioms LibraryChoice.individual
#print axioms LibraryChoice.fixed
#print axioms LibraryChoice.Portable.separate
#print axioms LibraryChoice.adaptive
#print axioms LibraryChoice.exclusive
#print axioms LibraryChoice.switch
