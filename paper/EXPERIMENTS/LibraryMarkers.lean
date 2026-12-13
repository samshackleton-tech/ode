import LibraryGroups
import XorSuppliers

/-! Sharp examples for XOR. Every index names a whole library.
The size bounds count possible storage states, not bits. -/
namespace LibraryChoice
open Checksum

private theorem equal {p q : Ops Byte} {R : Byte → Byte → Prop}
    (a : Laws p R) (b : Laws q R) : p = q := by
  have same (s : Byte) : R s (p.finish s) := (Checksum.unique a s _).mpr rfl
  have reads : p.finish = q.finish := funext fun s => (b.observe _ _ (same s)).symm
  have inject : Function.Injective p.finish := by
    intro s t eq
    exact (a.correct.short.encode s).symm.trans
      ((congrArg (p.update p.init) eq).trans (a.correct.short.encode t))
  have start := inject ((a.observe _ _ a.start).trans (a.observe _ _ b.start).symm)
  have step : p.update = q.update := by
    refine funext fun s => funext fun x => inject ?_
    exact (a.observe _ _ (a.step _ _ x (same s))).trans (a.observe _ _ (b.step _ _ x (same s))).symm
  cases p; cases q
  exact (Ops.mk.injEq ..).mpr ⟨start,step,reads⟩

/-- Equality of the three mathematical operations, not of code or authors. -/
theorem oneByte {I : Type} (lib : I → Ops Byte) (ok : ∀ i, Correct (lib i)) :
    Every lib ↔ ∀ i j, lib i = lib j := by
  constructor
  · intro yes i j
    exact equal (yes.laws (i := i) trivial) (yes.laws (i := j) trivial)
  · intro same s x h i _
    exact (ok i).reached.observe _ _ (h.least fun j _ => by rw [same j i]; exact (ok i).reached)

def pair (i : Fin 2) : Ops Byte :=
  if i.val = 0 then service .direct else service .inverted

theorem splitPair : Groups pair 1 ∧ ¬Every pair := by
  have correct (i : Fin 2) : Correct (pair i) := by
    unfold pair
    split
    · exact supplied .direct
    · exact supplied .inverted
  constructor
  · intro team len s x h i hi
    cases team with
    | nil => cases hi
    | cons j rest =>
      cases rest with
      | nil =>
        have yes : Separate pair (fun _ => True) := fixed.mpr (fun _ _ => correct _)
        exact (yes j trivial).restrict (A := (· ∈ [j])) (by simp) h hi
      | cons => simp at len
  · intro all
    have eq := (oneByte pair correct).mp all 0 1
    exact peek (congrArg Ops.init eq)

/-- Change just the selected update. Every subsequent input and answer
can be the same, even though the two libraries differ on initialization. -/
theorem sameAnswers (b : Byte) (rest : Plan (Fin 2))
    (keep : Uses (· = 0) (play pair rest b)) :
    let one := play pair (.feed 0 b rest) (pair 0).init
    let two := play pair (.feed 1 b rest) (pair 0).init
    Uses (· = 0) one ∧ ¬ Uses (· = 0) two ∧ two.map Prod.snd = one.map Prod.snd := by
  refine switch (lib := pair) (i := 0) (j := 1) (by decide) rfl b rest _ ?_
  simpa [pair, service] using keep

namespace Markers

/-- In addition to a byte, n+1 alternative states can also mean zero. -/
abbrev Store (n : Nat) := Byte ⊕ Fin (n+1)
abbrev Index (n : Nat) := Fin (n+2)
variable {n : Nat}

/-- Library 0 starts at marker 0. Library i advances marker i-1 to i
on a zero byte. Only the last library reads the last marker incorrectly. -/
def chain (i : Index n) : Ops (Store n) where
  init := if i.val = 0 then .inr 0 else .inl 0
  update s b := match s with
    | .inl x => .inl (x ^^^ b)
    | .inr j =>
      if h : i.val < n+1 ∧ i.val = j.val + 1 ∧ b = 0 then .inr ⟨i.val,h.1⟩ else .inl b
  finish s := match s with
    | .inl x => x
    | .inr j => if i.val = n+1 ∧ j.val = n then 1 else 0

/-- The team can use a marker only if it has every index through that marker. -/
private def meaning (A : Index n → Prop) : Store n → Byte → Prop
  | .inl z, x => z = x
  | .inr j, x => x = 0 ∧ ∀ a, a.val ≤ j.val → A a

private theorem included {A : Index n → Prop} (miss : ∃ a, ¬ A a)
    (i : Index n) (use : A i) : Laws (chain i) (meaning A) where
  start := by
    simp only [chain]
    split
    · rename_i h
      refine ⟨rfl, fun a le => ?_⟩
      have eq : a = i := Fin.ext (by change a.val ≤ 0 at le; omega)
      exact eq.symm ▸ use
    · rfl
  step := by
    intro s x b valid
    cases s with
    | inl z =>
      change z = x at valid
      rw [valid]; rfl
    | inr j =>
      obtain ⟨rfl,prev⟩ := valid
      simp only [chain]
      split
      · rename_i h
        refine ⟨by simp [h.2.2], fun a le => ?_⟩
        change a.val ≤ i.val at le
        by_cases same : a = i
        · exact same.symm ▸ use
        · have diff : a.val ≠ i.val := fun eq => same (Fin.ext eq)
          exact prev a (by omega)
      · simp [meaning]
  observe := by
    intro s x valid
    cases s with
    | inl z => exact valid
    | inr j =>
      obtain ⟨rfl,prev⟩ := valid
      simp only [chain]
      split
      · rename_i h
        obtain ⟨a,no⟩ := miss
        by_cases same : a = i
        · exact (no (same.symm ▸ use)).elim
        · have diff : a.val ≠ i.val := fun eq => same (Fin.ext eq)
          have bound := a.isLt
          exact (no (prev _ (by omega))).elim
      · rfl

/-- Omit any one index and every possible session works. -/
theorem proper {A : Index n → Prop} (miss : ∃ a, ¬ A a) : Portable chain A :=
  common.mpr ⟨meaning A, included miss⟩

theorem smaller (n : Nat) : Groups (chain (n := n)) (n+1) := by
  intro team short
  apply proper
  apply Classical.byContradiction
  intro none
  have all (a : Index n) : a ∈ team := Classical.byContradiction fun h => none ⟨a,h⟩
  have len := (List.nodup_finRange (n+2)).length_le_of_subset (l₂ := team) (fun {a} _ => all a)
  rw [List.length_finRange] at len
  omega

/-- Initialization and j successive zero bytes reach marker j. -/
theorem reach (j : Fin (n+1)) : Live chain (fun _ => True) (.inr j) 0 := by
  obtain ⟨k,h⟩ := j
  induction k with
  | zero => exact .start (0 : Index n) trivial
  | succ k ih =>
    let i : Index n := ⟨k+1,by omega⟩
    have next := (ih (by omega)).feed i 0 trivial
    simpa [chain,i,h] using next

theorem fails (n : Nat) : ¬Every (chain (n := n)) := by
  intro yes
  have eq := yes (reach (Fin.last n)) (i := Fin.last (n+1)) trivial
  simp [chain] at eq

/-- A single update exposes a failure no pair of libraries can exhibit. -/
theorem three :
    let p := chain (n := 1)
    Groups p 2 ∧ (p 2).finish ((p 1).update (p 0).init 0) = 1 ∧ ¬Every p :=
  ⟨smaller 1, by decide, fails 1⟩

end Markers

private def bytes : List Byte := (List.finRange (2^8)).map BitVec.ofFin

private theorem allBytes (x : Byte) : x ∈ bytes :=
  List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩

private theorem distinct {A B : Type} {xs : List A} (nd : xs.Nodup)
    {f : A → B} (inj : Function.Injective f) : (xs.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp _ nd
  intro a b ne eq
  exact ne (inj eq)

private theorem bytesOnce : bytes.Nodup :=
  distinct (List.nodup_finRange _) (fun _ _ eq => congrArg BitVec.toFin eq)

/-- The bound in sufficient cannot be reduced by one, for any number
of extra storage states. The family itself has exactly the critical size. -/
theorem sharp (r : Nat) :
    ∃ (S : Type) (lib : Fin (max 2 (r+1)) → Ops S) (all : List S),
      all.Nodup ∧ all.length = 256 + r ∧ (∀ s, s ∈ all) ∧
      Groups lib (max 2 (r+1) - 1) ∧ ¬Every lib := by
  cases r with
  | zero =>
    exact ⟨Byte, pair, bytes, bytesOnce, by simp [bytes], allBytes, splitPair⟩
  | succ n =>
    rw [Nat.max_eq_right (by omega : 2 ≤ n.succ + 1)]
    let ordinary : List (Markers.Store n) := bytes.map Sum.inl
    let extra : List (Markers.Store n) := (List.finRange (n+1)).map Sum.inr
    refine ⟨Markers.Store n, Markers.chain, ordinary ++ extra, ?_, ?_, ?_,
            Markers.smaller n, Markers.fails n⟩
    · refine List.nodup_append.mpr ⟨distinct bytesOnce (fun _ _ => Sum.inl.inj),
          distinct (List.nodup_finRange _) (fun _ _ => Sum.inr.inj), ?_⟩
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp
    · simp [ordinary, extra, bytes]
    · intro s
      cases s with
      | inl x => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, allBytes x, rfl⟩))
      | inr j => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))

end LibraryChoice

#print axioms LibraryChoice.oneByte
#print axioms LibraryChoice.splitPair
#print axioms LibraryChoice.sameAnswers
#print axioms LibraryChoice.Markers.proper
#print axioms LibraryChoice.Markers.smaller
#print axioms LibraryChoice.Markers.reach
#print axioms LibraryChoice.Markers.fails
#print axioms LibraryChoice.Markers.three
#print axioms LibraryChoice.sharp
