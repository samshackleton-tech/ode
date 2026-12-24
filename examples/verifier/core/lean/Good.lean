import Stays
/-!
# Good paths

A path is good if any two runs that it stands for are twins. A path in the loop is good under a condition: that every pair of states at the
loop's head is a pair of twins, if it fits what is known there and the register that has to grow is greater than now. (`Again` below. `Loop.lean`
does away with the condition.)

`Goods a`: the path that is followed, and all those put aside, are good. If all are after a step, all were before it.
-/

namespace OdeVerify

/-- A side of a fact, in the words of a path. -/
def side (w : Nat → Nat) (s : Nat) : Nat := if s % 4 ≤ 1 then cfg_verify.fixed s else w (16 + s / 4 % 32)

/-- The k-th of the facts that the proof claims at the loop's head. -/
def Holds (pb : List Nat) (τ : Nat → Nat) (w : Nat → Nat) (k : Nat) : Prop :=
  words.at pb (8 + 3 * k) ≠ 0 → Rel (words.at pb (8 + 3 * k)) (val τ (side w (words.at pb (8 + 3 * k + 1)))) (val τ (side w (words.at pb (8 + 3 * k + 2))))

/-- `h` are the words of a path that has just come to the loop's head from outside: the registers that the loop does not keep (word 32 + i of the
proof's table is 0) hold the symbols from `n0` on, each its own. -/
structure Headed (pb : List Nat) (h : Nat → Nat) (n0 : Nat) : Prop where
  low : 33 ≤ n0
  next : n0 ≤ h 0
  fresh : Fresh h
  flags : h 5 = 0
  var : ∀ i, i < 32 → words.at pb (32 + i) = 0 → n0 ≤ facts.sym (h (16 + i)) ∧ ∀ τ : Nat → Nat, val τ (h (16 + i)) = τ (facts.sym (h (16 + i)))
  own : ∀ i j, i < 64 → j < 64 → n0 ≤ facts.sym (h (16 + i)) → facts.sym (h (16 + j)) = facts.sym (h (16 + i)) → j = i
  only : ∀ i, i < 64 → n0 ≤ facts.sym (h (16 + i)) → i < 32 ∧ words.at pb (32 + i) = 0
  said : ∀ σ τ : Nat → Nat, Facts σ h → Agree n0 σ τ → (∀ k, k < 4 → Holds pb τ h k) → Facts τ h

/-- The table `a` remembers the path `h`. -/
structure Fits (pb a : List Nat) (h : Nat → Nat) (n0 : Nat) : Prop where
  headed : Headed pb h n0
  cells : ∀ i, i < 64 → words.at a (928 + i) = h (16 + i)
  sp : words.at a 912 = h 1

section
variable (E : Fn) (pb : List Nat) (head : Nat) (m0 m0' : M)

/-- In the loop: what is so of the numbers that the symbols stand for, and what is known of the rounds to come. -/
structure Again (h : Nat → Nat) (n0 : Nat) (ρ ρ' : Nat → Nat) : Prop where
  one : Facts ρ h
  two : Facts ρ' h
  same : Same h ρ ρ'
  again : ∀ τ τ' y y', Two m0 m0' h τ τ' y y' → Agree n0 ρ τ → Agree n0 ρ' τ' → val ρ (h (16 + cfg_verify.grower pb)) < y.g (cfg_verify.grower pb) → Twin E m0 m0' head y y'

/-- What is known of a path in the loop; of one outside it, nothing. -/
def Ctx (a : List Nat) (w ρ ρ' : Nat → Nat) : Prop := w 2 ≠ 0 → ∃ h n0, Fits pb a h n0 ∧ h 0 ≤ w 0 ∧ Again E pb head m0 m0' h n0 ρ ρ'

def Good (a : List Nat) (w : Nat → Nat) (pc : Nat) : Prop :=
  ∀ ρ ρ' m m', Two m0 m0' w ρ ρ' m m' → 8 * (32 - m.sp) < stack1 E.own → Ctx E pb head m0 m0' a w ρ ρ' → Twin E m0 m0' pc m m'

structure Goods (a : List Nat) : Prop where
  followed : words.at a 906 ≠ 0 → Good E pb head m0 m0' a (words.at a) (words.at a 905)
  aside : ∀ j, j < words.at a 907 → Good E pb head m0 m0' a (path a j) (words.at a (896 + j))

/-- What every step keeps. Of the paths put aside those in the loop are above those outside it, and the one that is followed is in it if any of them is. -/
structure Held (a : List Nat) : Prop where
  tab : Tab a
  mach : words.at a 908 = E.mach
  head : words.at a 909 = head
  want : words.at a 910 = cfg_verify.wanted E.own E.mach
  stack : words.at a 911 = stack1 E.own
  top : words.at a 907 ≤ 6
  marks : ∀ i j, i < j → j < words.at a 907 → path a i 2 ≠ 0 → path a j 2 ≠ 0
  mark : words.at a 906 ≠ 0 → ∀ j, j < words.at a 907 → path a j 2 ≠ 0 → words.at a 2 ≠ 0

end

section
variable {E : Fn} {pb : List Nat} {head : Nat} {m0 m0' m m' : M} {a b : List Nat} {ρ ρ' σ σ' w w' : Nat → Nat}

theorem Fits.same {h : Nat → Nat} {n0 : Nat} (F : Fits pb a h n0) (e : ∀ i, 912 ≤ i → i < 992 → words.at b i = words.at a i) : Fits pb b h n0 :=
  ⟨F.headed, fun i hi => by rw [e _ (by omega) (by omega)]; exact F.cells i hi, by rw [e _ (by omega) (by omega)]; exact F.sp⟩

theorem grower_lt (pb : List Nat) : cfg_verify.grower pb < 32 := Nat.mod_lt _ (by decide)

/-- What is known in the loop stays so when symbols are added. -/
theorem Again.on {h : Nat → Nat} {n0 : Nat} (H : Headed pb h n0) (G : Again E pb head m0 m0' h n0 ρ ρ') (A : Agree (h 0) ρ σ) (A' : Agree (h 0) ρ' σ') :
    Again E pb head m0 m0' h n0 σ σ' := by
  have B := grower_lt pb
  have f : ∀ {ρ σ : Nat → Nat}, Agree (h 0) ρ σ → Facts ρ h → Facts σ h := fun A F k hk hl => by
    obtain ⟨h1, h2⟩ := H.fresh.fact k hk hl; exact (A.says h1 h2).mpr (F k hk hl)
  refine ⟨f A G.one, f A' G.two, ⟨fun i hi c => ?_, fun hf => absurd H.flags hf⟩, fun τ τ' y y' T C C' g => G.again τ τ' y y' T (fun s hs => ?_) (fun s hs => ?_) ?_⟩
  · rw [A.val (H.fresh.cell i hi), A'.val (H.fresh.cell i hi)]; exact G.same.cell i hi c
  · rw [C s hs]; exact A s (Nat.lt_of_lt_of_le hs H.next)
  · rw [C' s hs]; exact A' s (Nat.lt_of_lt_of_le hs H.next)
  · rw [← A.val (H.fresh.cell (cfg_verify.grower pb) (by omega))]; exact g

theorem Ctx.on (C : Ctx E pb head m0 m0' a w ρ ρ') (hm : w' 2 ≠ 0 → w 2 ≠ 0) (hn : w 0 ≤ w' 0) (A : Agree (w 0) ρ σ) (A' : Agree (w 0) ρ' σ')
    (e : ∀ i, 912 ≤ i → i < 992 → words.at b i = words.at a i) : Ctx E pb head m0 m0' b w' σ σ' := fun h => by
  obtain ⟨h, n0, F, l, G⟩ := C (hm h)
  exact ⟨h, n0, F.same e, Nat.le_trans l hn, G.on F.headed (fun s hs => A s (Nat.lt_of_lt_of_le hs l)) (fun s hs => A' s (Nat.lt_of_lt_of_le hs l))⟩

/-- A path put aside is as good before a step as after it, if the step leaves it and the loop's head alone. -/
theorem Good.asBefore (G : Good E pb head m0 m0' b w pc) (e : ∀ i, 912 ≤ i → i < 992 → words.at b i = words.at a i) : Good E pb head m0 m0' a w pc :=
  fun ρ ρ' m m' T u C => G ρ ρ' m m' T u (C.on (fun h => h) (Nat.le_refl _) (.refl _ _) (.refl _ _) e)

theorem path_same (e : ∀ i, 128 ≤ i → i < 896 → words.at b i = words.at a i) {j : Nat} (hj : j < 6) {i : Nat} (hi : i < 128) : path b j i = path a j i := e _ (by omega) (by omega)

theorem Good.congr (h : ∀ i, i < 128 → w' i = w i) {pc : Nat} (G : Good E pb head m0 m0' a w pc) : Good E pb head m0 m0' a w' pc := fun ρ ρ' m m' T u C => by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  refine G ρ ρ' m m' ?_ u fun k => ?_
  · have := T.congr (w' := w) fun i hi _ _ => (h i hi).symm
    simpa only [h1] using this
  · rw [← h2] at k; obtain ⟨h, n0, F, l, G⟩ := C k; exact ⟨h, n0, F, by omega, G⟩

/-! ## Taking up a path -/

theorem at_take_up (ta : Tab a) (h0 : words.at a 907 ≠ 0) (h6 : words.at a 907 ≤ 6) (j : Nat) :
    words.at (cfg_verify.take_up a) j = if j = 906 then 1 else if j = 907 then words.at a 907 - 1 else if j = 905 then words.at a (896 + (words.at a 907 - 1))
      else if j < 128 then path a (words.at a 907 - 1) j else words.at a j := by
  unfold cfg_verify.take_up
  dsimp only [cfg_verify.TOP, cfg_verify.ASIDE, cfg_verify.GOES_ON, cfg_verify.PC, cfg_verify.ON]
  rw [ite_eq_right (by omega)]
  have t1 := tab_copy ta 0 (128 + 128 * (words.at a 907 - 1)) (n := 128) (by omega)
  have t2 := t1.put (i := 905) (by omega) (words.at a (896 + (words.at a 907 - 1)))
  have t3 := t2.put (i := 907) (by omega) (words.at a 907 - 1)
  have l := at_lt ta (896 + (words.at a 907 - 1))
  rw [at_put t3 (by omega), at_put t2 (by omega), at_put t1 (by omega), at_copy ta (by omega) (by omega), Nat.mod_eq_of_lt l,
    Nat.mod_eq_of_lt (show words.at a 907 - 1 < W64 by omega)]
  congr 3
  by_cases c : j < 128
  · rw [ite_eq_left (by omega), ite_eq_left c]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right c]

theorem tab_take_up (ta : Tab a) : Tab (cfg_verify.take_up a) := by
  unfold cfg_verify.take_up
  dsimp only [cfg_verify.TOP, cfg_verify.ASIDE, cfg_verify.GOES_ON, cfg_verify.PC, cfg_verify.ON]
  split
  · exact ta
  · exact (((tab_copy ta 0 _ (by omega)).put (by omega) _).put (by omega) _).put (by omega) _

theorem held_take_up (H : Held E head a) (h0 : words.at a 907 ≠ 0) : Held E head (cfg_verify.take_up a) := by
  have A := at_take_up H.tab h0 H.top
  have rest : ∀ i, 128 ≤ i → i < 905 ∨ 907 < i → words.at (cfg_verify.take_up a) i = words.at a i := fun i h1 h2 => by
    rw [A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have top : words.at (cfg_verify.take_up a) 907 = words.at a 907 - 1 := by rw [A, ite_eq_right (by omega), ite_eq_left rfl]
  have ht := H.top
  have now : ∀ i, i < 128 → words.at (cfg_verify.take_up a) i = path a (words.at a 907 - 1) i := fun i hi => by
    rw [A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  have p : ∀ j, j < words.at a 907 → path (cfg_verify.take_up a) j 2 = path a j 2 := fun j hj => rest _ (by omega) (by omega)
  refine ⟨tab_take_up H.tab, by rw [rest _ (by omega) (by omega)]; exact H.mach, by rw [rest _ (by omega) (by omega)]; exact H.head, by rw [rest _ (by omega) (by omega)]; exact H.want,
    by rw [rest _ (by omega) (by omega)]; exact H.stack, by rw [top]; omega, fun i j h1 h2 => ?_, fun _ j h1 => ?_⟩
  · rw [top] at h2; rw [p i (by omega), p j (by omega)]; exact H.marks i j h1 (by omega)
  · rw [top] at h1; rw [p j (by omega), now 2 (by omega)]; exact H.marks j _ h1 (by omega)

theorem goods_take_up (H : Held E head a) (off : words.at a 906 = 0) (h0 : words.at a 907 ≠ 0) (G : Goods E pb head m0 m0' (cfg_verify.take_up a)) : Goods E pb head m0 m0' a := by
  have A := at_take_up H.tab h0 H.top
  have rest : ∀ i, 128 ≤ i → i < 905 ∨ 907 < i → words.at (cfg_verify.take_up a) i = words.at a i := fun i h1 h2 => by
    rw [A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have ht := H.top
  refine ⟨fun on => absurd off on, fun j hj => ?_⟩
  by_cases e : j = words.at a 907 - 1
  · subst e
    have g := G.followed (by rw [A, ite_eq_left rfl]; decide)
    rw [show words.at (cfg_verify.take_up a) 905 = words.at a (896 + (words.at a 907 - 1)) by rw [A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]] at g
    refine (Good.congr (fun i hi => ?_) g).asBefore fun i h1 h2 => rest i (by omega) (by omega)
    rw [A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  · have g := G.aside j (by rw [A, ite_eq_right (by omega), ite_eq_left rfl]; omega)
    rw [rest _ (by omega) (by omega)] at g
    exact (Good.congr (fun i hi => (rest _ (by omega) (by omega)).symm) g).asBefore fun i h1 h2 => rest i (by omega) (by omega)

end

end OdeVerify
