import SoundLin
/-!
# Why the verifier's yes is right: which piece a byte belongs to

What a byte of memory holds is what the newest piece that has it says. `newest` says this of numbers, the
unknowns being known; `stretches` finds it out on rows. Here: that the two agree.
-/
namespace Ode
open Arithmetic

/-- A rule and the items of the proof that it reads, side by side, so that `split` finds the cases of the rule. -/
def V.at {α : Type} (v : V α) (items : Items) := v items

/-- `split at h`, also where `h` says what a rule by cases does with some items. -/
macro "vsplit" "at" h:ident : tactic => `(tactic| first | split at $h:ident | ((change V.at _ _ = _ at $h:ident; split at $h:ident) <;> try unfold V.at at $h:ident))

theorem atOnce_sound {facts : List Row} {g : Row} (h : atOnce facts g = true) {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ g := by
  unfold atOnce at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact plain_sound h ρ hf
  · exact (tightenRow_holds_iff g ρ).mp (plain_sound h ρ hf)
  · cases hu : rowUpperBound facts (Lin.scale (-1) g) with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h
      have le : u ≤ 0 := of_decide_eq_true h
      have := rowUpperBound_sound hf hu; rw [ev_scale] at this; omega

@[simp] theorem Piece.ev_hi (ρ : Nat → Int) (p : Piece) : ev ρ p.hi = ev ρ p.lo + ev ρ p.len := ev_add ..

/-- The piece has the byte `x` of the area. -/
abbrev Piece.has (ρ : Nat → Int) (p : Piece) (a : Area) (x : Int) : Prop := p.area = a ∧ ev ρ p.lo ≤ x ∧ x < ev ρ p.hi

/-- The newest piece that has the byte `x` of the area. -/
def newest (ρ : Nat → Int) (a : Area) (x : Int) (mem : List Piece) : Option Piece := mem.find? fun p => decide (p.has ρ a x)

theorem newest_cons_has {ρ : Nat → Int} {a : Area} {x : Int} {p : Piece} {older : List Piece} (h : p.has ρ a x) :
    newest ρ a x (p :: older) = some p := by unfold newest; rw [List.find?_cons_of_pos]; exact decide_eq_true h

theorem newest_cons_not {ρ : Nat → Int} {a : Area} {x : Int} {p : Piece} {older : List Piece} (h : ¬ p.has ρ a x) :
    newest ρ a x (p :: older) = newest ρ a x older := by unfold newest; rw [List.find?_cons_of_neg]; simpa using h

theorem newest_mem {ρ : Nat → Int} {a : Area} {x : Int} {mem : List Piece} {p : Piece} (h : newest ρ a x mem = some p) :
    p ∈ mem ∧ p.has ρ a x := by
  unfold newest at h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some h :)⟩

/-- To take away pieces that have no byte of those asked about changes nothing. -/
theorem newest_filter {ρ : Nat → Int} {a : Area} {x : Int} {keep : Piece → Bool} : ∀ {mem : List Piece},
    (∀ p ∈ mem, keep p = false → ¬ p.has ρ a x) → newest ρ a x (mem.filter keep) = newest ρ a x mem
  | [], _ => rfl
  | p :: older, h => by
    have ih := newest_filter (mem := older) fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases hk : keep p = true
    · rw [List.filter_cons_of_pos hk]
      by_cases hp : p.has ρ a x
      · rw [newest_cons_has hp, newest_cons_has hp]
      · rw [newest_cons_not hp, newest_cons_not hp, ih]
    · rw [List.filter_cons_of_neg hk, newest_cons_not (h p (List.mem_cons_self ..) (by simpa using hk)), ih]

theorem Piece.apart_sound {facts : List Row} {p : Piece} {lo hi : Row} (h : p.apart facts lo hi = true) {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) {a : Area} {x : Int} (h1 : ev ρ lo ≤ x) (h2 : x < ev ρ hi) : ¬ p.has ρ a x := fun ⟨_, g1, g2⟩ => by
  unfold Piece.apart at h
  rcases Bool.or_eq_true .. ▸ h with h | h <;> have := atOnce_sound h hf <;> rw [ev_sub] at this <;> omega

theorem Piece.clip_sound {facts : List Row} {p : Piece} {lo hi l h : Row} (c : p.clip facts lo hi = some (l, h)) {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) :
    (ev ρ lo ≤ ev ρ l ∧ ev ρ p.lo ≤ ev ρ l ∧ (ev ρ l = ev ρ lo ∨ ev ρ l = ev ρ p.lo)) ∧
    (ev ρ h ≤ ev ρ hi ∧ ev ρ h ≤ ev ρ p.hi ∧ (ev ρ h = ev ρ hi ∨ ev ρ h = ev ρ p.hi)) ∧ ev ρ l ≤ ev ρ h := by
  unfold Piece.clip at c
  split at c
  case h_2 => cases c
  next l' h' hl hh =>
  split at c
  case isFalse => cases c
  case isTrue hle =>
  simp only [Option.some.injEq, Prod.mk.injEq] at c
  obtain ⟨rfl, rfl⟩ := c
  refine ⟨?_, ?_, by have := atOnce_sound hle hf; rw [ev_sub] at this; omega⟩
  · split at hl
    · next h1 => cases hl; have := atOnce_sound h1 hf; rw [ev_sub] at this; omega
    · split at hl
      · next h1 => cases hl; have := atOnce_sound h1 hf; rw [ev_sub] at this; omega
      · cases hl
  · split at hh
    · next h1 => cases hh; have := atOnce_sound h1 hf; rw [ev_sub] at this; omega
    · split at hh
      · next h1 => cases hh; have := atOnce_sound h1 hf; rw [ev_sub] at this; omega
      · cases hh

/-- The stretches lie within the bytes asked about, have them all, and the piece of each is the newest that has its bytes. -/
theorem stretches_sound {facts : List Row} {a : Area} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) : ∀ (mem : List Piece) (lo hi : Row),
    (∀ t ∈ stretches facts a mem lo hi, ev ρ lo ≤ ev ρ t.lo ∧ ev ρ t.hi ≤ ev ρ hi ∧
      ∀ p, t.piece = some p → ∀ x, ev ρ t.lo ≤ x → x < ev ρ t.hi → newest ρ a x mem = some p) ∧
    ∀ x, ev ρ lo ≤ x → x < ev ρ hi → ∃ t ∈ stretches facts a mem lo hi, ev ρ t.lo ≤ x ∧ x < ev ρ t.hi
  | [], lo, hi => by
    unfold stretches
    split
    · next h => have := atOnce_sound h hf; rw [ev_sub] at this; exact ⟨fun _ m => (nomatch m), fun x _ _ => by omega⟩
    · refine ⟨fun t m => ?_, fun x h1 h2 => ⟨_, List.mem_singleton.mpr rfl, h1, h2⟩⟩
      rw [List.mem_singleton.mp m]; exact ⟨Int.le_refl _, Int.le_refl _, fun _ h => nomatch h⟩
  | p :: older, lo, hi => by
    unfold stretches
    split
    · next h => have := atOnce_sound h hf; rw [ev_sub] at this; exact ⟨fun _ m => (nomatch m), fun x _ _ => by omega⟩
    · split
      · next h =>
        have no : ∀ x, ev ρ lo ≤ x → x < ev ρ hi → ¬ p.has ρ a x := fun x h1 h2 hx => by
          rcases Bool.or_eq_true .. ▸ h with h | h
          · exact absurd hx.1 (by simpa using h)
          · exact Piece.apart_sound h hf h1 h2 hx
        obtain ⟨i1, i2⟩ := stretches_sound (a := a) hf older lo hi
        refine ⟨fun t m => ⟨(i1 t m).1, (i1 t m).2.1, fun q hq x h1 h2 => ?_⟩, i2⟩
        rw [newest_cons_not (no x (by have := (i1 t m).1; omega) (by have := (i1 t m).2.1; omega))]
        exact (i1 t m).2.2 q hq x h1 h2
      · next ha =>
        have area : p.area = a := by
          simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at ha; exact ha.1
        split
        · next l h hc =>
          obtain ⟨⟨l1, l2, l3⟩, ⟨h1, h2, h3⟩, lh⟩ := Piece.clip_sound hc hf
          obtain ⟨b1, b2⟩ := stretches_sound (a := a) hf older lo l
          obtain ⟨c1, c2⟩ := stretches_sound (a := a) hf older h hi
          refine ⟨fun t m => ?_, fun x x1 x2 => ?_⟩
          · rcases List.mem_append.mp m with m | m
            · obtain ⟨d1, d2, d3⟩ := b1 t m
              refine ⟨d1, by omega, fun q hq x x1 x2 => ?_⟩
              rw [newest_cons_not (fun hx => by have := hx.2.1; have := hx.2.2; omega)]; exact d3 q hq x x1 x2
            · rcases List.mem_cons.mp m with rfl | m
              · refine ⟨l1, h1, fun q hq x x1 x2 => ?_⟩
                dsimp only at hq x1 x2; cases hq; exact newest_cons_has ⟨area, by omega, by omega⟩
              · obtain ⟨d1, d2, d3⟩ := c1 t m
                refine ⟨by omega, d2, fun q hq x x1 x2 => ?_⟩
                rw [newest_cons_not (fun hx => by have := hx.2.1; have := hx.2.2; omega)]; exact d3 q hq x x1 x2
          · by_cases g1 : x < ev ρ l
            · obtain ⟨t, m, y⟩ := b2 x x1 g1
              exact ⟨t, List.mem_append_left _ m, y⟩
            · by_cases g2 : x < ev ρ h
              · exact ⟨⟨l, h, some p⟩, List.mem_append_right _ (List.mem_cons_self ..), by dsimp only; omega, g2⟩
              · obtain ⟨t, m, y⟩ := c2 x (by omega) x2
                exact ⟨t, List.mem_append_right _ (List.mem_cons_of_mem _ m), y⟩
        · refine ⟨fun t m => ?_, fun x h1 h2 => ⟨_, List.mem_singleton.mpr rfl, h1, h2⟩⟩
          rw [List.mem_singleton.mp m]; exact ⟨Int.le_refl _, Int.le_refl _, fun _ h => nomatch h⟩

/-- A stretch ends where the bytes asked about or a piece end, and its piece is one of those. -/
theorem stretches_from {facts : List Row} {a : Area} {P : Row → Prop} : ∀ (mem : List Piece) {lo hi : Row}, P lo → P hi → (∀ p ∈ mem, P p.lo ∧ P p.hi) →
    ∀ t ∈ stretches facts a mem lo hi, P t.lo ∧ P t.hi ∧ ∀ p, t.piece = some p → p ∈ mem ∧ p.area = a
  | [], lo, hi, h1, h2, _, t, m => by
    unfold stretches at m
    split at m
    · cases m
    · rw [List.mem_singleton.mp m]; exact ⟨h1, h2, fun _ h => nomatch h⟩
  | p :: older, lo, hi, h1, h2, h3, t, m => by
    have old : ∀ {lo hi}, P lo → P hi → t ∈ stretches facts a older lo hi → P t.lo ∧ P t.hi ∧ ∀ q, t.piece = some q → q ∈ p :: older ∧ q.area = a := fun h1 h2 m => by
      obtain ⟨g1, g2, g3⟩ := stretches_from older h1 h2 (fun q hq => h3 q (List.mem_cons_of_mem _ hq)) t m
      exact ⟨g1, g2, fun q hq => ⟨List.mem_cons_of_mem _ (g3 q hq).1, (g3 q hq).2⟩⟩
    unfold stretches at m
    split at m
    · cases m
    · split at m
      · exact old h1 h2 m
      · next ha =>
        have area : p.area = a := by
          simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at ha; exact ha.1
        split at m
        · next l h hc =>
          have hp := h3 p (List.mem_cons_self ..)
          have ends : P l ∧ P h := by
            unfold Piece.clip at hc
            split at hc
            · next l' h' hl hh =>
              split at hc
              · injection hc with hc; injection hc with e1 e2; subst e1 e2
                constructor
                · split at hl
                  · injection hl with hl; exact hl ▸ h1
                  · split at hl
                    · injection hl with hl; exact hl ▸ hp.1
                    · cases hl
                · split at hh
                  · injection hh with hh; exact hh ▸ h2
                  · split at hh
                    · injection hh with hh; exact hh ▸ hp.2
                    · cases hh
              · cases hc
            · cases hc
          rcases List.mem_append.mp m with m | m
          · exact old h1 ends.1 m
          · rcases List.mem_cons.mp m with rfl | m
            · exact ⟨ends.1, ends.2, fun q hq => by injection hq with hq; subst hq; exact ⟨List.mem_cons_self .., area⟩⟩
            · exact old ends.2 h2 m
        · rw [List.mem_singleton.mp m]; exact ⟨h1, h2, fun _ h => nomatch h⟩

theorem wholeAt_sound {facts : List Row} {a : Area} {lo hi : Row} {mem : List Piece} {p : Piece} (h : wholeAt facts a lo hi mem = some p)
    {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) (x : Int) (h1 : ev ρ lo ≤ x) (h2 : x < ev ρ hi) : newest ρ a x mem = some p := by
  unfold wholeAt at h
  split at h
  · next t ht =>
    obtain ⟨s1, s2⟩ := stretches_sound (a := a) hf mem lo hi
    obtain ⟨t', m, y1, y2⟩ := s2 x h1 h2
    rw [ht] at m; cases List.mem_singleton.mp m
    exact (s1 _ (ht ▸ List.mem_singleton.mpr rfl)).2.2 p h x y1 y2
  · cases h

/-- Bytes that are said to be quiet: each has a newest piece, and that is quiet. -/
theorem quietAt_sound {facts : List Row} {a : Area} {lo hi : Row} {mem : List Piece} (h : quietAt facts a lo hi mem = true)
    {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) (x : Int) (h1 : ev ρ lo ≤ x) (h2 : x < ev ρ hi) :
    ∃ p, newest ρ a x mem = some p ∧ p.quiet = true := by
  obtain ⟨s1, s2⟩ := stretches_sound (a := a) hf mem lo hi
  obtain ⟨t, m, y1, y2⟩ := s2 x h1 h2
  have q := List.all_eq_true.mp h t m
  cases ht : t.piece with
  | none => rw [ht] at q; cases q
  | some p => rw [ht] at q; exact ⟨p, (s1 t m).2.2 p ht x y1 y2, by simpa using q⟩

end Ode
