import Core
/-!
# Why the verifier's yes is right, 1: sums, the proof's items, and what follows from facts
-/
namespace Ode
open Arithmetic

/-- What a sum of unknowns is, the unknowns being the whole numbers `ρ`. -/
def ev (ρ : Nat → Int) (r : Row) : Int := dot r.coeff ρ + r.constant

theorem holds_iff {ρ : Nat → Int} {r : Row} : r.holds ρ ↔ 0 ≤ ev ρ r := Iff.rfl

theorem dot_stripGo (cs : List Int) (ρ : Nat → Int) : dot (Lin.stripGo cs) ρ = dot cs ρ := by
  induction cs generalizing ρ with
  | nil => rfl
  | cons c cs ih =>
    unfold Lin.stripGo
    split
    next h =>
      have := ih (fun n => ρ (n + 1))
      rw [h] at this
      split
      next hc => simp only [beq_iff_eq] at hc; simp [dot, hc, ← this]
      next => simp [dot, ← this]
    next d ds h =>
      have := ih (fun n => ρ (n + 1))
      rw [h] at this
      simp only [dot] at this ⊢
      omega

theorem dot_strip (cs : List Int) (ρ : Nat → Int) : dot (Lin.strip cs) ρ = dot cs ρ := by
  unfold Lin.strip
  split
  · exact dot_stripGo cs ρ
  · rfl

theorem dot_diffCoeff (xs ys : List Int) (ρ : Nat → Int) : dot (Lin.diffCoeff xs ys) ρ = dot xs ρ - dot ys ρ := by
  induction xs generalizing ys ρ with
  | nil => simp [Lin.diffCoeff, dot_scale, dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Lin.diffCoeff, dot]
    | cons y ys =>
      simp only [Lin.diffCoeff, dot, ih, Int.sub_mul]
      omega

theorem dot_var (x : Nat) (ρ : Nat → Int) : dot (List.replicate x 0 ++ [1]) ρ = ρ x := by
  induction x generalizing ρ with
  | zero => simp [dot]
  | succ x ih => simp [List.replicate_succ, dot, ih]

@[simp] theorem ev_const (ρ : Nat → Int) (k : Int) : ev ρ (Lin.const k) = k := by simp [ev, Lin.const, dot]
@[simp] theorem ev_var (ρ : Nat → Int) (x : Nat) : ev ρ (Lin.var x) = ρ x := by simp [ev, Lin.var, dot_var]
@[simp] theorem ev_add (ρ : Nat → Int) (a b : Row) : ev ρ (Lin.add a b) = ev ρ a + ev ρ b := by
  unfold Lin.add
  split
  next ha => simp [ev, List.isEmpty_iff.mp ha, dot]; omega
  next =>
    split
    next hb => simp [ev, List.isEmpty_iff.mp hb, dot]; omega
    next => simp only [ev, dot_strip, dot_sum]; omega
@[simp] theorem ev_scale (ρ : Nat → Int) (n : Int) (a : Row) : ev ρ (Lin.scale n a) = n * ev ρ a := by
  unfold Lin.scale
  split
  next hn => simp [beq_iff_eq.mp hn, ev_const]
  next =>
    split
    next hn => simp [beq_iff_eq.mp hn]
    next =>
      split
      next ha => simp [ev, List.isEmpty_iff.mp ha, dot]
      next => simp only [ev, dot_strip, dot_scale, Int.mul_add]
@[simp] theorem ev_sub (ρ : Nat → Int) (a b : Row) : ev ρ (Lin.sub a b) = ev ρ a - ev ρ b := by
  unfold Lin.sub
  split
  next hb => simp [ev, List.isEmpty_iff.mp hb, dot]; omega
  next => simp only [ev, dot_strip, dot_diffCoeff]; omega

theorem ev_isConst {ρ : Nat → Int} {a : Row} {k : Int} (h : Lin.isConst a = some k) : ev ρ a = k := by
  unfold Lin.isConst at h
  split at h
  next e =>
    injection h with h
    have : a.coeff = [] := by simpa using e
    simp [ev, this, dot, h]
  next => contradiction

/-! ## The monad -/

theorem V.bind_ok {x : V α} {f : α → V β} {items : Items} {r : β × Items}
    (h : (x >>= f) items = .ok r) : ∃ a rest, x items = .ok (a, rest) ∧ f a rest = .ok r := by
  change V.bind x f items = .ok r at h
  unfold V.bind at h
  split at h
  next a rest hx => exact ⟨a, rest, hx, h⟩
  next => contradiction

theorem V.pure_ok {a : α} {items : Items} {r : α × Items}
    (h : (Pure.pure a : V α) items = .ok r) : r = (a, items) := by
  change V.pure a items = .ok r at h
  unfold V.pure at h
  injection h with h; exact h.symm

theorem refuse_ok {why : String} {items : Items} {r : α × Items} (h : (refuse why : V α) items = .ok r) : False := by
  unfold refuse at h; contradiction

theorem need_ok {what : String} {facts goals : List Row} {items : Items} {r : α × Items}
    (h : (need what facts goals : V α) items = .ok r) : False := by
  unfold need at h; contradiction

/-! ## What follows from facts -/

theorem Lin.sameList_iff : ∀ {xs ys : List Int}, Lin.sameList xs ys = true ↔ xs = ys
  | [], [] => by simp [Lin.sameList]
  | [], _ :: _ => by simp [Lin.sameList]
  | _ :: _, [] => by simp [Lin.sameList]
  | x :: xs, y :: ys => by
    simp only [Lin.sameList, Bool.and_eq_true, beq_iff_eq, List.cons.injEq]
    rw [Lin.sameList_iff]

theorem Lin.same_iff {a b : Row} : Lin.same a b = true ↔ a = b := by
  cases a; cases b
  simp only [Lin.same, Bool.and_eq_true, beq_iff_eq, Lin.sameList_iff, Row.mk.injEq]
  exact And.comm

/-- The second list is `c` times the first: so is what they add up to. -/
theorem dot_timesCoeff (c : Int) : ∀ (xs ys : List Int) (ρ : Nat → Int), Lin.timesCoeff c xs ys = true → dot ys ρ = c * dot xs ρ
  | [], ys, ρ, h => by
    simp only [Lin.timesCoeff] at h
    simp [dot, dot_allZero ys ρ h]
  | x :: xs, [], ρ, h => by
    simp only [Lin.timesCoeff, Bool.and_eq_true, beq_iff_eq] at h
    have e := dot_timesCoeff c xs [] (fun n => ρ (n + 1)) h.2
    simp only [dot] at e ⊢
    rw [Int.mul_add, ← Int.mul_assoc, h.1, ← e]
    simp
  | x :: xs, y :: ys, ρ, h => by
    simp only [Lin.timesCoeff, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1, dot_timesCoeff c xs ys _ h.2]
    rw [Int.mul_add, Int.mul_assoc]

theorem lessTimes_sound {g f : Row} {c k : Int} (h : Lin.lessTimes g c f = some k) (ρ : Nat → Int) :
    ev ρ g - c * ev ρ f = k := by
  unfold Lin.lessTimes at h
  split at h
  next ht =>
    injection h with h
    have e := dot_timesCoeff c f.coeff g.coeff ρ ht
    simp only [ev, e, Int.mul_add]
    omega
  next => contradiction

/-- The least of some numbers is one of them. -/
theorem leastNat_mem : ∀ {l : List Nat} {c : Nat}, leastNat l = some c → c ∈ l
  | [], _, h => by simp [leastNat] at h
  | a :: l, c, h => by
    simp only [leastNat] at h
    cases hl : leastNat l with
    | none => simp only [hl, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
    | some b =>
      simp only [hl, Option.some.injEq] at h
      split at h
      next => subst h; exact List.mem_cons_self ..
      next => subst h; exact List.mem_cons_of_mem _ (leastNat_mem hl)

/-- `among` is membership. -/
theorem among_iff {facts : List Row} {g : Row} : among facts g = true ↔ g ∈ facts := by
  simp only [among, List.any_eq_true, Lin.same_iff]
  exact ⟨fun ⟨f, m, e⟩ => e ▸ m, fun m => ⟨g, m, rfl⟩⟩

/-- Two lists of multiples that are the same but for zeros at their ends are the same sum. -/
theorem dot_sameCoeff : ∀ (xs ys : List Int) (ρ : Nat → Int), Lin.sameCoeff xs ys = true → dot xs ρ = dot ys ρ
  | [], ys, ρ, h => by
    simp only [Lin.sameCoeff] at h
    simp [dot, dot_allZero ys ρ h]
  | x :: xs, [], ρ, h => by
    simp only [Lin.sameCoeff] at h
    rw [dot_allZero (x :: xs) ρ h]; rfl
  | x :: xs, y :: ys, ρ, h => by
    simp only [Lin.sameCoeff, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1, dot_sameCoeff xs ys _ h.2]

theorem plain_sound {facts : List Row} {g : Row} (h : plain facts g = true) (ρ : Nat → Int)
    (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ g := by
  unfold plain at h
  split at h
  next k hk => rw [ev_isConst hk]; simpa using h
  next =>
    obtain ⟨f, fin, hfk⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfk
    have f0 := hf f fin
    rw [holds_iff] at f0
    have e := dot_sameCoeff g.coeff f.coeff ρ hfk.2
    simp only [ev] at f0 ⊢
    omega

private theorem findSome_mem {α β : Type} {p : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? p = some b) : ∃ x ∈ xs, p x = some b := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.findSome?] at h
    cases ha : p a with
    | some v =>
      rw [ha] at h
      injection h with hv
      subst hv
      exact ⟨a, List.mem_cons_self .., ha⟩
    | none =>
      rw [ha] at h
      obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

theorem constOf_sound {facts : List Row} {r : Row} {k : Int} (h : constOf facts r = some k)
    (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) : ev ρ r = k := by
  unfold constOf at h
  cases hc : Lin.isConst r with
  | some k' =>
    simp only [hc, Option.some.injEq] at h
    subst h
    exact ev_isConst hc
  | none =>
    simp only [hc] at h
    obtain ⟨f, fin, hfk⟩ := findSome_mem h
    split at hfk
    next hsc =>
      split at hfk
      next hpl =>
        injection hfk with hk
        subst hk
        have f0 := hf f fin
        rw [holds_iff] at f0
        have e := dot_sameCoeff r.coeff f.coeff ρ hsc
        have hi := plain_sound hpl ρ hf
        simp only [ev_sub, ev_const] at hi
        simp only [ev] at f0 hi ⊢
        omega
      next => cases hfk
    next => cases hfk

theorem plainTimes_sound {facts : List Row} {g : Row} (h : plainTimes facts g = true) (ρ : Nat → Int)
    (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ g := by
  unfold plainTimes at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact plain_sound h ρ hf
  · split at h
    next => contradiction
    next b _ =>
      have h := (Bool.and_eq_true _ _ |>.mp h).2
      obtain ⟨f, fin, hfk⟩ := List.any_eq_true.mp h
      split at hfk
      next a _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfk
        obtain ⟨⟨_, k0⟩, hc⟩ := hfk
        split at hc
        next k hk =>
          have e := lessTimes_sound hk ρ
          have f0 := hf f fin
          rw [holds_iff] at f0
          have c0 : 0 ≤ k := by simpa using hc
          have := Int.mul_nonneg k0 f0
          omega
        next => contradiction
      next => contradiction

/-- The least of some numbers is one of them. -/
theorem least_mem : ∀ {l : List Int} {c : Int}, least l = some c → c ∈ l
  | [], _, h => by simp [least] at h
  | a :: l, c, h => by
    simp only [least] at h
    cases hl : least l with
    | none => simp only [hl, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
    | some b =>
      simp only [hl, Option.some.injEq] at h
      split at h
      next => subst h; exact List.mem_cons_self ..
      next => subst h; exact List.mem_cons_of_mem _ (least_mem hl)

/-- Two lists of multiples that sum to zero everywhere have opposite dot products. -/
theorem dot_negCoeff : ∀ (xs ys : List Int) (ρ : Nat → Int), Lin.negCoeff xs ys = true → dot xs ρ + dot ys ρ = 0
  | [], ys, ρ, h => by simp only [Lin.negCoeff] at h; simp [dot, dot_allZero ys ρ h]
  | x :: xs, [], ρ, h => by simp only [Lin.negCoeff] at h; rw [dot_allZero (x :: xs) ρ h]; simp [dot]
  | x :: xs, y :: ys, ρ, h => by
    simp only [Lin.negCoeff, Bool.and_eq_true, beq_iff_eq] at h
    have ih := dot_negCoeff xs ys (fun n => ρ (n + 1)) h.2
    simp only [dot]
    have : x * ρ 0 + y * ρ 0 = (x + y) * ρ 0 := by rw [Int.add_mul]
    rw [h.1, Int.zero_mul] at this
    omega

/-- A number the facts say at once that a row is no more than: it is no more than that. -/
theorem boundOf_sound {facts : List Row} {x : Row} {c : Int} (h : boundOf facts x = some c) (ρ : Nat → Int)
    (hf : ∀ f ∈ facts, f.holds ρ) : ev ρ x ≤ c := by
  obtain ⟨f, fin, hk⟩ := List.mem_filterMap.mp (least_mem h)
  split at hk
  next hneg =>
    injection hk with hk
    have ed := dot_negCoeff f.coeff x.coeff ρ hneg
    have f0 := hf f fin
    rw [holds_iff] at f0
    simp only [ev] at f0 ⊢
    omega
  next => cases hk

theorem entailAs_sound {what : String} {facts : List Row} {g : Row} {items : Items} {r : Unit × Items}
    (h : entailAs what facts g items = .ok r) (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ g := by
  unfold entailAs at h
  split at h
  next hp => exact plain_sound hp ρ hf
  next =>
    obtain ⟨a, rest, _, h2⟩ := V.bind_ok h
    split at h2
    next starts steps =>
      split at h2
      next hr =>
        apply Classical.byContradiction
        intro hn
        apply refutes_sound _ _ _ hr ρ
        intro row hrow
        cases hrow with
        | head => rw [holds_iff]; simp only [negation, ev_sub, ev_const]; omega
        | tail _ hm => exact hf row hm
      next => exact (refuse_ok h2).elim
    next => exact (refuse_ok h2).elim
    next => exact (need_ok h2).elim

theorem entail_sound {facts : List Row} {g : Row} {items : Items} {r : Unit × Items}
    (h : entail facts g items = .ok r) (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ g :=
  entailAs_sound (what := "entail") h ρ hf

theorem staysBelow_sound {facts : List Row} {x : Row} {m : Int} {items rest : Items}
    (h : staysBelow facts x m items = .ok (true, rest)) (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) :
    ev ρ x ≤ m - 1 := by
  have goal : ∀ {items : Items} {r : Unit × Items}, entail facts (Lin.sub (Lin.const (m - 1)) x) items = .ok r → ev ρ x ≤ m - 1 := by
    intro items r e
    have g := entail_sound e ρ hf
    simp only [ev_sub, ev_const] at g
    omega
  unfold staysBelow at h
  split at h
  next hp =>
    have g := plain_sound hp ρ hf
    simp only [ev_sub, ev_const] at g
    omega
  next =>
    split at h
    · have := V.pure_ok h; injection this with b _; cases b
    obtain ⟨item, rest1, _, h2⟩ := V.bind_ok h
    split at h2
    next name n =>
      split at h2
      next =>
        obtain ⟨_, r1, e1, _⟩ := V.bind_ok h2
        exact goal e1
      next =>
        split at h2
        next =>
          have := V.pure_ok h2
          injection this with hc _
          cases hc
        next => exact (refuse_ok h2).elim
    next => exact (refuse_ok h2).elim
    next => exact (need_ok h2).elim

theorem isBelow_sound {facts : List Row} {a b : Row} {items : Items} {t : Bool} {rest : Items}
    (h : isBelow facts a b items = .ok (t, rest)) (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) :
    t = decide (ev ρ a < ev ρ b) := by
  cases hk : Lin.sameCoeff a.coeff b.coeff with
  | true =>
    simp only [isBelow, hk, ↓reduceIte] at h
    have ed := dot_sameCoeff a.coeff b.coeff ρ hk
    have := V.pure_ok h
    injection this with hc _
    subst hc
    simp only [ev, ed]
    by_cases h1 : a.constant - b.constant < 0 <;> simp [h1] <;> omega
  | false =>
    simp only [isBelow, hk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨item, rest1, _, h2⟩ := V.bind_ok h
    split at h2
    next name n =>
      split at h2
      next =>
        obtain ⟨_, r1, e1, h3⟩ := V.bind_ok h2
        have := V.pure_ok h3
        injection this with hc _
        subst hc
        have g1 := entail_sound e1 ρ hf
        simp only [ev_sub, ev_const] at g1
        simp; omega
      next =>
        split at h2
        next =>
          obtain ⟨_, r1, e1, h3⟩ := V.bind_ok h2
          have := V.pure_ok h3
          injection this with hc _
          subst hc
          have g1 := entail_sound e1 ρ hf
          simp only [ev_sub] at g1
          simp; omega
        next => exact (refuse_ok h2).elim
    next => exact (refuse_ok h2).elim
    next => exact (need_ok h2).elim

theorem compare_sound {facts : List Row} {a b : Row} {items : Items} {c : Cmp} {rest : Items}
    (h : compare facts a b items = .ok (c, rest)) (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) :
    (c = .lt → ev ρ a < ev ρ b) ∧ (c = .eq → ev ρ a = ev ρ b) ∧ (c = .gt → ev ρ b < ev ρ a) := by
  cases hk : Lin.sameCoeff a.coeff b.coeff with
  | true =>
    simp only [compare, hk, ↓reduceIte] at h
    have ed := dot_sameCoeff a.coeff b.coeff ρ hk
    have := V.pure_ok h
    injection this with hc _
    subst hc
    simp only [ev, ed]
    by_cases h1 : a.constant - b.constant < 0 <;> by_cases h2 : a.constant - b.constant = 0 <;> simp [h1, h2] <;> omega
  | false =>
    simp only [compare, hk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨item, rest1, _, h2⟩ := V.bind_ok h
    split at h2
    next name n =>
      split at h2
      next =>
        obtain ⟨_, r1, e1, h3⟩ := V.bind_ok h2
        obtain ⟨_, r2, e2, h4⟩ := V.bind_ok h3
        have := V.pure_ok h4
        injection this with hc _
        subst hc
        have g1 := entail_sound e1 ρ hf
        have g2 := entail_sound e2 ρ hf
        simp only [ev_sub] at g1 g2
        refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> first | contradiction | omega
      next =>
        split at h2
        next =>
          obtain ⟨_, r1, e1, h3⟩ := V.bind_ok h2
          have := V.pure_ok h3
          injection this with hc _
          subst hc
          have g1 := entail_sound e1 ρ hf
          simp only [ev_sub, ev_const] at g1
          refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> first | contradiction | omega
        next =>
          split at h2
          next =>
            obtain ⟨_, r1, e1, h3⟩ := V.bind_ok h2
            have := V.pure_ok h3
            injection this with hc _
            subst hc
            have g1 := entail_sound e1 ρ hf
            simp only [ev_sub, ev_const] at g1
            refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> first | contradiction | omega
          next => exact (refuse_ok h2).elim
    next => exact (refuse_ok h2).elim
    next => exact (need_ok h2).elim

theorem constBelowZero_fails {r : Row} (h : constBelowZero r = true) (ρ : Nat → Int) : ¬ r.holds ρ := by
  unfold constBelowZero at h
  split at h
  next k hk =>
    rw [holds_iff, ev_isConst hk]
    have : k < 0 := by simpa using h
    omega
  next => contradiction

theorem dvd_coeffGcd_mem {cs : List Int} {c : Int} (h : c ∈ cs) : (coeffGcd cs : Int) ∣ c := by
  induction cs with
  | nil => cases h
  | cons a rest ih =>
    simp only [coeffGcd]
    cases h with
    | head =>
      exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    | tail _ hm =>
      have hd1 : (Nat.gcd a.natAbs (coeffGcd rest) : Int) ∣ (coeffGcd rest : Int) :=
        Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Int.dvd_trans hd1 (ih hm)

theorem dot_map_ediv_mul {cs : List Int} {g : Int} (hg : ∀ c ∈ cs, g ∣ c) (ρ : Nat → Int) :
    g * Arithmetic.dot (cs.map (fun c => c / g)) ρ = Arithmetic.dot cs ρ := by
  induction cs generalizing ρ with
  | nil => simp [Arithmetic.dot]
  | cons c rest ih =>
    have hc : g ∣ c := hg c (List.mem_cons_self ..)
    have hmul : g * (c / g) = c := Int.mul_ediv_cancel' hc
    have hrest := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (fun n => ρ (n + 1))
    simp only [List.map_cons, Arithmetic.dot, Int.mul_add, ← Int.mul_assoc, hmul, hrest]

private theorem dot_all_zero {ρ : Nat → Int} :
    ∀ (cs : List Int) (base : Nat), cs.all (· == 0) = true → Arithmetic.dot cs (fun t => ρ (base + t)) = 0
  | [], _, _ => rfl
  | c :: cs, base, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hshift : Arithmetic.dot cs (fun t => ρ (base + (t + 1))) =
        Arithmetic.dot cs (fun t => ρ (base + 1 + t)) := by
      apply congrArg (Arithmetic.dot cs); funext t; congr 1; omega
    simp only [Arithmetic.dot, h.1, Int.zero_mul, Int.zero_add, hshift]
    exact dot_all_zero cs (base + 1) h.2

private theorem dot_isSingleCoeff {ρ : Nat → Int} {target : Int} {i : Nat} :
    ∀ (cs : List Int) (base : Nat),
      isSingleCoeff target i cs base = true →
      Arithmetic.dot cs (fun t => ρ (base + t)) = target * ρ i
  | [], _, h => by simp [isSingleCoeff] at h
  | c :: cs, base, h => by
    unfold isSingleCoeff at h
    have hshift : Arithmetic.dot cs (fun t => ρ (base + (t + 1))) =
        Arithmetic.dot cs (fun t => ρ (base + 1 + t)) := by
      apply congrArg (Arithmetic.dot cs); funext t; congr 1; omega
    split at h
    next heq =>
      have hbi : base = i := beq_iff_eq.mp heq
      subst hbi
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [Arithmetic.dot, Nat.add_zero, h.1, hshift, dot_all_zero cs (base + 1) h.2, Int.add_zero]
    next _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [Arithmetic.dot, h.1, Int.zero_mul, Int.zero_add, hshift]
      exact dot_isSingleCoeff cs (base + 1) h.2

private theorem varUpper_foldl {ρ : Nat → Int} {i : Nat} :
    ∀ (facts : List Row) (acc : Option Int),
      (∀ f ∈ facts, f.holds ρ) →
      (∀ b, acc = some b → ρ i ≤ b) →
      ∀ u, facts.foldl (fun best f =>
        if isSingleCoeff (-1) i f.coeff 0 then
          match best with | none => some f.constant | some b => some (min b f.constant)
        else best) acc = some u → ρ i ≤ u
  | [], acc, _, hacc, u, h => hacc u h
  | f :: more, acc, hf, hacc, u, h => by
    simp only [List.foldl_cons] at h
    apply varUpper_foldl more _ (fun g mg => hf g (List.mem_cons_of_mem _ mg)) _ u h
    intro b hb
    split at hb
    next hcond =>
      have hd := dot_isSingleCoeff (ρ := ρ) f.coeff 0 hcond
      have hfn : (fun t => ρ (0 + t)) = ρ := by funext t; simp
      rw [hfn] at hd
      have hu := hf f (List.mem_cons_self ..)
      rw [holds_iff, ev, hd] at hu
      cases acc with
      | none =>
        simp only [Option.some.injEq] at hb; subst hb; omega
      | some prev =>
        simp only [Option.some.injEq] at hb; subst hb
        have hp := hacc prev rfl
        omega
    next => exact hacc b hb

private theorem varLower_foldl {ρ : Nat → Int} {i : Nat} :
    ∀ (facts : List Row) (acc : Option Int),
      (∀ f ∈ facts, f.holds ρ) →
      (∀ b, acc = some b → b ≤ ρ i) →
      ∀ l, facts.foldl (fun best f =>
        if isSingleCoeff (1 : Int) i f.coeff 0 then
          match best with | none => some (-f.constant) | some b => some (max b (-f.constant))
        else best) acc = some l → l ≤ ρ i
  | [], acc, _, hacc, l, h => hacc l h
  | f :: more, acc, hf, hacc, l, h => by
    simp only [List.foldl_cons] at h
    apply varLower_foldl more _ (fun g mg => hf g (List.mem_cons_of_mem _ mg)) _ l h
    intro b hb
    split at hb
    next hcond =>
      have hd := dot_isSingleCoeff (ρ := ρ) f.coeff 0 hcond
      have hfn : (fun t => ρ (0 + t)) = ρ := by funext t; simp
      rw [hfn] at hd
      have hl := hf f (List.mem_cons_self ..)
      rw [holds_iff, ev, hd] at hl
      cases acc with
      | none =>
        simp only [Option.some.injEq] at hb; subst hb; omega
      | some prev =>
        simp only [Option.some.injEq] at hb; subst hb
        have hp := hacc prev rfl
        omega
    next => exact hacc b hb

private theorem rowUpperBoundAux_sound {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ (cs : List Int) (i : Nat) {u : Int}, rowUpperBoundAux facts cs i = some u →
      Arithmetic.dot cs (fun k => ρ (i + k)) ≤ u
  | [], _, _, h => by simp only [rowUpperBoundAux, Option.some.injEq] at h; subst h; simp [Arithmetic.dot]
  | c :: cs, i, u, h => by
    simp only [rowUpperBoundAux] at h
    have shift_dot : Arithmetic.dot cs (fun k => ρ (i + (k + 1))) = Arithmetic.dot cs (fun k => ρ (i + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    split at h
    next hc0 =>
      have hc : c = 0 := by simpa using hc0
      subst hc
      have ih := rowUpperBoundAux_sound hf cs (i + 1) h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add, shift_dot]
      exact ih
    next hc0 =>
      split at h
      next hcpos =>
        cases hu : varUpper facts i with
        | none => simp [hu] at h
        | some ui =>
          cases hr : rowUpperBoundAux facts cs (i + 1) with
          | none => simp [hu, hr] at h
          | some rest =>
            simp only [hu, hr, Option.some.injEq] at h; subst h
            have hui := varUpper_foldl facts none hf (fun _ hc => by cases hc) ui hu
            have ih := rowUpperBoundAux_sound hf cs (i + 1) hr
            have hmul : c * ρ i ≤ c * ui := Int.mul_le_mul_of_nonneg_left hui (by omega)
            simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
            omega
      next hcnotpos =>
        cases hl : varLower facts i with
        | none => simp [hl] at h
        | some li =>
          cases hr : rowUpperBoundAux facts cs (i + 1) with
          | none => simp [hl, hr] at h
          | some rest =>
            simp only [hl, hr, Option.some.injEq] at h; subst h
            have hli := varLower_foldl facts none hf (fun _ hc => by cases hc) li hl
            have ih := rowUpperBoundAux_sound hf cs (i + 1) hr
            have hcneg : 0 ≤ -c := by omega
            have hmul' : (-c) * li ≤ (-c) * ρ i := Int.mul_le_mul_of_nonneg_left hli hcneg
            have hmul : c * ρ i ≤ c * li := by
              have h1 : (-c) * li = -(c * li) := Int.neg_mul c li
              have h2 : (-c) * ρ i = -(c * ρ i) := Int.neg_mul c (ρ i)
              omega
            simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
            omega

theorem rowUpperBound_sound {facts : List Row} {r : Row} {u : Int} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : rowUpperBound facts r = some u) : ev ρ r ≤ u := by
  unfold rowUpperBound at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have ih := rowUpperBoundAux_sound hf r.coeff 0 ha
  have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
  rw [hfn] at ih
  simp only [ev]
  omega

theorem tightenRow_holds_iff (r : Row) (ρ : Nat → Int) :
    (tightenRow r).holds ρ ↔ r.holds ρ := by
  unfold tightenRow
  dsimp only
  split
  next hg =>
    let gi : Int := (coeffGcd r.coeff : Int)
    have hpos : 0 < gi := by omega
    have hdot : gi * Arithmetic.dot (r.coeff.map (fun c => c / gi)) ρ = Arithmetic.dot r.coeff ρ :=
      dot_map_ediv_mul (fun c hc => dvd_coeffGcd_mem hc) ρ
    have hdiv : gi * (r.constant / gi) + r.constant % gi = r.constant := Int.mul_ediv_add_emod r.constant gi
    have hmod0 : 0 ≤ r.constant % gi := Int.emod_nonneg r.constant (by omega)
    simp only [Row.holds]
    constructor
    · intro h
      have hmul : 0 ≤ gi * (Arithmetic.dot (r.coeff.map (fun c => c / gi)) ρ + r.constant / gi) :=
        Int.mul_nonneg (by omega) h
      rw [Int.mul_add, hdot] at hmul
      omega
    · intro h
      have hle : -Arithmetic.dot (r.coeff.map (fun c => c / gi)) ρ * gi ≤ r.constant := by
        rw [Int.neg_mul, Int.mul_comm]; omega
      have hed := Int.le_ediv_of_mul_le hpos hle
      show 0 ≤ Arithmetic.dot (r.coeff.map (fun c => c / gi)) ρ + r.constant / gi
      omega
  next => exact Iff.rfl

theorem primNeqRow_ev_mul (r : Row) (ρ : Nat → Int) :
    ∃ g : Int, 0 < g ∧ g * ev ρ (primNeqRow r) = ev ρ r := by
  unfold primNeqRow
  dsimp only
  by_cases hg : Nat.gcd (coeffGcd r.coeff) r.constant.natAbs > 1
  · simp only [hg, ↓reduceIte]
    let g := Nat.gcd (coeffGcd r.coeff) r.constant.natAbs
    let gi : Int := (g : Int)
    have hd_c : ∀ c ∈ r.coeff, gi ∣ c := fun c hc =>
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) (dvd_coeffGcd_mem hc)
    have hd_k : gi ∣ r.constant := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    refine ⟨gi, by omega, ?_⟩
    show gi * (Arithmetic.dot (r.coeff.map (fun c => c / gi)) ρ + r.constant / gi) = Arithmetic.dot r.coeff ρ + r.constant
    rw [Int.mul_add, dot_map_ediv_mul hd_c ρ, Int.mul_ediv_cancel' hd_k]
  · simp only [hg, ↓reduceIte]
    exact ⟨1, by omega, by omega⟩

theorem primNeqRow_pos_of_pos {r : Row} {ρ : Nat → Int} (h : 0 < ev ρ r) :
    0 < ev ρ (primNeqRow r) := by
  obtain ⟨g, hg, hmul⟩ := primNeqRow_ev_mul r ρ
  by_cases hp : 0 < ev ρ (primNeqRow r)
  · exact hp
  · have hle : ev ρ (primNeqRow r) ≤ 0 := by omega
    have hm : g * ev ρ (primNeqRow r) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega

theorem primNeqRow_ev_eq_zero_iff (r : Row) (ρ : Nat → Int) :
    ev ρ (primNeqRow r) = 0 ↔ ev ρ r = 0 := by
  obtain ⟨g, hg, hmul⟩ := primNeqRow_ev_mul r ρ
  constructor
  · intro h0; rw [h0, Int.mul_zero] at hmul; exact hmul.symm
  · intro h0
    rw [h0] at hmul
    rcases Int.mul_eq_zero.mp hmul with hg0 | hr0
    · omega
    · exact hr0

/-- A way assumed: either no input goes it, or the tightened rows are added to the facts (or were plain numbers). -/
theorem assume_sound {s : Sym} {rows : List Row} {items : Items} {res : Option Sym} {rest : Items}
    (h : assume s rows items = .ok (res, rest)) (ρ : Nat → Int) (hf : ∀ f ∈ s.facts, f.holds ρ) :
    match res with
    | none => ¬ ∀ r ∈ rows, r.holds ρ
    | some s' => s' = s ∨ s' = { s with facts := rows.map tightenRow ++ s.facts } := by
  unfold assume at h
  split at h
  next hany =>
    have := V.pure_ok h
    injection this with hc _
    subst hc
    obtain ⟨r, rin, hr⟩ := List.any_eq_true.mp hany
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp rin
    exact fun all => constBelowZero_fails hr ρ ((tightenRow_holds_iff r0 ρ).mpr (all r0 hr0))
  next =>
    split at h
    next =>
      have := V.pure_ok h
      injection this with hc _
      subst hc
      exact Or.inl rfl
    next =>
      obtain ⟨item, rest1, _, h2⟩ := V.bind_ok h
      split at h2
      next name n =>
        split at h2
        next =>
          have := V.pure_ok h2
          injection this with hc _
          subst hc
          exact Or.inr rfl
        next =>
          split at h2
          next =>
            obtain ⟨item2, rest2, _, h3⟩ := V.bind_ok h2
            split at h3
            next starts steps =>
              split at h3
              next hr =>
                have := V.pure_ok h3
                injection this with hc _
                subst hc
                intro all
                apply refutes_sound _ _ _ hr ρ
                intro row hrow
                cases List.mem_append.mp hrow with
                | inl m =>
                  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp m
                  exact (tightenRow_holds_iff r0 ρ).mpr (all r0 hr0)
                | inr m => exact hf row m
              next => exact (refuse_ok h3).elim
            next => exact (refuse_ok h3).elim
          next => exact (refuse_ok h2).elim
      next => exact (refuse_ok h2).elim
      next => exact (need_ok h2).elim

end Ode
