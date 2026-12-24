import Meaning
/-!
# A path of the verifier, and two runs of the function

`cfg_verify` keeps, of a path, 128 words: cells for the registers and the slots, what was compared, and facts. `Two` says how they
stand to two runs that have come this way side by side: each symbol stands for a number in each run (`ρ`, `ρ'`), and what is marked
clean is the same in both.
-/

namespace OdeVerify

/-- One run, in the state m. `m0` is the state at the function's entry. The slots that `S` holds of have their cells. -/
structure Inv (m0 : M) (S : Nat → Prop) (w : Nat → Nat) (ρ : Nat → Nat) (m : M) : Prop where
  zero : ρ 32 = 0
  low : ∀ s, ρ s < W64
  entry : ∀ r, r < 32 → ρ r = m0.g r
  sp : m.sp = w 1
  reg : ∀ r, r < 32 → (m.g r : Int) = val ρ (w (16 + r))
  slot : ∀ i, i < 32 → S i → (m.sl i : Int) = val ρ (w (48 + i))
  flag : w 5 ≠ 0 → ∃ x y : Nat, m.fl = some (x, y) ∧ (x : Int) = val ρ (w 4) ∧ (y : Int) = val ρ (w 5)
  facts : Facts ρ w
  small : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64

/-- The next new symbol, word 0, is one that no cell and no fact speaks of yet. -/
structure Fresh (w : Nat → Nat) : Prop where
  next : 33 ≤ w 0
  sp : w 1 ≤ 32
  cell : ∀ i, i < 64 → facts.sym (w (16 + i)) < w 0
  flag : w 5 ≠ 0 → facts.sym (w 4) < w 0 ∧ facts.sym (w 5) < w 0
  fact : ∀ k, k < 48 → k < w 3 → w (80 + k) % 1024 < w 0 ∧ w (80 + k) / 1024 % 1024 < w 0

/-- What is clean is the same in both. -/
structure Same (w ρ ρ' : Nat → Nat) : Prop where
  cell : ∀ i, i < 64 → facts.clean (w (16 + i)) = 1 → val ρ (w (16 + i)) = val ρ' (w (16 + i))
  flag : w 5 ≠ 0 → (facts.clean (w 4) = 1 → val ρ (w 4) = val ρ' (w 4)) ∧ (facts.clean (w 5) = 1 → val ρ (w 5) = val ρ' (w 5))

structure TwoS (m0 m0' : M) (S : Nat → Prop) (w ρ ρ' : Nat → Nat) (m m' : M) : Prop where
  fresh : Fresh w
  one : Inv m0 S w ρ m
  two : Inv m0' S w ρ' m'
  same : Same w ρ ρ'

/-- The slots in use have their cells. -/
abbrev Two (m0 m0' : M) (w ρ ρ' : Nat → Nat) (m m' : M) : Prop := TwoS m0 m0' (fun i => w 1 ≤ i) w ρ ρ' m m'

/-! ## Changes to a path -/

/-- The assignments agree on the symbols below n. -/
def Agree (n : Nat) (ρ σ : Nat → Nat) : Prop := ∀ s, s < n → σ s = ρ s

theorem Agree.refl (n : Nat) (ρ : Nat → Nat) : Agree n ρ ρ := fun _ _ => rfl
theorem Agree.trans {n k : Nat} {ρ σ τ : Nat → Nat} (h : Agree n ρ σ) (h' : Agree k σ τ) (l : n ≤ k) : Agree n ρ τ :=
  fun s hs => by rw [h' s (Nat.lt_of_lt_of_le hs l), h s hs]
theorem Agree.val {n : Nat} {ρ σ : Nat → Nat} (h : Agree n ρ σ) {v : Nat} (hv : facts.sym v < n) : val σ v = val ρ v := by
  unfold OdeVerify.val; rw [h _ hv]
theorem Agree.says {n : Nat} {ρ σ : Nat → Nat} (h : Agree n ρ σ) {f : Nat} (h1 : f % 1024 < n) (h2 : f / 1024 % 1024 < n) :
    Says σ f ↔ Says ρ f := by unfold Says; rw [h _ h1, h _ h2]
theorem agree_upd (ρ : Nat → Nat) (n x : Nat) : Agree n ρ (upd ρ n x) := fun s hs => upd_other ρ x (by omega)

/-- Only words that say nothing of a path differ: the loop's mark, facts beyond those that count, and what is not of the path. -/
theorem TwoS.congr {m0 m0' m m' : M} {S : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m')
    (h : ∀ i, i < 128 → i ≠ 2 → (i < 80 ∨ i < 80 + w 3) → w' i = w i) : TwoS m0 m0' S w' ρ ρ' m m' := by
  have h0 := h 0 (by omega) (by omega) (by omega); have h1 := h 1 (by omega) (by omega) (by omega); have h3 := h 3 (by omega) (by omega) (by omega)
  have h4 := h 4 (by omega) (by omega) (by omega); have h5 := h 5 (by omega) (by omega) (by omega)
  have hc : ∀ i, i < 64 → w' (16 + i) = w (16 + i) := fun i hi => h _ (by omega) (by omega) (by omega)
  have hs : ∀ i, i < 32 → w' (48 + i) = w (48 + i) := fun i hi => h _ (by omega) (by omega) (by omega)
  have hf : ∀ k, k < 48 → k < w 3 → w' (80 + k) = w (80 + k) := fun i hi hk => h _ (by omega) (by omega) (by omega)
  have inv : ∀ {m0 ρ m}, Inv m0 S w ρ m → Inv m0 S w' ρ m := fun {m0 ρ m} I =>
    ⟨I.zero, I.low, I.entry, by rw [h1]; exact I.sp, fun r hr => by rw [hc r (by omega)]; exact I.reg r hr,
      fun i hi hS => by rw [hs i hi]; exact I.slot i hi hS, by rw [h4, h5]; exact I.flag,
      fun k hk hlt => by rw [h3] at hlt; rw [hf k hk hlt]; exact I.facts k hk hlt, I.small⟩
  refine ⟨⟨by rw [h0]; exact T.fresh.next, by rw [h1]; exact T.fresh.sp, fun i hi => by rw [hc i hi, h0]; exact T.fresh.cell i hi,
    by rw [h0, h4, h5]; exact T.fresh.flag, fun k hk hlt => by rw [h3] at hlt; rw [hf k hk hlt, h0]; exact T.fresh.fact k hk hlt⟩,
    inv T.one, inv T.two, ⟨fun i hi => by rw [hc i hi]; exact T.same.cell i hi, by rw [h4, h5]; exact T.same.flag⟩⟩

/-- Register i, or slot i - 32, is set. -/
def mset (m : M) (i x : Nat) : M := if i < 32 then { m with g := upd m.g i x } else { m with sl := upd m.sl (i - 32) x }

@[simp] theorem mset_sp (m : M) (i x : Nat) : (mset m i x).sp = m.sp := by unfold mset; split <;> rfl
@[simp] theorem mset_fl (m : M) (i x : Nat) : (mset m i x).fl = m.fl := by unfold mset; split <;> rfl
theorem mset_reg {i : Nat} (h : i < 32) (m : M) (x : Nat) : mset m i x = { m with g := upd m.g i x } := by simp [mset, h]
theorem mset_slot (m : M) (i x : Nat) : mset m (32 + i) x = { m with sl := upd m.sl i x } := by
  unfold mset; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem mset_small {m : M} (h : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64) {x : Nat} (hx : x < W64) (i : Nat) :
    (∀ r, (mset m i x).g r < W64) ∧ ∀ j, (mset m i x).sl j < W64 := by
  unfold mset; split
  · exact ⟨upd_lt h.1 hx, h.2⟩
  · exact ⟨h.1, upd_lt h.2 hx⟩

/-- The cell i is set to `v`, the number x in the one run and x' in the other. Of the slots, i's is known now too. -/
theorem TwoS.set {m0 m0' m m' : M} {S S' : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m') {i v x x' : Nat} (hi : i < 64)
    (h : ∀ j, j < 128 → w' j = if j = 16 + i then v else w j) (hS : ∀ j, S' j → S j ∨ 32 + j = i) (hv : facts.sym v < w 0)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (sx : x < W64) (sx' : x' < W64) (c : facts.clean v = 1 → x = x') :
    TwoS m0 m0' S' w' ρ ρ' (mset m i x) (mset m' i x') := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  rw [ite_eq_right (by omega)] at h0 h1 h3 h4 h5
  have hf : ∀ k, k < 48 → w' (80 + k) = w (80 + k) := fun k hk => by rw [h _ (by omega), ite_eq_right (by omega)]
  have inv : ∀ {m0 ρ m} {x : Nat}, Inv m0 S w ρ m → (x : Int) = val ρ v → x < W64 → Inv m0 S' w' ρ (mset m i x) := fun {m0 ρ m x} I hx sx => by
    refine ⟨I.zero, I.low, I.entry, by rw [mset_sp, h1]; exact I.sp, fun r hr => ?_, fun j hj hSj => ?_, by rw [h4, h5, mset_fl]; exact I.flag,
      fun k hk hlt => by rw [h3] at hlt; rw [hf k hk]; exact I.facts k hk hlt, mset_small I.small sx i⟩
    · rw [h _ (by omega)]
      by_cases e : r = i
      · subst e; simp [mset, hr, hx]
      · rw [ite_eq_right (by omega), ← I.reg r hr]
        unfold mset; split
        · simp [upd_other _ _ e]
        · rfl
    · rw [h _ (by omega)]
      by_cases e : 32 + j = i
      · subst e; rw [mset_slot]; simp [hx, ← Nat.add_assoc]
      · rw [ite_eq_right (by omega), ← I.slot j hj ((hS j hSj).resolve_right e)]
        unfold mset; split
        · rfl
        · simp [upd_other _ _ (show j ≠ i - 32 by omega)]
  refine ⟨⟨by rw [h0]; exact T.fresh.next, by rw [h1]; exact T.fresh.sp, fun j hj => ?_, by rw [h0, h4, h5]; exact T.fresh.flag,
    fun k hk hlt => by rw [h3] at hlt; rw [hf k hk, h0]; exact T.fresh.fact k hk hlt⟩, inv T.one hx sx, inv T.two hx' sx',
    ⟨fun j hj => ?_, by rw [h4, h5]; exact T.same.flag⟩⟩
  · rw [h _ (by omega), h0]; split
    · exact hv
    · exact T.fresh.cell j hj
  · rw [h _ (by omega)]; split
    · intro hc; rw [← hx, ← hx', c hc]
    · exact T.same.cell j hj

/-- A new symbol stands for any two numbers. -/
theorem TwoS.symbol {m0 m0' m m' : M} {S : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m')
    (h : ∀ j, j < 128 → w' j = if j = 0 then w 0 + 1 else w j) {x x' : Nat} (sx : x < W64) (sx' : x' < W64) : TwoS m0 m0' S w' (upd ρ (w 0) x) (upd ρ' (w 0) x') m m' := by
  have n := T.fresh.next
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  simp only [↓reduceIte] at h0
  rw [ite_eq_right (by omega)] at h1 h3 h4 h5
  have hc : ∀ i, i < 64 → w' (16 + i) = w (16 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega)]
  have hs : ∀ i, i < 32 → w' (48 + i) = w (48 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega)]
  have hf : ∀ k, k < 48 → w' (80 + k) = w (80 + k) := fun k hk => by rw [h _ (by omega), ite_eq_right (by omega)]
  have symSlot : ∀ i, i < 32 → facts.sym (w (48 + i)) < w 0 := fun i hi => by
    have := T.fresh.cell (32 + i) (by omega); rwa [← Nat.add_assoc] at this
  have inv : ∀ {m0 ρ m} {x : Nat}, Inv m0 S w ρ m → x < W64 → Inv m0 S w' (upd ρ (w 0) x) m := fun {m0 ρ m x} I sx => by
    have A := agree_upd ρ (w 0) x
    refine ⟨by rw [A 32 (by omega)]; exact I.zero, upd_lt I.low sx, fun r hr => by rw [A r (by omega)]; exact I.entry r hr, by rw [h1]; exact I.sp,
      fun r hr => by rw [hc r (by omega), A.val (T.fresh.cell r (by omega))]; exact I.reg r hr,
      fun i hi hS => by rw [hs i hi, A.val (symSlot i hi)]; exact I.slot i hi hS, fun hne => ?_,
      fun k hk hlt => by rw [h3] at hlt; rw [hf k hk, A.says (T.fresh.fact k hk hlt).1 (T.fresh.fact k hk hlt).2]; exact I.facts k hk hlt, I.small⟩
    rw [h5] at hne
    obtain ⟨a, b⟩ := T.fresh.flag hne
    rw [h4, h5, A.val a, A.val b]; exact I.flag hne
  have A := agree_upd ρ (w 0) x; have A' := agree_upd ρ' (w 0) x'
  refine ⟨⟨by omega, by rw [h1]; exact T.fresh.sp, fun i hi => by rw [hc i hi, h0]; have := T.fresh.cell i hi; omega,
    fun hne => by rw [h5] at hne; rw [h0, h4, h5]; have := T.fresh.flag hne; omega,
    fun k hk hlt => by rw [h3] at hlt; rw [hf k hk, h0]; have := T.fresh.fact k hk hlt; omega⟩, inv T.one sx, inv T.two sx',
    ⟨fun i hi hcl => ?_, fun hne => ?_⟩⟩
  · rw [hc i hi] at hcl ⊢
    rw [A.val (T.fresh.cell i hi), A'.val (T.fresh.cell i hi)]; exact T.same.cell i hi hcl
  · rw [h5] at hne
    obtain ⟨a, b⟩ := T.fresh.flag hne
    rw [h4, h5, A.val a, A.val b, A'.val a, A'.val b]; exact T.same.flag hne

/-- Nothing is known of the flags. -/
theorem TwoS.noFlags {m0 m0' m m' : M} {S : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m')
    (h : ∀ j, j < 128 → w' j = if j = 5 then 0 else w j) (f f' : Option (Nat × Nat)) :
    TwoS m0 m0' S w' ρ ρ' { m with fl := f } { m' with fl := f' } := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h3 := h 3 (by omega); have h5 := h 5 (by omega)
  simp only [↓reduceIte] at h5
  rw [ite_eq_right (by omega)] at h0 h1 h3
  have hc : ∀ i, i < 64 → w' (16 + i) = w (16 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega)]
  have hs : ∀ i, i < 32 → w' (48 + i) = w (48 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega)]
  have hf : ∀ k, k < 48 → w' (80 + k) = w (80 + k) := fun k hk => by rw [h _ (by omega), ite_eq_right (by omega)]
  have inv : ∀ {m0 ρ m} {f : Option (Nat × Nat)}, Inv m0 S w ρ m → Inv m0 S w' ρ { m with fl := f } := fun {m0 ρ m f} I =>
    ⟨I.zero, I.low, I.entry, by rw [h1]; exact I.sp, fun r hr => by rw [hc r (by omega)]; exact I.reg r hr,
      fun i hi hS => by rw [hs i hi]; exact I.slot i hi hS, fun hne => absurd h5 hne,
      fun k hk hlt => by rw [h3] at hlt; rw [hf k hk]; exact I.facts k hk hlt, I.small⟩
  exact ⟨⟨by rw [h0]; exact T.fresh.next, by rw [h1]; exact T.fresh.sp, fun i hi => by rw [hc i hi, h0]; exact T.fresh.cell i hi,
    fun hne => absurd h5 hne, fun k hk hlt => by rw [h3] at hlt; rw [hf k hk, h0]; exact T.fresh.fact k hk hlt⟩,
    inv T.one, inv T.two, ⟨fun i hi => by rw [hc i hi]; exact T.same.cell i hi, fun hne => absurd h5 hne⟩⟩

/-- Two numbers have been compared. -/
theorem TwoS.compared {m0 m0' m m' : M} {S : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m') {v u x y x' y' : Nat}
    (h : ∀ j, j < 128 → w' j = if j = 5 then u else if j = 4 then v else w j) (hv : facts.sym v < w 0) (hu : facts.sym u < w 0)
    (hx : (x : Int) = val ρ v) (hy : (y : Int) = val ρ u) (hx' : (x' : Int) = val ρ' v) (hy' : (y' : Int) = val ρ' u)
    (cx : facts.clean v = 1 → x = x') (cy : facts.clean u = 1 → y = y') :
    TwoS m0 m0' S w' ρ ρ' { m with fl := some (x, y) } { m' with fl := some (x', y') } := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0 h1 h3
  simp only [↓reduceIte, Nat.reduceEqDiff] at h4 h5
  have hc : ∀ i, i < 64 → w' (16 + i) = w (16 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hs : ∀ i, i < 32 → w' (48 + i) = w (48 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hf : ∀ k, k < 48 → w' (80 + k) = w (80 + k) := fun k hk => by rw [h _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have inv : ∀ {m0 ρ m} {x y : Nat}, Inv m0 S w ρ m → (x : Int) = val ρ v → (y : Int) = val ρ u → Inv m0 S w' ρ { m with fl := some (x, y) } :=
    fun {m0 ρ m x y} I hx hy =>
    ⟨I.zero, I.low, I.entry, by rw [h1]; exact I.sp, fun r hr => by rw [hc r (by omega)]; exact I.reg r hr,
      fun i hi hS => by rw [hs i hi]; exact I.slot i hi hS, fun _ => ⟨x, y, rfl, by rw [h4]; exact hx, by rw [h5]; exact hy⟩,
      fun k hk hlt => by rw [h3] at hlt; rw [hf k hk]; exact I.facts k hk hlt, I.small⟩
  exact ⟨⟨by rw [h0]; exact T.fresh.next, by rw [h1]; exact T.fresh.sp, fun i hi => by rw [hc i hi, h0]; exact T.fresh.cell i hi,
    fun _ => by rw [h4, h5, h0]; exact ⟨hv, hu⟩, fun k hk hlt => by rw [h3] at hlt; rw [hf k hk, h0]; exact T.fresh.fact k hk hlt⟩,
    inv T.one hx hy, inv T.two hx' hy', ⟨fun i hi => by rw [hc i hi]; exact T.same.cell i hi,
    fun _ => by rw [h4, h5]; exact ⟨fun c => by rw [← hx, ← hx', cx c], fun c => by rw [← hy, ← hy', cy c]⟩⟩⟩

/-- The stack pointer moves; the slots in use now have their cells. -/
theorem TwoS.moved {m0 m0' m m' : M} {S S' : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m') {k : Nat}
    (h : ∀ j, j < 128 → w' j = if j = 1 then k else w j) (hk : k ≤ 32) (hS : ∀ i, S' i → S i) :
    TwoS m0 m0' S' w' ρ ρ' { m with sp := k } { m' with sp := k } := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  rw [ite_eq_right (by omega)] at h0 h3 h4 h5
  simp only [↓reduceIte] at h1
  have hc : ∀ i, i < 64 → w' (16 + i) = w (16 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega)]
  have hs : ∀ i, i < 32 → w' (48 + i) = w (48 + i) := fun i hi => by rw [h _ (by omega), ite_eq_right (by omega)]
  have hf : ∀ k, k < 48 → w' (80 + k) = w (80 + k) := fun k hk => by rw [h _ (by omega), ite_eq_right (by omega)]
  have inv : ∀ {m0 ρ m}, Inv m0 S w ρ m → Inv m0 S' w' ρ { m with sp := k } := fun {m0 ρ m} I =>
    ⟨I.zero, I.low, I.entry, h1.symm, fun r hr => by rw [hc r (by omega)]; exact I.reg r hr, fun i hi hSi => by rw [hs i hi]; exact I.slot i hi (hS i hSi),
      by rw [h4, h5]; exact I.flag, fun k hk hlt => by rw [h3] at hlt; rw [hf k hk]; exact I.facts k hk hlt, I.small⟩
  exact ⟨⟨by rw [h0]; exact T.fresh.next, by rw [h1]; exact hk, fun i hi => by rw [hc i hi, h0]; exact T.fresh.cell i hi,
    by rw [h0, h4, h5]; exact T.fresh.flag, fun k hk hlt => by rw [h3] at hlt; rw [hf k hk, h0]; exact T.fresh.fact k hk hlt⟩,
    inv T.one, inv T.two, ⟨fun i hi => by rw [hc i hi]; exact T.same.cell i hi, by rw [h4, h5]; exact T.same.flag⟩⟩

/-- Facts are added, true in both runs. -/
theorem TwoS.learned {m0 m0' m m' : M} {S : Nat → Prop} {w w' ρ ρ' : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m')
    (h : ∀ i, NoFact i → w' i = w i)
    (new : More (fun f => Says ρ f ∧ Says ρ' f ∧ f % 1024 < w 0 ∧ f / 1024 % 1024 < w 0) w w') : TwoS m0 m0' S w' ρ ρ' m m' := by
  have h0 := h 0 (by unfold NoFact; omega); have h1 := h 1 (by unfold NoFact; omega)
  have h4 := h 4 (by unfold NoFact; omega); have h5 := h 5 (by unfold NoFact; omega)
  have hc : ∀ i, i < 64 → w' (16 + i) = w (16 + i) := fun i hi => h _ (by unfold NoFact; omega)
  have hs : ∀ i, i < 32 → w' (48 + i) = w (48 + i) := fun i hi => h _ (by unfold NoFact; omega)
  have inv : ∀ {m0 ρ m}, Inv m0 S w ρ m → More (Says ρ) w w' → Inv m0 S w' ρ m := fun {m0 ρ m} I M =>
    ⟨I.zero, I.low, I.entry, by rw [h1]; exact I.sp, fun r hr => by rw [hc r (by omega)]; exact I.reg r hr,
      fun i hi hS => by rw [hs i hi]; exact I.slot i hi hS, by rw [h4, h5]; exact I.flag, M.facts I.facts, I.small⟩
  refine ⟨⟨by rw [h0]; exact T.fresh.next, by rw [h1]; exact T.fresh.sp, fun i hi => by rw [hc i hi, h0]; exact T.fresh.cell i hi,
    by rw [h0, h4, h5]; exact T.fresh.flag, fun k hk hlt => ?_⟩,
    inv T.one ⟨new.count, new.old, fun k a b c => (new.new k a b c).1⟩, inv T.two ⟨new.count, new.old, fun k a b c => (new.new k a b c).2.1⟩,
    ⟨fun i hi => by rw [hc i hi]; exact T.same.cell i hi, by rw [h4, h5]; exact T.same.flag⟩⟩
  by_cases e : k < w 3
  · rw [new.old k hk e, h0]; exact T.fresh.fact k hk e
  · rw [h0]; exact (new.new k hk (by omega) hlt).2.2

end OdeVerify
