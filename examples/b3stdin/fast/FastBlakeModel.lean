import Blake3Words

/-!
# BLAKE3 in pieces of 128 KiB

For every message of fewer than 2^64 bytes, hashing it in pieces of 128 KiB, with the hashes of the two halves of the last piece kept apart and a stack of 54
levels (`stepState128`, `finishState128`), gives what the tree over the whole message gives (`Blake3Words.serial`).
-/

namespace FastBlakeModel
open Blake3Words

/-- Abstract 128 KiB streaming state: 54-level slot table + delayed `(left64, right64)` pair. -/
structure StreamState (A : Type) where
  slots : Nat → A
  left64 : A
  right64 : A

/-- Binary-carry walk starting at level `lvl` (`rem` is the count of previous 128 KiB blocks). -/
def carryWalk {A : Type} (s : Ops A) (st : Nat → A) (cv : A) (rem lvl fuel : Nat) : A :=
  match fuel with
  | 0 => cv
  | fuel' + 1 =>
    if rem % 2 == 0 then cv
    else carryWalk s st (s.merge (st lvl) cv 4) (rem / 2) (lvl + 1) fuel'

def targetLvl (rem lvl fuel : Nat) : Nat :=
  match fuel with
  | 0 => lvl
  | fuel' + 1 =>
    if rem % 2 == 0 then lvl
    else targetLvl (rem / 2) (lvl + 1) fuel'

def mergeRoot {A : Type} (s : Ops A) (st : Nat → A) (cv : A) (rem lvl fuel : Nat) : A :=
  match fuel with
  | 0 => cv
  | fuel' + 1 =>
    if rem == 0 then cv
    else if rem % 2 == 0 then mergeRoot s st cv (rem / 2) (lvl + 1) fuel'
    else if rem == 1 then s.merge (st lvl) cv 12
    else mergeRoot s st (s.merge (st lvl) cv 4) (rem / 2) (lvl + 1) fuel'

def finishCarryMerge {A : Type} (s : Ops A) (st : Nat → A) (prev tcv : A) (rem lvl fuel : Nat) : A :=
  match fuel with
  | 0 => tcv
  | fuel' + 1 =>
    if rem % 2 == 0 then
      if rem == 0 then s.merge prev tcv 12
      else mergeRoot s st (s.merge prev tcv 4) (rem / 2) (lvl + 1) fuel'
    else
      finishCarryMerge s st (s.merge (st lvl) prev 4) tcv (rem / 2) (lvl + 1) fuel'

/-- Invariant for a binary-carry Merkle stack holding `m` completed subtrees of size `1024 * 2^base`. -/
def StackInv {A : Type} (s : Ops A) (base m : Nat) (slots : Nat → A) : Prop :=
  ∀ i, (m / 2 ^ i) % 2 = 1 →
    slots (base + i) =
      serial s (1024 * 2 ^ base * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (base + i)) false

private theorem shift_off (lvl q k : Nat) :
    1024 * 2 ^ lvl * (q * 2 ^ (k + 1)) = 1024 * 2 ^ (lvl + 1) * (q * 2 ^ k) := by
  have h1 : 2 ^ (lvl + 1) = 2 ^ lvl * 2 := Nat.pow_succ ..
  have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
  rw [h1, h2]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_left_comm q 2 (2 ^ k)]

private theorem mul_even_half {lvl m : Nat} (hpar : m % 2 = 0) :
    1024 * 2 ^ (lvl + 1) * (m / 2) = 1024 * 2 ^ lvl * m := by
  have hm : 2 * (m / 2) = m := by omega
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, hm, ← Nat.mul_assoc]

private theorem mul_odd_half {lvl m : Nat} (hodd : m % 2 = 1) :
    1024 * 2 ^ (lvl + 1) * (m / 2) = 1024 * 2 ^ lvl * (m - 1) := by
  have hm : 2 * (m / 2) = m - 1 := by omega
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, hm, ← Nat.mul_assoc]

private theorem mul_odd_half_add {lvl m : Nat} (hodd : m % 2 = 1) :
    1024 * 2 ^ (lvl + 1) * (m / 2) + 1024 * 2 ^ lvl = 1024 * 2 ^ lvl * m := by
  rw [mul_odd_half hodd, ← Nat.mul_succ, show (m - 1).succ = m by omega]

private theorem mul_even_half_add {lvl m : Nat} (hpar : m % 2 = 0) :
    1024 * 2 ^ (lvl + 1) * (m / 2) + 1024 * 2 ^ lvl = 1024 * 2 ^ lvl * (m + 1) := by
  rw [mul_even_half hpar, ← Nat.mul_succ]

private theorem mul_odd_half_succ {lvl m : Nat} (hodd : m % 2 = 1) :
    1024 * 2 ^ (lvl + 1) * (m / 2 + 1) = 1024 * 2 ^ lvl * (m + 1) := by
  have hm : 2 * (m / 2 + 1) = m + 1 := by omega
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, hm, ← Nat.mul_assoc]

private theorem shift_inv {A : Type} {s : Ops A} {slots : Nat → A} {lvl m : Nat}
    (hinv : ∀ i, (m / 2 ^ i) % 2 = 1 →
      slots (lvl + i) =
        serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) :
    ∀ i, ((m / 2) / 2 ^ i) % 2 = 1 →
      slots (lvl + 1 + i) =
        serial s (1024 * 2 ^ (lvl + 1) * (((m / 2) / 2 ^ (i + 1)) * 2 ^ (i + 1)))
          (1024 * 2 ^ (lvl + 1 + i)) false := by
  intro i hi
  have h1 : (m / 2) / 2 ^ i = m / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
  have h2 : (m / 2) / 2 ^ (i + 1) = m / 2 ^ (i + 2) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  rw [h1] at hi
  have hstep := hinv (i + 1) hi
  rw [h2]
  have hidx : lvl + (i + 1) = lvl + 1 + i := by omega
  rw [hidx, shift_off lvl (m / 2 ^ (i + 2)) (i + 1)] at hstep
  exact hstep

private theorem carry_preserves_top {A : Type} (s : Ops A) (slots : Nat → A) :
    ∀ fuel lvl m base (cv : A),
      base ≤ lvl →
      m + 1 < 2 ^ fuel →
      (∀ i, (m / 2 ^ i) % 2 = 1 →
        slots (lvl + i) =
          serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) →
      cv = serial s (1024 * 2 ^ lvl * m) (1024 * 2 ^ lvl) false →
      let t := targetLvl m lvl fuel
      let c := carryWalk s slots cv m lvl fuel
      lvl ≤ t ∧ t < lvl + fuel ∧
      (∀ i, ((m + 1) / 2 ^ i) % 2 = 1 →
        (if lvl + i = t then c else slots (lvl + i)) =
          serial s (1024 * 2 ^ lvl * (((m + 1) / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl m _ _ _ hm
    simp only [Nat.pow_zero] at hm; omega
  | succ fuel' ih =>
    intro lvl m base cv hbl hm hinv hcv
    by_cases hpar : m % 2 = 0
    · have hev : (m % 2 == 0) = true := by simp [hpar]
      simp only [targetLvl, carryWalk, hev, ↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, ?_⟩
      intro i hbit
      cases i with
      | zero =>
        simp only [Nat.add_zero, ↓reduceIte]
        have hq : (m + 1) / 2 = m / 2 := by omega
        have hm2 : (m / 2) * 2 = m := by omega
        rw [hq, hm2, hcv]
      | succ j =>
        have hne : lvl + (j + 1) ≠ lvl := by omega
        simp only [hne, ↓reduceIte]
        have hq1 : (m + 1) / 2 ^ (j + 1) = m / 2 ^ (j + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          rw [show (m + 1) / 2 = m / 2 by omega]
        have hq2 : (m + 1) / 2 ^ (j + 2) = m / 2 ^ (j + 2) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          rw [show (m + 1) / 2 = m / 2 by omega]
        rw [hq1] at hbit
        rw [hq2]
        exact hinv (j + 1) hbit
    · have hodd : m % 2 = 1 := by omega
      have hev : (m % 2 == 0) = false := by simp [hodd]
      simp only [targetLvl, carryWalk, hev, Bool.false_eq_true, ↓reduceIte]
      have hslot0 : slots lvl = serial s (1024 * 2 ^ lvl * (m - 1)) (1024 * 2 ^ lvl) false := by
        have h0 := hinv 0 (by simpa using hodd)
        simp only [Nat.add_zero] at h0
        have : (m / 2) * 2 = m - 1 := by omega
        rwa [this] at h0
      have hmerge : s.merge (slots lvl) cv 4 =
          serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ (lvl + 1)) false := by
        rw [serial_pow2, Ops.parent, rootFlag, mul_odd_half_add hodd, mul_odd_half hodd, ← hslot0, ← hcv]
        rfl
      have hm' : m / 2 + 1 < 2 ^ fuel' := by
        rw [Nat.pow_succ] at hm; omega
      obtain ⟨htlo, hthi, hpost⟩ := ih (lvl + 1) (m / 2) base (s.merge (slots lvl) cv 4)
        (by omega) hm' (shift_inv hinv) hmerge
      refine ⟨by omega, by omega, ?_⟩
      intro i hbit
      cases i with
      | zero =>
        have : (m + 1) % 2 = 0 := by omega
        simp [this] at hbit
      | succ j =>
        have hm1 : (m + 1) / 2 = m / 2 + 1 := by omega
        have hq1 : (m + 1) / 2 ^ (j + 1) = (m / 2 + 1) / 2 ^ j := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hm1]
        have hq2 : (m + 1) / 2 ^ (j + 2) = (m / 2 + 1) / 2 ^ (j + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hm1]
        rw [hq1] at hbit
        have hp := hpost j hbit
        have hidx : lvl + (j + 1) = lvl + 1 + j := by omega
        rw [hidx, hq2, shift_off lvl ((m / 2 + 1) / 2 ^ (j + 1)) (j + 1)]
        exact hp

/-- `mergeRoot` merges any right-hand subtree `cv` (spanning `r` bytes with `1 ≤ r ≤ 1024 * 2^lvl`)
at offset `1024 * 2^lvl * m` with the active slots of `m ≥ 1`, producing `serial s 0 (1024 * 2^lvl * m + r) true`. -/
theorem mergeRoot_eq_serial {A : Type} (s : Ops A) (slots : Nat → A) :
    ∀ fuel lvl m r (cv : A),
      1 ≤ m → m < 2 ^ fuel →
      1 ≤ r → r ≤ 1024 * 2 ^ lvl →
      (∀ i, (m / 2 ^ i) % 2 = 1 →
        slots (lvl + i) =
          serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) →
      cv = serial s (1024 * 2 ^ lvl * m) r false →
      mergeRoot s slots cv m lvl fuel = serial s 0 (1024 * 2 ^ lvl * m + r) true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl m _ _ hm1 hm2
    simp only [Nat.pow_zero] at hm2; omega
  | succ fuel' ih =>
    intro lvl m r cv hm1 hm2 hr1 hr2 hinv hcv
    have hm0 : (m == 0) = false := by simp [show m ≠ 0 by omega]
    by_cases hpar : m % 2 = 0
    · have hev : (m % 2 == 0) = true := by simp [hpar]
      simp only [mergeRoot, hm0, Bool.false_eq_true, ↓reduceIte, hev]
      have hm1' : 1 ≤ m / 2 := by omega
      have hm2' : m / 2 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm2; omega
      have hr2' : r ≤ 1024 * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; omega
      have hmul := mul_even_half (lvl := lvl) hpar
      have := ih (lvl + 1) (m / 2) r cv hm1' hm2' hr1 hr2' (shift_inv hinv) (hmul.symm ▸ hcv)
      rwa [hmul] at this
    · have hodd : m % 2 = 1 := by omega
      have hev : (m % 2 == 0) = false := by simp [hodd]
      have hslot0 : slots lvl = serial s (1024 * 2 ^ lvl * (m - 1)) (1024 * 2 ^ lvl) false := by
        have h0 := hinv 0 (by simpa using hodd)
        simp only [Nat.add_zero] at h0
        have : (m / 2) * 2 = m - 1 := by omega
        rwa [this] at h0
      by_cases hone : m = 1
      · subst hone
        simp only [mergeRoot, hm0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [Nat.mul_one] at hcv ⊢
        simp only [Nat.sub_self, Nat.mul_zero] at hslot0
        rw [serial_pow_add s 0 lvl r true hr1 hr2, Nat.zero_add, Ops.parent, rootFlag, ← hslot0, ← hcv]
        rfl
      · have honeB : (m == 1) = false := by simp [hone]
        simp only [mergeRoot, hm0, hev, honeB, Bool.false_eq_true, ↓reduceIte]
        have hm1' : 1 ≤ m / 2 := by omega
        have hm2' : m / 2 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm2; omega
        have hnewcv : s.merge (slots lvl) cv 4 =
            serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ lvl + r) false := by
          rw [serial_pow_add s _ lvl r false hr1 hr2, Ops.parent, rootFlag,
              mul_odd_half_add hodd, mul_odd_half hodd, ← hslot0, ← hcv]
          rfl
        have hr2' : 1024 * 2 ^ lvl + r ≤ 1024 * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; omega
        have hres := ih (lvl + 1) (m / 2) (1024 * 2 ^ lvl + r) (s.merge (slots lvl) cv 4)
          hm1' hm2' (by omega) hr2' (shift_inv hinv) hnewcv
        have htot : 1024 * 2 ^ (lvl + 1) * (m / 2) + (1024 * 2 ^ lvl + r) = 1024 * 2 ^ lvl * m + r := by
          rw [← Nat.add_assoc, mul_odd_half_add hodd]
        rwa [htot] at hres

/-- `finishCarryMerge` merges `prev` (the `m`-th subtree of size `1024 * 2^lvl`, `m ≥ 0`) with the
active slots of `m`, and then merges the right tail `tcv` (length `1 ≤ r ≤ 1024 * 2^lvl`) into the
final BLAKE3 root `serial s 0 (1024 * 2^lvl * (m + 1) + r) true`! -/
theorem finishCarryMerge_eq_serial {A : Type} (s : Ops A) (slots : Nat → A) :
    ∀ fuel lvl m r (prev tcv : A),
      m + 1 < 2 ^ fuel →
      1 ≤ r → r ≤ 1024 * 2 ^ lvl →
      (∀ i, (m / 2 ^ i) % 2 = 1 →
        slots (lvl + i) =
          serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) →
      prev = serial s (1024 * 2 ^ lvl * m) (1024 * 2 ^ lvl) false →
      tcv = serial s (1024 * 2 ^ lvl * (m + 1)) r false →
      finishCarryMerge s slots prev tcv m lvl fuel =
        serial s 0 (1024 * 2 ^ lvl * (m + 1) + r) true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl m _ _ _ hm
    simp only [Nat.pow_zero] at hm; omega
  | succ fuel' ih =>
    intro lvl m r prev tcv hm hr1 hr2 hinv hprev htcv
    by_cases hpar : m % 2 = 0
    · have hev : (m % 2 == 0) = true := by simp [hpar]
      simp only [finishCarryMerge, hev, ↓reduceIte]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hprev htcv ⊢
        rw [serial_pow_add s 0 lvl r true hr1 hr2, Nat.zero_add, Ops.parent, rootFlag, ← hprev, ← htcv]
        rfl
      · have hm0B : (m == 0) = false := by simp [hm0]
        simp only [hm0B, Bool.false_eq_true, ↓reduceIte]
        have hpair : s.merge prev tcv 4 =
            serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ lvl + r) false := by
          rw [serial_pow_add s _ lvl r false hr1 hr2, Ops.parent, rootFlag,
              mul_even_half_add hpar, mul_even_half hpar, ← hprev, ← htcv]
          rfl
        have hm1' : 1 ≤ m / 2 := by omega
        have hm2' : m / 2 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm; omega
        have hr2' : 1024 * 2 ^ lvl + r ≤ 1024 * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; omega
        have hres := mergeRoot_eq_serial s slots fuel' (lvl + 1) (m / 2) (1024 * 2 ^ lvl + r)
          (s.merge prev tcv 4) hm1' hm2' (by omega) hr2' (shift_inv hinv) hpair
        have htot : 1024 * 2 ^ (lvl + 1) * (m / 2) + (1024 * 2 ^ lvl + r) = 1024 * 2 ^ lvl * (m + 1) + r := by
          rw [← Nat.add_assoc, mul_even_half_add hpar]
        rwa [htot] at hres
    · have hodd : m % 2 = 1 := by omega
      have hev : (m % 2 == 0) = false := by simp [hodd]
      simp only [finishCarryMerge, hev, Bool.false_eq_true, ↓reduceIte]
      have hslot0 : slots lvl = serial s (1024 * 2 ^ lvl * (m - 1)) (1024 * 2 ^ lvl) false := by
        have h0 := hinv 0 (by simpa using hodd)
        simp only [Nat.add_zero] at h0
        have : (m / 2) * 2 = m - 1 := by omega
        rwa [this] at h0
      have hmerge : s.merge (slots lvl) prev 4 =
          serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ (lvl + 1)) false := by
        rw [serial_pow2, Ops.parent, rootFlag, mul_odd_half_add hodd, mul_odd_half hodd, ← hslot0, ← hprev]
        rfl
      have hm' : m / 2 + 1 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm; omega
      have htcv' : tcv = serial s (1024 * 2 ^ (lvl + 1) * (m / 2 + 1)) r false := by
        rw [mul_odd_half_succ hodd]; exact htcv
      have hres := ih (lvl + 1) (m / 2) r (s.merge (slots lvl) prev 4) tcv
        hm' hr1 (by rw [Nat.pow_succ]; omega) (shift_inv hinv) hmerge htcv'
      have htot : 1024 * 2 ^ (lvl + 1) * (m / 2 + 1) + r = 1024 * 2 ^ lvl * (m + 1) + r := by
        rw [mul_odd_half_succ hodd]
      rwa [htot] at hres

/-- Complete invariant for `state128` after `k` blocks of 128 KiB (`0 ≤ k < 2^47`). -/
def State128Inv {A : Type} (s : Ops A) (k : Nat) (st : StreamState A) : Prop :=
  k = 0 ∨
  (1 ≤ k ∧
    StackInv s 7 (k - 1) st.slots ∧
    st.left64 = serial s (131072 * (k - 1)) 65536 false ∧
    st.right64 = serial s (131072 * (k - 1) + 65536) 65536 false)

def stepState128 {A : Type} (s : Ops A) (clr : A) (st : StreamState A) (k : Nat) (l64 r64 : A) : StreamState A :=
  if k = 0 then
    { slots := fun _ => clr, left64 := l64, right64 := r64 }
  else
    let prev := s.merge st.left64 st.right64 4
    let c := carryWalk s st.slots prev (k - 1) 7 47
    let t := targetLvl (k - 1) 7 47
    { slots := fun lvl => if lvl = t then c else if lvl < t then clr else st.slots lvl,
      left64 := l64,
      right64 := r64 }

theorem stepState128_inv {A : Type} (s : Ops A) (clr : A) (st : StreamState A) (k : Nat) (l64 r64 : A)
    (hk : k < 2 ^ 47)
    (hinv : State128Inv s k st)
    (hl : l64 = serial s (131072 * k) 65536 false)
    (hr : r64 = serial s (131072 * k + 65536) 65536 false) :
    State128Inv s (k + 1) (stepState128 s clr st k l64 r64) := by
  right
  by_cases hk0 : k = 0
  · subst hk0
    simp only [stepState128, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨by omega, ?_, hl, hr⟩
    intro i hi; simp at hi
  · have hprev_inv : StackInv s 7 (k - 1) st.slots ∧
        st.left64 = serial s (131072 * (k - 1)) 65536 false ∧
        st.right64 = serial s (131072 * (k - 1) + 65536) 65536 false := by
      rcases hinv with rfl | ⟨_, h1, h2, h3⟩
      · exact absurd rfl hk0
      · exact ⟨h1, h2, h3⟩
    have hprev_eq : s.merge st.left64 st.right64 4 =
        serial s (1024 * 2 ^ 7 * (k - 1)) (1024 * 2 ^ 7) false := by
      have hsp := serial_pow2 s (131072 * (k - 1)) 6 false
      simp only [Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsp
      have h1 : 1024 * 2 ^ 7 = 131072 := by decide
      have h2 : 1024 * 2 ^ 6 = 65536 := by decide
      rw [h1, h2] at hsp
      rw [h1, hsp, hprev_inv.2.1, hprev_inv.2.2]
    have hcar := carry_preserves_top s st.slots 47 7 (k - 1) 7
      (s.merge st.left64 st.right64 4) (Nat.le_refl _) (by omega) hprev_inv.1 hprev_eq
    simp only [stepState128, hk0, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨by omega, ?_, hl, hr⟩
    intro i hi
    have hkm : k - 1 + 1 = k := by omega
    rw [← hkm] at hi ⊢
    have hp := hcar.2.2 i hi
    have hge_t : targetLvl (k - 1) 7 47 ≤ 7 + i := by
      have aux : ∀ fuel lvl m j,
          ((m + 1) / 2 ^ j) % 2 = 1 →
          m + 1 < 2 ^ fuel →
          targetLvl m lvl fuel ≤ lvl + j := by
        intro fuel
        induction fuel with
        | zero => intro lvl m _ _ hm; simp only [Nat.pow_zero] at hm; omega
        | succ f ihf =>
          intro lvl m j hbi hm
          by_cases hp0 : m % 2 = 0
          · simp [targetLvl, hp0]
          · have ho : m % 2 = 1 := by omega
            have hf : (m % 2 == 0) = false := by simp [ho]
            simp only [targetLvl, hf, Bool.false_eq_true, ↓reduceIte]
            cases j with
            | zero =>
              have : (m + 1) % 2 = 0 := by omega
              simp [this] at hbi
            | succ j' =>
              have hq : (m + 1) / 2 ^ (j' + 1) = (m / 2 + 1) / 2 ^ j' := by
                rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (m + 1) / 2 = m / 2 + 1 by omega]
              rw [hq] at hbi
              have := ihf (lvl + 1) (m / 2) j' hbi (by rw [Nat.pow_succ] at hm; omega)
              omega
      exact aux 47 7 (k - 1) i hi (by omega)
    simp only [Nat.add_sub_cancel]
    by_cases heq : 7 + i = targetLvl (k - 1) 7 47
    · simp only [heq, ↓reduceIte] at hp ⊢; exact hp
    · have hnotlt : ¬ 7 + i < targetLvl (k - 1) 7 47 := by omega
      simp only [heq, ↓reduceIte] at hp
      simp only [heq, hnotlt, ↓reduceIte]
      exact hp

def finishState128 {A : Type} (s : Ops A) (st : StreamState A) (k tailLen : Nat) (tailCv : A) : A :=
  if k = 0 then tailCv
  else if tailLen = 0 then
    if k = 1 then s.merge st.left64 st.right64 12
    else mergeRoot s st.slots (s.merge st.left64 st.right64 4) (k - 1) 7 47
  else
    finishCarryMerge s st.slots (s.merge st.left64 st.right64 4) tailCv (k - 1) 7 47

theorem finishState128_eq_serial {A : Type} (s : Ops A) (st : StreamState A) (k tailLen : Nat) (tailCv : A)
    (hk : k < 2 ^ 47) (htl : tailLen < 131072)
    (hinv : State128Inv s k st)
    (htail : (k = 0 → tailCv = serial s 0 tailLen true) ∧
             (k ≠ 0 → 1 ≤ tailLen → tailCv = serial s (131072 * k) tailLen false)) :
    finishState128 s st k tailLen tailCv = serial s 0 (131072 * k + tailLen) true := by
  unfold finishState128
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add]
    exact htail.1 rfl
  · simp only [hk0, ↓reduceIte]
    have hst : 1 ≤ k ∧ StackInv s 7 (k - 1) st.slots ∧
        st.left64 = serial s (131072 * (k - 1)) 65536 false ∧
        st.right64 = serial s (131072 * (k - 1) + 65536) 65536 false := by
      rcases hinv with rfl | h; exact absurd rfl hk0; exact h
    by_cases htl0 : tailLen = 0
    · subst htl0
      simp only [↓reduceIte, Nat.add_zero]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [↓reduceIte, Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hst ⊢
        have hsp := serial_pow2 s 0 6 true
        simp only [Ops.parent, rootFlag, ↓reduceIte, Nat.zero_add] at hsp
        have h1 : 1024 * 2 ^ 7 = 131072 := by decide
        have h2 : 1024 * 2 ^ 6 = 65536 := by decide
        rw [h1, h2] at hsp
        rw [hsp, hst.2.2.1, hst.2.2.2]
      · simp only [hk1, ↓reduceIte]
        have hprev : s.merge st.left64 st.right64 4 =
            serial s (1024 * 2 ^ 7 * (k - 1)) 131072 false := by
          have hsp := serial_pow2 s (131072 * (k - 1)) 6 false
          simp only [Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsp
          have h1 : 1024 * 2 ^ 7 = 131072 := by decide
          have h2 : 1024 * 2 ^ 6 = 65536 := by decide
          rw [h1, h2] at hsp
          rw [h1, hsp, hst.2.2.1, hst.2.2.2]
        have hres := mergeRoot_eq_serial s st.slots 47 7 (k - 1) 131072
          (s.merge st.left64 st.right64 4) (by omega) (by omega) (by omega) (by decide) hst.2.1 hprev
        have htot : 1024 * 2 ^ 7 * (k - 1) + 131072 = 131072 * k := by
          have : 1024 * 2 ^ 7 = 131072 := by decide
          omega
        rwa [htot] at hres
    · simp only [htl0, ↓reduceIte]
      have hprev : s.merge st.left64 st.right64 4 =
          serial s (1024 * 2 ^ 7 * (k - 1)) (1024 * 2 ^ 7) false := by
        have hsp := serial_pow2 s (131072 * (k - 1)) 6 false
        simp only [Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsp
        have h1 : 1024 * 2 ^ 7 = 131072 := by decide
        have h2 : 1024 * 2 ^ 6 = 65536 := by decide
        rw [h1, h2] at hsp
        rw [h1, hsp, hst.2.2.1, hst.2.2.2]
      have hkm : k - 1 + 1 = k := by omega
      have htc : tailCv = serial s (1024 * 2 ^ 7 * (k - 1 + 1)) tailLen false := by
        rw [hkm, show 1024 * 2 ^ 7 = 131072 by decide]
        exact htail.2 hk0 (by omega)
      have hres := finishCarryMerge_eq_serial s st.slots 47 7 (k - 1) tailLen
        (s.merge st.left64 st.right64 4) tailCv (by omega) (by omega) (by omega) hst.2.1 hprev htc
      have htot : 1024 * 2 ^ 7 * (k - 1 + 1) + tailLen = 131072 * k + tailLen := by
        rw [hkm, show 1024 * 2 ^ 7 = 131072 by decide]
      rwa [htot] at hres

end FastBlakeModel
