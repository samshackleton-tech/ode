import Slices
import Blake3
/-!
# BLAKE3, written twice

`fn_verify` finds a contract's hash with the BLAKE3 that its specification defines, on lists of bytes. `proof-core/Blake3.lean` defines BLAKE3 for `accord-verify-lean`, on arrays of words of 32 bits. For texts of at most 1 MiB they are the same function.
-/

namespace OdeVerify

open b3_slice Ode.Blake3

/-! ## Numbers and words -/


/-- The lowest n bits go to the top. -/
theorem or_is {v n m : Nat} (h : n + m = 32) (hv : v < 2 ^ 32) : v >>> n ||| v <<< m % 2 ^ 32 = v / 2 ^ n + v % 2 ^ n * 2 ^ m := by
  have lt : v / 2 ^ n < 2 ^ m := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add, Nat.add_comm m n, h]; exact hv
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← h, Nat.pow_add, Nat.mul_mod_mul_right, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lt, Nat.shiftLeft_eq, Nat.add_comm]

theorem rotr16_is (x : UInt32) : (Ode.Blake3.rotr x 16).toNat = b3_rotr16 x.toNat := by
  unfold Ode.Blake3.rotr b3_rotr16
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]; exact or_is (n := 16) (m := 16) rfl x.toNat_lt
theorem rotr12_is (x : UInt32) : (Ode.Blake3.rotr x 12).toNat = b3_rotr12 x.toNat := by
  unfold Ode.Blake3.rotr b3_rotr12
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]; exact or_is (n := 12) (m := 20) rfl x.toNat_lt
theorem rotr8_is (x : UInt32) : (Ode.Blake3.rotr x 8).toNat = b3_rotr8 x.toNat := by
  unfold Ode.Blake3.rotr b3_rotr8
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]; exact or_is (n := 8) (m := 24) rfl x.toNat_lt
theorem rotr7_is (x : UInt32) : (Ode.Blake3.rotr x 7).toNat = b3_rotr7 x.toNat := by
  unfold Ode.Blake3.rotr b3_rotr7
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]; exact or_is (n := 7) (m := 25) rfl x.toNat_lt
theorem add_is (x y : UInt32) : (x + y).toNat = b3_add32 x.toNat y.toNat := UInt32.toNat_add x y

/-! ## The mixing function -/

/-- What becomes of the four words that are mixed: of the first (0), the second (1), the third (2) or the fourth. -/
def mixed (a b c d x y : UInt32) (which : Nat) : UInt32 :=
  let a1 := a + b + x
  let d1 := Ode.Blake3.rotr (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := Ode.Blake3.rotr (b ^^^ c1) 12
  let a2 := a1 + b1 + y
  let d2 := Ode.Blake3.rotr (d1 ^^^ a2) 8
  let c2 := c1 + d2
  if which = 0 then a2 else if which = 1 then Ode.Blake3.rotr (b1 ^^^ c2) 7 else if which = 2 then c2 else d2

theorem mixed_is (a b c d x y : UInt32) (which : Nat) : (mixed a b c d x y which).toNat = b3_g_word a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat which := by
  unfold mixed b3_g_word
  simp only [← add_is, ← UInt32.toNat_xor, ← rotr16_is, ← rotr12_is, ← rotr8_is, ← rotr7_is]
  repeat' split
  all_goals rfl

theorem get_set (v : Array UInt32) (i j : Nat) (x : UInt32) (h : i < v.size) : (v.set! i x)[j]! = if i = j then x else v[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split
  · simp [*]
  · rfl

theorem mix_is {v : Array UInt32} {a b c d : Nat} (x y : UInt32) (n : v.size = 16) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) (j : Nat) :
    (mix v a b c d x y)[j]! = if d = j then mixed v[a]! v[b]! v[c]! v[d]! x y 3 else if c = j then mixed v[a]! v[b]! v[c]! v[d]! x y 2 else if b = j then mixed v[a]! v[b]! v[c]! v[d]! x y 1 else if a = j then mixed v[a]! v[b]! v[c]! v[d]! x y 0 else v[j]! := by
  unfold mix
  dsimp only
  rw [get_set _ _ _ _ (by simp [n]; omega), get_set _ _ _ _ (by simp [n]; omega), get_set _ _ _ _ (by simp [n]; omega), get_set _ _ _ _ (by omega)]
  unfold mixed; simp
theorem mix_size (v : Array UInt32) (a b c d : Nat) (x y : UInt32) : (mix v a b c d x y).size = v.size := by unfold mix; simp

/-! ## A round -/

/-- The first half of a round: down each column. -/
def columns (v m : Array UInt32) : Array UInt32 := mix (mix (mix (mix v 0 4 8 12 m[0]! m[1]!) 1 5 9 13 m[2]! m[3]!) 2 6 10 14 m[4]! m[5]!) 3 7 11 15 m[6]! m[7]!
/-- The second: down each diagonal. -/
def diagonals (v m : Array UInt32) : Array UInt32 := mix (mix (mix (mix v 0 5 10 15 m[8]! m[9]!) 1 6 11 12 m[10]! m[11]!) 2 7 8 13 m[12]! m[13]!) 3 4 9 14 m[14]! m[15]!
theorem round_is (v m : Array UInt32) : round v m = diagonals (columns v m) m := rfl

theorem columns_size (v m : Array UInt32) : (columns v m).size = v.size := by unfold columns; simp only [mix_size]
theorem diagonals_size (v m : Array UInt32) : (diagonals v m).size = v.size := by unfold diagonals; simp only [mix_size]

/-- `mix`, on words that are given by their numbers. -/
def mixAt (F : Nat → UInt32) (a b c d : Nat) (x y : UInt32) (j : Nat) : UInt32 :=
  if d = j then mixed (F a) (F b) (F c) (F d) x y 3 else if c = j then mixed (F a) (F b) (F c) (F d) x y 2 else if b = j then mixed (F a) (F b) (F c) (F d) x y 1 else if a = j then mixed (F a) (F b) (F c) (F d) x y 0 else F j
theorem mix_at {v : Array UInt32} {F : Nat → UInt32} (h : ∀ j, v[j]! = F j) {a b c d : Nat} (x y : UInt32) (n : v.size = 16) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) (j : Nat) : (mix v a b c d x y)[j]! = mixAt F a b c d x y j := by
  rw [mix_is x y n ha hb hc hd]; unfold mixAt; simp only [h]

theorem columns_is {v m : Array UInt32} (n : v.size = 16) : ∀ j, j < 16 → (columns v m)[j]! = mixed v[j % 4]! v[j % 4 + 4]! v[j % 4 + 8]! v[j % 4 + 12]! m[2 * (j % 4)]! m[2 * (j % 4) + 1]! (j / 4) := by
  have s1 := mix_at (v := v) (F := fun j => (v[j]! : UInt32)) (fun _ => rfl) (a := 0) (b := 4) (c := 8) (d := 12) m[0]! m[1]! n (by decide) (by decide) (by decide) (by decide)
  have s2 := mix_at s1 (a := 1) (b := 5) (c := 9) (d := 13) m[2]! m[3]! (by simp only [mix_size]; exact n) (by decide) (by decide) (by decide) (by decide)
  have s3 := mix_at s2 (a := 2) (b := 6) (c := 10) (d := 14) m[4]! m[5]! (by simp only [mix_size]; exact n) (by decide) (by decide) (by decide) (by decide)
  have s4 := mix_at s3 (a := 3) (b := 7) (c := 11) (d := 15) m[6]! m[7]! (by simp only [mix_size]; exact n) (by decide) (by decide) (by decide) (by decide)
  intro j hj
  unfold columns
  rw [s4]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem diagonals_is {v m : Array UInt32} (n : v.size = 16) : ∀ j, j < 16 → (diagonals v m)[j]! =
    mixed v[(j % 4 + 4 - j / 4) % 4]! v[4 + ((j % 4 + 4 - j / 4) % 4 + 1) % 4]! v[8 + ((j % 4 + 4 - j / 4) % 4 + 2) % 4]! v[12 + ((j % 4 + 4 - j / 4) % 4 + 3) % 4]! m[8 + 2 * ((j % 4 + 4 - j / 4) % 4)]! m[8 + 2 * ((j % 4 + 4 - j / 4) % 4) + 1]! (j / 4) := by
  have s1 := mix_at (v := v) (F := fun j => (v[j]! : UInt32)) (fun _ => rfl) (a := 0) (b := 5) (c := 10) (d := 15) m[8]! m[9]! n (by decide) (by decide) (by decide) (by decide)
  have s2 := mix_at s1 (a := 1) (b := 6) (c := 11) (d := 12) m[10]! m[11]! (by simp only [mix_size]; exact n) (by decide) (by decide) (by decide) (by decide)
  have s3 := mix_at s2 (a := 2) (b := 7) (c := 8) (d := 13) m[12]! m[13]! (by simp only [mix_size]; exact n) (by decide) (by decide) (by decide) (by decide)
  have s4 := mix_at s3 (a := 3) (b := 4) (c := 9) (d := 14) m[14]! m[15]! (by simp only [mix_size]; exact n) (by decide) (by decide) (by decide) (by decide)
  intro j hj
  unfold diagonals
  rw [s4]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Bytes and words -/

/-- The bytes l are the n words of a, the lowest byte of each first. -/
structure AsWords (l : List Nat) (a : Array UInt32) (n : Nat) : Prop where
  size : a.size = n
  bytes : ∀ j, l.getD j 0 < 256
  words : ∀ i, i < n → elf.rd_u32 l (4 * i) = (a[i]!).toNat

theorem byte_lt (w k : Nat) : b3_byte_of_u32 w k < 256 := by
  unfold b3_byte_of_u32
  repeat' split
  all_goals exact Nat.mod_lt _ (by decide)
/-- Bytes that are made of words. -/
theorem rd_words {n : Nat} {f w : Nat → Nat} (hf : ∀ j, f j = b3_byte_of_u32 (w (j / 4)) (j % 4)) {i : Nat} (hi : i < n) (hw : w i < 4294967296) : elf.rd_u32 ((List.range (4 * n)).map f) (4 * i) = w i := by
  simp only [elf.rd_u32, InLean.readLE_4, InLean.readLE_2]
  rw [get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega), hf, hf, hf, hf]
  rw [show 4 * i / 4 = i by omega, show (4 * i + 1) / 4 = i by omega, show (4 * i + 2) / 4 = i by omega, show (4 * i + 2 + 1) / 4 = i by omega, show 4 * i % 4 = 0 by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 2) % 4 = 2 by omega,
    show (4 * i + 2 + 1) % 4 = 3 by omega]
  unfold b3_byte_of_u32
  simp only [ite_true, Nat.one_ne_zero, ite_false, Nat.reduceEqDiff]
  omega
theorem get_lt {n : Nat} {f : Nat → Nat} (h : ∀ j, f j < 256) (j : Nat) : ((List.range n).map f).getD j 0 < 256 := by
  by_cases c : j < n
  · rw [get_map _ _ c]; exact h j
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_map]; omega)]; decide

section
variable {st ms : List Nat} {v m : Array UInt32}

theorem columns_same (S : AsWords st v 16) (M : AsWords ms m 16) : AsWords (b3_col_bytes st ms) (columns v m) 16 := by
  refine ⟨(columns_size v m).trans S.size, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_col_bytes; exact get_lt (fun j => byte_lt _ _) j
  · have e : b3_col_word st ms (i % 4) (i / 4) = ((columns v m)[i]!).toNat := by
      unfold b3_col_word
      rw [columns_is S.size i hi, mixed_is, S.words _ (by omega), S.words _ (by omega), S.words _ (by omega), S.words _ (by omega), show 8 * (i % 4) = 4 * (2 * (i % 4)) by omega, show 4 * (2 * (i % 4)) + 4 = 4 * (2 * (i % 4) + 1) by omega, M.words _ (by omega), M.words _ (by omega)]
    rw [← e]
    unfold b3_col_bytes
    exact rd_words (n := 16) (w := fun i => b3_col_word st ms (i % 4) (i / 4)) (fun j => rfl) hi (by rw [e]; exact UInt32.toNat_lt _)

theorem diagonals_same (S : AsWords st v 16) (M : AsWords ms m 16) : AsWords (b3_diag_bytes st ms) (diagonals v m) 16 := by
  refine ⟨(diagonals_size v m).trans S.size, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_diag_bytes; exact get_lt (fun j => byte_lt _ _) j
  · have e : b3_diag_word st ms i = ((diagonals v m)[i]!).toNat := by
      unfold b3_diag_word
      dsimp only
      rw [diagonals_is S.size i hi, mixed_is, S.words _ (by omega), S.words _ (by omega), S.words _ (by omega), S.words _ (by omega), show 32 + 8 * ((i % 4 + 4 - i / 4) % 4) = 4 * (8 + 2 * ((i % 4 + 4 - i / 4) % 4)) by omega,
        show 4 * (8 + 2 * ((i % 4 + 4 - i / 4) % 4)) + 4 = 4 * (8 + 2 * ((i % 4 + 4 - i / 4) % 4) + 1) by omega, M.words _ (by omega), M.words _ (by omega)]
    rw [← e]
    unfold b3_diag_bytes
    exact rd_words (n := 16) (w := fun i => b3_diag_word st ms i) (fun j => rfl) hi (by rw [e]; exact UInt32.toNat_lt _)

theorem round_same (S : AsWords st v 16) (M : AsWords ms m 16) : AsWords (b3_round_bytes st ms) (round v m) 16 := by rw [round_is]; exact diagonals_same (columns_same S M) M

/-- The words of the message in the next round's order. -/
def next (m : Array UInt32) : Array UInt32 := Ode.Blake3.order.map fun i => m[i]!
theorem order_is : ∀ i, i < 16 → Ode.Blake3.order[i]! = b3_perm_idx i ∧ b3_perm_idx i < 16 := by decide
theorem next_same (M : AsWords ms m 16) : AsWords (b3_perm_bytes ms) (next m) 16 := by
  refine ⟨by unfold next; rw [Array.size_map]; rfl, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_perm_bytes; exact get_lt (fun j => M.bytes _) j
  · have to := order_is i hi
    have lt := to.2
    have e : (next m)[i]! = m[b3_perm_idx i]! := by
      have h : i < Ode.Blake3.order.size := hi
      unfold next
      rw [getElem!_pos _ i (by rw [Array.size_map]; exact h), Array.getElem_map, ← to.1, getElem!_pos Ode.Blake3.order i h]
    rw [e, ← M.words _ lt]
    simp only [b3_perm_bytes, elf.rd_u32, InLean.readLE_4, InLean.readLE_2]
    rw [get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega)]
    unfold b3_perm_byte
    rw [show 4 * i / 4 = i by omega, show (4 * i + 1) / 4 = i by omega, show (4 * i + 2) / 4 = i by omega, show (4 * i + 2 + 1) / 4 = i by omega, show 4 * i % 4 = 0 by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 2) % 4 = 2 by omega,
      show (4 * i + 2 + 1) % 4 = 3 by omega]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

/-- So many rounds. -/
def rounds : Nat → Array UInt32 × Array UInt32 → Array UInt32 × Array UInt32
  | 0, x => x
  | k + 1, x => rounds k (round x.1 x.2, next x.2)
theorem rounds_go (l : List Nat) : ∀ x, l.foldl (fun (x : Array UInt32 × Array UInt32) (_ : Nat) => (round x.1 x.2, next x.2)) x = rounds l.length x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => intro x; rw [List.foldl_cons, ih, List.length_cons, rounds]
theorem rounds_is (k : Nat) (x : Array UInt32 × Array UInt32) : (List.range k).foldl (fun (v, m) _ => (round v m, Ode.Blake3.order.map fun i => m[i]!)) x = rounds k x := by
  have e : (fun (x : Array UInt32 × Array UInt32) (_ : Nat) => match x with | (v, m) => (round v m, Ode.Blake3.order.map fun i => m[i]!)) = fun x _ => (round x.1 x.2, next x.2) := by funext ⟨v, m⟩ _; rfl
  rw [e, rounds_go, List.length_range]
theorem rounds_same (S : AsWords st v 16) (M : AsWords ms m 16) : AsWords (b3_rounds7 st ms) (rounds 7 (v, m)).1 16 := by
  have M1 := next_same M; have M2 := next_same M1; have M3 := next_same M2; have M4 := next_same M3; have M5 := next_same M4; have M6 := next_same M5
  have S1 := round_same S M; have S2 := round_same S1 M1; have S3 := round_same S2 M2; have S4 := round_same S3 M3; have S5 := round_same S4 M4; have S6 := round_same S5 M5
  unfold b3_rounds7
  dsimp only
  simp only [rounds]
  exact round_same S6 M6

/-! ## The compression function -/

theorem at_left (a b : Array UInt32) {i : Nat} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_append]; omega), getElem!_pos a i h, Array.getElem_append_left h]
theorem at_right (a b : Array UInt32) {i : Nat} (h : a.size ≤ i) : (a ++ b)[i]! = b[i - a.size]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append_right h]

theorem iv_is : ∀ i, i < 8 → (iv[i]!).toNat = b3_iv_word i := by decide
theorem iv_first : ∀ i, i < 4 → (iv.extract 0 4)[i]! = iv[i]! := by decide

/-- The state that the rounds start from. -/
def start (cv : Array UInt32) (counter len : Nat) (flags : UInt32) : Array UInt32 := cv ++ iv.extract 0 4 ++ #[UInt32.ofNat counter, UInt32.ofNat (counter / 4294967296), UInt32.ofNat len, flags]

theorem start_same {cs : List Nat} {cv : Array UInt32} (C : AsWords cs cv 8) (counter len : Nat) (flags : UInt32) : AsWords (b3_init_st_bytes cs counter len flags.toNat) (start cv counter len flags) 16 := by
  have s : (cv ++ iv.extract 0 4).size = 12 := by rw [Array.size_append, C.size]; rfl
  refine ⟨by unfold start; rw [Array.size_append, s]; rfl, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_init_st_bytes; exact get_lt (fun j => byte_lt _ _) j
  · have e : b3_init_st_word cs counter len flags.toNat i = ((start cv counter len flags)[i]!).toNat := by
      unfold b3_init_st_word start
      by_cases c : i < 8
      · rw [ite_eq_left c, at_left _ _ (by omega), at_left _ _ (by rw [C.size]; exact c), C.words i c]
      rw [ite_eq_right c]
      by_cases c' : i < 12
      · rw [ite_eq_left c', at_left _ _ (by omega), at_right _ _ (by rw [C.size]; omega), C.size, iv_first _ (by omega), iv_is _ (by omega)]
      rw [ite_eq_right c', at_right _ _ (by omega), s]
      obtain rfl | rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      · exact (UInt32.toNat_ofNat').symm
      · exact (UInt32.toNat_ofNat').symm
      · exact (UInt32.toNat_ofNat').symm
      · exact Nat.mod_eq_of_lt flags.toNat_lt
    rw [← e]
    unfold b3_init_st_bytes
    exact rd_words (n := 16) (w := fun i => b3_init_st_word cs counter len flags.toNat i) (fun j => rfl) hi (by rw [e]; exact UInt32.toNat_lt _)

/-- Xor goes byte by byte. -/
theorem xor_byte {a b c d : Nat} (ha : a < 256) (hb : b < 256) : (a + 256 * c) ^^^ (b + 256 * d) = (a ^^^ b) % 256 + 256 * (c ^^^ d) := by
  have h1 := Nat.xor_mod_two_pow (a := a + 256 * c) (b := b + 256 * d) (n := 8)
  have h2 := Nat.xor_div_two_pow (a := a + 256 * c) (b := b + 256 * d) (n := 8)
  have h3 := Nat.xor_mod_two_pow (a := a) (b := b) (n := 8)
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at h1 h2 h3
  rw [show (a + 256 * c) % 256 = a by omega, show (b + 256 * d) % 256 = b by omega] at h1
  rw [show (a + 256 * c) / 256 = c by omega, show (b + 256 * d) / 256 = d by omega] at h2
  rw [show a % 256 = a by omega, show b % 256 = b by omega] at h3
  omega
theorem xor_word {a0 a1 a2 a3 b0 b1 b2 b3 : Nat} (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (_ : a3 < 256) (k0 : b0 < 256) (k1 : b1 < 256) (k2 : b2 < 256) (_ : b3 < 256) :
    (a0 + 256 * a1 + 65536 * (a2 + 256 * a3)) ^^^ (b0 + 256 * b1 + 65536 * (b2 + 256 * b3)) = (a0 ^^^ b0) % 256 + 256 * ((a1 ^^^ b1) % 256) + 65536 * ((a2 ^^^ b2) % 256 + 256 * (a3 ^^^ b3)) := by
  rw [show a0 + 256 * a1 + 65536 * (a2 + 256 * a3) = a0 + 256 * (a1 + 256 * (a2 + 256 * a3)) by omega, show b0 + 256 * b1 + 65536 * (b2 + 256 * b3) = b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) by omega, xor_byte h0 k0, xor_byte h1 k1, xor_byte h2 k2]
  omega

theorem out_same {cs : List Nat} {n : Node} (root : Bool) (C : AsWords cs n.cv 8) (M : AsWords ms n.block 16) :
    AsWords (b3_compress_bytes cs ms n.counter n.len (if root then n.flags ||| 8 else n.flags).toNat) (n.out root) 8 := by
  have R := rounds_same (start_same C n.counter n.len (if root then n.flags ||| 8 else n.flags)) M
  have e : n.out root = (Array.range 8).map fun i => (rounds 7 (start n.cv n.counter n.len (if root then n.flags ||| 8 else n.flags), n.block)).1[i]! ^^^ (rounds 7 (start n.cv n.counter n.len (if root then n.flags ||| 8 else n.flags), n.block)).1[i + 8]! := by
    unfold Node.out
    dsimp only
    rw [rounds_is]; rfl
  unfold b3_compress_bytes
  rw [e]
  generalize b3_rounds7 _ _ = l at R
  generalize (rounds 7 _).1 = v at R
  refine ⟨by simp, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_xor_out_bytes; exact get_lt (fun j => Nat.mod_lt _ (by decide)) j
  · rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, Array.getElem_range, UInt32.toNat_xor, ← R.words i (by omega), ← R.words (i + 8) (by omega)]
    simp only [b3_xor_out_bytes, elf.rd_u32, InLean.readLE_4, InLean.readLE_2]
    rw [get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega), xor_word (R.bytes _) (R.bytes _) (R.bytes _) (R.bytes _) (R.bytes _) (R.bytes _) (R.bytes _) (R.bytes _)]
    unfold b3_xor_out_byte
    have top : ∀ x y : Nat, x < 256 → y < 256 → (x ^^^ y) % 256 = x ^^^ y := fun x y hx hy => Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) hx hy)
    rw [← top _ _ (R.bytes (4 * i + 2 + 1)) (R.bytes (4 * (i + 8) + 2 + 1))]
    rw [show 4 * i + 32 = 4 * (i + 8) by omega, show 4 * i + 1 + 32 = 4 * (i + 8) + 1 by omega, show 4 * i + 2 + 32 = 4 * (i + 8) + 2 by omega, show 4 * i + 2 + 1 + 32 = 4 * (i + 8) + 2 + 1 by omega]

/-! ## Blocks and chunks -/

/-- The text: `len` bytes of l from `at'` on are those of b from `s` on. -/
def Text (l : List Nat) (at' : Nat) (b : ByteArray) (s len : Nat) : Prop := ∀ i, i < len → l.getD (at' + i) 0 = (b.get! (s + i)).toNat

theorem Text.part {l : List Nat} {at' s len : Nat} {b : ByteArray} (T : Text l at' b s len) {k n : Nat} (h : k + n ≤ len) : Text l (at' + k) b (s + k) n := fun i hi => by
  rw [Nat.add_assoc, Nat.add_assoc]; exact T (k + i) (by omega)

theorem four_bytes {a b c d : UInt32} (ha : a.toNat < 256) (hb : b.toNat < 256) (hc : c.toNat < 256) (hd : d.toNat < 256) : (a ||| (b <<< 8) ||| (c <<< 16) ||| (d <<< 24)).toNat = a.toNat + 256 * b.toNat + 65536 * (c.toNat + 256 * d.toNat) := by
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  rw [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl, show (24 : UInt32).toNat % 32 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (a := b.toNat <<< 8) (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (a := c.toNat <<< 16) (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (a := d.toNat <<< 24) (by rw [Nat.shiftLeft_eq]; omega)]
  have join : ∀ {x n : Nat} (y : Nat), x < 2 ^ n → x ||| y <<< n = y <<< n + x := fun y h => (Nat.or_comm _ _).trans (Nat.shiftLeft_add_eq_or_of_lt h y).symm
  rw [join b.toNat (by omega), join c.toNat (by rw [Nat.shiftLeft_eq]; omega), join d.toNat (by simp only [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]; omega

theorem block_same {l : List Nat} {at' s n k : Nat} {b : ByteArray} (T : Text l at' b s (min 64 n)) (hk : k = min 64 n) : AsWords (b3_block64 l at' n) (Ode.Blake3.words b s k) 16 := by
  subst hk
  have B : ∀ j, j < 64 → b3_slice_byte l at' n j = (if j < min 64 n then UInt32.ofNat (b.get! (s + j)).toNat else 0).toNat ∧ b3_slice_byte l at' n j < 256 := fun j hj => by
    unfold b3_slice_byte
    by_cases c : j < n
    · have lt := (b.get! (s + j)).toNat_lt
      rw [ite_eq_left c, ite_eq_left (by omega), T j (by omega), UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, lt⟩
    · rw [ite_eq_right c, ite_eq_right (by omega)]; exact ⟨rfl, by decide⟩
  refine ⟨by unfold Ode.Blake3.words; simp, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_block64
    by_cases c : j < 64
    · rw [get_map _ _ c]; exact (B j c).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_map]; omega)]; decide
  · unfold Ode.Blake3.words
    dsimp only
    rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, Array.getElem_range]
    have g : ∀ j, j < 64 → (b3_block64 l at' n).getD j 0 = (if j < min 64 n then UInt32.ofNat (b.get! (s + j)).toNat else 0).toNat ∧ (if j < min 64 n then UInt32.ofNat (b.get! (s + j)).toNat else 0).toNat < 256 := fun j hj => by
      unfold b3_block64; rw [get_map _ _ hj, ← (B j hj).1]; exact ⟨rfl, (B j hj).2⟩
    rw [four_bytes (g _ (by omega)).2 (g _ (by omega)).2 (g _ (by omega)).2 (g _ (by omega)).2]
    simp only [elf.rd_u32, InLean.readLE_4, InLean.readLE_2]
    rw [(g (4 * i) (by omega)).1, (g (4 * i + 1) (by omega)).1, (g (4 * i + 2) (by omega)).1, (g (4 * i + 2 + 1) (by omega)).1]

/-- Block k of a chunk, and what has come of those before it. -/
def blockNode (b : ByteArray) (s len counter blocks : Nat) (cv : Array UInt32) (k : Nat) : Node :=
  { cv, block := Ode.Blake3.words b (s + 64 * k) (min 64 (len - 64 * k)), counter, len := min 64 (len - 64 * k), flags := (if k == 0 then 1 else 0) ||| (if k + 1 == blocks then 2 else 0) }
def soFar (b : ByteArray) (s len counter blocks k : Nat) : Array UInt32 := (List.range k).foldl (fun cv k => (blockNode b s len counter blocks cv k).out false) iv
theorem chunk_is (b : ByteArray) (s len counter : Nat) : chunk b s len counter = blockNode b s len counter (max 1 ((len + 63) / 64)) (soFar b s len counter (max 1 ((len + 63) / 64)) (max 1 ((len + 63) / 64) - 1)) (max 1 ((len + 63) / 64) - 1) := rfl

theorem last_flags (k : Nat) (root : Bool) : (if root then ((if k == 0 then 1 else 0) ||| 2 : UInt32) ||| 8 else (if k == 0 then 1 else 0) ||| 2).toNat = ((if 64 * k = 0 then 1 else 0) + 2) + if (if root then 1 else 0) = 1 then 8 else 0 := by
  by_cases h : k = 0
  · subst h; cases root <;> rfl
  · rw [ite_eq_right (c := 64 * k = 0) (by omega), show (k == 0) = false by simpa using h]; cases root <;> rfl
theorem other_flags (k : Nat) : (if false then ((if k == 0 then 1 else 0) ||| 0 : UInt32) ||| 8 else (if k == 0 then 1 else 0) ||| 0).toNat = if 64 * k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · subst h; rfl
  · rw [ite_eq_right (c := 64 * k = 0) (by omega), show (k == 0) = false by simpa using h]; rfl

theorem chunk_same {l : List Nat} {at' s len : Nat} {b : ByteArray} (T : Text l at' b s len) (counter : Nat) (root : Bool) : ∀ (d k : Nat) (cs : List Nat), k + d + 1 = max 1 ((len + 63) / 64) → AsWords cs (soFar b s len counter (max 1 ((len + 63) / 64)) k) 8 →
    AsWords (b3_chunk_bytes cs l at' (64 * k) (len - 64 * k) counter (if root then 1 else 0)) ((chunk b s len counter).out root) 8 := by
  intro d
  induction d with
  | zero =>
    intro k cs hk C
    have le : len - 64 * k ≤ 64 := by omega
    rw [b3_chunk_bytes, ite_eq_left le, chunk_is, show max 1 ((len + 63) / 64) - 1 = k by omega]
    rw [← last_flags]
    have := out_same (n := blockNode b s len counter (max 1 ((len + 63) / 64)) (soFar b s len counter (max 1 ((len + 63) / 64)) k) k) root C
      (block_same (l := l) (at' := at' + 64 * k) (n := len - 64 * k) (T.part (by omega)) rfl)
    unfold blockNode at this ⊢
    dsimp only at this ⊢
    rwa [show (k + 1 == max 1 ((len + 63) / 64)) = true by simpa using hk, show min 64 (len - 64 * k) = len - 64 * k by omega] at this ⊢
  | succ d ih =>
    intro k cs hk C
    have gt : ¬len - 64 * k ≤ 64 := by omega
    rw [b3_chunk_bytes, ite_eq_right gt]
    have := out_same (n := blockNode b s len counter (max 1 ((len + 63) / 64)) (soFar b s len counter (max 1 ((len + 63) / 64)) k) k) false C
      (block_same (l := l) (at' := at' + 64 * k) (n := len - 64 * k) (T.part (by omega)) rfl)
    refine ih (k + 1) _ (by omega) ?_
    unfold soFar
    rw [List.range_succ, List.foldl_append]
    show AsWords _ ((blockNode b s len counter (max 1 ((len + 63) / 64)) (soFar b s len counter (max 1 ((len + 63) / 64)) k) k).out false) 8
    rw [← other_flags]
    unfold blockNode at this ⊢
    dsimp only at this ⊢
    rwa [show (k + 1 == max 1 ((len + 63) / 64)) = false by simp; omega, show min 64 (len - 64 * k) = 64 by omega] at this ⊢

/-! ## The tree -/

theorem iv_same : AsWords b3_iv_bytes iv 8 := by
  refine ⟨rfl, fun j => ?_, fun i hi => ?_⟩
  · unfold b3_iv_bytes; exact get_lt (fun j => byte_lt _ _) j
  · rw [iv_is i hi]
    unfold b3_iv_bytes
    exact rd_words (n := 8) (w := b3_iv_word) (fun j => rfl) hi (by rw [← iv_is i hi]; exact UInt32.toNat_lt _)

theorem cat_same {x y : List Nat} {a b : Array UInt32} (A : AsWords x a 8) (B : AsWords y b 8) : AsWords (b3_cat64_bytes x y) (a ++ b) 16 := by
  refine ⟨by rw [Array.size_append, A.size, B.size], fun j => ?_, fun i hi => ?_⟩
  · unfold b3_cat64_bytes; exact get_lt (fun j => by unfold b3_cat64_byte; split; exact A.bytes _; exact B.bytes _) j
  · simp only [b3_cat64_bytes, elf.rd_u32, InLean.readLE_4, InLean.readLE_2]
    rw [get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega), get_map _ _ (by omega)]
    unfold b3_cat64_byte
    by_cases c : i < 8
    · rw [at_left _ _ (by rw [A.size]; exact c), ← A.words i c, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp only [elf.rd_u32, InLean.readLE_4, InLean.readLE_2]
    · rw [at_right _ _ (by rw [A.size]; omega), A.size, ← B.words (i - 8) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 4 * i - 32 = 4 * (i - 8) by omega, show 4 * i + 1 - 32 = 4 * (i - 8) + 1 by omega, show 4 * i + 2 - 32 = 4 * (i - 8) + 2 by omega, show 4 * i + 2 + 1 - 32 = 4 * (i - 8) + 2 + 1 by omega]; simp only [elf.rd_u32, InLean.readLE_4, InLean.readLE_2]

/-- How many chunks go to the left. -/
theorem split_is {len : Nat} (h : 1024 < len) (h' : len ≤ 1048576) : b3_split_chunks len = 2 ^ Nat.log2 ((len - 1) / 1024) := by
  have k : ∀ e, 2 ^ e ≤ (len - 1) / 1024 → (len - 1) / 1024 < 2 ^ (e + 1) → Nat.log2 ((len - 1) / 1024) = e := fun e h1 h2 => (Nat.log2_eq_iff (by omega)).mpr ⟨h1, h2⟩
  unfold b3_split_chunks
  repeat' split
  · rw [k 9 (by omega) (by omega)]
  · rw [k 8 (by omega) (by omega)]
  · rw [k 7 (by omega) (by omega)]
  · rw [k 6 (by omega) (by omega)]
  · rw [k 5 (by omega) (by omega)]
  · rw [k 4 (by omega) (by omega)]
  · rw [k 3 (by omega) (by omega)]
  · rw [k 2 (by omega) (by omega)]
  · rw [k 1 (by omega) (by omega)]
  · rw [k 0 (by omega) (by omega)]
theorem split_fits {len d : Nat} (h : 1024 < len) (h' : len ≤ 1024 * 2 ^ (d + 1)) : 2 ^ Nat.log2 ((len - 1) / 1024) ≤ 2 ^ d ∧ 1024 * 2 ^ Nat.log2 ((len - 1) / 1024) < len ∧ len ≤ 2 * (1024 * 2 ^ Nat.log2 ((len - 1) / 1024)) := by
  have nz : (len - 1) / 1024 ≠ 0 := by omega
  have h1 := Nat.log2_self_le nz
  have h2 := Nat.lt_log2_self (n := (len - 1) / 1024)
  have h3 : Nat.log2 ((len - 1) / 1024) < d + 1 := (Nat.log2_lt nz).mpr (by omega)
  rw [Nat.pow_succ] at h2
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega), by omega, by omega⟩

theorem tree_small {b : ByteArray} {s len counter : Nat} (h : len ≤ 1024) : tree b s len counter = chunk b s len counter := by rw [tree, dite_eq_left h]
theorem tree_big {b : ByteArray} {s len counter : Nat} (h : ¬len ≤ 1024) : tree b s len counter =
    { cv := iv, block := (tree b s (1024 * 2 ^ Nat.log2 ((len - 1) / 1024)) counter).out false ++ (tree b (s + 1024 * 2 ^ Nat.log2 ((len - 1) / 1024)) (len - 1024 * 2 ^ Nat.log2 ((len - 1) / 1024)) (counter + 2 ^ Nat.log2 ((len - 1) / 1024))).out false, counter := 0, len := 64, flags := 4 } := by
  rw [tree, dite_eq_right h]; dsimp only; rw [Nat.mul_div_cancel_left _ (by decide)]

theorem whole_chunk {l : List Nat} {at' s len : Nat} {b : ByteArray} (T : Text l at' b s len) (counter : Nat) (root : Bool) : AsWords (b3_chunk_bytes b3_iv_bytes l at' 0 len counter (if root then 1 else 0)) ((chunk b s len counter).out root) 8 :=
  chunk_same T counter root (max 1 ((len + 63) / 64) - 1) 0 _ (by omega) iv_same

/-- A node over two others. -/
theorem parent_same {x y : List Nat} {a b : Array UInt32} (A : AsWords x a 8) (B : AsWords y b 8) :
    AsWords (b3_compress_bytes b3_iv_bytes (b3_cat64_bytes x y) 0 64 4) (Node.out ⟨iv, a ++ b, 0, 64, 4⟩ false) 8 ∧ AsWords (b3_compress_bytes b3_iv_bytes (b3_cat64_bytes x y) 0 64 12) (Node.out ⟨iv, a ++ b, 0, 64, 4⟩ true) 8 := by
  have h1 := out_same (n := ⟨iv, a ++ b, 0, 64, 4⟩) false iv_same (cat_same A B)
  have h2 := out_same (n := ⟨iv, a ++ b, 0, 64, 4⟩) true iv_same (cat_same A B)
  rw [show (if false then (4 : UInt32) ||| 8 else 4).toNat = 4 from by decide] at h1
  rw [show (if true then (4 : UInt32) ||| 8 else 4).toNat = 12 from by decide] at h2
  exact ⟨h1, h2⟩

theorem tree_same {l : List Nat} {b : ByteArray} : ∀ (d len at' s counter : Nat), len ≤ 1024 * 2 ^ d → counter * 1024 + len ≤ 1048576 → Text l at' b s len → AsWords (b3_tree_node l at' len (d * 65536 + counter)) ((tree b s len counter).out false) 8 := by
  have small : ∀ (d len at' s counter : Nat), len ≤ 1024 → counter * 1024 + len ≤ 1048576 → Text l at' b s len → AsWords (b3_tree_node l at' len (d * 65536 + counter)) ((tree b s len counter).out false) 8 := fun d len at' s counter h h' T => by
    rw [b3_tree_node, ite_eq_left h, tree_small h, show (d * 65536 + counter) % 65536 = counter by omega]; exact whole_chunk T counter false
  intro d
  induction d with
  | zero => intro len at' s counter h h' T; exact small 0 len at' s counter (by omega) h' T
  | succ d ih =>
    intro len at' s counter h h' T
    by_cases c : len ≤ 1024
    · exact small _ _ _ _ _ c h' T
    obtain ⟨f1, f2, f3⟩ := split_fits (by omega) h
    rw [b3_tree_node, ite_eq_right c, ite_eq_right (by omega), tree_big c, split_is (by omega) (by omega), show (d + 1) * 65536 + counter - 65536 = d * 65536 + counter by omega, Nat.add_assoc (d * 65536)]
    generalize 2 ^ Nat.log2 ((len - 1) / 1024) = k at *
    have L := ih (1024 * k) at' s counter (by omega) (by omega) (fun i hi => T i (by omega))
    have fits : (counter + k) * 1024 + (len - 1024 * k) = counter * 1024 + len := by rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm k, Nat.add_sub_cancel' (Nat.le_of_lt f2)]
    have R := ih (len - 1024 * k) (at' + 1024 * k) (s + 1024 * k) (counter + k) (by omega) (Nat.le_trans (Nat.le_of_eq fits) h') (T.part (by omega))
    exact (parent_same L R).1

/-- The hash of a text of at most 1 MiB, as bytes and as words. -/
theorem root_same {l : List Nat} {b : ByteArray} {at' s len : Nat} (h' : len ≤ 1048576) (T : Text l at' b s len) : AsWords (b3_tree_root l at' len) ((tree b s len 0).out true) 8 := by
  unfold b3_tree_root
  by_cases c : len ≤ 1024
  · rw [ite_eq_left c, tree_small c]; exact whole_chunk T 0 true
  obtain ⟨f1, f2, f3⟩ := split_fits (d := 9) (by omega) h'
  rw [ite_eq_right c, tree_big c, split_is (by omega) h']
  generalize 2 ^ Nat.log2 ((len - 1) / 1024) = k at *
  have L := tree_same 9 (1024 * k) at' s 0 (by omega) (by omega) (fun i hi => T i (by omega))
  have R := tree_same 9 (len - 1024 * k) (at' + 1024 * k) (s + 1024 * k) (0 + k) (by omega) (by omega) (T.part (by omega))
  rw [Nat.zero_add] at R ⊢
  exact (parent_same L R).2

/-! ## The hash as a number, and its letters -/

/-- So many bytes as one number, the first the highest. -/
def big (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => big f n * 256 + f n

theorem foldl_at (a : Array UInt32) (f : Nat → UInt32 → Nat) (x : Nat) : a.foldl f x = (List.range a.size).foldl (fun n i => f n a[i]!) x := by
  have e : a = ((List.range a.size).map fun i => a[i]!).toArray := by
    apply Array.ext
    · simp
    · intro i h1 h2; simp [getElem!_pos a i h1]
  conv => lhs; rw [e]
  rw [List.foldl_toArray, List.foldl_map]

theorem hash_is {l : List Nat} {b : ByteArray} (S : AsWords l ((tree b 0 b.size 0).out true) 8) : Ode.Blake3.hash b = big (l.getD · 0) 32 := by
  unfold Ode.Blake3.hash
  generalize (tree b 0 b.size 0).out true = a at S
  rw [foldl_at, S.size]
  have go : ∀ k, k ≤ 8 → (List.range k).foldl (fun (n i : Nat) => let w := (a[i]!).toNat; (((n * 256 + w % 256) * 256 + w / 256 % 256) * 256 + w / 65536 % 256) * 256 + w / 16777216) 0 = big (l.getD · 0) (4 * k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      have w := S.words k (by omega)
      have h0 := S.bytes (4 * k); have h1 := S.bytes (4 * k + 1); have h2 := S.bytes (4 * k + 2); have h3 := S.bytes (4 * k + 2 + 1)
      simp only [elf.rd_u32, InLean.readLE_4, InLean.readLE_2] at w
      rw [show 4 * (k + 1) = 4 * k + 2 + 1 + 1 by omega]
      show (((big (l.getD · 0) (4 * k) * 256 + (a[k]!).toNat % 256) * 256 + (a[k]!).toNat / 256 % 256) * 256 + (a[k]!).toNat / 65536 % 256) * 256 + (a[k]!).toNat / 16777216 =
        (((big (l.getD · 0) (4 * k) * 256 + l.getD (4 * k) 0) * 256 + l.getD (4 * k + 1) 0) * 256 + l.getD (4 * k + 2) 0) * 256 + l.getD (4 * k + 2 + 1) 0
      rw [← w]
      generalize l.getD (4 * k) 0 = x0 at *; generalize l.getD (4 * k + 1) 0 = x1 at *; generalize l.getD (4 * k + 2) 0 = x2 at *; generalize l.getD (4 * k + 2 + 1) 0 = x3 at *
      rw [show (x0 + 256 * x1 + 65536 * (x2 + 256 * x3)) % 256 = x0 by omega, show (x0 + 256 * x1 + 65536 * (x2 + 256 * x3)) / 256 % 256 = x1 by omega, show (x0 + 256 * x1 + 65536 * (x2 + 256 * x3)) / 65536 % 256 = x2 by omega,
        show (x0 + 256 * x1 + 65536 * (x2 + 256 * x3)) / 16777216 = x3 by omega]
  exact go 8 (by decide)

theorem big_top {f : Nat → Nat} (h : ∀ i, f i < 256) (m j : Nat) : big f (m + j) / 256 ^ j = big f m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih, ← Nat.add_assoc, big, Nat.pow_succ, Nat.mul_comm (256 ^ j), ← Nat.div_div_eq_div_mul]
    have := h (m + j)
    rw [show (big f (m + j) * 256 + f (m + j)) / 256 = big f (m + j) by omega]
theorem big_same {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) : big f n = big g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [big, big, ih fun i hi => h i (by omega), h n (by omega)]

/-- Five bits of the hash. -/
theorem five_bits {l : List Nat} (h : ∀ j, l.getD j 0 < 256) {k : Nat} (hk : k < 52) :
    big (l.getD · 0) 32 * 16 / 32 ^ (51 - k) % 32 = b32_verdict.b32_idx (l.getD (5 * k / 8) 0 * 256 + if 5 * k / 8 + 1 < 32 then l.getD (5 * k / 8 + 1) 0 else 0) (5 * k % 8) := by
  let f : Nat → Nat := fun j => if j < 32 then l.getD j 0 else 0
  have hf : ∀ i, f i < 256 := fun i => by show (if i < 32 then l.getD i 0 else 0) < 256; split; exact h i; decide
  have e : big (l.getD · 0) 32 * 256 = big f 33 := by
    rw [show big f 33 = big f 32 * 256 + f 32 from rfl, show f 32 = 0 from rfl, Nat.add_zero, big_same (g := f) fun i hi => (ite_eq_left hi).symm]
  have n31 : 5 * k / 8 ≤ 31 := by omega
  have f0 : l.getD (5 * k / 8) 0 = f (5 * k / 8) := (ite_eq_left (by omega)).symm
  rw [f0, show (if 5 * k / 8 + 1 < 32 then l.getD (5 * k / 8 + 1) 0 else 0) = f (5 * k / 8 + 1) from rfl]
  have p : 32 ^ (51 - k) * 16 = 256 ^ (31 - 5 * k / 8) * 2 ^ (11 - 5 * k % 8) := by
    rw [show 32 = 2 ^ 5 from rfl, show 256 = 2 ^ 8 from rfl, show 16 = 2 ^ 4 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have q : big (l.getD · 0) 32 * 16 / 32 ^ (51 - k) = ((big f (5 * k / 8) * 256 + f (5 * k / 8)) * 256 + f (5 * k / 8 + 1)) / 2 ^ (11 - 5 * k % 8) := by
    rw [← Nat.mul_div_mul_right (big (l.getD · 0) 32 * 16) (32 ^ (51 - k)) (show 0 < 16 by decide), p, Nat.mul_assoc, show 16 * 16 = 256 from rfl, e, ← Nat.div_div_eq_div_mul, show 33 = 5 * k / 8 + 1 + 1 + (31 - 5 * k / 8) by omega, big_top hf]; rfl
  rw [q]
  have lt : 5 * k % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize big f (5 * k / 8) = x; generalize f (5 * k / 8) = y; generalize f (5 * k / 8 + 1) = z; generalize 5 * k % 8 = v at lt
  clear q p e f0 hf f h
  unfold b32_verdict.b32_idx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  all_goals simp only [Nat.sub_zero, Nat.reduceSub, Nat.reducePow, Nat.reduceEqDiff, Nat.one_ne_zero, ite_true, ite_false]; omega

theorem letter_is : ∀ i, i < 32 → "abcdefghijklmnopqrstuvwxyz234567".toList.getD i 'a' = Char.ofNat (if i < 26 then (97 + i) % 256 else (24 + i) % 256) ∧ (if i < 26 then (97 + i) % 256 else (24 + i) % 256) < 128 := by decide +kernel
theorem idx_lt (w v : Nat) : b32_verdict.b32_idx w v < 32 := by unfold b32_verdict.b32_idx; repeat' split
                                                                all_goals omega

/-- The letters that `acc_cid_ok` compares. -/
theorem letters {l want : List Nat} (h : ∀ j, j < 52 → b32_verdict.b32_char l j = want.getD j 0) (bytes : ∀ j, l.getD j 0 < 256) (n : want.length = 52) :
    base32 (big (l.getD · 0) 32) = String.ofList (want.map Char.ofNat) ∧ ∀ c ∈ want, c < 128 := by
  have c : ∀ k, k < 52 → "abcdefghijklmnopqrstuvwxyz234567".toList.getD (big (l.getD · 0) 32 * 16 / 32 ^ (51 - k) % 32) 'a' = Char.ofNat (want.getD k 0) ∧ want.getD k 0 < 128 := fun k hk => by
    rw [← h k hk, five_bits bytes hk]
    unfold b32_verdict.b32_char
    dsimp only
    exact letter_is _ (idx_lt _ _)
  have w : want = (List.range 52).map (want.getD · 0) := by
    apply List.ext_getElem
    · simp [n]
    · intro i h1 h2; rw [List.getElem_map, List.getElem_range]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  refine ⟨?_, fun x hx => ?_⟩
  · unfold base32
    conv => rhs; rw [w, List.map_map]
    exact congrArg _ (List.map_congr_left fun k hk => (c k (List.mem_range.mp hk)).1)
  · rw [w] at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact (c k (List.mem_range.mp hk)).2

theorem chunks_ok {l want : List Nat} : ∀ n, b32_verdict.b32_chunks_ok l want n = 1 → ∀ j, j < 4 * n → b32_verdict.b32_char l j = want.getD j 0 := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro h j hj
    rw [b32_verdict.b32_chunks_ok, ite_eq_right (by omega), Nat.add_sub_cancel] at h
    split at h
    next c =>
      by_cases lt : j < 4 * n
      · exact ih h j lt
      unfold b32_verdict.b32_chunk4 b32_verdict.b32_char_eq at c
      have take : ∀ {q : Prop} [Decidable q], (if q then 1 else 0) = 1 → q := by intro q _ h; split at h; assumption; cases h
      obtain ⟨c0, c1, c2, c3⟩ := take c
      obtain rfl | rfl | rfl | rfl : j = 4 * n ∨ j = 4 * n + 1 ∨ j = 4 * n + 2 ∨ j = 4 * n + 3 := by omega
      · exact take c0
      · exact take c1
      · exact take c2
      · exact take c3
    · cases h

/-- **The name of a contract is the one that `accord-verify-lean` gives it.** In l, from `at'` on, there are the bytes of b; and `acc_cid_ok` finds that `want` is their name. -/
theorem name_is {l want : List Nat} {at' : Nat} {b : ByteArray} (small : b.size ≤ 1048576) (le : at' + b.size ≤ l.length) (T : Text l at' b 0 b.size) (n : want.length = 52) (h : acc_cid_gate.acc_cid_ok l at' b.size want ≠ 0) :
    contractId b = String.ofList (want.map Char.ofNat) ∧ ∀ c ∈ want, c < 128 := by
  have S := root_same small T
  unfold acc_cid_gate.acc_cid_ok b3_slice_digest at h
  dsimp only at h
  rw [ite_eq_left (show at' ≤ l.length ∧ b.size ≤ l.length - at' ∧ b.size ≤ 1048576 by omega)] at h
  have ok : b32_verdict.b32_chunks_ok (b3_tree_root l at' b.size) want 13 = 1 := by split at h; assumption; exact absurd rfl h
  unfold contractId
  rw [hash_is S]
  exact letters (chunks_ok 13 ok) S.bytes n

end

end OdeVerify
