import FastB3Common

/-! # AArch64: four chunks side by side -/

namespace Fast
open Blake3Words FastBlakeModel
open InLean (readLE leBytes)

attribute [-simp] List.getD_eq_getElem?_getD

variable {msg s : List Nat} {p n : Nat}

/-! ## Four lanes -/

theorem lane4_eq {cvs ms rs : List Nat} {hs : Nat → CV} {bs : Nat → Block} {c : Nat → Nat} {n fl i : Nat} (C : Cvs 4 cvs hs) (B : Blocks 4 ms bs) (R : Rest 4 rs c n fl) (hi : i < 4)
    (hc : c i < 2 ^ 64) : lane4 cvs ms rs i = held (compress (hs i) (bs i) (c i) n fl).first := by
  unfold lane4
  extract_lets v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  have e0 : v0 = (start (hs i) (c i) n fl).words := by
    unfold v0
    rw [C.at (q := i) (j := 0) hi (by decide) (by omega), C.at (q := i + 4) (j := 1) hi (by decide) (by omega), C.at (q := i + 8) (j := 2) hi (by decide) (by omega),
      C.at (q := i + 12) (j := 3) hi (by decide) (by omega), C.at (q := i + 16) (j := 4) hi (by decide) (by omega), C.at (q := i + 20) (j := 5) hi (by decide) (by omega),
      C.at (q := i + 24) (j := 6) hi (by decide) (by omega), C.at (q := i + 28) (j := 7) hi (by decide) (by omega), R.at (q := i) (j := 0) hi (by decide) (by omega),
      R.at (q := i + 4) (j := 1) hi (by decide) (by omega), R.at (q := i + 8) (j := 2) hi (by decide) (by omega), R.at (q := i + 12) (j := 3) hi (by decide) (by omega)]
    exact start_lane hc
  have e2 : v2 = (bs i).words := block_of fun j hj => B i hi j hj
  clear_value v0 v2; subst e0 e2
  rw [show v15 = bytes (rounds 7 (start (hs i) (c i) n fl) (bs i)).words from seven _ _]
  simp only [read_block, Nat.reduceMod, Nat.reduceDiv]
  exact congrArg bytes (finish_first _ (hs i))

theorem group4_block_eq {cvs ms rs : List Nat} {hs : Nat → CV} {bs : Nat → Block} {c : Nat → Nat} {n fl : Nat} (C : Cvs 4 cvs hs) (B : Blocks 4 ms bs) (R : Rest 4 rs c n fl)
    (hc : ∀ i, i < 4 → c i < 2 ^ 64) : Cvs 4 (group4_block cvs ms rs) fun i => (compress (hs i) (bs i) (c i) n fl).first := by
  unfold group4_block
  refine cvs_of rfl fun i hi j hj => ?_
  rw [show (4 * j + i) % 4 = i by omega, show (4 * j + i) / 4 = j by omega, getD_map hi, lane4_eq C B R hi (hc i hi), word_cv]

theorem cols4_eq (h : At msg p 3136 s) {q : Nat → Nat} (e : ∀ i, i < 4 → q i = p + 1024 * i) : Blocks 4 (cols4 s) fun i => Blake3Words.block msg (q i) 64 := by
  unfold cols4
  refine blocks_of rfl fun i hi j hj => ?_
  rw [show (4 * j + i) % 4 = i by omega, show (4 * j + i) / 4 = j by omega]
  exact h.word (b := 1024 * i) (by omega) hj (by omega) (e i hi).symm

variable {cvs ct : List Nat} {c : Nat → Nat} {first j : Nat}

theorem step4_eq (h : At msg p 3136 s) (C : Cvs 4 cvs (chains msg c j)) (T : Counters 4 ct c) (hc : ∀ i, i < 4 → c i < 2 ^ 64 ∧ 1024 * c i + 64 * j = p + 1024 * i) (fl : Nat) :
    Cvs 4 (step4 cvs s ct fl) (next msg c j fl) :=
  group4_block_eq C (cols4_eq h fun i hi => (hc i hi).2) (T.rest 64 fl) fun i hi => (hc i hi).1

theorem four_blocks_eq (h : At msg p 3328 s) (C : Cvs 4 cvs (chains msg c j)) (T : Counters 4 ct c) (hc : ∀ i, i < 4 → c i < 2 ^ 64 ∧ 1024 * c i + 64 * j = p + 1024 * i) (fl : Nat) :
    Cvs 4 (four_blocks cvs s ct (if j = 0 then 1 else 0) fl) (next msg c (j + 3) fl) := by
  have a := step4_eq (h.cut (i := 0) (j := 3136) rfl (by omega) rfl) C T hc (if j = 0 then 1 else 0); rw [next_chain] at a
  have b := step4_eq (h.cut (i := 64) (j := 3200) rfl (by omega) rfl) a T (fun i hi => ⟨(hc i hi).1, by have := (hc i hi).2; omega⟩) 0; rw [show next msg c (j + 1) 0 = _ from next_chain (j + 1)] at b
  have d := step4_eq (h.cut (i := 128) (j := 3264) rfl (by omega) rfl) b T (fun i hi => ⟨(hc i hi).1, by have := (hc i hi).2; omega⟩) 0; rw [show next msg c (j + 1 + 1) 0 = _ from next_chain (j + 1 + 1)] at d
  exact step4_eq (h.cut (i := 192) (j := 3328) rfl (by omega) rfl) d T (fun i hi => ⟨(hc i hi).1, by have := (hc i hi).2; omega⟩) fl

theorem leaves4_eq (h : At msg (1024 * first) 4096 s) (lt : msg.length < 2 ^ 64) : Cvs 4 (leaves4 s first) (leaves msg (first + ·)) := by
  have := h.inside
  unfold leaves4
  extract_lets v0 v2 v4 v6 v7 v8 v9
  have C : Cvs 4 (bytes v2) (chains msg (first + ·) 0) := cvs_of rfl fun i hi j hj => by rw [show (4 * j + i) / 4 = j by omega]; rfl
  have T : Counters 4 (bytes v6) (first + ·) := counters_of rfl fun i hi => by
    unfold v4
    rw [ite_eq_left (by omega), getD_map (by omega), show 4 * 0 + i = i by omega, ite_eq_right (by omega), getD_map (by omega), show 4 * 1 + i - 4 = i by omega,
      Nat.mod_eq_of_lt (show first + i < 18446744073709551616 by omega)]
    exact ⟨rfl, rfl⟩
  have a := four_blocks_eq (h.cut (i := 0) (j := 3328) rfl (by omega) rfl) C T (fun i hi => ⟨by omega, by omega⟩) 0; rw [show next msg (first + ·) (0 + 3) 0 = _ from next_chain 3] at a
  have b := four_blocks_eq (h.cut (i := 256) (j := 3584) rfl (by omega) rfl) a T (fun i hi => ⟨by omega, by omega⟩) 0; rw [show next msg (first + ·) (3 + 1 + 3) 0 = _ from next_chain 7] at b
  have d := four_blocks_eq (h.cut (i := 512) (j := 3840) rfl (by omega) rfl) b T (fun i hi => ⟨by omega, by omega⟩) 0; rw [show next msg (first + ·) (7 + 1 + 3) 0 = _ from next_chain 11] at d
  have e := four_blocks_eq (h.cut (i := 768) (j := 4096) rfl (by omega) rfl) d T (fun i hi => ⟨by omega, by omega⟩) 2; rw [show next msg (first + ·) (11 + 1 + 3) 2 = _ from next_leaf] at e
  exact e

/-! ## The tree over the leaves -/

theorem group4_eq (h : At msg (1024 * first) 4096 s) (lt : msg.length < 2 ^ 64) (root : Bool) : group4 s first (rootFlag root) = held (serial (operations msg) (1024 * first) 4096 root) := by
  have L := leaves4_eq h lt
  have r8 : rootFlag root + 4 < 2 ^ 32 := by cases root <;> decide
  have leaf {i : Nat} (hi : i < 4) {f : Nat → Nat} (e : ∀ k, k < 8 → f k = 8 * i + k) : ((List.range 8).map fun k => readLE (leaves4_flat s first) 4 (4 * f k)).flatMap (leBytes 4) = held (leaves msg (first + ·) i) :=
    congrArg bytes (cv_of fun k hk => by
      rw [e k hk, leaves4_flat, untranspose4, read_table (by omega), show (8 * i + k) % 8 = k by omega, show (8 * i + k) / 8 = i by omega, L i hi k hk]; exact cv_mod _ _)
  unfold group4 merge4_leaves; dsimp only
  rw [leaf (i := 0) (by decide) fun k _ => (by omega : k = 8 * 0 + k), leaf (i := 1) (by decide) fun k _ => (by omega : 8 + k = 8 * 1 + k), leaf (i := 2) (by decide) fun k _ => (by omega : 16 + k = 8 * 2 + k),
    leaf (i := 3) (by decide) fun k _ => (by omega : 24 + k = 8 * 3 + k), parent_value_eq _ _ (by decide), parent_value_eq _ _ (by decide), parent_value_eq _ _ r8,
    serial_two msg _ 1 4096 2048 root rfl rfl, serial_two msg _ 0 2048 1024 false rfl rfl, serial_two msg _ 0 2048 1024 false rfl rfl,
    serial_small _ _ _ _ (Nat.le_refl _), serial_small _ _ _ _ (Nat.le_refl _), serial_small _ _ _ _ (Nat.le_refl _), serial_small _ _ _ _ (Nat.le_refl _)]
  rw [show 1024 * first = 1024 * (first + 0) by omega, show 1024 * (first + 0) + 1024 = 1024 * (first + 1) by omega, show 1024 * (first + 0) + 2048 = 1024 * (first + 2) by omega,
    show 1024 * (first + 2) + 1024 = 1024 * (first + 3) by omega]; rfl

theorem group8_eq (h : At msg (1024 * first) 8192 s) (lt : msg.length < 2 ^ 64) : group8 s first = held (serial (operations msg) (1024 * first) 8192 false) := by
  rw [group8, show group4 _ first 0 = _ from group4_eq (h.cut rfl (by decide) rfl) lt false, show group4 _ (first + 4) 0 = _ from group4_eq (h.cut rfl (by decide) (by omega)) lt false,
    parent_value_eq _ _ (by decide), serial_two msg _ 2 8192 4096 false rfl rfl, Nat.mul_add]; rfl

theorem group16_eq (h : At msg (1024 * first) 16384 s) (lt : msg.length < 2 ^ 64) : group16 s first = held (serial (operations msg) (1024 * first) 16384 false) := by
  rw [group16, group8_eq (h.cut rfl (by decide) rfl) lt, group8_eq (first := first + 8) (h.cut rfl (by decide) (by omega)) lt,
    parent_value_eq _ _ (by decide), serial_two msg _ 3 16384 8192 false rfl rfl, Nat.mul_add]; rfl

theorem group32_eq (h : At msg (1024 * first) 32768 s) (lt : msg.length < 2 ^ 64) : group32 s first = held (serial (operations msg) (1024 * first) 32768 false) := by
  rw [group32, group16_eq (h.cut rfl (by decide) rfl) lt, group16_eq (first := first + 16) (h.cut rfl (by decide) (by omega)) lt,
    parent_value_eq _ _ (by decide), serial_two msg _ 4 32768 16384 false rfl rfl, Nat.mul_add]; rfl

theorem tree_at_eq {b : Nat} (h : At msg (1024 * b) n s) (lt : msg.length < 2 ^ 64) : ∀ k q m (root : Bool), q % 1024 = 0 → 1 ≤ m → m ≤ 1024 * 2 ^ k → q + m ≤ n →
    tree_at s q m (1024 * 2 ^ k - 1) b (rootFlag root) = held (serial (operations msg) (1024 * b + q) m root) := by
  intro k
  induction k with
  | zero =>
    intro q m root _ _ le at_
    rw [tree_at, ite_eq_left (.inl (by simpa using le)), leaf_at_eq h root at_ lt rfl, serial_small _ _ _ _ (by simpa using le)]
  | succ k ih =>
    intro q m root whole one le at_
    have pos := Nat.two_pow_pos k
    have r8 : rootFlag root + 4 < 2 ^ 32 := by cases root <;> decide
    rw [Nat.pow_succ] at le ⊢
    rw [tree_at]
    by_cases small : m ≤ 1024
    · rw [ite_eq_left (.inl small), leaf_at_eq h root at_ lt rfl, serial_small _ _ _ _ small]
    rw [ite_eq_right (by omega)]
    by_cases four : m = 4096
    · subst four
      have e : 1024 * b + q = 1024 * (b + q / 1024) := by omega
      rw [ite_eq_left rfl, group4_eq (first := b + q / 1024) (h.cut rfl at_ e) lt, e]
    rw [ite_eq_right four, show (1024 * (2 ^ k * 2) - 1) / 2 = 1024 * 2 ^ k - 1 by omega, show 1024 * 2 ^ k - 1 + 1 = 1024 * 2 ^ k by omega]
    split
    · exact ih q m root whole one ‹_› at_
    · next more =>
      have L := ih q (1024 * 2 ^ k) false whole (by omega) (Nat.le_refl _) (by omega)
      have R := ih (q + 1024 * 2 ^ k) (m - 1024 * 2 ^ k) false (by omega) (by omega) (by omega) (by omega)
      have two := serial_pow_add (operations msg) (1024 * b + q) k (m - 1024 * 2 ^ k) root (by omega) (by omega)
      rw [show 1024 * 2 ^ k + (m - 1024 * 2 ^ k) = m by omega] at two
      rw [show tree_at s q (1024 * 2 ^ k) (1024 * 2 ^ k - 1) b 0 = _ from L, show tree_at s (q + 1024 * 2 ^ k) (m - 1024 * 2 ^ k) (1024 * 2 ^ k - 1) b 0 = _ from R, parent_value_eq _ _ r8, two, ← Nat.add_assoc]; rfl

/-! ## The two halves of a block, and what is behind the last block -/

theorem parts (lt : msg.length < 2 ^ 64) : Parts msg side64 tail_cv where
  left {k b} h := by
    have h : At msg (1024 * (128 * k)) 131072 b := by rwa [show 1024 * (128 * k) = 131072 * k by omega]
    rw [side64, ite_eq_left rfl, block128_l64, group32_eq (h.cut rfl (by decide) rfl) lt, group32_eq (first := 128 * k + 32) (h.cut rfl (by decide) (by omega)) lt, parent_value_eq _ _ (by decide),
      serial_two msg _ 5 65536 32768 false rfl rfl, show 131072 * k = 1024 * (128 * k) by omega, show 1024 * (128 * k) + 32768 = 1024 * (128 * k + 32) by omega]; rfl
  right {k b} h := by
    have h : At msg (1024 * (128 * k)) 131072 b := by rwa [show 1024 * (128 * k) = 131072 * k by omega]
    rw [side64, ite_eq_right (by decide), block128_r64, group32_eq (first := 128 * k + 64) (h.cut rfl (by decide) (by omega)) lt, group32_eq (first := 128 * k + 96) (h.cut rfl (by decide) (by omega)) lt,
      parent_value_eq _ _ (by decide), serial_two msg _ 5 65536 32768 false rfl rfl, show 131072 * k + 65536 = 1024 * (128 * k + 64) by omega,
      show 1024 * (128 * k + 64) + 32768 = 1024 * (128 * k + 96) by omega]; rfl
  tail {k n b} root h hn := by
    have h : At msg (1024 * (128 * k)) n b := by rwa [show 1024 * (128 * k) = 131072 * k by omega]
    rw [tail_cv, h.length, show 131072 * k = 1024 * (128 * k) by omega]
    split
    · next le => rw [leaf_at_eq h root (by omega) lt rfl, serial_small _ _ _ _ le]; rfl
    · exact tree_at_eq h lt 7 0 n root rfl (by omega) (by omega) (by omega)

theorem state_eq (k : Nat) : b3_state128 msg k = state128 side64 msg k := by
  induction k with
  | zero => rw [b3_state128, ite_eq_left rfl]; rfl
  | succ k ih => rw [b3_state128, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, ih]; rfl

theorem arm64 {msg : List Nat} (small : ∀ b ∈ msg, b < 256) (lt : msg.length < 2 ^ 64) : hex64_nl (b3_hash msg) = hexLine (Specified.blake3 msg) := by
  rw [show b3_hash msg = hash side64 tail_cv msg by unfold b3_hash hash; rw [state_eq, state_eq]; rfl, hash_eq (parts lt) small lt]
  exact (hex_eq _).trans (congrArg hexLine (Specified.blake3_eq msg small)).symm

end Fast
