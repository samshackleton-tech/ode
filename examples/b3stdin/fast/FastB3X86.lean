import FastB3Common

/-! # x86-64: sixteen chunks side by side

Lane i has not the chunk i but `reverse i`, its four bits read backwards. So the two halves of a subtree are always in lanes that one instruction joins. -/

namespace FastX86
open FastBlakeModel Fast
open InLean (wordsOf bytesOf)

attribute [-simp] List.getD_eq_getElem?_getD

variable {msg s : List Nat} {p n : Nat}

theorem reverse_lt {i : Nat} (hi : i < 16) : reverse i < 16 := by unfold reverse; omega

/-! ## Sixteen lanes -/

theorem finish_start (x : Block) (h : CV) (t n fl : Nat) : [x.words.getD 0 0 ^^^ x.words.getD 8 0, x.words.getD 1 0 ^^^ x.words.getD 9 0, x.words.getD 2 0 ^^^ x.words.getD 10 0,
    x.words.getD 3 0 ^^^ x.words.getD 11 0, x.words.getD 4 0 ^^^ x.words.getD 12 0, x.words.getD 5 0 ^^^ x.words.getD 13 0, x.words.getD 6 0 ^^^ x.words.getD 14 0,
    x.words.getD 7 0 ^^^ x.words.getD 15 0, x.words.getD 8 0 ^^^ (start h t n fl).words.getD 0 0, x.words.getD 9 0 ^^^ (start h t n fl).words.getD 1 0,
    x.words.getD 10 0 ^^^ (start h t n fl).words.getD 2 0, x.words.getD 11 0 ^^^ (start h t n fl).words.getD 3 0, x.words.getD 12 0 ^^^ (start h t n fl).words.getD 4 0,
    x.words.getD 13 0 ^^^ (start h t n fl).words.getD 5 0, x.words.getD 14 0 ^^^ (start h t n fl).words.getD 6 0, x.words.getD 15 0 ^^^ (start h t n fl).words.getD 7 0] =
      (FastBlakeModel.finish x h).words := rfl

theorem lane16_eq {cvs ms rs : List Nat} {hs : Nat → CV} {bs : Nat → Block} {c : Nat → Nat} {n fl i : Nat} (C : Cvs 16 cvs hs) (B : Blocks 16 ms bs) (R : Rest 16 rs c n fl) (hi : i < 16)
    (hc : c i < 2 ^ 64) : lane16 cvs ms rs i = (compress (hs i) (bs i) (c i) n fl).words := by
  unfold lane16
  extract_lets v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  have e0 : v0 = (start (hs i) (c i) n fl).words := by
    unfold v0
    rw [C.at (q := i) (j := 0) hi (by decide) (by omega), C.at (q := i + 16) (j := 1) hi (by decide) (by omega), C.at (q := i + 32) (j := 2) hi (by decide) (by omega),
      C.at (q := i + 48) (j := 3) hi (by decide) (by omega), C.at (q := i + 64) (j := 4) hi (by decide) (by omega), C.at (q := i + 80) (j := 5) hi (by decide) (by omega),
      C.at (q := i + 96) (j := 6) hi (by decide) (by omega), C.at (q := i + 112) (j := 7) hi (by decide) (by omega), R.at (q := i) (j := 0) hi (by decide) (by omega),
      R.at (q := i + 16) (j := 1) hi (by decide) (by omega), R.at (q := i + 32) (j := 2) hi (by decide) (by omega), R.at (q := i + 48) (j := 3) hi (by decide) (by omega)]
    exact start_lane hc
  have e2 : v2 = (bs i).words := block_of fun j hj => B i hi j hj
  clear_value v0 v2; subst e0 e2
  rw [show v15 = (rounds 7 (start (hs i) (c i) n fl) (bs i)).words from seven _ _]
  exact finish_start _ (hs i) _ _ _

theorem group16_block_eq {cvs ms rs : List Nat} {hs : Nat → CV} {bs : Nat → Block} {c : Nat → Nat} {n fl : Nat} (C : Cvs 16 cvs hs) (B : Blocks 16 ms bs) (R : Rest 16 rs c n fl)
    (hc : ∀ i, i < 16 → c i < 2 ^ 64) : Blocks 16 (group16_block cvs ms rs) fun i => compress (hs i) (bs i) (c i) n fl := fun i hi j hj => by
  unfold group16_block; dsimp only
  rw [getD_map (by omega), show (16 * j + i) % 16 = i by omega, show (16 * j + i) / 16 = j by omega, getD_map hi, lane16_eq C B R hi (hc i hi)]

theorem first_getD (b : Block) {j : Nat} (hj : j < 8) : b.words.getD j 0 = b.first.words.getD j 0 := by
  match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem first_half {t : List Nat} {bs : Nat → Block} (B : Blocks 16 t bs) : Cvs 16 ((List.range 128).map fun k => t.getD k 0) fun i => (bs i).first := fun i hi j hj => by
  rw [getD_map (by omega), ← first_getD _ hj]; exact B i hi j (by omega)

theorem iv_lanes (f : Nat → Nat) (hf : ∀ i, i < 16 → ∀ j, j < 8 → f (16 * j + i) = j) :
    Cvs 16 ((List.range 128).map fun k => iv.words.getD (f k) 0) fun _ => iv := fun i hi j hj => by rw [getD_map (by omega), hf i hi j hj]

/-! ## The leaves of four parts of the message -/

/-- The number of the chunk of each lane, where the four parts begin with these. -/
abbrev chunk (ts : List Nat) (i : Nat) : Nat := ts.getD (reverse i / 4) 0 + reverse i % 4

/-- Four parts of the message, n bytes each, `d` behind where the chunk begins. -/
def Four (msg ts : List Nat) (d n : Nat) (a b c e : List Nat) : Prop := ∀ q, q < 4 → At msg (1024 * ts.getD q 0 + d) n ([a, b, c, e].getD q [])

theorem Four.of {t0 t1 t2 t3 d : Nat} {a b c e : List Nat} (h0 : At msg (1024 * t0 + d) n a) (h1 : At msg (1024 * t1 + d) n b) (h2 : At msg (1024 * t2 + d) n c) (h3 : At msg (1024 * t3 + d) n e) :
    Four msg [t0, t1, t2, t3] d n a b c e := fun q hq => by
  match q, hq with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3

theorem Four.cut {ts a b c e : List Nat} {d d' i j m : Nat} (h : Four msg ts d n a b c e) (ij : i + m = j) (le : j ≤ n) (to : d + i = d') :
    Four msg ts d' m (a.extract i j) (b.extract i j) (c.extract i j) (e.extract i j) := fun q hq => by
  have := (h q hq).cut (q := 1024 * ts.getD q 0 + d') ij le (by omega)
  match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ => exact this

theorem columns_eq {ts a b c e : List Nat} {d : Nat} (F : Four msg ts d 3136 a b c e) : Blocks 16 (columns a b c e) fun i => FastBlakeModel.block msg (1024 * chunk ts i + d) 64 := fun i hi j hj => by
  have r := reverse_lt hi
  have w : ∀ q, q < 4 → [wordsOf a, wordsOf b, wordsOf c, wordsOf e].getD q [] = wordsOf ([a, b, c, e].getD q []) := fun q hq => by match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  unfold columns; dsimp only
  rw [getD_map (by omega), show (16 * j + i) % 16 = i by omega, show (16 * j + i) / 16 = j by omega, w _ (by omega)]
  exact (F _ (by omega)).word (b := 1024 * (reverse i % 4)) (by omega) hj (by omega) (by unfold chunk; omega)

variable {ts cvs ct a b d e : List Nat} {j : Nat}

theorem step16_eq (F : Four msg ts (64 * j) 3136 a b d e) (C : Cvs 16 cvs (chains msg (chunk ts) j)) (T : Counters 16 ct (chunk ts)) (hc : ∀ i, i < 16 → chunk ts i < 2 ^ 64) (fl : Nat) :
    Cvs 16 (step16 cvs a b d e ct fl) (next msg (chunk ts) j fl) :=
  first_half (group16_block_eq C (columns_eq F) (T.rest 64 fl) hc)

theorem four_steps_eq (F : Four msg ts (64 * j) 3328 a b d e) (C : Cvs 16 cvs (chains msg (chunk ts) j)) (T : Counters 16 ct (chunk ts)) (hc : ∀ i, i < 16 → chunk ts i < 2 ^ 64) (fl : Nat) :
    Cvs 16 (four_steps cvs a b d e ct (if j = 0 then 1 else 0) fl) (next msg (chunk ts) (j + 3) fl) := by
  have x := step16_eq (F.cut (i := 0) (j := 3136) rfl (by omega) rfl) C T hc (if j = 0 then 1 else 0); rw [next_chain] at x
  have y := step16_eq (F.cut (i := 64) (j := 3200) rfl (by omega) (by omega)) x T hc 0; rw [show next msg (chunk ts) (j + 1) 0 = _ from next_chain (j + 1)] at y
  have z := step16_eq (F.cut (i := 128) (j := 3264) rfl (by omega) (by omega)) y T hc 0; rw [show next msg (chunk ts) (j + 1 + 1) 0 = _ from next_chain (j + 1 + 1)] at z
  exact step16_eq (F.cut (i := 192) (j := 3328) rfl (by omega) (by omega)) z T hc fl

theorem leaves16_eq {t0 t1 t2 t3 : Nat} (F : Four msg [t0, t1, t2, t3] 0 4096 a b d e) (lt : msg.length < 2 ^ 64) : Cvs 16 (leaves16 a b d e t0 t1 t2 t3) (leaves msg (chunk [t0, t1, t2, t3])) := by
  have hc : ∀ i, i < 16 → chunk [t0, t1, t2, t3] i < 2 ^ 64 := fun i hi => by have := (F (reverse i / 4) (by have := reverse_lt hi; omega)).inside; unfold chunk; omega
  unfold leaves16
  extract_lets v0 v2 v3 v5 v7 v8 v9 v10
  have C : Cvs 16 v2 (chains msg (chunk [t0, t1, t2, t3]) 0) := iv_lanes (fun k => k / 16) fun i hi j hj => by omega
  have T : Counters 16 v7 (chunk [t0, t1, t2, t3]) := fun i hi j hj => by
    unfold v7 v5; rw [getD_map (by omega)]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [ite_eq_left (by omega), getD_map (by omega), show 16 * 0 + i = i by omega]; exact congrArg (· % 4294967296) (Nat.mod_eq_of_lt (hc i hi))
    · rw [ite_eq_right (by omega), getD_map (by omega), show 16 * 1 + i - 16 = i by omega]; exact congrArg (fun x => x / 4294967296 % 4294967296) (Nat.mod_eq_of_lt (hc i hi))
  have x := four_steps_eq (j := 0) (F.cut (i := 0) (j := 3328) rfl (by omega) rfl) C T hc 0; rw [show next msg (chunk [t0, t1, t2, t3]) (0 + 3) 0 = _ from next_chain 3] at x
  have y := four_steps_eq (j := 4) (F.cut (i := 256) (j := 3584) rfl (by omega) rfl) x T hc 0; rw [show next msg (chunk [t0, t1, t2, t3]) (4 + 3) 0 = _ from next_chain 7] at y
  have z := four_steps_eq (j := 8) (F.cut (i := 512) (j := 3840) rfl (by omega) rfl) y T hc 0; rw [show next msg (chunk [t0, t1, t2, t3]) (8 + 3) 0 = _ from next_chain 11] at z
  have w := four_steps_eq (j := 12) (F.cut (i := 768) (j := 4096) rfl (by omega) rfl) z T hc 2; rw [show next msg (chunk [t0, t1, t2, t3]) (12 + 3) 2 = _ from next_leaf] at w
  exact w

/-! ## The leaves of 32 KiB: twice sixteen lanes, for the even and the odd chunks -/

/-- Two tables, one behind the other: `hs 0` and `hs 1`. -/
def Two (t : List Nat) (hs : Nat → Nat → CV) : Prop := ∀ k, k < 2 → ∀ i, i < 16 → ∀ j, j < 8 → t.getD (128 * k + (16 * j + i)) 0 = (hs k i).words.getD j 0

/-- The number of the chunk in lane i of table k. -/
abbrev nth (first k i : Nat) : Nat := first + 2 * reverse i + k

/-- The numbers of the chunks, in two words, for both tables. -/
def Numbers (t : List Nat) (first : Nat) : Prop :=
  ∀ k, k < 2 → ∀ i, i < 16 → t.getD (32 * k + i) 0 = nth first k i % 4294967296 ∧ t.getD (32 * k + (16 + i)) 0 = nth first k i / 4294967296 % 4294967296

variable {t : List Nat} {hs : Nat → Nat → CV} {first : Nat}

theorem side_eq {d : Nat} (h : At msg (1024 * first + d) 31808 s) (C : Two t hs) (T : Numbers ct first) (hc : ∀ k, k < 2 → ∀ i, i < 16 → nth first k i < 2 ^ 64) (fl : Nat) {k : Nat} (hk : k < 2) :
    Blocks 16 (side t s ct fl k) fun i => compress (hs k i) (FastBlakeModel.block msg (1024 * nth first k i + d) 64) (nth first k i) 64 fl := by
  unfold side; dsimp only
  refine group16_block_eq (hs := hs k) (bs := fun i => FastBlakeModel.block msg (1024 * nth first k i + d) 64) (fun i hi j hj => ?_) (fun i hi j hj => ?_)
    (rest_of (f := fun q => ct.getD (32 * k + q) 0) (T k hk) 64 fl) (hc k hk)
  · rw [getD_map (by omega)]; exact C k hk i hi j hj
  · have := reverse_lt hi
    rw [getD_map (by omega), show (16 * j + i) % 16 = i by omega, show (16 * j + i) / 16 = j by omega]
    exact h.word (b := 1024 * (2 * reverse i + k)) (by omega) hj (by omega) (by unfold nth; omega)

theorem dual_eq (h : At msg (1024 * first + 64 * j) 31808 s) (C : Two t fun k => chains msg (nth first k) j) (T : Numbers ct first) (hc : ∀ k, k < 2 → ∀ i, i < 16 → nth first k i < 2 ^ 64) (fl : Nat) :
    Two (dual t s ct fl) fun k => next msg (nth first k) j fl := fun k hk i hi q hq => by
  have S := side_eq h C T hc fl hk i hi q (by omega)
  rw [first_getD _ hq] at S
  unfold dual; dsimp only
  rw [getD_map (by omega)]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [ite_eq_left (by omega), show 128 * 0 + (16 * q + i) = 16 * q + i by omega]; exact S
  · rw [ite_eq_right (by omega), show 128 * 1 + (16 * q + i) - 128 = 16 * q + i by omega]; exact S

/-- 2, 4 and 8 blocks one after the other. The first of all has the flag 1, the last has `fl`. -/
theorem chain2_eq (h : At msg (1024 * first + 64 * j) 31872 s) (C : Two t fun k => chains msg (nth first k) j) (T : Numbers ct first) (hc : ∀ k, k < 2 → ∀ i, i < 16 → nth first k i < 2 ^ 64) (fl : Nat) :
    Two (chain2 t s ct (if j = 0 then 1 else 0) fl) fun k => next msg (nth first k) (j + 1) fl := by
  have x := dual_eq (h.cut (i := 0) (j := 31808) rfl (by omega) rfl) C T hc (if j = 0 then 1 else 0); simp only [next_chain] at x
  exact dual_eq (h.cut (i := 64) (j := 31872) rfl (by omega) (by omega)) x T hc fl

theorem chain4_eq (h : At msg (1024 * first + 64 * j) 32000 s) (C : Two t fun k => chains msg (nth first k) j) (T : Numbers ct first) (hc : ∀ k, k < 2 → ∀ i, i < 16 → nth first k i < 2 ^ 64) (fl : Nat) :
    Two (chain4 t s ct (if j = 0 then 1 else 0) fl) fun k => next msg (nth first k) (j + 3) fl := by
  have x := chain2_eq (h.cut (i := 0) (j := 31872) rfl (by omega) rfl) C T hc 0; simp only [show ∀ c, next msg c (j + 1) 0 = _ from fun _ => next_chain (j + 1)] at x
  exact chain2_eq (j := j + 2) (h.cut (i := 128) (j := 32000) rfl (by omega) (by omega)) x T hc fl

theorem chain8_eq (h : At msg (1024 * first + 64 * j) 32256 s) (C : Two t fun k => chains msg (nth first k) j) (T : Numbers ct first) (hc : ∀ k, k < 2 → ∀ i, i < 16 → nth first k i < 2 ^ 64) (fl : Nat) :
    Two (chain8 t s ct (if j = 0 then 1 else 0) fl) fun k => next msg (nth first k) (j + 7) fl := by
  have x := chain4_eq (h.cut (i := 0) (j := 32000) rfl (by omega) rfl) C T hc 0; simp only [show ∀ c, next msg c (j + 3) 0 = _ from fun _ => next_chain (j + 3)] at x
  exact chain4_eq (j := j + 4) (h.cut (i := 256) (j := 32256) rfl (by omega) (by omega)) x T hc fl

theorem leaves32_eq (h : At msg (1024 * first) 32768 s) (lt : msg.length < 2 ^ 64) : Two (leaves32 s first) fun k => leaves msg (nth first k) := by
  have := h.inside
  have hc : ∀ k, k < 2 → ∀ i, i < 16 → nth first k i < 2 ^ 64 := fun k hk i hi => by have := reverse_lt hi; unfold nth; omega
  unfold leaves32
  extract_lets v0 v2 v4 v6 v7
  have C : Two v2 fun k => chains msg (nth first k) 0 := fun k hk i hi j hj => by
    unfold v2; rw [getD_map (by omega), show (128 * k + (16 * j + i)) / 16 % 8 = j by omega]; rfl
  have T : Numbers v6 first := fun k hk i hi => by
    have n : v4.getD (k * 16 + i) 0 = nth first k i := by
      unfold v4; rw [getD_map (by omega), show (k * 16 + i) % 16 = i by omega, show (k * 16 + i) / 16 = k by omega]; exact Nat.mod_eq_of_lt (hc k hk i hi)
    constructor
    · unfold v6; rw [getD_map (by omega), ite_eq_left (by omega), show (32 * k + i) / 32 * 16 + (32 * k + i) % 16 = k * 16 + i by omega, n]
    · unfold v6; rw [getD_map (by omega), ite_eq_right (by omega), show (32 * k + (16 + i)) / 32 * 16 + (32 * k + (16 + i)) % 16 = k * 16 + i by omega, n]
  have x := chain8_eq (j := 0) (h.cut (i := 0) (j := 32256) rfl (by omega) rfl) C T hc 0; simp only [show ∀ c, next msg c (0 + 7) 0 = _ from fun _ => next_chain 7] at x
  have y := chain8_eq (j := 8) (h.cut (i := 512) (j := 32768) rfl (by omega) rfl) x T hc 2; simp only [show ∀ c, next msg c (8 + 7) 2 = _ from fun _ => next_leaf] at y
  exact y

theorem parent_getD (l r : CV) {j : Nat} (hj : j < 16) : (parentBlock l r).words.getD j 0 = if j < 8 then l.words.getD j 0 else r.words.getD (j - 8) 0 := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

theorem parents_eq (C : Two t hs) : Cvs 16 (parents t) fun i => parent (hs 0 i) (hs 1 i) 4 := by
  refine first_half (group16_block_eq (hs := fun _ => iv) (bs := fun i => parentBlock (hs 0 i) (hs 1 i)) (c := fun _ => 0) (iv_lanes (fun k => k / 16) fun i hi j hj => by omega) (fun i hi j hj => ?_)
    (rest_of (f := fun _ => 0 % 4294967296) (fun _ _ => ⟨rfl, rfl⟩) 64 4) fun _ _ => by decide)
  dsimp only
  rw [parent_getD _ _ hj]
  split
  · next low => rw [← C 0 (by decide) i hi j low]; congr 1; omega
  · next high => rw [← C 1 (by decide) i hi (j - 8) (by omega)]; congr 1; omega

/-! ## The tree over sixteen lanes -/

/-- The two lanes whose parent comes to lane i. -/
def leftOf (w i : Nat) : Nat := if w ≥ 8 then i % 8 else if w ≥ 4 then i % 4 else i / 4 * 4 + i % 2
def rightOf (w i : Nat) : Nat := if w ≥ 8 then leftOf w i + 8 else if w ≥ 4 then leftOf w i + 4 else leftOf w i + 2

theorem parent_row_eq {hs : Nat → CV} (C : Cvs 16 t hs) (w : Nat) (hw : ∀ i, i < 16 → leftOf w i < 16 ∧ rightOf w i < 16) :
    Cvs 16 (parent_row t w) fun i => parent (hs (leftOf w i)) (hs (rightOf w i)) 4 := fun i hi j hj => by
  unfold parent_row; dsimp only
  rw [getD_map (by omega), show (16 * j + i) % 16 = i by omega, show (16 * j + i) / 16 = j by omega, getD_map hi]
  have e : parent_lane t w i = parent_value (hs (leftOf w i)).words (hs (rightOf w i)).words 4 := by
    unfold parent_lane; dsimp only
    rw [← cv_of fun j hj => C _ (hw i hi).1 j hj, ← cv_of fun j hj => C _ (hw i hi).2 j hj]; rfl
  rw [e, parent_value_eq _ _ (by decide)]

theorem end_pair_eq {hs : Nat → CV} (C : Cvs 16 t hs) (root : Bool) {gap : Nat} (hg : gap = 4 ∨ gap = 2 ∨ gap = 1) :
    end_pair t (rootFlag root) gap = (parent (hs 0) (hs gap) (rootFlag root + 4)).words := by
  have r8 : rootFlag root + 4 < 2 ^ 32 := by cases root <;> decide
  unfold end_pair; dsimp only
  rw [cv_of fun j hj => C.at (i := 0) (by decide) hj (by omega)]
  rcases hg with rfl | rfl | rfl
  · rw [ite_eq_left (by decide), cv_of fun j hj => C.at (i := 4) (by decide) hj (by omega), parent_value_eq _ _ r8]
  · rw [ite_eq_right (by decide), ite_eq_left (by decide), cv_of fun j hj => C.at (i := 2) (by decide) hj (by omega), parent_value_eq _ _ r8]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), cv_of fun j hj => C.at (i := 1) (by decide) hj (by omega), parent_value_eq _ _ r8]

/-- Lane i has the hash of the `m` bytes that begin `h * (reverse (i % w) % M)` bytes behind q: w lanes are different, and there are M pieces of h bytes in all. -/
def Row (msg : List Nat) (q h M m w : Nat) (t : List Nat) : Prop := Cvs 16 t fun i => serial (operations msg) (q + h * (reverse (i % w) % M)) m false

/-- One row up in the tree: half as many lanes are different, and each has twice as many bytes. -/
theorem Row.up {q h M m m' k : Nat} (w : Nat) (R : Row msg q h M m (2 * w) t) (hm : m = 1024 * 2 ^ k) (hm' : m' = 1024 * 2 ^ (k + 1))
    (f : ∀ i, i < 16 → leftOf w i < 16 ∧ rightOf w i < 16 ∧ reverse (leftOf w i % (2 * w)) % M = reverse (i % w) % M ∧
      h * (reverse (rightOf w i % (2 * w)) % M) = h * (reverse (i % w) % M) + m) : Row msg q h M m' w (parent_row t w) := fun i hi j hj => by
  rw [parent_row_eq R w (fun i hi => ⟨(f i hi).1, (f i hi).2.1⟩) i hi j hj]; dsimp only
  rw [serial_two msg _ k m' m false hm' hm, (f i hi).2.2.1, (f i hi).2.2.2, Nat.add_assoc]; rfl

theorem Row.top {q h M m m' k w gap : Nat} (R : Row msg q h M m w t) (hm : m = 1024 * 2 ^ k) (hm' : m' = 1024 * 2 ^ (k + 1)) (hg : gap = 4 ∨ gap = 2 ∨ gap = 1)
    (f : h * (reverse (0 % w) % M) = 0 ∧ h * (reverse (gap % w) % M) = m) (root : Bool) : end_pair t (rootFlag root) gap = (serial (operations msg) q m' root).words := by
  rw [end_pair_eq R root hg, f.1, f.2, serial_two msg q k m' m root hm' hm, Nat.add_zero]

/-- The hash of 16, 8 or 4 KiB. -/
theorem group_value_eq {c q m : Nat} (h : At msg (1024 * c) n s) (lt : msg.length < 2 ^ 64) (whole : q % 1024 = 0) (le : q + m ≤ n) (hm : m = 16384 ∨ m = 8192 ∨ m = 4096) (root : Bool) :
    group_value s q m c (rootFlag root) = (serial (operations msg) (1024 * c + q) m root).words := by
  obtain ⟨first, f⟩ : ∃ first, c + q / 1024 = first := ⟨_, rfl⟩
  have e : 1024 * c + q = 1024 * first := by omega
  -- what sixteen lanes with chunks from four parts have at the start
  have go {M t0 t1 t2 t3 : Nat} {x y z w : List Nat} (F : Four msg [t0, t1, t2, t3] 0 4096 x y z w) (at_ : ∀ r, r < 16 → [t0, t1, t2, t3].getD (r / 4) 0 + r % 4 = first + r % M) :
      Row msg (1024 * first) 1024 M 1024 (2 * 8) (leaves16 x y z w t0 t1 t2 t3) := fun i hi j hj => by
    rw [leaves16_eq F lt i hi j hj]; dsimp only
    rw [show i % (2 * 8) = i by omega, serial_small _ _ _ _ (Nat.le_refl _), show leaves msg (chunk [t0, t1, t2, t3]) i = (operations msg).leaf (1024 * chunk [t0, t1, t2, t3] i) 1024 false from rfl,
      show chunk [t0, t1, t2, t3] i = first + reverse i % M from at_ _ (reverse_lt hi), Nat.mul_add]
  have p0 (b : 4096 ≤ m) : At msg (1024 * first + 0) 4096 (s.extract q (q + 4096)) := h.cut rfl (by omega) (by omega)
  have p1 (b : 8192 ≤ m) : At msg (1024 * (first + 4) + 0) 4096 (s.extract (q + 4096) (q + 8192)) := h.cut (by omega) (by omega) (by omega)
  have p2 (b : 12288 ≤ m) : At msg (1024 * (first + 8) + 0) 4096 (s.extract (q + 8192) (q + 12288)) := h.cut (by omega) (by omega) (by omega)
  have p3 (b : 16384 ≤ m) : At msg (1024 * (first + 12) + 0) 4096 (s.extract (q + 12288) (q + 16384)) := h.cut (by omega) (by omega) (by omega)
  have sum {t0 t1 t2 t3 M : Nat} (a : ∀ r, r < 4 → t0 + r = first + r % M ∧ t1 + r = first + (4 + r) % M ∧ t2 + r = first + (8 + r) % M ∧ t3 + r = first + (12 + r) % M) (r : Nat) (hr : r < 16) :
      [t0, t1, t2, t3].getD (r / 4) 0 + r % 4 = first + r % M := by
    have ⟨a, b, c, d⟩ := a (r % 4) (by omega)
    rcases (show r / 4 = 0 ∨ r / 4 = 1 ∨ r / 4 = 2 ∨ r / 4 = 3 by omega) with z | z | z | z <;> rw [z]
    · exact a.trans (by rw [show r % 4 = r by omega])
    · exact b.trans (by rw [show 4 + r % 4 = r by omega])
    · exact c.trans (by rw [show 8 + r % 4 = r by omega])
    · exact d.trans (by rw [show 12 + r % 4 = r by omega])
  rw [e]; unfold group_value; dsimp only; rw [f]
  rcases hm with rfl | rfl | rfl
  · rw [ite_eq_left (by decide)]
    have R := go (M := 16) (.of (p0 (by decide)) (p1 (by decide)) (p2 (by decide)) (p3 (by decide))) (sum fun r hr => by omega)
    have R := R.up 8 (k := 0) (m' := 2048) rfl rfl (by decide +kernel)
    have R := R.up 4 (k := 1) (m' := 4096) rfl rfl (by decide +kernel)
    have R := R.up 2 (k := 2) (m' := 8192) rfl rfl (by decide +kernel)
    exact R.top (k := 3) (m' := 16384) rfl rfl (.inr (.inr rfl)) (by decide +kernel) root
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    have R := go (M := 8) (.of (p0 (by decide)) (p1 (by decide)) (p0 (by decide)) (p1 (by decide))) (sum fun r hr => by omega)
    have R := R.up 8 (k := 0) (m' := 2048) rfl rfl (by decide +kernel)
    have R := R.up 4 (k := 1) (m' := 4096) rfl rfl (by decide +kernel)
    exact R.top (k := 2) (m' := 8192) rfl rfl (.inr (.inl rfl)) (by decide +kernel) root
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    have R := go (M := 4) (.of (p0 (by decide)) (p0 (by decide)) (p0 (by decide)) (p0 (by decide))) (sum fun r hr => by omega)
    have R := R.up 8 (k := 0) (m' := 2048) rfl rfl (by decide +kernel)
    exact R.top (k := 1) (m' := 4096) rfl rfl (.inl rfl) (by decide +kernel) root

theorem group32_eq (h : At msg (1024 * first) 32768 s) (lt : msg.length < 2 ^ 64) (root : Bool) : group32 s first (rootFlag root) = (serial (operations msg) (1024 * first) 32768 root).words := by
  have R : Row msg (1024 * first) 2048 16 2048 (2 * 8) (pairs s first) := fun i hi j hj => by
    have := reverse_lt hi
    rw [pairs, parents_eq (leaves32_eq h lt) i hi j hj]; dsimp only
    rw [show i % (2 * 8) = i by omega, show reverse i % 16 = reverse i by omega, serial_two msg _ 0 2048 1024 false rfl rfl, serial_small _ _ _ _ (Nat.le_refl _), serial_small _ _ _ _ (Nat.le_refl _),
      show 1024 * first + 2048 * reverse i = 1024 * nth first 0 i by unfold nth; omega, show 1024 * nth first 0 i + 1024 = 1024 * nth first 1 i by unfold nth; omega]; rfl
  have R := R.up 8 (k := 1) (m' := 4096) rfl rfl (by decide +kernel)
  have R := R.up 4 (k := 2) (m' := 8192) rfl rfl (by decide +kernel)
  have R := R.up 2 (k := 3) (m' := 16384) rfl rfl (by decide +kernel)
  exact R.top (k := 4) (m' := 32768) rfl rfl (.inr (.inr rfl)) (by decide +kernel) root

theorem tree_at_eq {b : Nat} (h : At msg (1024 * b) n s) (lt : msg.length < 2 ^ 64) : ∀ k q m (root : Bool), q % 1024 = 0 → 1 ≤ m → m ≤ 1024 * 2 ^ k → q + m ≤ n →
    tree_at s q m (1024 * 2 ^ k - 1) b (rootFlag root) = (serial (operations msg) (1024 * b + q) m root).words := by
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
    by_cases all : m = 32768
    · subst all
      have e : 1024 * b + q = 1024 * (b + q / 1024) := by omega
      rw [ite_eq_left rfl, group32_eq (first := b + q / 1024) (h.cut rfl at_ e) lt, e]
    rw [ite_eq_right all]
    by_cases group : m = 16384 ∨ m = 8192 ∨ m = 4096
    · rw [← group_value_eq h lt whole at_ group root]
      rcases group with rfl | rfl | rfl
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (by decide), ite_eq_left rfl]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rw [ite_eq_right fun e => group (.inl e), ite_eq_right fun e => group (.inr (.inl e)), ite_eq_right fun e => group (.inr (.inr e)),
      show (1024 * (2 ^ k * 2) - 1) / 2 = 1024 * 2 ^ k - 1 by omega, show 1024 * 2 ^ k - 1 + 1 = 1024 * 2 ^ k by omega]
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
    rw [side64, ite_eq_left rfl, block128_l64, show group32 _ (128 * k) 0 = _ from group32_eq (h.cut rfl (by decide) rfl) lt false,
      show group32 _ (128 * k + 32) 0 = _ from group32_eq (h.cut rfl (by decide) (by omega)) lt false, parent_value_eq _ _ (by decide),
      serial_two msg _ 5 65536 32768 false rfl rfl, show 131072 * k = 1024 * (128 * k) by omega, show 1024 * (128 * k) + 32768 = 1024 * (128 * k + 32) by omega]; rfl
  right {k b} h := by
    have h : At msg (1024 * (128 * k)) 131072 b := by rwa [show 1024 * (128 * k) = 131072 * k by omega]
    rw [side64, ite_eq_right (by decide), block128_r64, show group32 _ (128 * k + 64) 0 = _ from group32_eq (h.cut rfl (by decide) (by omega)) lt false,
      show group32 _ (128 * k + 96) 0 = _ from group32_eq (h.cut rfl (by decide) (by omega)) lt false,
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

theorem x86_64 {msg : List Nat} (small : ∀ b ∈ msg, b < 256) (lt : msg.length < 2 ^ 64) : hex64_nl (bytesOf (b3_hash msg)) = b3stdinOutput msg := by
  rw [show b3_hash msg = Fast.hash side64 tail_cv msg by unfold b3_hash Fast.hash; rw [state_eq, state_eq]; rfl, hash_eq (parts lt) small lt]
  exact hex_eq _

end FastX86
