import FastB3Defs

/-!
# What both contracts say

The definitions in a contract work on lists of bytes, the proof (`Blake3Words.lean`) on structures of 32-bit words. Here is, for each definition that the
two contracts share, what it is in the model: a block, a leaf of up to 1024 bytes, the table of subtrees, the tree over the whole message. The one thing that
each contract does in its own way is to hash many chunks side by side. `Parts` says what that has to give.
-/

namespace Fast
open Blake3Words FastBlakeModel
open InLean (readLE readLE_2 readLE_4 leBytes)

attribute [-simp] List.getD_eq_getElem?_getD

/-! ## Lists of numbers for the structures of the model -/

theorem getD_map {α : Type} {f : Nat → α} {d : α} {n i : Nat} (h : i < n) : ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem cv_of {f : Nat → Nat} {h : CV} (e : ∀ j, j < 8 → f j = h.words.getD j 0) : (List.range 8).map f = h.words := by
  change [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] = _
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]; rfl

theorem block_of {f : Nat → Nat} {m : Block} (e : ∀ j, j < 16 → f j = m.words.getD j 0) : (List.range 16).map f = m.words := by
  change [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15] = _
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide),
    e 8 (by decide), e 9 (by decide), e 10 (by decide), e 11 (by decide), e 12 (by decide), e 13 (by decide), e 14 (by decide), e 15 (by decide)]; rfl

theorem cv_small (h : CV) : ∀ w ∈ h.words, w < 4294967296 := by
  intro w m; simp only [CV.words, Quad.words, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> exact Fin.isLt _

theorem block_small (m : Block) : ∀ w ∈ m.words, w < 4294967296 := by
  intro w h; simp only [Block.words, Quad.words, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;> exact Fin.isLt _

theorem getD_small {l : List Nat} (h : ∀ w ∈ l, w < 4294967296) (k : Nat) : l.getD k 0 < 4294967296 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[k]? with
  | none => decide
  | some w => exact h w (List.mem_of_getElem? e)

/-! ## Words as their bytes -/

/-- The bytes of these words, the lowest of each first: so a contract holds a list of words. -/
abbrev bytes (ws : List Nat) : List Nat := ws.flatMap (leBytes 4)
/-- A hash, as a contract holds it. -/
abbrev held (h : CV) : List Nat := bytes h.words

theorem read4 (s : List Nat) (o : Nat) : readLE s 4 o = s.getD o 0 + 256 * s.getD (o + 1) 0 + 65536 * s.getD (o + 2) 0 + 16777216 * s.getD (o + 3) 0 := by
  rw [readLE_4, readLE_2, readLE_2]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega

/-- Byte r of word k. -/
theorem bytes_getD : ∀ (ws : List Nat) (k r : Nat), r < 4 → (bytes ws).getD (4 * k + r) 0 = ws.getD k 0 / 256 ^ r % 256
  | [], k, r, _ => by simp only [bytes, List.flatMap_nil, List.getD_nil, Nat.zero_div, Nat.zero_mod]
  | w :: ws, 0, r, h => by
    match r, h with
    | 0, _ => exact congrArg (· % 256) (Nat.div_one w).symm
    | 1, _ => rfl
    | 2, _ => exact congrArg (· % 256) (Nat.div_div_eq_div_mul w 256 256)
    | 3, _ => exact congrArg (· % 256) (by show w / 256 / 256 / 256 = w / 256 ^ 3; omega)
  | w :: ws, k + 1, r, h => by rw [show 4 * (k + 1) + r = 4 * k + r + 1 + 1 + 1 + 1 by omega]; exact bytes_getD ws k r h

theorem read_bytes (ws : List Nat) (k : Nat) : readLE (bytes ws) 4 (4 * k) = ws.getD k 0 % 4294967296 := by
  rw [read4, show (bytes ws).getD (4 * k) 0 = _ from bytes_getD ws k 0 (by decide), bytes_getD _ _ _ (by decide), bytes_getD _ _ _ (by decide), bytes_getD _ _ _ (by decide)]; omega

theorem read_table {f : Nat → Nat} {n k : Nat} (h : k < n) : readLE (bytes ((List.range n).map f)) 4 (4 * k) = f k % 4294967296 := by rw [read_bytes, getD_map h]
theorem read_small {ws : List Nat} (h : ∀ w ∈ ws, w < 4294967296) {o : Nat} (e : o % 4 = 0) : readLE (bytes ws) 4 o = ws.getD (o / 4) 0 := by
  rw [show o = 4 * (o / 4) by omega, read_bytes, Nat.mod_eq_of_lt (getD_small h _)]; congr 1; omega
theorem read_cv (h : CV) {o : Nat} (e : o % 4 = 0) : readLE (held h) 4 o = h.words.getD (o / 4) 0 := read_small (cv_small h) e
theorem read_block (m : Block) {o : Nat} (e : o % 4 = 0) : readLE (bytes m.words) 4 o = m.words.getD (o / 4) 0 := read_small (block_small m) e
theorem cv_mod (h : CV) (j : Nat) : h.words.getD j 0 % 4294967296 = h.words.getD j 0 := Nat.mod_eq_of_lt (getD_small (cv_small h) j)
theorem block_mod (m : Block) (j : Nat) : m.words.getD j 0 % 4294967296 = m.words.getD j 0 := Nat.mod_eq_of_lt (getD_small (block_small m) j)
theorem word_cv (h : CV) (j : Nat) : readLE (held h) 4 (4 * j) = h.words.getD j 0 := by rw [read_bytes, cv_mod]
theorem word_block (m : Block) (j : Nat) : readLE (bytes m.words) 4 (4 * j) = m.words.getD j 0 := by rw [read_bytes, block_mod]
theorem read_quad (x y z w : Word) {o : Nat} (e : o % 4 = 0) : readLE (bytes [x.val, y.val, z.val, w.val]) 4 o = [x.val, y.val, z.val, w.val].getD (o / 4) 0 :=
  read_small (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl | rfl) <;> exact Fin.isLt _) e

/-- Bytes are the bytes of the words that they make. -/
theorem bytes_read {s : List Nat} {n : Nat} (len : s.length = 4 * n) (small : ∀ i, s.getD i 0 < 256) : bytes ((List.range n).map fun j => readLE s 4 (4 * j)) = s := by
  have length (ws : List Nat) : (bytes ws).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [bytes, List.flatMap_cons, List.length_append, ← bytes, ih, List.length_cons]; show 4 + _ = _; omega
  apply List.ext_getElem
  · rw [length, List.length_map, List.length_range, len]
  · intro i a b
    have at_ {l : List Nat} (h : i < l.length) : l[i] = l.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ i = 4 * k + r := ⟨i / 4, i % 4, by omega, by omega⟩
    rw [at_ a, at_ b, bytes_getD _ _ _ hr, getD_map (by omega), read4]
    have := small (4 * k); have := small (4 * k + 1); have := small (4 * k + 2); have := small (4 * k + 3)
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [Nat.reducePow, Nat.add_zero]; omega

/-! ## One block

A lemma that is `(rfl)`, and not `rfl`, leaves a step in a proof by `simp`: the kernel has no long way to find for itself. -/

theorem g_eq (x y z w a b : Word) : g (bytes [x.val, y.val, z.val, w.val]) a.val b.val = bytes (Quad.mix ⟨x, y, z, w⟩ a b).words := by
  unfold g; rw [read_quad _ _ _ _ rfl, read_quad _ _ _ _ rfl, read_quad _ _ _ _ rfl, read_quad _ _ _ _ rfl]; rfl
theorem permute_eq (m : Block) : permute_ (bytes m.words) = bytes (permute m).words := by
  unfold permute_; simp only [read_block, Nat.reduceMod, Nat.reduceDiv]; rfl
theorem round_eq (s m : Block) : round_ (bytes s.words) (bytes m.words) = bytes (round s m).words := by
  unfold round_
  simp only [read_block, Nat.reduceMod, Nat.reduceDiv]
  simp only [Block.words, Quad.words, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, g_eq, read_quad, Nat.reduceMod, Nat.reduceDiv]
  rfl

/-- Seven rounds, as the contracts write them. -/
theorem seven (s m : Block) :
    (let v1 := round_ (bytes s.words) (bytes m.words); let v2 := permute_ (bytes m.words); let v3 := round_ v1 v2; let v4 := permute_ v2; let v5 := round_ v3 v4; let v6 := permute_ v4
     let v7 := round_ v5 v6; let v8 := permute_ v6; let v9 := round_ v7 v8; let v10 := permute_ v8; let v11 := round_ v9 v10; let v12 := permute_ v10
     round_ v11 v12) = bytes (rounds 7 s m).words := by
  simp only [round_eq, permute_eq, rounds]

/-- The state at the end, from that after the rounds. -/
theorem finish_eq (x : Block) (h : CV) : [x.words.getD 0 0 ^^^ x.words.getD 8 0, x.words.getD 1 0 ^^^ x.words.getD 9 0, x.words.getD 2 0 ^^^ x.words.getD 10 0,
    x.words.getD 3 0 ^^^ x.words.getD 11 0, x.words.getD 4 0 ^^^ x.words.getD 12 0, x.words.getD 5 0 ^^^ x.words.getD 13 0, x.words.getD 6 0 ^^^ x.words.getD 14 0,
    x.words.getD 7 0 ^^^ x.words.getD 15 0, x.words.getD 8 0 ^^^ h.words.getD 0 0, x.words.getD 9 0 ^^^ h.words.getD 1 0, x.words.getD 10 0 ^^^ h.words.getD 2 0,
    x.words.getD 11 0 ^^^ h.words.getD 3 0, x.words.getD 12 0 ^^^ h.words.getD 4 0, x.words.getD 13 0 ^^^ h.words.getD 5 0, x.words.getD 14 0 ^^^ h.words.getD 6 0,
    x.words.getD 15 0 ^^^ h.words.getD 7 0] = (finish x h).words := rfl

/-- What the contracts make of the counter, the length and the flags. -/
theorem start_eq (h : CV) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    [h.words.getD 0 0, h.words.getD 1 0, h.words.getD 2 0, h.words.getD 3 0, h.words.getD 4 0, h.words.getD 5 0, h.words.getD 6 0, h.words.getD 7 0,
      1779033703, 3144134277, 1013904242, 2773480762,
      t % 4294967296, t / 4294967296 % 4294967296, (n + 4294967296 * fl) % 4294967296, (n + 4294967296 * fl) / 4294967296 % 4294967296] = (start h t n fl).words := by
  rw [show (n + 4294967296 * fl) % 4294967296 = n % 2 ^ 32 by omega, show (n + 4294967296 * fl) / 4294967296 % 4294967296 = fl % 2 ^ 32 by omega]; rfl

theorem compress16_eq (h : CV) (m : Block) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    compress16 (held h) (bytes m.words) t (n + 4294967296 * fl) = bytes (compress h m t n fl).words := by
  unfold compress16
  simp -zeta only [read_cv, Nat.reduceMod, Nat.reduceDiv]
  rw [start_eq h ht hn hf]
  extract_lets v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  rw [show v13 = bytes (rounds 7 (start h t n fl) m).words from seven (start h t n fl) m]
  simp only [read_block, Nat.reduceMod, Nat.reduceDiv]
  exact congrArg bytes (finish_eq _ h)

theorem finish_first (x : Block) (h : CV) : [x.words.getD 0 0 ^^^ x.words.getD 8 0, x.words.getD 1 0 ^^^ x.words.getD 9 0, x.words.getD 2 0 ^^^ x.words.getD 10 0,
    x.words.getD 3 0 ^^^ x.words.getD 11 0, x.words.getD 4 0 ^^^ x.words.getD 12 0, x.words.getD 5 0 ^^^ x.words.getD 13 0, x.words.getD 6 0 ^^^ x.words.getD 14 0,
    x.words.getD 7 0 ^^^ x.words.getD 15 0] = (finish x h).first.words := rfl

theorem first_eq (x : Block) : (List.range 8).map (fun i => x.words.getD i 0) = x.first.words := rfl

theorem chaining_value_eq (h : CV) (m : Block) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    chaining_value (held h) (bytes m.words) t n fl = held (compress h m t n fl).first := by
  unfold chaining_value
  rw [Nat.mod_eq_of_lt (by omega), compress16_eq h m ht hn hf]
  exact congrArg bytes (Eq.trans (List.map_congr_left fun i _ => word_block _ i) (first_eq _))

theorem block_cv_eq (h : CV) {bs : List Nat} {m : Block} (w : bs = bytes m.words) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    block_cv (held h) bs t n fl = held (compress h m t n fl).first := by
  rw [block_cv, w, chaining_value_eq h m ht hn hf]

/-- The parent of two. -/
def parent (l r : CV) (fl : Nat) : CV := (compress iv (parentBlock l r) 0 64 fl).first

theorem parent_value_eq (l r : CV) {fl : Nat} (hf : fl < 2 ^ 32) : parent_value (held l) (held r) fl = held (parent l r fl) := by
  unfold parent_value
  simp -zeta only [read_cv, Nat.reduceMod, Nat.reduceDiv]
  exact block_cv_eq iv (m := parentBlock l r) rfl (by decide) (by decide) hf

/-! ## A part of the message -/

/-- `s` is what the message has from `p` on: n bytes. -/
structure At (msg : List Nat) (p n : Nat) (s : List Nat) : Prop where
  length : s.length = n
  inside : p + n ≤ msg.length
  small : ∀ i, msg.getD i 0 < 256
  same : ∀ i, i < n → s.getD i 0 = msg.getD (p + i) 0

theorem At.all {msg : List Nat} (h : ∀ b ∈ msg, b < 256) : At msg 0 msg.length msg where
  length := rfl
  inside := by omega
  small i := by
    rw [List.getD_eq_getElem?_getD]
    cases e : msg[i]? with
    | none => decide
    | some b => exact h b (List.mem_of_getElem? e)
  same i _ := by rw [Nat.zero_add]

variable {msg s : List Nat} {p n : Nat}

theorem At.cut (h : At msg p n s) {i j m q : Nat} (e : i + m = j) (le : j ≤ n) (at_ : p + i = q) : At msg q m (s.extract i j) where
  length := by have := h.length; rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  inside := by have := h.inside; omega
  small := h.small
  same k lt := by
    rw [List.extract_eq_take_drop, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      h.same _ (by omega)]; congr 1; omega

theorem of_getD {l : List Nat} {n : Nat} (h : l.length = n) : l = (List.range n).map fun i => l.getD i 0 := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, h]
  · intro i a b; rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]; rfl

/-- The word j of a block, from its bytes. -/
theorem block_getD (h : ∀ i, msg.getD i 0 < 256) {j : Nat} (lt : j < 16) : (block msg p n).words.getD j 0 =
    byteAt msg p n (4 * j) + 256 * byteAt msg p n (4 * j + 1) + 65536 * byteAt msg p n (4 * j + 2) + 16777216 * byteAt msg p n (4 * j + 3) := by
  have b (k : Nat) : byteAt msg p n k < 256 := by unfold byteAt; split; exact h _; decide
  have e : (block msg p n).words.getD j 0 = (little (byteAt msg p n) j).val := by
    match j, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | _ + 16, h => omega
  have := b (4 * j); have := b (4 * j + 1); have := b (4 * j + 2); have := b (4 * j + 3)
  rw [e]; exact Nat.mod_eq_of_lt (by omega)

/-- A word of a part of the message is a word of the block that is there. -/
theorem At.word (h : At msg p n s) {q b j r : Nat} (e : 4 * q = b + 4 * j) (lt : j < 16) (le : b + 64 ≤ n) (at_ : p + b = r) :
    readLE s 4 (4 * q) = (block msg r 64).words.getD j 0 := by
  have b' (k : Nat) (hk : k < 4) : s.getD (4 * q + k) 0 = byteAt msg r 64 (4 * j + k) := by
    rw [byteAt, ite_eq_left (by omega), h.same _ (by omega), ← List.getD_eq_getElem?_getD]; congr 1; omega
  rw [read4, block_getD h.small lt, ← b' 1 (by decide), ← b' 2 (by decide), ← b' 3 (by decide), ← Nat.add_zero (4 * j), ← b' 0 (by decide)]; rfl

theorem At.byte (h : At msg p n s) (i : Nat) : s.getD i 0 < 256 := by
  by_cases lt : i < n
  · rw [h.same i lt]; exact h.small _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.length]; omega)]; decide

theorem At.block (h : At msg p 64 s) : s = bytes (block msg p 64).words := by
  rw [← bytes_read (n := 16) h.length h.byte]
  exact congrArg bytes (block_of fun j lt => h.word (b := 0) (by omega) lt (by omega) (by omega))

/-- What is not there counts as zeros. -/
theorem At.padded (h : At msg p n s) {b m r : Nat} (le : b + m ≤ n) (at_ : p + b = r) : padded s b m = bytes (Blake3Words.block msg r m).words := by
  have e : ∀ k, byte_at s b m k = byteAt msg r m k := fun k => by
    unfold byte_at byteAt; split
    · rw [h.same _ (by omega), ← List.getD_eq_getElem?_getD]; congr 1; omega
    · rfl
  have small (k : Nat) : byteAt msg r m k < 256 := by unfold byteAt; split; exact h.small _; decide
  unfold Fast.padded; simp only [e]
  rw [← bytes_read (n := 16) (s := (List.range 64).map fun k => byteAt msg r m k) (by rw [List.length_map, List.length_range]) fun i => by
    by_cases lt : i < 64
    · rw [getD_map lt]; exact small i
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]; decide]
  exact congrArg bytes (block_of fun j lt => by
    rw [read4, getD_map (by omega), getD_map (by omega), getD_map (by omega), getD_map (by omega)]; exact (block_getD h.small lt).symm)

/-! ## A leaf of the tree: up to 1024 bytes -/

theorem chain_eq (h : At msg p n s) {b m t : Nat} {root : Bool} (le : b + m ≤ n) (ht : t < 2 ^ 64) (hq : (p + b) / 1024 = t) :
    ∀ k i, i + k = (m - 1) / 64 → chain (held (prior (operations msg) (p + b) i)) s (b + 64 * i) (m - 64 * i) t (if i = 0 then 1 else 0) (rootFlag root) =
      held ((operations msg).leaf (p + b) m root) := by
  have r8 : rootFlag root ≤ 8 := by cases root <;> decide
  intro k
  induction k with
  | zero =>
    intro i hi
    have fl : (if i = 0 then 1 else 0) + rootFlag root + 2 < 2 ^ 32 := by split <;> omega
    rw [chain, Nat.mod_eq_of_lt ht, Ops.leaf]
    simp only [← hi, Nat.add_zero, hq]
    split
    · exact block_cv_eq _ (h.padded (by omega) (by omega)) ht (by omega) fl
    · have e : m - 64 * i = 64 := by omega
      rw [ite_eq_left e, e]
      exact block_cv_eq _ (h.cut rfl (by omega) (by omega)).block ht (by decide) fl
  | succ k ih =>
    intro i hi
    rw [chain, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt ht]
    have fl : (if i = 0 then 1 else 0) < 2 ^ 32 := by split <;> decide
    rw [block_cv_eq _ (h.cut rfl (by omega) (q := p + b + 64 * i) (by omega)).block ht (by decide) fl]
    have := ih (i + 1) (by omega)
    rw [ite_eq_right (Nat.succ_ne_zero i), prior, hq] at this
    rw [show b + 64 * i + 64 = b + 64 * (i + 1) by omega, show m - 64 * i - 64 = m - 64 * (i + 1) by omega]; exact this

theorem leaf_at_eq {c : Nat} (h : At msg (1024 * c) n s) {b m r : Nat} (root : Bool) (le : b + m ≤ n) (ht : msg.length < 2 ^ 64) (at_ : 1024 * c + b = r) :
    leaf_at s b m c (rootFlag root) = held ((operations msg).leaf r m root) := by
  subst at_; have := h.inside
  exact chain_eq h (root := root) le (t := c + b / 1024) (by omega) (by omega) _ 0 (Nat.zero_add _)

/-! ## A message of up to 64 bytes -/

/-- Words of zeros behind the first k. -/
theorem At.zeros (h : At msg 0 n s) {k : Nat} (len : n = 4 * k) (le : k ≤ 16) :
    bytes ((List.range 16).map fun j => if j < k then readLE (s.extract 0 (4 * k)) 4 (4 * j) else 0) = bytes (Blake3Words.block msg 0 n).words := by
  refine congrArg bytes (block_of fun j lt => ?_)
  have all : s.extract 0 (4 * k) = s := by rw [List.extract_eq_take_drop, List.drop_zero, List.take_of_length_le (by rw [h.length]; omega)]
  rw [all, block_getD h.small lt]
  have b (i : Nat) : byteAt msg 0 n i = if i < n then s.getD i 0 else 0 := by
    unfold byteAt; split
    · rw [h.same i ‹_›, List.getD_eq_getElem?_getD]
    · rfl
  simp only [b]
  split
  · rw [read4, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem small_eq (h : At msg 0 n s) (le : n ≤ 64) (all : n = msg.length) : small s = held (serial (operations msg) 0 n true) := by
  have e : small s = chaining_value (held iv) (bytes (Blake3Words.block msg 0 n).words) 0 n 11 := by
    unfold small
    rw [h.length]
    extract_lets v0 v8
    suffices v8 = bytes (Blake3Words.block msg 0 n).words by rw [this]; rfl
    unfold v8
    split
    · next e => exact e ▸ (h.cut (i := 0) (j := 64) rfl (by omega) rfl).block
    split
    · next e => exact h.zeros (k := 12) e (by decide)
    split
    · next e => exact h.zeros (k := 8) e (by decide)
    split
    · next e => exact h.zeros (k := 4) e (by decide)
    split
    · next e => exact h.zeros (k := 0) e (by decide)
    · exact h.padded (by omega) rfl
  rw [e, chaining_value_eq iv _ (by decide) (by omega) (by decide), serial_small _ _ _ _ (by omega)]
  have j : (n - 1) / 64 = 0 := by omega
  simp only [Ops.leaf, j]
  rfl

/-! ## The table of subtrees -/

theorem length_held (h : CV) : (held h).length = 32 := rfl

/-- The hash in each place of the table: 54 subtrees, and the two halves of the last block. -/
def stateSlot (st : StreamState CV) (i : Nat) : CV := if i < 54 then st.slots i else if i = 54 then st.left64 else st.right64

/-- The 1792 bytes of the table are these 56 hashes. -/
def Holds (a : List Nat) (st : StreamState CV) : Prop := ∀ i, i < 56 → slot_bytes a i = held (stateSlot st i)

variable {a : List Nat} {st : StreamState CV}

theorem slot_of {i : Nat} {h : CV} (e : ∀ k, k < 32 → a.getD (32 * i + k) 0 = (held h).getD k 0) : slot_bytes a i = held h := by
  rw [of_getD (length_held h)]; exact List.map_congr_left fun k m => e k (List.mem_range.mp m)

theorem Holds.byte (H : Holds a st) {i k : Nat} (lt : i < 56) (hk : k < 32) : a.getD (32 * i + k) 0 = (held (stateSlot st i)).getD k 0 := by
  rw [← H i lt]; exact (getD_map (f := fun k => slot_byte a i k) hk).symm

theorem Holds.parent (H : Holds a st) {i : Nat} (lt : i < 56) (r : CV) {fl : Nat} (hf : fl < 2 ^ 32) : slot_parent a i (held r) fl = held (parent (stateSlot st i) r fl) := by
  rw [slot_parent, H i lt, parent_value_eq _ _ hf]

/-- The hash of the last block. -/
theorem Holds.last (H : Holds a st) {fl : Nat} (hf : fl < 2 ^ 32) : slot_parent a 54 (slot_bytes a 55) fl = held (Fast.parent st.left64 st.right64 fl) := by
  rw [H 55 (by decide)]; exact H.parent (by decide) _ hf

theorem stateSlot_low {i : Nat} (lt : i < 54) : stateSlot st i = st.slots i := ite_eq_left lt

theorem carry_cv_eq (H : Holds a st) : ∀ fuel lvl rem cv, lvl + fuel = 54 → carry_cv (held cv) a rem lvl = held (carryWalk (operations msg) st.slots cv rem lvl fuel) := by
  intro fuel
  induction fuel with
  | zero => intro lvl rem cv e; rw [carry_cv, ite_eq_left (by omega)]; rfl
  | succ fuel ih =>
    intro lvl rem cv e
    rw [carry_cv, ite_eq_right (by omega), carryWalk]
    split
    · next even => rw [ite_eq_left (by simpa using even)]
    · next odd => rw [ite_eq_right (by simpa using odd), H.parent (by omega) _ (by decide), ih _ _ _ (by omega), stateSlot_low (by omega)]; rfl

theorem target_lvl_eq : ∀ fuel lvl rem, lvl + fuel = 54 → target_lvl rem lvl = targetLvl rem lvl fuel := by
  intro fuel
  induction fuel with
  | zero => intro lvl rem e; rw [target_lvl, ite_eq_left (by omega)]; exact e.symm
  | succ fuel ih =>
    intro lvl rem e
    rw [target_lvl, ite_eq_right (by omega), targetLvl]
    split
    · next even => rw [ite_eq_left (by simpa using even)]
    · next odd => rw [ite_eq_right (by simpa using odd), ih _ _ (by omega)]

theorem merge_root_eq (H : Holds a st) : ∀ fuel lvl rem cv, lvl + fuel = 54 → merge_root (held cv) a rem lvl = held (mergeRoot (operations msg) st.slots cv rem lvl fuel) := by
  intro fuel
  induction fuel with
  | zero => intro lvl rem cv e; rw [merge_root, ite_eq_left (by omega)]; rfl
  | succ fuel ih =>
    intro lvl rem cv e
    rw [merge_root, ite_eq_right (by omega), mergeRoot]
    simp only [beq_iff_eq]
    by_cases z : rem = 0
    · rw [ite_eq_left z, ite_eq_left z]
    rw [ite_eq_right z, ite_eq_right z]
    by_cases even : rem % 2 = 0
    · rw [ite_eq_left even, ite_eq_left even, ih _ _ _ (by omega)]
    rw [ite_eq_right even, ite_eq_right even]
    by_cases one : rem = 1
    · rw [ite_eq_left one, ite_eq_left one, H.parent (by omega) _ (by decide), stateSlot_low (by omega)]; rfl
    · rw [ite_eq_right one, ite_eq_right one, H.parent (by omega) _ (by decide), ih _ _ _ (by omega), stateSlot_low (by omega)]; rfl

theorem finish_carry_merge_eq (H : Holds a st) (tcv : CV) : ∀ fuel lvl rem prev, lvl + fuel = 54 →
    finish_carry_merge (held prev) (held tcv) a rem lvl = held (finishCarryMerge (operations msg) st.slots prev tcv rem lvl fuel) := by
  intro fuel
  induction fuel with
  | zero => intro lvl rem prev e; rw [finish_carry_merge, ite_eq_left (by omega)]; rfl
  | succ fuel ih =>
    intro lvl rem prev e
    rw [finish_carry_merge, ite_eq_right (by omega), finishCarryMerge]
    simp only [beq_iff_eq]
    by_cases even : rem % 2 = 0
    · rw [ite_eq_left even, ite_eq_left even]
      by_cases z : rem = 0
      · rw [ite_eq_left z, ite_eq_left z, parent_value_eq _ _ (by decide)]; rfl
      · rw [ite_eq_right z, ite_eq_right z, parent_value_eq _ _ (by decide), merge_root_eq (msg := msg) H fuel _ _ _ (by omega)]; rfl
    · rw [ite_eq_right even, ite_eq_right even, H.parent (by omega) _ (by decide), ih _ _ _ (by omega), stateSlot_low (by omega)]; rfl

theorem zero_byte {k : Nat} (lt : k < 32) : (held zeroCV).getD k 0 = 0 := by
  rw [show held zeroCV = List.replicate 32 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left lt]; rfl

theorem empty_holds : Holds empty_state { slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV } := fun i lt => slot_of fun k hk => by
  rw [empty_state, getD_map (by omega), show stateSlot { slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV } i = zeroCV by unfold stateSlot; split; rfl; split <;> rfl,
    zero_byte hk]

theorem put_holds (H : Holds a st) (car l r : CV) (tgt : Nat) : Holds (put_state a (held car) (held l) (held r) tgt)
    { slots := fun i => if i = tgt then car else if i < tgt then zeroCV else st.slots i, left64 := l, right64 := r } := fun i lt => slot_of fun k hk => by
  rw [put_state, getD_map (by omega), put_state_byte, stateSlot]
  by_cases low : i < 54
  · rw [ite_eq_left (by omega), ite_eq_left low]
    dsimp only
    by_cases below : i < tgt
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left below, zero_byte hk]
    rw [ite_eq_right (by omega)]
    by_cases there : i = tgt
    · rw [ite_eq_left (by omega), ite_eq_left there]; exact congrArg (List.getD _ · 0) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right there, ite_eq_right below, H.byte lt hk, stateSlot_low low]
  · rw [ite_eq_right (by omega), ite_eq_right low]
    by_cases left : i = 54
    · rw [ite_eq_left (by omega), ite_eq_left left]; exact congrArg (List.getD _ · 0) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right left]; exact congrArg (List.getD _ · 0) (by omega)

/-! ## The whole message

The two contracts differ in how they hash 64 KiB, and what is behind the last block of 128 KiB: `side` and `tail`. The rest is the same. -/

/-- What `side` and `tail` have to do. -/
structure Parts (msg : List Nat) (side : List Nat → Nat → Nat → List Nat) (tail : List Nat → Nat → Nat → List Nat) : Prop where
  left : ∀ {k b}, At msg (131072 * k) 131072 b → side b k 0 = held (serial (operations msg) (131072 * k) 65536 false)
  right : ∀ {k b}, At msg (131072 * k) 131072 b → side b k 1 = held (serial (operations msg) (131072 * k + 65536) 65536 false)
  tail : ∀ {k n b} (root : Bool), At msg (131072 * k) n b → n < 131072 → tail b (128 * k) (rootFlag root) = held (serial (operations msg) (131072 * k) n root)

/-- The table after k blocks. -/
def state128 (side : List Nat → Nat → Nat → List Nat) (msg : List Nat) : Nat → List Nat
  | 0 => empty_state
  | k + 1 => store128 (state128 side msg k) (carry_prev (state128 side msg k) k) (side (msg.extract (k * 131072) ((k + 1) * 131072)) k 0)
      (side (msg.extract (k * 131072) ((k + 1) * 131072)) k 1) k

/-- The hash, from the table and what is behind the last block. -/
def finish (tail : List Nat → Nat → Nat → List Nat) (a rest : List Nat) (k : Nat) : List Nat :=
  if k = 0 then if rest.length ≤ 64 then small rest else tail rest 0 8
  else if rest.length = 0 then
    if k = 1 then slot_parent a 54 (slot_bytes a 55) 12 else merge_root (slot_parent a 54 (slot_bytes a 55) 4) a (k - 1) 7
  else finish_carry_merge (slot_parent a 54 (slot_bytes a 55) 4) (tail rest (128 * k) 0) a (k - 1) 7

variable {side tail : List Nat → Nat → Nat → List Nat}

theorem state_holds (P : Parts msg side tail) (small : ∀ b ∈ msg, b < 256) :
    ∀ k, k * 131072 ≤ msg.length → k < 2 ^ 47 → ∃ st, State128Inv (operations msg) k st ∧ Holds (state128 side msg k) st := by
  intro k
  induction k with
  | zero => intro _ _; exact ⟨_, .inl rfl, empty_holds⟩
  | succ k ih =>
    intro le lt
    obtain ⟨st, I, H⟩ := ih (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) le) (Nat.lt_of_succ_lt lt)
    have b := (At.all small).cut (Nat.succ_mul k 131072).symm le ((Nat.zero_add _).trans (Nat.mul_comm k 131072))
    refine ⟨_, stepState128_inv (operations msg) zeroCV st k _ _ (Nat.lt_of_succ_lt lt) I rfl rfl, ?_⟩
    rw [state128, P.left b, P.right b, store128, step128_tgt, carry_prev]
    by_cases z : k = 0
    · rw [ite_eq_left z, ite_eq_left z, stepState128, ite_eq_left z]
      refine fun i hi => (put_holds H zeroCV _ _ 54 i hi).trans (congrArg held ?_)
      unfold stateSlot; dsimp only
      split
      · rw [ite_eq_right (by omega)]
      · rfl
    · rw [ite_eq_right z, ite_eq_right z, stepState128, ite_eq_right z, H.last (by decide), carry_cv_eq (msg := msg) H 47 7 _ _ (by decide), target_lvl_eq 47 7 _ (by decide)]
      exact put_holds H _ _ _ _

theorem finish_eq_serial (P : Parts msg side tail) {k n : Nat} {rest : List Nat} (R : At msg (131072 * k) n rest) (all : 131072 * k + n = msg.length) (lt : n < 131072)
    (hk : k < 2 ^ 47) (I : State128Inv (operations msg) k st) (H : Holds a st) : finish tail a rest k = held (serial (operations msg) 0 msg.length true) := by
  have F := finishState128_eq_serial (operations msg) st k n (serial (operations msg) (131072 * k) n (k == 0)) hk lt I
    ⟨fun z => by subst z; rfl, fun z _ => by rw [show (k == 0) = false by simpa using z]⟩
  rw [all] at F; rw [← F, finish, finishState128, R.length]
  by_cases z : k = 0
  · subst z
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split
    · exact small_eq R ‹_› (by omega)
    · exact P.tail true R lt
  rw [ite_eq_right z, ite_eq_right z]
  by_cases none : n = 0
  · rw [ite_eq_left none, ite_eq_left none]
    split
    · exact H.last (by decide)
    · rw [H.last (by decide), merge_root_eq (msg := msg) H 47 7 _ _ (by decide)]; rfl
  · rw [ite_eq_right none, ite_eq_right none, H.last (by decide), show (k == 0) = false by simpa using z, show tail rest (128 * k) 0 = _ from P.tail false R lt, finish_carry_merge_eq (msg := msg) H _ 47 7 _ _ (by decide)]; rfl

/-- The hash of the message. -/
def hash (side tail : List Nat → Nat → Nat → List Nat) (msg : List Nat) : List Nat :=
  if msg.length < 131072 then finish tail (state128 side msg 0) (msg.extract 0 msg.length) 0
  else finish tail (state128 side msg (msg.length / 131072)) (msg.extract (msg.length / 131072 * 131072) msg.length) (msg.length / 131072)

theorem hash_eq (P : Parts msg side tail) (small : ∀ b ∈ msg, b < 256) (lt : msg.length < 2 ^ 64) : hash side tail msg = held (serial (operations msg) 0 msg.length true) := by
  have go (k n : Nat) (all : 131072 * k + n = msg.length) (hn : n < 131072) : finish tail (state128 side msg k) (msg.extract (k * 131072) msg.length) k = held (serial (operations msg) 0 msg.length true) := by
    obtain ⟨st, I, H⟩ := state_holds P small k (by omega) (by omega)
    exact finish_eq_serial P ((At.all small).cut (by omega) (Nat.le_refl _) (by omega)) all hn (by omega) I H
  unfold hash
  split
  · exact go 0 msg.length (by omega) ‹_›
  · exact go _ (msg.length % 131072) (by omega) (Nat.mod_lt _ (by decide))

/-! ## Lanes

Both contracts hash several chunks side by side: in a table for W lanes, the word j of lane i is at W * j + i. -/

def Lanes (W count : Nat) (t : List Nat) (ws : Nat → List Nat) : Prop := ∀ i, i < W → ∀ j, j < count → readLE t 4 (4 * (W * j + i)) = (ws i).getD j 0
abbrev Cvs (W : Nat) (t : List Nat) (hs : Nat → CV) : Prop := Lanes W 8 t fun i => (hs i).words
abbrev Blocks (W : Nat) (t : List Nat) (bs : Nat → Block) : Prop := Lanes W 16 t fun i => (bs i).words
/-- The number of each lane's chunk, in two words. -/
abbrev Counters (W : Nat) (t : List Nat) (c : Nat → Nat) : Prop := Lanes W 2 t fun i => [c i % 4294967296, c i / 4294967296 % 4294967296]
/-- The last four words of each lane's state at the start. -/
abbrev Rest (W : Nat) (t : List Nat) (c : Nat → Nat) (n fl : Nat) : Prop := Lanes W 4 t fun i => [c i % 4294967296, c i / 4294967296 % 4294967296, n % 4294967296, fl % 4294967296]

theorem Lanes.at {W count i j q : Nat} {t : List Nat} {ws : Nat → List Nat} (L : Lanes W count t ws) (hi : i < W) (hj : j < count) (e : q = W * j + i) :
    readLE t 4 (4 * q) = (ws i).getD j 0 := e ▸ L i hi j hj

/-- A table is made from its words. -/
theorem table_of {W count n : Nat} {f : Nat → Nat} {ws : Nat → List Nat} (hn : n = W * count) (small : ∀ i j, (ws i).getD j 0 % 4294967296 = (ws i).getD j 0)
    (e : ∀ i, i < W → ∀ j, j < count → f (W * j + i) = (ws i).getD j 0) : Lanes W count (bytes ((List.range n).map f)) ws := fun i hi j hj => by
  have : W * (j + 1) ≤ W * count := Nat.mul_le_mul_left W hj
  rw [Nat.mul_succ] at this
  rw [read_table (by omega), e i hi j hj, small]
theorem cvs_of {W n : Nat} {f : Nat → Nat} {hs : Nat → CV} (hn : n = W * 8) (e : ∀ i, i < W → ∀ j, j < 8 → f (W * j + i) = (hs i).words.getD j 0) :
    Cvs W (bytes ((List.range n).map f)) hs := table_of hn (fun i => cv_mod (hs i)) e
theorem blocks_of {W n : Nat} {f : Nat → Nat} {bs : Nat → Block} (hn : n = W * 16) (e : ∀ i, i < W → ∀ j, j < 16 → f (W * j + i) = (bs i).words.getD j 0) :
    Blocks W (bytes ((List.range n).map f)) bs := table_of hn (fun i => block_mod (bs i)) e
theorem counters_of {W n : Nat} {f c : Nat → Nat} (hn : n = W * 2) (e : ∀ i, i < W → f (W * 0 + i) = c i % 4294967296 ∧ f (W * 1 + i) = c i / 4294967296 % 4294967296) :
    Counters W (bytes ((List.range n).map f)) c :=
  table_of hn (fun i j => match j with | 0 | 1 => Nat.mod_mod _ _ | _ + 2 => rfl) fun i hi j hj => match j, hj with | 0, _ => (e i hi).1 | 1, _ => (e i hi).2

theorem rest_of {W : Nat} {f c : Nat → Nat} (C : ∀ i, i < W → f i = c i % 4294967296 ∧ f (W + i) = c i / 4294967296 % 4294967296) (n fl : Nat) :
    Rest W (bytes ((List.range (4 * W)).map fun k => if k < 2 * W then f k else if k < 3 * W then n % 4294967296 else fl % 4294967296)) c n fl := fun i hi j hj => by
  have k : W * j + i < 4 * W := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
  rw [read_table k]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [ite_eq_left (by omega), Nat.mul_zero, Nat.zero_add, (C i hi).1]; exact Nat.mod_mod _ _
  · rw [ite_eq_left (by omega), Nat.mul_one, (C i hi).2]; exact Nat.mod_mod _ _
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact Nat.mod_mod _ _
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact Nat.mod_mod _ _

theorem Counters.rest {W : Nat} {t : List Nat} {c : Nat → Nat} (C : Counters W t c) (n fl : Nat) :
    Rest W (bytes ((List.range (4 * W)).map fun k => if k < 2 * W then readLE t 4 (4 * k) else if k < 3 * W then n % 4294967296 else fl % 4294967296)) c n fl :=
  rest_of (fun i hi => ⟨C.at hi (j := 0) (by decide) (by omega), C.at hi (j := 1) (by decide) (by omega)⟩) n fl

/-- The state of lane i at the start, from the three tables. -/
theorem start_lane {h : CV} {t n fl : Nat} (ht : t < 2 ^ 64) : (h.words ++ [1779033703, 3144134277, 1013904242, 2773480762] ++ [t % 4294967296, t / 4294967296 % 4294967296, n % 4294967296, fl % 4294967296]) =
    (start h t n fl).words := rfl

/-- What lane i has after j of the 16 blocks of the chunk number c i. -/
abbrev chains (msg : List Nat) (c : Nat → Nat) (j : Nat) : Nat → CV := fun i => prior (operations msg) (1024 * c i) j
/-- One block more, with these flags. -/
abbrev next (msg : List Nat) (c : Nat → Nat) (j fl : Nat) : Nat → CV := fun i => (compress (chains msg c j i) (Blake3Words.block msg (1024 * c i + 64 * j) 64) (c i) 64 fl).first
abbrev leaves (msg : List Nat) (c : Nat → Nat) : Nat → CV := fun i => (operations msg).leaf (1024 * c i) 1024 false

theorem next_chain {c : Nat → Nat} (j : Nat) : next msg c j (if j = 0 then 1 else 0) = chains msg c (j + 1) := by
  funext i
  rw [chains, prior, Nat.mul_div_cancel_left _ (by decide)]; rfl
theorem next_leaf {c : Nat → Nat} : next msg c 15 2 = leaves msg c := by
  funext i
  rw [leaves, Ops.leaf, Nat.mul_div_cancel_left _ (by decide)]; rfl

/-- A subtree of two halves. -/
theorem serial_two (msg : List Nat) (q p n h : Nat) (root : Bool) (hn : n = 1024 * 2 ^ (p + 1)) (hh : h = 1024 * 2 ^ p) :
    serial (operations msg) q n root = Fast.parent (serial (operations msg) q h false) (serial (operations msg) (q + h) h false) (rootFlag root + 4) := by
  rw [hn, serial_pow2, hh]; rfl

/-! ## In hexadecimal -/

theorem held_serialize (h : CV) : held h = serialize h := by
  refine congrArg (List.flatMap · h.words) (funext fun w => ?_)
  show [w % 256, w / 256 % 256, w / 256 / 256 % 256, w / 256 / 256 / 256 % 256] = [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

/-- Two hexadecimal digits for each byte, and a new line. -/
def hexLine (d : List Nat) : List Nat := d.flatMap (fun b => [hexDigit (b / 16), hexDigit (b % 16)]) ++ [10]

theorem hex_eq (h : CV) : hex64_nl (held h) = hexLine (serialize h) := by
  have digit {n : Nat} (hn : n < 16) : hex_digit n = hexDigit n := by unfold hex_digit hexDigit; split <;> exact Nat.mod_eq_of_lt (by omega)
  have same : hex64_nl (serialize h) = (serialize h).flatMap (fun b => [hex_digit (b / 16), hex_digit (b % 16)]) ++ [10] := rfl
  rw [held_serialize, same, hexLine]
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg (·.flatten ++ [10]) (List.map_congr_left fun b m => ?_)
  have lt : b < 256 := by
    simp only [serialize, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at m
    obtain ⟨w, _, rfl | rfl | rfl | rfl⟩ := m <;> exact Nat.mod_lt _ (by decide)
  rw [digit (by omega), digit (by omega)]

end Fast
