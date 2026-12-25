import FastB3Defs

/-!
# What both contracts say

The definitions in a contract work on lists of numbers, the model (`FastBlakeModel.lean`) on structures of 32-bit words. Here is, for each definition that the
two contracts share, what it is in the model: a block, a leaf of up to 1024 bytes, the table of subtrees, the tree over the whole message. The one thing that
each contract does in its own way is to hash many chunks side by side. `Parts` says what that has to give.
-/

namespace Fast
open FastBlakeModel
open InLean (wordsOf bytesOf)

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

theorem words_bytes : ∀ {ws : List Nat}, (∀ w ∈ ws, w < 4294967296) → wordsOf (bytesOf ws) = ws
  | [], _ => rfl
  | w :: ws, h => by
    change (w % 256 + 256 * (w / 256 % 256) + 65536 * (w / 65536 % 256) + 16777216 * (w / 16777216 % 256)) :: wordsOf (bytesOf ws) = _
    have := h w (List.mem_cons_self ..)
    rw [words_bytes fun x m => h x (List.mem_cons_of_mem _ m)]; congr 1; omega

/-! ## One block

A lemma that is `(rfl)`, and not `rfl`, leaves a step in a proof by `simp`: the kernel has no long way to find for itself. -/

theorem g_eq (x y z w a b : Word) : g [x.val, y.val, z.val, w.val] a.val b.val = (Quad.mix ⟨x, y, z, w⟩ a b).words := (rfl)
theorem permute_eq (m : Block) : permute_ m.words = (permute m).words := (rfl)
theorem round_eq (s m : Block) : round_ s.words m.words = (round s m).words := by
  unfold round_
  simp only [Block.words, Quad.words, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, g_eq]
  rfl

/-- Seven rounds, as the contracts write them. -/
theorem seven (s m : Block) :
    (let v1 := round_ s.words m.words; let v2 := permute_ m.words; let v3 := round_ v1 v2; let v4 := permute_ v2; let v5 := round_ v3 v4; let v6 := permute_ v4
     let v7 := round_ v5 v6; let v8 := permute_ v6; let v9 := round_ v7 v8; let v10 := permute_ v8; let v11 := round_ v9 v10; let v12 := permute_ v10
     round_ v11 v12) = (rounds 7 s m).words := by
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
      1779033703 % 4294967296, 3144134277 % 4294967296, 1013904242 % 4294967296, 2773480762 % 4294967296,
      t % 4294967296, t / 4294967296, (n + 4294967296 * fl) % 4294967296, (n + 4294967296 * fl) / 4294967296] = (start h t n fl).words := by
  rw [show (n + 4294967296 * fl) % 4294967296 = n % 2 ^ 32 by omega, show (n + 4294967296 * fl) / 4294967296 = fl % 2 ^ 32 by omega,
    show t / 4294967296 = t / 2 ^ 32 % 2 ^ 32 by omega]; rfl

theorem compress16_eq (h : CV) (m : Block) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    compress16 h.words m.words t (n + 4294967296 * fl) = (compress h m t n fl).words := by
  unfold compress16
  rw [start_eq h ht hn hf]
  extract_lets v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  rw [show v13 = (rounds 7 (start h t n fl) m).words from seven (start h t n fl) m]
  exact finish_eq _ h

theorem finish_first (x : Block) (h : CV) : [x.words.getD 0 0 ^^^ x.words.getD 8 0, x.words.getD 1 0 ^^^ x.words.getD 9 0, x.words.getD 2 0 ^^^ x.words.getD 10 0,
    x.words.getD 3 0 ^^^ x.words.getD 11 0, x.words.getD 4 0 ^^^ x.words.getD 12 0, x.words.getD 5 0 ^^^ x.words.getD 13 0, x.words.getD 6 0 ^^^ x.words.getD 14 0,
    x.words.getD 7 0 ^^^ x.words.getD 15 0] = (finish x h).first.words := rfl

theorem first_eq (x : Block) : (List.range 8).map (fun i => x.words.getD i 0) = x.first.words := rfl

theorem chaining_value_eq (h : CV) (m : Block) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    chaining_value h.words m.words t n fl = (compress h m t n fl).first.words := by
  unfold chaining_value
  rw [Nat.mod_eq_of_lt (by omega), compress16_eq h m ht hn hf]
  exact first_eq _

theorem block_cv_eq (h : CV) {bs : List Nat} {m : Block} (w : wordsOf bs = m.words) {t n fl : Nat} (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    block_cv h.words bs t n fl = (compress h m t n fl).first.words := by
  rw [block_cv, w, chaining_value_eq h m ht hn hf]

/-- The parent of two. -/
def parent (l r : CV) (fl : Nat) : CV := (compress iv (parentBlock l r) 0 64 fl).first

theorem parent_value_eq (l r : CV) {fl : Nat} (hf : fl < 2 ^ 32) : parent_value l.words r.words fl = (parent l r fl).words :=
  block_cv_eq iv (m := parentBlock l r) (words_bytes (block_small (parentBlock l r))) (by decide) (by decide) hf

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

theorem wordsOf_getD : ∀ (s : List Nat) (q : Nat), 4 * q + 4 ≤ s.length →
    (wordsOf s).getD q 0 = s.getD (4 * q) 0 + 256 * s.getD (4 * q + 1) 0 + 65536 * s.getD (4 * q + 2) 0 + 16777216 * s.getD (4 * q + 3) 0
  | _ :: _ :: _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: _ :: _ :: rest, q + 1, h => wordsOf_getD rest q (by simp only [List.length_cons] at h; omega)
  | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h => by simp only [List.length_cons, List.length_nil] at h; omega

theorem length_wordsOf : ∀ s : List Nat, (wordsOf s).length = s.length / 4
  | _ :: _ :: _ :: _ :: rest => by rw [wordsOf, List.length_cons, length_wordsOf rest]; simp only [List.length_cons]; omega
  | [] | [_] | [_, _] | [_, _, _] => by simp [wordsOf]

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
    (wordsOf s).getD q 0 = (block msg r 64).words.getD j 0 := by
  have b' (k : Nat) (hk : k < 4) : s.getD (4 * q + k) 0 = byteAt msg r 64 (4 * j + k) := by
    rw [byteAt, ite_eq_left (by omega), h.same _ (by omega), ← List.getD_eq_getElem?_getD]; congr 1; omega
  rw [wordsOf_getD s q (by rw [h.length]; omega), block_getD h.small lt, ← b' 1 (by decide), ← b' 2 (by decide), ← b' 3 (by decide), ← Nat.add_zero (4 * j), ← b' 0 (by decide)]; rfl

theorem At.block (h : At msg p 64 s) : wordsOf s = (block msg p 64).words := by
  rw [of_getD (l := wordsOf s) (n := 16) (by rw [length_wordsOf, h.length])]
  exact block_of fun j lt => h.word (b := 0) (by omega) lt (by omega) (by omega)

/-- What is not there counts as zeros. -/
theorem At.padded (h : At msg p n s) {b m r : Nat} (le : b + m ≤ n) (at_ : p + b = r) : wordsOf (padded s b m) = (FastBlakeModel.block msg r m).words := by
  have e : ∀ k, byte_at s b m k = byteAt msg r m k := fun k => by
    unfold byte_at byteAt; split
    · rw [h.same _ (by omega), ← List.getD_eq_getElem?_getD]; congr 1; omega
    · rfl
  unfold Fast.padded; simp only [e]
  exact block_of fun j lt => (block_getD h.small lt).symm

/-! ## A leaf of the tree: up to 1024 bytes -/

theorem chain_eq (h : At msg p n s) {b m t : Nat} {root : Bool} (le : b + m ≤ n) (ht : t < 2 ^ 64) (hq : (p + b) / 1024 = t) :
    ∀ k i, i + k = (m - 1) / 64 → chain (prior (operations msg) (p + b) i).words s (b + 64 * i) (m - 64 * i) t (if i = 0 then 1 else 0) (rootFlag root) =
      ((operations msg).leaf (p + b) m root).words := by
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
    leaf_at s b m c (rootFlag root) = ((operations msg).leaf r m root).words := by
  subst at_; have := h.inside
  exact chain_eq h (root := root) le (t := c + b / 1024) (by omega) (by omega) _ 0 (Nat.zero_add _)

/-! ## A message of up to 64 bytes -/

/-- Words of zeros behind the first k. -/
theorem At.zeros (h : At msg 0 n s) {k : Nat} (len : n = 4 * k) (le : k ≤ 16) :
    (List.range 16).map (fun j => if j < k then (wordsOf (s.extract 0 (4 * k))).getD j 0 else 0) = (FastBlakeModel.block msg 0 n).words := by
  refine block_of fun j lt => ?_
  have all : s.extract 0 (4 * k) = s := by rw [List.extract_eq_take_drop, List.drop_zero, List.take_of_length_le (by rw [h.length]; omega)]
  rw [all, block_getD h.small lt]
  have b (i : Nat) : byteAt msg 0 n i = if i < n then s.getD i 0 else 0 := by
    unfold byteAt; split
    · rw [h.same i ‹_›, List.getD_eq_getElem?_getD]
    · rfl
  simp only [b]
  split
  · rw [wordsOf_getD s j (by rw [h.length]; omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem small_eq (h : At msg 0 n s) (le : n ≤ 64) (all : n = msg.length) : small s = (serial (operations msg) 0 n true).words := by
  have e : small s = chaining_value iv.words (FastBlakeModel.block msg 0 n).words 0 n 11 := by
    unfold small
    rw [h.length]
    extract_lets v0 v8
    suffices v8 = (FastBlakeModel.block msg 0 n).words by rw [this]; rfl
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

theorem length_serialize (h : CV) : (serialize h).length = 32 := rfl

/-- The hash in each place of the table: 54 subtrees, and the two halves of the last block. -/
def stateSlot (st : StreamState CV) (i : Nat) : CV := if i < 54 then st.slots i else if i = 54 then st.left64 else st.right64

/-- The 1792 bytes of the table are these 56 hashes. -/
def Holds (a : List Nat) (st : StreamState CV) : Prop := ∀ i, i < 56 → slot_bytes a i = serialize (stateSlot st i)

variable {a : List Nat} {st : StreamState CV}

theorem slot_of {i : Nat} {h : CV} (e : ∀ k, k < 32 → a.getD (32 * i + k) 0 = (serialize h).getD k 0) : slot_bytes a i = serialize h := by
  rw [of_getD (length_serialize h)]; exact List.map_congr_left fun k m => e k (List.mem_range.mp m)

theorem Holds.byte (H : Holds a st) {i k : Nat} (lt : i < 56) (hk : k < 32) : a.getD (32 * i + k) 0 = (serialize (stateSlot st i)).getD k 0 := by
  rw [← H i lt]; exact (getD_map (f := fun k => slot_byte a i k) hk).symm

theorem Holds.words (H : Holds a st) {i : Nat} (lt : i < 56) : wordsOf (slot_bytes a i) = (stateSlot st i).words := by
  rw [H i lt]; exact words_bytes (cv_small _)

theorem Holds.parent (H : Holds a st) {i : Nat} (lt : i < 56) (r : CV) {fl : Nat} (hf : fl < 2 ^ 32) : slot_parent a i r.words fl = (parent (stateSlot st i) r fl).words := by
  rw [slot_parent, H.words lt, parent_value_eq _ _ hf]

/-- The hash of the last block. -/
theorem Holds.last (H : Holds a st) {fl : Nat} (hf : fl < 2 ^ 32) : slot_parent a 54 (wordsOf (slot_bytes a 55)) fl = (Fast.parent st.left64 st.right64 fl).words := by
  rw [H.words (by decide)]; exact H.parent (by decide) _ hf

theorem stateSlot_low {i : Nat} (lt : i < 54) : stateSlot st i = st.slots i := ite_eq_left lt

theorem carry_cv_eq (H : Holds a st) : ∀ fuel lvl rem cv, lvl + fuel = 54 → carry_cv cv.words a rem lvl = (carryWalk (operations msg) st.slots cv rem lvl fuel).words := by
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

theorem merge_root_eq (H : Holds a st) : ∀ fuel lvl rem cv, lvl + fuel = 54 → merge_root cv.words a rem lvl = (mergeRoot (operations msg) st.slots cv rem lvl fuel).words := by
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
    finish_carry_merge prev.words tcv.words a rem lvl = (finishCarryMerge (operations msg) st.slots prev tcv rem lvl fuel).words := by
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

theorem zero_byte {k : Nat} (lt : k < 32) : (serialize zeroCV).getD k 0 = 0 := by
  rw [show serialize zeroCV = List.replicate 32 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left lt]; rfl

theorem empty_holds : Holds empty_state { slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV } := fun i lt => slot_of fun k hk => by
  rw [empty_state, getD_map (by omega), show stateSlot { slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV } i = zeroCV by unfold stateSlot; split; rfl; split <;> rfl,
    zero_byte hk]

theorem put_holds (H : Holds a st) (car l r : CV) (tgt : Nat) : Holds (put_state a (bytesOf car.words) (bytesOf l.words) (bytesOf r.words) tgt)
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
  left : ∀ {k b}, At msg (131072 * k) 131072 b → side b k 0 = (serial (operations msg) (131072 * k) 65536 false).words
  right : ∀ {k b}, At msg (131072 * k) 131072 b → side b k 1 = (serial (operations msg) (131072 * k + 65536) 65536 false).words
  tail : ∀ {k n b} (root : Bool), At msg (131072 * k) n b → n < 131072 → tail b (128 * k) (rootFlag root) = (serial (operations msg) (131072 * k) n root).words

/-- The table after k blocks. -/
def state128 (side : List Nat → Nat → Nat → List Nat) (msg : List Nat) : Nat → List Nat
  | 0 => empty_state
  | k + 1 => store128 (state128 side msg k) (bytesOf (carry_prev (state128 side msg k) k)) (bytesOf (side (msg.extract (k * 131072) ((k + 1) * 131072)) k 0))
      (bytesOf (side (msg.extract (k * 131072) ((k + 1) * 131072)) k 1)) k

/-- The hash, from the table and what is behind the last block. -/
def finish (tail : List Nat → Nat → Nat → List Nat) (a rest : List Nat) (k : Nat) : List Nat :=
  if k = 0 then if rest.length ≤ 64 then small rest else tail rest 0 8
  else if rest.length = 0 then
    if k = 1 then slot_parent a 54 (wordsOf (slot_bytes a 55)) 12 else merge_root (slot_parent a 54 (wordsOf (slot_bytes a 55)) 4) a (k - 1) 7
  else finish_carry_merge (slot_parent a 54 (wordsOf (slot_bytes a 55)) 4) (tail rest (128 * k) 0) a (k - 1) 7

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
      refine fun i hi => (put_holds H zeroCV _ _ 54 i hi).trans (congrArg serialize ?_)
      unfold stateSlot; dsimp only
      split
      · rw [ite_eq_right (by omega)]
      · rfl
    · rw [ite_eq_right z, ite_eq_right z, stepState128, ite_eq_right z, H.last (by decide), carry_cv_eq (msg := msg) H 47 7 _ _ (by decide), target_lvl_eq 47 7 _ (by decide)]
      exact put_holds H _ _ _ _

theorem finish_eq_serial (P : Parts msg side tail) {k n : Nat} {rest : List Nat} (R : At msg (131072 * k) n rest) (all : 131072 * k + n = msg.length) (lt : n < 131072)
    (hk : k < 2 ^ 47) (I : State128Inv (operations msg) k st) (H : Holds a st) : finish tail a rest k = (serial (operations msg) 0 msg.length true).words := by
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

theorem hash_eq (P : Parts msg side tail) (small : ∀ b ∈ msg, b < 256) (lt : msg.length < 2 ^ 64) : hash side tail msg = (serial (operations msg) 0 msg.length true).words := by
  have go (k n : Nat) (all : 131072 * k + n = msg.length) (hn : n < 131072) : finish tail (state128 side msg k) (msg.extract (k * 131072) msg.length) k = (serial (operations msg) 0 msg.length true).words := by
    obtain ⟨st, I, H⟩ := state_holds P small k (by omega) (by omega)
    exact finish_eq_serial P ((At.all small).cut (by omega) (Nat.le_refl _) (by omega)) all hn (by omega) I H
  unfold hash
  split
  · exact go 0 msg.length (by omega) ‹_›
  · exact go _ (msg.length % 131072) (by omega) (Nat.mod_lt _ (by decide))

/-! ## Lanes

Both contracts hash several chunks side by side: in a table for W lanes, the word j of lane i is at W * j + i. -/

def Lanes (W count : Nat) (t : List Nat) (ws : Nat → List Nat) : Prop := ∀ i, i < W → ∀ j, j < count → t.getD (W * j + i) 0 = (ws i).getD j 0
abbrev Cvs (W : Nat) (t : List Nat) (hs : Nat → CV) : Prop := Lanes W 8 t fun i => (hs i).words
abbrev Blocks (W : Nat) (t : List Nat) (bs : Nat → Block) : Prop := Lanes W 16 t fun i => (bs i).words
/-- The number of each lane's chunk, in two words. -/
abbrev Counters (W : Nat) (t : List Nat) (c : Nat → Nat) : Prop := Lanes W 2 t fun i => [c i % 4294967296, c i / 4294967296]
/-- The last four words of each lane's state at the start. -/
abbrev Rest (W : Nat) (t : List Nat) (c : Nat → Nat) (n fl : Nat) : Prop := Lanes W 4 t fun i => [c i % 4294967296, c i / 4294967296, n % 4294967296, fl % 4294967296]

theorem Lanes.at {W count i j q : Nat} {t : List Nat} {ws : Nat → List Nat} (L : Lanes W count t ws) (hi : i < W) (hj : j < count) (e : q = W * j + i) :
    t.getD q 0 = (ws i).getD j 0 := e ▸ L i hi j hj

theorem rest_of {W : Nat} {f c : Nat → Nat} (C : ∀ i, i < W → f i = c i % 4294967296 ∧ f (W + i) = c i / 4294967296) (n fl : Nat) :
    Rest W ((List.range (4 * W)).map fun k => if k < 2 * W then f k else if k < 3 * W then n % 4294967296 else fl % 4294967296) c n fl := fun i hi j hj => by
  have k : W * j + i < 4 * W := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
  rw [getD_map k]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [ite_eq_left (by omega), Nat.mul_zero, Nat.zero_add]; exact (C i hi).1
  · rw [ite_eq_left (by omega), Nat.mul_one]; exact (C i hi).2
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem Counters.rest {W : Nat} {t : List Nat} {c : Nat → Nat} (C : Counters W t c) (n fl : Nat) :
    Rest W ((List.range (4 * W)).map fun k => if k < 2 * W then t.getD k 0 else if k < 3 * W then n % 4294967296 else fl % 4294967296) c n fl :=
  rest_of (fun i hi => ⟨C.at hi (j := 0) (by decide) (by omega), C.at hi (j := 1) (by decide) (by omega)⟩) n fl

/-- The state of lane i at the start, from the three tables. -/
theorem start_lane {h : CV} {t n fl : Nat} (ht : t < 2 ^ 64) : (h.words ++ [1779033703, 3144134277, 1013904242, 2773480762] ++ [t % 4294967296, t / 4294967296, n % 4294967296, fl % 4294967296]) =
    (start h t n fl).words := by
  rw [show t / 4294967296 = t / 2 ^ 32 % 2 ^ 32 by omega]; rfl

/-- What lane i has after j of the 16 blocks of the chunk number c i. -/
abbrev chains (msg : List Nat) (c : Nat → Nat) (j : Nat) : Nat → CV := fun i => prior (operations msg) (1024 * c i) j
/-- One block more, with these flags. -/
abbrev next (msg : List Nat) (c : Nat → Nat) (j fl : Nat) : Nat → CV := fun i => (compress (chains msg c j i) (FastBlakeModel.block msg (1024 * c i + 64 * j) 64) (c i) 64 fl).first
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

theorem hex_eq (h : CV) : hex64_nl (bytesOf h.words) = hex64Nl (serialize h) := by
  refine List.map_congr_left fun i m => ?_
  have lt := List.mem_range.mp m
  have digit {n : Nat} (hn : n < 16) : hex_digit n = hexDigit n := by unfold hex_digit hexDigit; split <;> exact Nat.mod_eq_of_lt (by omega)
  have b : (serialize h).getD (i / 2) 0 < 256 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : (serialize h)[i / 2]? with
    | none => decide
    | some b =>
      have := List.mem_of_getElem? e
      simp only [serialize, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at this
      obtain ⟨w, _, rfl | rfl | rfl | rfl⟩ := this <;> exact Nat.mod_lt _ (by decide)
  rw [hex64_byte, show bytesOf h.words = serialize h from rfl, digit (by omega), digit (by omega)]
  simp only [beq_iff_eq]

end Fast
