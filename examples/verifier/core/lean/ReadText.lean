import ReadContract
import Read
/-!
# The tokens of a contract's text

`fn_tokens` keeps the tokens of a text in a table. Here is what the table says of the text; and that `odeverify`'s lexer makes the same tokens of it, line ends left out, but in three places: `0x10`, which is one number to
`odeverify` and here a number and a name; `..==`; and `(` that begins a line. Whoever reads the tokens has to know that these are not there.
-/

namespace OdeVerify

open Ode.ExecRead (Tok lexLoop tokenize isIdentStart isIdentCont)

/-! ## The table -/

/-- Where the token before i ends. -/
def ended (t : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => fn_tokens.start t i + fn_tokens.length t i

/-- The bytes of a text that has tokens and spaces only. -/
def Known (b : Nat) : Prop := b = 32 ∨ fn_tokens.is_letter b = 1 ∨ fn_tokens.is_digit b = 1 ∨ b ∈ [40, 41, 123, 125, 44, 58, 43, 45, 10, 61, 62, 46]

/-- At byte p of the text there is a token of kind k and of n bytes. -/
inductive TokenAt (src : List Nat) (p : Nat) : Nat → Nat → Prop
  | word : fn_tokens.is_letter (odeGet src p) = 1 → TokenAt src p (fn_tokens.word src p (fn_tokens.run_end src p 1 - p)) (fn_tokens.run_end src p 1 - p)
  | number : fn_tokens.is_letter (odeGet src p) ≠ 1 → fn_tokens.is_digit (odeGet src p) = 1 → TokenAt src p 23 (fn_tokens.run_end src p 0 - p)
  | two : fn_tokens.is_letter (odeGet src p) ≠ 1 → fn_tokens.is_digit (odeGet src p) ≠ 1 → fn_tokens.symbol2 (odeGet src p) (odeGet src (p + 1)) ≠ 0 → TokenAt src p (fn_tokens.symbol2 (odeGet src p) (odeGet src (p + 1))) 2
  | one : fn_tokens.is_letter (odeGet src p) ≠ 1 → fn_tokens.is_digit (odeGet src p) ≠ 1 → fn_tokens.symbol2 (odeGet src p) (odeGet src (p + 1)) = 0 → fn_tokens.symbol (odeGet src p) ≠ 0 → TokenAt src p (fn_tokens.symbol (odeGet src p)) 1

/-- The table t has the m tokens of the text's first p bytes. -/
structure Toks (t src : List Nat) (m p : Nat) : Prop where
  tab : Tab t
  count : words.at t 0 = m
  read : words.at t 1 = p
  bad : words.at t 2 = 0
  few : m ≤ 1000
  far : p ≤ src.length
  each : ∀ i, i < m → ended t i ≤ fn_tokens.start t i ∧ (∀ k, ended t i ≤ k → k < fn_tokens.start t i → odeGet src k = 32) ∧ TokenAt src (fn_tokens.start t i) (fn_tokens.kind t i) (fn_tokens.length t i) ∧ ended t (i + 1) ≤ p
  rest : ended t m ≤ p ∧ ∀ k, ended t m ≤ k → k < p → odeGet src k = 32
  none : ∀ i, m ≤ i → i < 1000 → words.at t (8 + i) = 0
  known : ∀ k, k < p → Known (odeGet src k)

section
variable {t src : List Nat} {m p : Nat}

theorem ended_succ (t : List Nat) (i : Nat) : ended t (i + 1) = fn_tokens.start t i + fn_tokens.length t i := rfl

theorem get_none {p : Nat} (h : src.length ≤ p) : odeGet src p = 0 := by unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- The digits, and the letters if l is 1, from p on. -/
theorem run_is (src : List Nat) (p l : Nat) : fn_tokens.run_end src p l = p + ((src.drop p).takeWhile fun b => fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)).length := by
  induction h : src.length - p generalizing p with
  | zero => rw [fn_tokens.run_end, ite_eq_left (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    have lt : p < src.length := by omega
    rw [fn_tokens.run_end, ite_eq_right (by omega), List.drop_eq_getElem_cons lt, List.takeWhile_cons, show odeGet src p = src[p] by unfold odeGet; simp [lt]]
    by_cases c : fn_tokens.is_digit src[p] = 1 ∨ l = 1 ∧ fn_tokens.is_letter src[p] = 1
    · rw [ite_eq_left c, ih (p + 1) (by omega), ite_eq_left (by simpa using c), List.length_cons]; omega
    · rw [ite_eq_right c, ite_eq_right (by simpa using c)]; rfl

theorem run_le (src : List Nat) (p l : Nat) (h : p ≤ src.length) : fn_tokens.run_end src p l ≤ src.length := by
  rw [run_is]
  have := (List.takeWhile_sublist (l := src.drop p) fun b => fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)).length_le
  rw [List.length_drop] at this; omega

theorem run_known {src : List Nat} {p l k : Nat} (h1 : p ≤ k) (h2 : k < fn_tokens.run_end src p l) : fn_tokens.is_digit (odeGet src k) = 1 ∨ l = 1 ∧ fn_tokens.is_letter (odeGet src k) = 1 := by
  rw [run_is] at h2
  have m := List.all_takeWhile (p := fun b => fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)) (l := src.drop p)
  have pre := List.takeWhile_prefix (l := src.drop p) fun b => fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)
  generalize (src.drop p).takeWhile _ = w at h2 m pre
  have lt : k - p < w.length := by omega
  have e : odeGet src k = w[k - p] := by
    rw [pre.getElem lt, List.getElem_drop]; unfold odeGet
    have : k < src.length := by have := pre.length_le; rw [List.length_drop] at this; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; simp [show p + (k - p) = k by omega]
  rw [e]; simpa using List.all_eq_true.mp m _ (List.getElem_mem lt)

theorem run_gt {l : Nat} (lt : p < src.length) (h : fn_tokens.is_digit (odeGet src p) = 1 ∨ l = 1 ∧ fn_tokens.is_letter (odeGet src p) = 1) : p < fn_tokens.run_end src p l := by
  rw [fn_tokens.run_end, ite_eq_right (by omega), ite_eq_left h, run_is]; omega

theorem word_small (src : List Nat) (p n : Nat) : fn_tokens.word src p n < 256 ∧ fn_tokens.word src p n ≠ 0 := by
  have go : ∀ {c : Prop} [Decidable c] {a b : Nat}, a < 256 ∧ a ≠ 0 → b < 256 ∧ b ≠ 0 → (if c then a else b) < 256 ∧ (if c then a else b) ≠ 0 := by intro c _ a b h1 h2; split <;> assumption
  unfold fn_tokens.word; dsimp only
  exact go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (by decide))))))))))))

/-- What there is to know of a token. -/
theorem TokenAt.is {k n : Nat} (h : TokenAt src p k n) : p < src.length ∧ 0 < n ∧ p + n ≤ src.length ∧ k < 256 ∧ k ≠ 0 ∧ ∀ j, p ≤ j → j < p + n → Known (odeGet src j) := by
  cases h with
  | word h =>
    have lt : p < src.length := Nat.lt_of_not_le fun c => by rw [get_none c] at h; exact absurd h (by decide)
    have := run_gt lt (.inr ⟨rfl, h⟩); have := run_le src p 1 (by omega)
    exact ⟨lt, by omega, by omega, (word_small ..).1, (word_small ..).2, fun j h1 h2 => by rcases run_known h1 (show j < fn_tokens.run_end src p 1 by omega) with h | h; exact .inr (.inr (.inl h)); exact .inr (.inl h.2)⟩
  | number _ h =>
    have lt : p < src.length := Nat.lt_of_not_le fun c => by rw [get_none c] at h; exact absurd h (by decide)
    have := run_gt (l := 0) lt (.inl h); have := run_le src p 0 (by omega)
    exact ⟨lt, by omega, by omega, by decide, by decide, fun j h1 h2 => by rcases run_known h1 (show j < fn_tokens.run_end src p 0 by omega) with h | h; exact .inr (.inr (.inl h)); omega⟩
  | two _ _ h =>
    have lt : p + 1 < src.length := Nat.lt_of_not_le fun c => by rw [get_none c] at h; unfold fn_tokens.symbol2 at h; simp at h
    unfold fn_tokens.symbol2 at h ⊢
    refine ⟨by omega, by omega, by omega, ?_, h, fun j h1 h2 => ?_⟩
    · repeat' split
      all_goals decide
    · have : j = p ∨ j = p + 1 := by omega
      revert h
      unfold Known
      rcases this with rfl | rfl
      all_goals repeat' split
      all_goals rename_i c; try obtain ⟨c1, c2⟩ := c
      all_goals simp [*]
  | one _ _ _ h =>
    have lt : p < src.length := Nat.lt_of_not_le fun c => by rw [get_none c] at h; unfold fn_tokens.symbol at h; simp at h
    unfold fn_tokens.symbol at h ⊢
    refine ⟨lt, by omega, by omega, ?_, h, fun j h1 h2 => ?_⟩
    · repeat' split
      all_goals decide
    · obtain rfl : j = p := by omega
      revert h; unfold Known
      repeat' split
      all_goals simp [*]

/-- One more token, of the n bytes at q: before it there were spaces only. -/
theorem Toks.add (T : Toks t src m p) (small : src.length ≤ 65535) {k n : Nat} (h : TokenAt src p k n) (good : words.at (fn_tokens.add t k p n) 2 = 0) : Toks (fn_tokens.add t k p n) src (m + 1) (p + n) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.is
  have tc := T.tab
  unfold fn_tokens.add at good ⊢
  simp only [fn_tokens.COUNT, fn_tokens.READ, fn_tokens.BAD, fn_tokens.TOKEN, T.count] at good ⊢
  split at good
  · rw [at_put tc (by omega)] at good; simp at good
  next few =>
  rw [ite_eq_right few]
  have t1 := tc.put (i := 8 + m) (by omega) (k + 256 * n + 4294967296 * p)
  have t2 := t1.put (i := 0) (by omega) (m + 1)
  have at' : ∀ j, words.at (words.put (words.put (words.put t (8 + m) (k + 256 * n + 4294967296 * p)) 0 (m + 1)) 1 (p + n)) j = if j = 1 then p + n else if j = 0 then m + 1 else if j = 8 + m then k + 256 * n + 4294967296 * p else words.at t j := fun j => by
    rw [at_put t2 (by omega), at_put t1 (by omega), at_put tc (by omega)]
    repeat' split
    all_goals first | rfl | omega
  generalize ht : words.put (words.put (words.put t (8 + m) (k + 256 * n + 4294967296 * p)) 0 (m + 1)) 1 (p + n) = t' at at' ⊢
  have tk : ∀ i, fn_tokens.token t' i = if i = m then k + 256 * n + 4294967296 * p else fn_tokens.token t i := fun i => by
    unfold fn_tokens.token; simp only [fn_tokens.TOKEN, at']
    repeat' split
    all_goals first | rfl | omega
  have old : ∀ i, i ≠ m → fn_tokens.start t' i = fn_tokens.start t i ∧ fn_tokens.length t' i = fn_tokens.length t i ∧ fn_tokens.kind t' i = fn_tokens.kind t i := fun i h => by
    unfold fn_tokens.start fn_tokens.length fn_tokens.kind; rw [tk, ite_eq_right h]; exact ⟨rfl, rfl, rfl⟩
  have new : fn_tokens.start t' m = p ∧ fn_tokens.length t' m = n ∧ fn_tokens.kind t' m = k := by
    unfold fn_tokens.start fn_tokens.length fn_tokens.kind; rw [tk, ite_eq_left rfl]; omega
  have en : ∀ i, i ≤ m → ended t' i = ended t i := fun i h => by
    cases i with
    | zero => rfl
    | succ i => rw [ended_succ, ended_succ, (old i (by omega)).1, (old i (by omega)).2.1]
  have en' : ended t' (m + 1) = p + n := by rw [ended_succ, new.1, new.2.1]
  refine ⟨by rw [← ht]; exact t2.put (by omega) _, by rw [at']; simp, by rw [at']; simp, by rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact T.bad, by omega, a3, fun i hi => ?_, ⟨by omega, fun j h1 h2 => by omega⟩,
    fun i h1 h2 => by rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact T.none i (by omega) h2, fun j hj => ?_⟩
  · by_cases e : i = m
    · subst e; rw [en i (Nat.le_refl _), new.1, new.2.1, new.2.2, en']; exact ⟨T.rest.1, T.rest.2, h, Nat.le_refl _⟩
    · obtain ⟨b1, b2, b3, b4⟩ := T.each i (by omega)
      obtain ⟨c1, c2, c3⟩ := old i e
      rw [en i (by omega), c1, c2, c3, en (i + 1) (by omega)]; exact ⟨b1, b2, b3, by omega⟩
  · by_cases c : j < p
    · exact T.known j c
    · exact a6 j (by omega) hj

/-- A space. -/
theorem Toks.space (T : Toks t src m p) (lt : p < src.length) (small : src.length ≤ 65535) (h : odeGet src p = 32) : Toks (words.put t 1 (p + 1)) src m (p + 1) := by
  have at' : ∀ j, words.at (words.put t 1 (p + 1)) j = if j = 1 then p + 1 else words.at t j := fun j => by
    rw [at_put T.tab (by omega), Nat.mod_eq_of_lt (show p + 1 < 18446744073709551616 by omega)]
  have tc := T.tab.put (i := 1) (by omega) (p + 1)
  generalize words.put t 1 (p + 1) = t' at at' tc ⊢
  have tk : ∀ i, fn_tokens.token t' i = fn_tokens.token t i := fun i => by
    unfold fn_tokens.token; simp only [fn_tokens.TOKEN, at']; rw [ite_eq_right (show 8 + i ≠ 1 by omega)]
  have old : ∀ i, fn_tokens.start t' i = fn_tokens.start t i ∧ fn_tokens.length t' i = fn_tokens.length t i ∧ fn_tokens.kind t' i = fn_tokens.kind t i := fun i => by
    unfold fn_tokens.start fn_tokens.length fn_tokens.kind; rw [tk]; exact ⟨rfl, rfl, rfl⟩
  have en : ∀ i, ended t' i = ended t i := fun i => by
    cases i with
    | zero => rfl
    | succ i => rw [ended_succ, ended_succ, (old i).1, (old i).2.1]
  refine ⟨tc, by rw [at', ite_eq_right (by omega)]; exact T.count, by rw [at', ite_eq_left rfl], by rw [at', ite_eq_right (by omega)]; exact T.bad, T.few, lt, fun i hi => ?_, ⟨by rw [en]; exact Nat.le_succ_of_le T.rest.1, fun j h1 h2 => ?_⟩, fun i h1 h2 => by rw [at', ite_eq_right (by omega)]; exact T.none i h1 h2, fun j hj => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := T.each i hi
    rw [en, en, (old i).1, (old i).2.1, (old i).2.2]; exact ⟨b1, b2, b3, Nat.le_succ_of_le b4⟩
  · rw [en] at h1
    by_cases c : j < p
    · exact T.rest.2 j h1 c
    · obtain rfl : j = p := by omega
      exact h
  · by_cases c : j < p
    · exact T.known j c
    · obtain rfl : j = p := by omega
      exact .inl h

/-- One step. -/
theorem Toks.step (T : Toks t src m p) (small : src.length ≤ 65535) (good : words.at (fn_tokens.read_one t src) 2 = 0) : ∃ m' p', Toks (fn_tokens.read_one t src) src m' p' ∧ (p < src.length → p < p') := by
  unfold fn_tokens.read_one at good ⊢
  simp only [fn_tokens.READ, fn_tokens.BAD, T.read, T.bad] at good ⊢
  have next : (if p + 1 < src.length then odeGet src (p + 1) else 0) = odeGet src (p + 1) := by split; rfl; rw [get_none (by omega)]
  simp only [next] at good ⊢
  by_cases far : p ≥ src.length
  · rw [ite_eq_left (.inr far)]; exact ⟨m, p, T, fun h => by omega⟩
  have lt : p < src.length := by omega
  rw [ite_eq_right (by simp; exact lt)] at good ⊢
  by_cases c1 : odeGet src p = 32
  · rw [ite_eq_left c1]; exact ⟨m, p + 1, T.space lt small c1, fun _ => Nat.lt_succ_self p⟩
  rw [ite_eq_right c1] at good ⊢
  have token : ∀ {k n : Nat}, TokenAt src p k n → words.at (fn_tokens.add t k p n) 2 = 0 → ∃ m' p', Toks (fn_tokens.add t k p n) src m' p' ∧ (p < src.length → p < p') := fun h g => ⟨_, _, T.add small h g, fun _ => by have := h.is.2.1; omega⟩
  by_cases c2 : fn_tokens.is_letter (odeGet src p) = 1
  · rw [ite_eq_left c2] at good ⊢; exact token (.word c2) good
  rw [ite_eq_right c2] at good ⊢
  by_cases c3 : fn_tokens.is_digit (odeGet src p) = 1
  · rw [ite_eq_left c3] at good ⊢; exact token (.number c2 c3) good
  rw [ite_eq_right c3] at good ⊢
  by_cases c4 : fn_tokens.symbol2 (odeGet src p) (odeGet src (p + 1)) ≠ 0
  · rw [ite_eq_left c4] at good ⊢; exact token (.two c2 c3 c4) good
  rw [ite_eq_right c4] at good ⊢
  by_cases c5 : fn_tokens.symbol (odeGet src p) ≠ 0
  · rw [ite_eq_left c5] at good ⊢; exact token (.one c2 c3 (Decidable.not_not.mp c4) c5) good
  rw [ite_eq_right c5] at good
  rw [at_put T.tab (by omega)] at good; simp at good

theorem Toks.start : Toks words.clear src 0 0 := by
  have z : ∀ i, words.at words.clear i = 0 := at_clear
  exact ⟨tab_clear, z 0, z 1, z 2, by omega, by omega, fun i h => by omega, ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩, fun i _ _ => z _, fun k h => by omega⟩

/-- A text of which `fn_tokens` has not said that anything is wrong is read to its end. -/
theorem toks (small : src.length ≤ 65535) (good : words.at (fn_tokens.read_n words.clear src src.length) 2 = 0) : ∃ m, Toks (fn_tokens.read_n words.clear src src.length) src m src.length := by
  have go : ∀ n, words.at (fn_tokens.read_n words.clear src n) 2 = 0 → ∃ m p, Toks (fn_tokens.read_n words.clear src n) src m p ∧ (n ≤ p ∨ src.length ≤ p) := fun n => by
    induction n with
    | zero => intro _; rw [fn_tokens.read_n, ite_eq_left rfl]; exact ⟨0, 0, .start, .inl (Nat.le_refl _)⟩
    | succ n ih =>
      intro g
      rw [fn_tokens.read_n, ite_eq_right (by omega), Nat.add_sub_cancel] at g ⊢
      have before : words.at (fn_tokens.read_n words.clear src n) 2 = 0 := Decidable.byContradiction fun c => by
        unfold fn_tokens.read_one at g; dsimp only at g; rw [ite_eq_left (.inl c)] at g; exact c g
      obtain ⟨m, p, T, h⟩ := ih before
      obtain ⟨m', p', T', h'⟩ := T.step small g
      refine ⟨m', p', T', ?_⟩
      by_cases c : p < src.length
      · have := h' c; omega
      · have : fn_tokens.read_one (fn_tokens.read_n words.clear src n) src = fn_tokens.read_n words.clear src n := by
          unfold fn_tokens.read_one; dsimp only; rw [ite_eq_left (.inr (by show words.at _ 1 ≥ _; rw [T.read]; omega))]
        rw [this] at T'; have := T'.read.symm.trans T.read; omega
  obtain ⟨m, p, T, h⟩ := go _ good
  have : p = src.length := by have := T.far; omega
  subst this; exact ⟨m, T⟩

/-! ## The same tokens in `odeverify`'s lexer -/

/-- The text from byte p on. -/
def chars (src : List Nat) (p : Nat) : List Char := (src.drop p).map Char.ofNat

/-- Does token i begin a line? -/
def newLine (t : List Nat) : Nat → Bool
  | 0 => true
  | i + 1 => fn_tokens.kind t i == 25

/-- From token i on `odeverify`'s lexer gives the tokens l. -/
def Lex (t src : List Nat) (i : Nat) (l : List Tok) : Prop :=
  ∀ f acc, src.length + 1 ≤ f + ended t i → lexLoop f (newLine t i) (chars src (ended t i)) acc = .ok (acc.reverse ++ l)

theorem newLine_succ (t : List Nat) (i : Nat) : newLine t (i + 1) = (fn_tokens.kind t i == 25) := rfl
theorem chars_cons (lt : p < src.length) : chars src p = Char.ofNat (odeGet src p) :: chars src (p + 1) := by
  unfold chars; rw [List.drop_eq_getElem_cons lt, List.map_cons, show odeGet src p = src[p] by unfold odeGet; simp [lt]]
theorem char_is : ∀ n, n < 256 → (Char.ofNat n).toNat = n := by decide +kernel
theorem Known.lt {b : Nat} (h : Known b) : b < 128 := by
  unfold Known fn_tokens.is_letter fn_tokens.is_digit at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · omega
  · split at h; omega; cases h
  · split at h; omega; cases h
  · omega
theorem chars_nil (h : src.length ≤ p) : chars src p = [] := by unfold chars; rw [List.drop_eq_nil_of_le h]; rfl

theorem lex_spaces {b : Bool} {acc : List Tok} : ∀ (n : Nat) {p f : Nat}, p + n ≤ src.length → (∀ k, p ≤ k → k < p + n → odeGet src k = 32) → src.length + 1 ≤ f + p → ∃ f', src.length + 1 ≤ f' + (p + n) ∧ lexLoop f b (chars src p) acc = lexLoop f' b (chars src (p + n)) acc
  | 0, _, f, _, _, h => ⟨f, h, rfl⟩
  | n + 1, p, f, le, sp, h => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨f', h1, h2⟩ := lex_spaces (b := b) (acc := acc) n (p := p + 1) (f := f) (by omega) (fun k a b => sp k (by omega) (by omega)) (by omega)
    refine ⟨f', by omega, ?_⟩
    rw [chars_cons (by omega), sp p (Nat.le_refl _) (by omega), show p + (n + 1) = p + 1 + n by omega, ← h2]; rfl

section
variable {i : Nat} {l : List Tok}

theorem Toks.has (T : Toks t src m p) (h : fn_tokens.kind t i ≠ 0) : i < m := Nat.lt_of_not_le fun c => h (by
  unfold fn_tokens.kind fn_tokens.token; split
  next k => rw [show fn_tokens.TOKEN = 8 from rfl, T.none i c k]
  next => rfl)

/-- After the spaces before a token. -/
theorem Toks.lex (T : Toks t src m src.length) (hi : i < m) (h : ∀ f acc, src.length ≤ f + fn_tokens.start t i → lexLoop (f + 1) (newLine t i) (chars src (fn_tokens.start t i)) acc = .ok (acc.reverse ++ l)) : Lex t src i l := by
  intro f acc hf
  obtain ⟨b1, b2, b3, b4⟩ := T.each i hi
  obtain ⟨f', h1, h2⟩ := lex_spaces (b := newLine t i) (acc := acc) (fn_tokens.start t i - ended t i) (p := ended t i) (f := f) (by have := b3.is.1; omega) (fun k a b => b2 k a (by omega)) hf
  rw [show ended t i + (fn_tokens.start t i - ended t i) = fn_tokens.start t i by omega] at h1 h2
  obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by have := b3.is.1; omega⟩
  rw [h2]; exact h f' acc (by omega)

/-- There is nothing after the last token. -/
theorem Toks.lex_end (T : Toks t src m src.length) : Lex t src m [] := by
  intro f acc hf
  obtain ⟨f', h1, h2⟩ := lex_spaces (b := newLine t m) (acc := acc) (src.length - ended t m) (p := ended t m) (f := f) (by have := T.rest.1; omega) (fun k a b => T.rest.2 k a (by have := T.rest.1; omega)) hf
  rw [show ended t m + (src.length - ended t m) = src.length by have := T.rest.1; omega] at h1 h2
  obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
  rw [h2, chars_nil (Nat.le_refl _), List.append_nil]; rfl

/-- The kinds of words. -/
def wordly : List Nat := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24]
theorem word_wordly (src : List Nat) (p n : Nat) : fn_tokens.word src p n ∈ wordly := by
  have go : ∀ {c : Prop} [Decidable c] {a b : Nat}, a ∈ wordly → b ∈ wordly → (if c then a else b) ∈ wordly := by intro c _ a b h1 h2; split <;> assumption
  unfold fn_tokens.word; dsimp only
  exact go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (go (by decide) (by decide))))))))))))
theorem symbol2_is (c d : Nat) : fn_tokens.symbol2 c d = 0 ∨ c = 61 ∧ d = 61 ∧ fn_tokens.symbol2 c d = 9 ∨ c = 45 ∧ d = 62 ∧ fn_tokens.symbol2 c d = 10 ∨ c = 46 ∧ d = 46 ∧ fn_tokens.symbol2 c d = 11 := by
  unfold fn_tokens.symbol2; repeat' split
  all_goals rename_i h
  all_goals first | exact .inr (.inl ⟨h.1, h.2, rfl⟩) | exact .inr (.inr (.inl ⟨h.1, h.2, rfl⟩)) | exact .inr (.inr (.inr ⟨h.1, h.2, rfl⟩)) | exact .inl rfl
theorem symbol_is (c : Nat) : fn_tokens.symbol c = 0 ∨ (c, fn_tokens.symbol c) ∈ [(40, 1), (41, 2), (123, 3), (125, 4), (44, 5), (58, 6), (43, 7), (45, 8), (10, 25)] := by
  unfold fn_tokens.symbol; repeat' split
  all_goals first | (rename_i h; subst h; right; decide) | exact .inl rfl

/-- A token by its kind. -/
theorem TokenAt.kinds {k n : Nat} (h : TokenAt src p k n) :
    k ∈ wordly ∧ fn_tokens.is_letter (odeGet src p) = 1 ∧ n = fn_tokens.run_end src p 1 - p ∧ k = fn_tokens.word src p n ∨
    k = 23 ∧ fn_tokens.is_letter (odeGet src p) ≠ 1 ∧ fn_tokens.is_digit (odeGet src p) = 1 ∧ n = fn_tokens.run_end src p 0 - p ∨
    n = 2 ∧ (odeGet src p, odeGet src (p + 1), k) ∈ [(61, 61, 9), (45, 62, 10), (46, 46, 11)] ∨
    n = 1 ∧ fn_tokens.symbol2 (odeGet src p) (odeGet src (p + 1)) = 0 ∧ (odeGet src p, k) ∈ [(40, 1), (41, 2), (123, 3), (125, 4), (44, 5), (58, 6), (43, 7), (45, 8), (10, 25)] := by
  cases h with
  | word h => exact .inl ⟨word_wordly .., h, rfl, rfl⟩
  | number h1 h2 => exact .inr (.inl ⟨rfl, h1, h2, rfl⟩)
  | two _ _ h => 
    refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    rcases symbol2_is (odeGet src p) (odeGet src (p + 1)) with c | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact absurd c h
    all_goals rw [c, a, b]; decide
  | one _ _ h1 h => exact .inr (.inr (.inr ⟨rfl, h1, (symbol_is _).resolve_left h⟩))

/-- No byte of the text is one that no token has. -/
theorem Toks.no (T : Toks t src m src.length) {b : Nat} (hb : b < 256) (h : (b == 32 || fn_tokens.is_letter b == 1 || fn_tokens.is_digit b == 1 || [40, 41, 123, 125, 44, 58, 43, 45, 10, 61, 62, 46].contains b) = false) (k : Nat) (lt : k < src.length) : odeGet src k ≠ b := by
  intro e; subst e
  have := T.known k lt
  unfold Known at this
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rcases this with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · rw [List.contains_eq_mem] at h4; simp [h] at h4

theorem plus_next {f : Nat} {b : Bool} {cs : List Char} {acc : List Tok} (h : cs.head? ≠ some '%') : lexLoop (f + 1) b ('+' :: cs) acc = lexLoop f false cs (.sym "+" :: acc) := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    have h : d ≠ '%' := fun e => h (by rw [e]; rfl)
    rw [lexLoop]
    simp only [show ('+' == '\n') = false by decide, show ('+' == ' ' || '+' == '\t' || '+' == '\r') = false by decide, show ('+' == '/' && (d :: ds).head? == some '/') = false from rfl,
      show isIdentStart '+' = false by decide, show '+'.isDigit = false by decide, Bool.false_eq_true, ite_false]
    split <;> first
      | rfl
      | (rename_i e; injection e with e1 e2; first | exact absurd e1 (by decide) | (injection e2 with e3; first | exact absurd e3 h))
      | (rename_i e; cases e; done)
      | (rename_i e; cases e; exact (ite_eq_left (by decide)).trans rfl)
theorem minus_next {f : Nat} {b : Bool} {cs : List Char} {acc : List Tok} (h : cs.head? ≠ some '%') (h2 : cs.head? ≠ some '>') : lexLoop (f + 1) b ('-' :: cs) acc = lexLoop f false cs (.sym "-" :: acc) := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    have h : d ≠ '%' := fun e => h (by rw [e]; rfl)
    have h2 : d ≠ '>' := fun e => h2 (by rw [e]; rfl)
    rw [lexLoop]
    simp only [show ('-' == '\n') = false by decide, show ('-' == ' ' || '-' == '\t' || '-' == '\r') = false by decide, show ('-' == '/' && (d :: ds).head? == some '/') = false from rfl,
      show isIdentStart '-' = false by decide, show '-'.isDigit = false by decide, Bool.false_eq_true, ite_false]
    split <;> first
      | rfl
      | (rename_i e; injection e with e1 e2; first | exact absurd e1 (by decide) | (injection e2 with e3; first | exact absurd e3 h | exact absurd e3 h2))
      | (rename_i e; cases e; done)
      | (rename_i e; cases e; exact (ite_eq_left (by decide)).trans rfl)

/-- What the lexer does at token i, if this is what it does with its bytes. -/
theorem Toks.lex_by (T : Toks t src m src.length) (hi : i < m) {toks : List Tok}
    (step : ∀ f acc, lexLoop (f + 1) (newLine t i) (chars src (fn_tokens.start t i)) acc = lexLoop f (newLine t (i + 1)) (chars src (fn_tokens.start t i + fn_tokens.length t i)) (toks.reverse ++ acc)) (L : Lex t src (i + 1) l) :
    Lex t src i (toks ++ l) := T.lex hi fun f acc hf => by
  have n := (T.each i hi).2.2.1.is.2.1
  rw [step, ← ended_succ, L f _ (by rw [ended_succ]; omega)]; simp

/-- The character after byte p. -/
theorem Toks.next (T : Toks t src m src.length) {p b : Nat} (hb : b < 256) (e : (chars src p).head? = some (Char.ofNat b)) : p < src.length ∧ odeGet src p = b := by
  by_cases c : p < src.length
  · rw [chars_cons c, List.head?_cons] at e; injection e with e
    have e := congrArg Char.toNat e
    rw [char_is _ (Nat.lt_trans (T.known _ c).lt (by decide)), char_is _ hb] at e; exact ⟨c, e⟩
  · rw [chars_nil (by omega)] at e; cases e

theorem Toks.at_ (T : Toks t src m src.length) (hi : i < m) : TokenAt src (fn_tokens.start t i) (fn_tokens.kind t i) (fn_tokens.length t i) := (T.each i hi).2.2.1

/-- The signs that are the same wherever they stand. -/
theorem Toks.lex_sign (T : Toks t src m src.length) {k : Nat} {s : String} (hk : fn_tokens.kind t i = k) (h : (k, s) ∈ [(2, ")"), (3, "{"), (4, "}"), (5, ","), (6, ":"), (7, "+"), (8, "-"), (9, "=="), (10, "->")]) (L : Lex t src (i + 1) l) :
    Lex t src i (.sym s :: l) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have hi := T.has (by rw [hk]; omega)
  have at_ := T.at_ hi
  have lt := at_.is
  refine T.lex_by hi (toks := [.sym s]) (fun f acc => ?_) L
  rw [newLine_succ, hk, show (k == 25) = false by rw [beq_eq_false_iff_ne]; omega]
  rw [hk] at at_
  generalize fn_tokens.start t i = p at *; generalize fn_tokens.length t i = n at *
  have what := at_.kinds
  have percent : (chars src (p + 1)).head? ≠ some '%' := fun e => by
    obtain ⟨h1, h2⟩ := T.next (b := 37) (by decide) e
    exact T.no (by decide) (by decide) _ h1 h2
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [wordly] at what
  · rw [what.1, chars_cons lt.1, what.2.2]; rfl
  · rw [what.1, chars_cons lt.1, what.2.2]; rfl
  · rw [what.1, chars_cons lt.1, what.2.2]; rfl
  · rw [what.1, chars_cons lt.1, what.2.2]; rfl
  · rw [what.1, chars_cons lt.1, what.2.2]; rfl
  · rw [what.1, chars_cons lt.1, what.2.2]; exact plus_next percent
  · rw [what.1, chars_cons lt.1, what.2.2]
    refine minus_next percent fun e => ?_
    obtain ⟨-, h2⟩ := T.next (b := 62) (by decide) e
    have := what.2.1; rw [h2, what.2.2] at this; exact absurd this (by decide)
  · obtain ⟨rfl, h1, h2⟩ := what; rw [chars_cons lt.1, chars_cons (show p + 1 < src.length by omega), h1, h2]; rfl
  · obtain ⟨rfl, h1, h2⟩ := what; rw [chars_cons lt.1, chars_cons (show p + 1 < src.length by omega), h1, h2]; rfl

/-- `(`, where it does not begin a line. -/
theorem Toks.lex_open (T : Toks t src m src.length) (hk : fn_tokens.kind t i = 1) (on : newLine t i = false) (L : Lex t src (i + 1) l) : Lex t src i (.sym "(" :: l) := by
  have hi := T.has (by rw [hk]; decide)
  have at_ := T.at_ hi
  have lt := at_.is
  refine T.lex_by hi (toks := [.sym "("]) (fun f acc => ?_) L
  rw [newLine_succ, hk, on]
  rw [hk] at at_
  have what := at_.kinds; simp [wordly] at what
  rw [what.1, chars_cons lt.1, what.2.2]; rfl

/-- A line's end. -/
theorem Toks.lex_line (T : Toks t src m src.length) (hk : fn_tokens.kind t i = 25) (L : Lex t src (i + 1) l) : Lex t src i l := by
  have hi := T.has (by rw [hk]; decide)
  have at_ := T.at_ hi
  have lt := at_.is
  refine T.lex_by hi (toks := []) (fun f acc => ?_) L
  rw [newLine_succ, hk]
  rw [hk] at at_
  have what := at_.kinds; simp [wordly] at what
  rw [what.1, chars_cons lt.1, what.2.2]; rfl

/-- `..`, before a number. -/
theorem Toks.lex_dots (T : Toks t src m src.length) (hk : fn_tokens.kind t i = 11) (next : fn_tokens.kind t (i + 1) = 23) (L : Lex t src (i + 1) l) : Lex t src i (.sym ".." :: l) := by
  have hi := T.has (by rw [hk]; decide)
  have hi' := T.has (i := i + 1) (by rw [next]; decide)
  have at_ := T.at_ hi
  have lt := at_.is
  obtain ⟨b1, b2, b3, -⟩ := T.each _ hi'
  refine T.lex_by hi (toks := [.sym ".."]) (fun f acc => ?_) L
  rw [newLine_succ, hk]
  rw [hk] at at_
  have what := at_.kinds; simp [wordly] at what
  obtain ⟨h0, h1, h2⟩ := what
  rw [ended_succ] at b1 b2
  have ne : ∀ ds, chars src (fn_tokens.start t i + 2) ≠ '=' :: ds := fun ds e => by
    obtain ⟨c1, c2⟩ := T.next (p := fn_tokens.start t i + 2) (b := 61) (by decide) (by rw [e]; rfl)
    rcases Nat.lt_or_eq_of_le b1 with c | c
    · have := b2 (fn_tokens.start t i + 2) (by omega) (by omega); omega
    · rw [next, ← c, h0] at b3; have := b3.kinds; simp [wordly, c2] at this; exact absurd this.2.1 (by decide)
  rw [h0, chars_cons lt.1, chars_cons (show fn_tokens.start t i + 1 < src.length by omega), h1, h2]
  show lexLoop (f + 1) _ ('.' :: '.' :: chars src (fn_tokens.start t i + 2)) acc = lexLoop f false (chars src (fn_tokens.start t i + 2)) (.sym ".." :: acc)
  generalize chars src (fn_tokens.start t i + 2) = cs at ne
  cases cs with
  | nil => rfl
  | cons d ds =>
    have h : d ≠ '=' := fun e => ne ds (by rw [e])
    rw [lexLoop]
    simp only [show ('.' == '\n') = false by decide, show ('.' == ' ' || '.' == '\t' || '.' == '\r') = false by decide, show ('.' == '/' && ('.' :: d :: ds).head? == some '/') = false from rfl,
      show isIdentStart '.' = false by decide, show '.'.isDigit = false by decide, Bool.false_eq_true, ite_false]

/-! ### Words and numbers -/

/-- The n bytes from p on, as text. -/
def textOf (src : List Nat) (p n : Nat) : String := String.ofList (((src.drop p).take n).map Char.ofNat)

/-- The number that these digits are. -/
def decimal (l : List Nat) (v : Nat) : Nat := l.foldl (fun v b => v * 10 + (b - 48)) v

theorem while_same {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.takeWhile p = l.takeWhile q ∧ l.dropWhile p = l.dropWhile q
  | [], _ => ⟨rfl, rfl⟩
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := while_same (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.takeWhile_cons, List.takeWhile_cons, List.dropWhile_cons, List.dropWhile_cons, h x List.mem_cons_self, h1, h2]; exact ⟨rfl, rfl⟩
theorem while_take {α : Type} (p : α → Bool) : ∀ l : List α, l.take (l.takeWhile p).length = l.takeWhile p ∧ l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => ⟨rfl, rfl⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := while_take p l
    rw [List.takeWhile_cons, List.dropWhile_cons]
    cases p x
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp [h1], by simp [h2]⟩

/-- The characters of a run. -/
theorem run_chars (known : ∀ k, k < src.length → Known (odeGet src k)) {l : Nat} {q : Char → Bool} (lt : p < src.length) (h : fn_tokens.is_digit (odeGet src p) = 1 ∨ l = 1 ∧ fn_tokens.is_letter (odeGet src p) = 1)
    (hq : ∀ b, b < 128 → q (Char.ofNat b) = (fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1))) :
    Char.ofNat (odeGet src p) :: (chars src (p + 1)).takeWhile q = ((src.drop p).take (fn_tokens.run_end src p l - p)).map Char.ofNat ∧ (chars src (p + 1)).dropWhile q = chars src (p + (fn_tokens.run_end src p l - p)) := by
  have hd : src.drop p = odeGet src p :: src.drop (p + 1) := by rw [List.drop_eq_getElem_cons lt]; congr 1; unfold odeGet; simp [lt]
  have same : ∀ b ∈ src.drop (p + 1), (q ∘ Char.ofNat) b = (fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)) := fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [List.length_drop] at hk
    have := known (p + 1 + k) (by omega)
    unfold odeGet at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [List.getElem_drop]; exact hq _ this.lt
  obtain ⟨w1, w2⟩ := while_same same
  obtain ⟨t1, t2⟩ := while_take (fun b => fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)) (src.drop (p + 1))
  have n : fn_tokens.run_end src p l - p = ((src.drop (p + 1)).takeWhile fun b => fn_tokens.is_digit b == 1 || (l == 1 && fn_tokens.is_letter b == 1)).length + 1 := by
    rw [run_is, hd, List.takeWhile_cons, ite_eq_left (by simpa using h), List.length_cons]; omega
  unfold chars
  rw [List.takeWhile_map, List.dropWhile_map, w1, w2, n, ← List.map_cons, hd, List.take_succ_cons, t1, ← t2, List.drop_drop]
  exact ⟨rfl, by rw [Nat.add_assoc, Nat.add_comm 1]⟩

theorem cont_is : ∀ b, b < 128 → isIdentCont (Char.ofNat b) = (fn_tokens.is_digit b == 1 || (1 == 1 && fn_tokens.is_letter b == 1)) := by decide +kernel
theorem digit_is : ∀ b, b < 128 → Char.isDigit (Char.ofNat b) = (fn_tokens.is_digit b == 1 || (0 == 1 && fn_tokens.is_letter b == 1)) := by decide +kernel
theorem start_is : ∀ b, b < 128 → fn_tokens.is_letter b = 1 → (Char.ofNat b == '\n') = false ∧ (Char.ofNat b == ' ' || Char.ofNat b == '\t' || Char.ofNat b == '\r') = false ∧ (Char.ofNat b == '/') = false ∧ isIdentStart (Char.ofNat b) = true := by decide +kernel
theorem first_is : ∀ b, b < 128 → fn_tokens.is_digit b = 1 → (Char.ofNat b == '\n') = false ∧ (Char.ofNat b == ' ' || Char.ofNat b == '\t' || Char.ofNat b == '\r') = false ∧ (Char.ofNat b == '/') = false ∧ isIdentStart (Char.ofNat b) = false ∧
    (Char.ofNat b).isDigit = true ∧ Ode.hexDigit (Char.ofNat b) = some (b - 48) ∧ b - 48 < 10 := by decide +kernel

/-- A word. -/
theorem Toks.lex_text (T : Toks t src m src.length) (hk : fn_tokens.kind t i ∈ wordly) (L : Lex t src (i + 1) l) : Lex t src i (.ident (textOf src (fn_tokens.start t i) (fn_tokens.length t i)) :: l) := by
  have hi := T.has fun h => by rw [h] at hk; exact absurd hk (by decide)
  have at_ := T.at_ hi
  have lt := at_.is
  refine T.lex_by hi (toks := [.ident (textOf src (fn_tokens.start t i) (fn_tokens.length t i))]) (fun f acc => ?_) L
  have b0 : (fn_tokens.kind t i == 25) = false := by rw [beq_eq_false_iff_ne]; intro h; rw [h] at hk; exact absurd hk (by decide)
  rw [newLine_succ, b0]
  generalize fn_tokens.start t i = p at *; generalize fn_tokens.length t i = n at *; generalize fn_tokens.kind t i = k at *
  rcases at_.kinds with ⟨-, h, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · obtain ⟨r1, r2⟩ := run_chars T.known lt.1 (.inr ⟨rfl, h⟩) cont_is
    obtain ⟨c1, c2, c3, c4⟩ := start_is _ (T.known p lt.1).lt h
    rw [chars_cons lt.1, lexLoop]
    simp only [c1, c2, c3, c4, Bool.false_eq_true, Bool.false_and, ite_false, ite_true, r1, r2]
    rfl
  · exact absurd hk (by decide)
  · exfalso; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd hk (by decide)
  · exfalso; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hk (by decide)

theorem digits_are : ∀ (l : List Nat) (v : Nat), (∀ b ∈ l, b < 128 ∧ fn_tokens.is_digit b = 1) → Ode.readDigits 10 (l.map Char.ofNat) v = some (decimal l v)
  | [], _, _ => rfl
  | b :: l, v, h => by
    obtain ⟨h1, h2⟩ := h b List.mem_cons_self
    obtain ⟨-, -, -, -, -, c6, c7⟩ := first_is b h1 h2
    rw [List.map_cons, Ode.readDigits, c6]
    dsimp only
    rw [ite_eq_left c7, digits_are l _ fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl

/-- A number, if no word is next to it. -/
theorem Toks.lex_number (T : Toks t src m src.length) (hk : fn_tokens.kind t i = 23) (next : fn_tokens.kind t (i + 1) ∉ wordly) (L : Lex t src (i + 1) l) :
    Lex t src i (.num (decimal ((src.drop (fn_tokens.start t i)).take (fn_tokens.length t i)) 0) :: l) := by
  have hi := T.has (by rw [hk]; decide)
  have at_ := T.at_ hi
  have lt := at_.is
  refine T.lex_by hi (toks := [.num (decimal ((src.drop (fn_tokens.start t i)).take (fn_tokens.length t i)) 0)]) (fun f acc => ?_) L
  rw [newLine_succ, hk]
  -- no letter comes next
  have far : fn_tokens.start t i + fn_tokens.length t i < src.length → fn_tokens.is_letter (odeGet src (fn_tokens.start t i + fn_tokens.length t i)) ≠ 1 := fun c h => by
    rw [← ended_succ] at c h
    by_cases more : i + 1 < m
    · obtain ⟨b1, b2, b3, -⟩ := T.each _ more
      rcases Nat.lt_or_eq_of_le b1 with d | d
      · rw [b2 _ (Nat.le_refl _) d] at h; exact absurd h (by decide)
      · rw [← d] at b3
        rcases b3.kinds with ⟨k, -⟩ | ⟨-, k, -⟩ | ⟨-, k⟩ | ⟨-, -, k⟩
        · exact next k
        · exact k h
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k; rcases k with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] at h <;> exact absurd h (by decide)
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k; rcases k with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] at h <;> exact absurd h (by decide)
    · obtain rfl : m = i + 1 := by omega
      rw [T.rest.2 _ (Nat.le_refl _) c] at h; exact absurd h (by decide)
  rw [hk] at at_
  generalize fn_tokens.start t i = p at *; generalize fn_tokens.length t i = n at *
  rcases at_.kinds with ⟨h, -⟩ | ⟨-, -, h, rfl⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact absurd h (by decide)
  · obtain ⟨r1, r2⟩ := run_chars (l := 0) T.known lt.1 (.inl h) digit_is
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := first_is _ (T.known p lt.1).lt h
    have hex : (Char.ofNat (odeGet src p) == '0' && ((chars src (p + 1)).head? == some 'x' || (chars src (p + 1)).head? == some 'X')) = false := by
      have no : ∀ b, b < 256 → fn_tokens.is_letter b = 1 → fn_tokens.is_digit b ≠ 1 → ((chars src (p + 1)).head? == some (Char.ofNat b)) = false := fun b hb h1 h2 => by
        rw [beq_eq_false_iff_ne]; intro e
        obtain ⟨d1, d2⟩ := T.next hb e
        have one : fn_tokens.run_end src p 0 = p + 1 := by
          rw [fn_tokens.run_end, ite_eq_right (by omega), ite_eq_left (.inl h), fn_tokens.run_end, ite_eq_right (by omega), d2, ite_eq_right fun c => by rcases c with c | c; exact h2 c; exact absurd c.1 (by decide)]
        rw [one, Nat.add_sub_cancel_left] at far
        exact far d1 (by rw [d2]; exact h1)
      rw [show 'x' = Char.ofNat 120 by decide, show 'X' = Char.ofNat 88 by decide, no 120 (by decide) (by decide) (by decide), no 88 (by decide) (by decide) (by decide)]; simp
    rw [chars_cons lt.1, lexLoop]
    simp only [c1, c2, c3, c4, c5, hex, Bool.false_eq_true, Bool.false_and, ite_false, ite_true, r1, r2]
    rw [digits_are _ _ fun b hb => ?_]
    rotate_left
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [List.length_take, List.length_drop] at hk
      have e : odeGet src (p + k) = src[p + k]'(by omega) := by unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [List.getElem_take, List.getElem_drop, ← e]
      exact ⟨(T.known _ (by omega)).lt, by rcases run_known (src := src) (p := p) (l := 0) (k := p + k) (by omega) (by omega) with h | h; exact h; exact absurd h.1 (by decide)⟩
    rfl
  · exfalso; simp at h
  · exfalso; simp at h

/-! ### The words that mean something -/

/-- Eight letters in one number, 0 for one that is not there. -/
def pack (l : List Nat) : Nat := l.getD 7 0 + l.getD 6 0 * 256 + l.getD 5 0 * 65536 + l.getD 4 0 * 16777216 + l.getD 3 0 * 4294967296 + l.getD 2 0 * 1099511627776 + l.getD 1 0 * 281474976710656 + l.getD 0 0 * 72057594037927936

theorem pack_inj {a b : List Nat} (ha : a.length ≤ 8) (hb : b.length ≤ 8) (a0 : ∀ x ∈ a, 0 < x ∧ x < 256) (b0 : ∀ x ∈ b, 0 < x ∧ x < 256) (h : pack a = pack b) : a = b := by
  have small : ∀ {l : List Nat}, (∀ x ∈ l, 0 < x ∧ x < 256) → ∀ k, l.getD k 0 < 256 := fun {l} h k => by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[k]? with
    | none => decide
    | some x => exact (h x (List.mem_of_getElem? e)).2
  have a1 := small a0; have b1 := small b0
  have each : ∀ k, k < 8 → a.getD k 0 = b.getD k 0 := by
    have a10 := a1 0; have a11 := a1 1; have a12 := a1 2; have a13 := a1 3; have a14 := a1 4; have a15 := a1 5; have a16 := a1 6; have a17 := a1 7
    have b10 := b1 0; have b11 := b1 1; have b12 := b1 2; have b13 := b1 3; have b14 := b1 4; have b15 := b1 5; have b16 := b1 6; have b17 := b1 7
    unfold pack at h
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  apply List.ext_getElem?
  intro k
  by_cases c : k < 8
  · have h := each k c
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at h
    cases e : a[k]? with
    | none => cases e' : b[k]? with
      | none => rfl
      | some y => rw [e, e'] at h; have := (b0 y (List.mem_of_getElem? e')).1; simp at h; omega
    | some x => cases e' : b[k]? with
      | none => rw [e, e'] at h; have := (a0 x (List.mem_of_getElem? e)).1; simp at h; omega
      | some y => rw [e, e'] at h; exact congrArg some h
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem letters_is (p n : Nat) : fn_tokens.letters src p n = pack ((src.drop p).take n) := by
  have each : ∀ k, fn_tokens.letter src p n k = ((src.drop p).take n).getD k 0 := fun k => by
    unfold fn_tokens.letter
    rw [List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases c : k < n
    · rw [ite_eq_left c, List.getElem?_drop]
      split
      · unfold odeGet; rw [List.getD_eq_getElem?_getD]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    · rw [ite_eq_right c, ite_eq_right (fun h => c h.1)]; rfl
  unfold fn_tokens.letters pack; simp only [each]

/-- The words, by their kinds. -/
def keywords : List (Nat × String) := [(12, "spec"), (13, "fn"), (14, "contract"), (15, "ensures"), (16, "stack"), (17, "in"), (18, "vartime"), (19, "u64"), (24, "usize"), (20, "nat"), (21, "result")]

theorem word_of (src : List Nat) (p n : Nat) : fn_tokens.word src p n = 22 ∨ n ≤ 8 ∧ ∃ s, (fn_tokens.word src p n, s) ∈ keywords ∧ fn_tokens.letters src p n = pack (s.toList.map Char.toNat) := by
  have go : ∀ {w c k : Nat} {s : String} {b : Nat}, n ≤ 8 → (k, s) ∈ keywords → pack (s.toList.map Char.toNat) = c → (b = 22 ∨ n ≤ 8 ∧ ∃ s, (b, s) ∈ keywords ∧ w = pack (s.toList.map Char.toNat)) →
      ((if w = c then k else b) = 22 ∨ n ≤ 8 ∧ ∃ s, ((if w = c then k else b), s) ∈ keywords ∧ w = pack (s.toList.map Char.toNat)) := by
    intro w c k s b h8 hk hc h
    split
    next e => exact .inr ⟨h8, s, hk, by rw [e, hc]⟩
    next => exact h
  unfold fn_tokens.word; dsimp only
  by_cases h8 : n > 8
  · rw [ite_eq_left h8]; exact .inl rfl
  · rw [ite_eq_right h8]
    have h8 : n ≤ 8 := by omega
    exact go (s := "spec") h8 (by decide) (by decide) (go (s := "fn") h8 (by decide) (by decide) (go (s := "contract") h8 (by decide) (by decide) (go (s := "ensures") h8 (by decide) (by decide) (go (s := "stack") h8 (by decide) (by decide)
      (go (s := "in") h8 (by decide) (by decide) (go (s := "vartime") h8 (by decide) (by decide) (go (s := "u64") h8 (by decide) (by decide) (go (s := "usize") h8 (by decide) (by decide) (go (s := "nat") h8 (by decide) (by decide)
      (go (s := "result") h8 (by decide) (by decide) (.inl rfl)))))))))))

theorem Toks.bytes (T : Toks t src m src.length) (j : Nat) : odeGet src j < 256 := by
  by_cases c : j < src.length
  · exact Nat.lt_trans (T.known j c).lt (by decide)
  · rw [get_none (by omega)]; decide

/-- A word that means something. -/
theorem Toks.lex_word (T : Toks t src m src.length) {k : Nat} {s : String} (hk : fn_tokens.kind t i = k) (h : (k, s) ∈ keywords) (L : Lex t src (i + 1) l) : Lex t src i (.ident s :: l) := by
  have w : k ∈ wordly := by have : ∀ x ∈ keywords, x.1 ∈ wordly := by decide
                            exact this _ h
  have hi := T.has fun e => by rw [← hk, e] at w; exact absurd w (by decide)
  have at_ := T.at_ hi
  have lt := at_.is
  have L := T.lex_text (by rw [hk]; exact w) L
  rw [hk] at at_
  generalize fn_tokens.start t i = p at *; generalize fn_tokens.length t i = n at *
  suffices e : textOf src p n = s by rwa [e] at L
  obtain ⟨e1, e2⟩ : n = fn_tokens.run_end src p 1 - p ∧ k = fn_tokens.word src p n := by
    rcases at_.kinds with ⟨-, -, h1, h2⟩ | ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact ⟨h1, h2⟩
    · exact absurd w (by decide)
    · exfalso; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd w (by decide)
    · exfalso; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd w (by decide)
  have run : ∀ b ∈ (src.drop p).take n, 0 < b ∧ b < 256 := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rw [List.length_take, List.length_drop] at hj
    have e : odeGet src (p + j) = src[p + j]'(by omega) := by unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [List.getElem_take, List.getElem_drop, ← e]
    refine ⟨?_, Nat.lt_trans (T.known _ (by omega)).lt (by decide)⟩
    rcases run_known (src := src) (p := p) (l := 1) (k := p + j) (by omega) (by omega) with h | h
    · exact Nat.pos_of_ne_zero fun z => by rw [z] at h; exact absurd h (by decide)
    · exact Nat.pos_of_ne_zero fun z => by rw [z] at h; exact absurd h.2 (by decide)
  rcases word_of src p n with e | ⟨h8, s', h', e⟩
  · rw [← e2] at e; have : ∀ x ∈ keywords, x.1 ≠ 22 := by decide
    exact absurd e (this _ h)
  · rw [← e2] at h'
    have same : ∀ x ∈ keywords, ∀ y ∈ keywords, x.1 = y.1 → x.2 = y.2 := by decide
    obtain rfl : s' = s := same _ h' _ h rfl
    have good : ∀ x ∈ keywords, (x.2.toList.map Char.toNat).length ≤ 8 ∧ (∀ b ∈ x.2.toList.map Char.toNat, 0 < b ∧ b < 256) ∧ String.ofList ((x.2.toList.map Char.toNat).map Char.ofNat) = x.2 := by decide
    obtain ⟨g1, g2, g3⟩ := good _ h
    rw [letters_is] at e
    unfold textOf
    rw [pack_inj (by rw [List.length_take]; omega) g1 run g2 e]; exact g3

/-! ### What `fn_contract` takes for a name and for a number -/

/-- A letter and a digit. -/
theorem digit_text {c k : Nat} (h : fn_contract.digit t src i c = k) (lt : k < 10) :
    fn_tokens.kind t i = 22 ∧ textOf src (fn_tokens.start t i) (fn_tokens.length t i) = String.ofList [Char.ofNat c, Char.ofNat (48 + k)] := by
  unfold fn_contract.digit at h; dsimp only at h
  split at h
  · omega
  next c' =>
    simp only [not_or, Decidable.not_not, ne_eq] at c'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := c'
    have d : 48 ≤ odeGet src (fn_tokens.start t i + 1) ∧ odeGet src (fn_tokens.start t i + 1) ≤ 57 := by
      unfold fn_tokens.is_digit at h5; split at h5; assumption; exact absurd rfl h5
    refine ⟨h1, ?_⟩
    unfold textOf
    have g : ∀ j (hj : j < src.length), odeGet src j = src[j] := fun j hj => by unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [h2, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_succ_cons, List.take_zero, ← g, ← g, h4, show odeGet src (fn_tokens.start t i + 1) = 48 + k by omega]; rfl

theorem dec_is (bytes : ∀ j, odeGet src j < 256) (p : Nat) : ∀ n, p + n ≤ src.length → fn_contract.dec_val src p n ≤ 4294967296 → fn_contract.dec_val src p n = decimal ((src.drop p).take n) 0
  | 0, _, _ => by rw [fn_contract.dec_val]; rfl
  | n + 1, le, h => by
    rw [fn_contract.dec_val, ite_eq_right (by omega), Nat.add_sub_cancel] at h ⊢
    dsimp only at h ⊢
    split at h
    · exact absurd h (by decide)
    next c =>
      split at h
      · exact absurd h (by decide)
      next c' =>
        simp only [not_or, Nat.not_lt] at c
        have g : odeGet src (p + n) = src[p + n]'(by omega) := by unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [ite_eq_right (by simp only [not_or, Nat.not_lt]; exact c), ite_eq_right c', dec_is bytes p n (by omega) (by omega)]
        unfold decimal
        rw [show (src.drop p).take (n + 1) = (src.drop p).take n ++ [src[p + n]'(by omega)] by rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; rfl, List.foldl_append, ← g]; rfl

/-- A number of at most 2^32. -/
theorem Toks.number_is (T : Toks t src m src.length) (h : fn_contract.number t src i ≤ 4294967296) : fn_tokens.kind t i = 23 ∧ decimal ((src.drop (fn_tokens.start t i)).take (fn_tokens.length t i)) 0 = fn_contract.number t src i := by
  unfold fn_contract.number at h ⊢; dsimp only at h ⊢
  split at h
  · exact absurd h (by decide)
  next c =>
    split at h
    · exact absurd h (by decide)
    next c' =>
      simp only [not_or, Decidable.not_not, ne_eq, Nat.not_lt] at c
      rw [ite_eq_right (by simp only [not_or, Decidable.not_not, ne_eq, Nat.not_lt]; exact c), ite_eq_right c']
      exact ⟨c.1.1.1, (dec_is T.bytes _ _ c.2 h).symm⟩

/-! ### The text -/

/-- The bytes of the text, as `odeverify` takes them from a file, are characters. -/
theorem Toks.text {b : ByteArray} (T : Toks t (nums b) m (nums b).length) : String.fromUTF8? b = some (String.ofList (chars (nums b) 0)) := by
  have enc : ∀ b, b < 128 → String.utf8EncodeChar (Char.ofNat b) = [UInt8.ofNat b] := by decide +kernel
  have e : b = (chars (nums b) 0).utf8Encode := by
    apply ByteArray.ext
    unfold chars List.utf8Encode
    rw [List.drop_zero, List.flatMap_map, List.data_toByteArray]
    have go : ∀ l : List UInt8, (∀ x ∈ l, x.toNat < 128) → (l.map UInt8.toNat).flatMap (fun b => String.utf8EncodeChar (Char.ofNat b)) = l := fun l h => by
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.map_cons, List.flatMap_cons, enc _ (h x List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx), UInt8.ofNat_toNat]; rfl
    show _ = ((b.data.toList.map UInt8.toNat).flatMap _).toArray
    rw [go _ fun x hx => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩ : x.toNat ∈ nums b)
      have := T.known j hj; unfold odeGet nums at this; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, e] at this; exact this.lt]
  unfold String.fromUTF8?
  split
  next h => congr 1; show (⟨b, h⟩ : String) = ⟨(chars (nums b) 0).utf8Encode, _⟩; congr
  next h => exact absurd (ByteArray.IsValidUTF8.intro _ e) h

theorem tokenize_is (L : Lex t src 0 l) : tokenize (String.ofList (chars src 0)) = .ok l := by
  unfold tokenize
  have n : (String.ofList (chars src 0)).length = src.length := by unfold String.length chars; rw [String.toList_ofList, List.length_map, List.length_drop, Nat.sub_zero]
  rw [n, String.toList_ofList]
  exact L (src.length + 1) [] (Nat.le_add_right _ _)

end

end

end OdeVerify
