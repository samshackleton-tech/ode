import ReadText
/-!
# The syntax of a contract that `fn_contract` accepts

What each function of `fn_contract` takes from the text is a piece of the syntax of `ReadContract.lean`; the tokens are those that this piece is written with, and the table says what the piece says.
-/

namespace OdeVerify

theorem get_any (t : List Nat) (i v j : Nat) : odeGet (odePut t i v) j = v ∨ odeGet (odePut t i v) j = odeGet t j := by
  by_cases h : i < t.length
  · rw [get_odePut t i v j h]; split
    · exact .inl rfl
    · exact .inr rfl
  · unfold odePut; rw [ite_eq_right h]; exact .inr rfl

/-- A table stays one, whatever is written to it, and wherever. -/
theorem Tab.any {t : List Nat} (ht : Tab t) (i v : Nat) : Tab (words.put t i v) := by
  refine ⟨by rw [length_put, ht.len], fun k => ?_⟩
  have step : ∀ (t : List Nat) (i v : Nat), (∀ k, odeGet t k < 256) → ∀ k, odeGet (odePut t i (v % 256)) k < 256 := fun t i v h k => by
    rcases get_any t i (v % 256) k with e | e <;> rw [e]
    · exact Nat.mod_lt _ (by decide)
    · exact h k
  unfold words.put odePuts
  simp only [List.foldl_cons, List.foldl_nil]
  repeat refine step _ _ _ ?_ k <;> intro k
  exact ht.byte k

section
variable {c t src : List Nat}
open fn_contract

theorem tab_bad (h : Tab c) : Tab (bad c) := h.any _ _
theorem tab_take (h : Tab c) (k : Nat) : Tab (take c t k) := by unfold take; split; exact h.any _ _; exact tab_bad h
theorem tab_range (h : Tab c) (o : Nat) : Tab (read_range c t src o) := by
  unfold read_range; dsimp only; split
  · exact h.any _ _
  · split; exact tab_bad h; exact (((h.any _ _).any _ _).any _ _).any _ _
theorem tab_type (h : Tab c) (o k : Nat) : Tab (read_type c t src o k) := by
  unfold read_type; split; exact (tab_take h _).any _ _; exact tab_range (tab_take h _) _
theorem tab_mode (h : Tab c) (o : Nat) : Tab (read_mode c t o) := by unfold read_mode; split; exact (tab_take h _).any _ _; exact h
theorem tab_param (h : Tab c) (k : Nat) : Tab (read_param c t src k) := by
  unfold read_param; dsimp only; split
  · exact h
  · have h' : Tab (if k = 0 then c else take c t fn_tokens.COMMA) := by split; exact h; exact tab_take h _
    generalize (if k = 0 then c else take c t fn_tokens.COMMA) = c' at h' ⊢
    split; exact tab_bad h'; exact tab_type (tab_mode (tab_take (tab_take (h'.any _ _) _) _) _) _ _
theorem tab_params (h : Tab c) (k : Nat) : Tab (read_params_n c t src k) := by
  induction k with
  | zero => rw [read_params_n]; exact h
  | succ k ih => rw [read_params_n, ite_eq_right (by omega)]; exact tab_param ih _
theorem tab_head (h : Tab c) : Tab (read_head c t src) := by
  unfold read_head; dsimp only
  exact tab_take (tab_take (tab_range (tab_take (tab_mode (tab_take (tab_take (tab_params (tab_take (tab_take h _) _) _) _) _) _) _) _) _) _
theorem tab_define (h : Tab c) (k : Nat) : Tab (define c k) := by unfold define; dsimp only; split; exact tab_bad h; exact h.any _ _
theorem tab_atom (h : Tab c) (k : Nat) : Tab (add_atom c t src k) := by
  unfold add_atom; dsimp only; split
  · split; exact tab_bad h; exact (h.any _ _).any _ _
  · split; exact tab_bad h; exact (h.any _ _).any _ _
theorem tab_more (h : Tab c) : Tab (read_more c t src) := by unfold read_more; dsimp only; split; exact tab_atom (tab_take h _) _; exact h
theorem tab_mores (h : Tab c) (k : Nat) : Tab (read_more_n c t src k) := by
  induction k with
  | zero => rw [read_more_n]; exact h
  | succ k ih => rw [read_more_n, ite_eq_right (by omega)]; exact tab_more ih
theorem tab_expr (h : Tab c) : Tab (read_expr c t src) := by unfold read_expr; exact tab_mores (tab_atom (h.any _ _) _) _
theorem tab_def_value (h : Tab c) : Tab (read_def_value c t src) := by
  unfold read_def_value; dsimp only
  exact tab_take (tab_take (tab_take (tab_take (tab_expr (tab_take (tab_take (tab_take (tab_take h _) _) _) _)) _) _) _) _
theorem tab_def_name (h : Tab c) : Tab (read_def_name c t) := by unfold read_def_name; exact tab_take (tab_take (tab_take (tab_take (tab_take (tab_take h _) _) _) _) _) _
theorem tab_def (h : Tab c) : Tab (read_def c t src) := by unfold read_def; split; exact h; exact tab_define (tab_def_value (tab_def_name h)) _
theorem tab_defs (h : Tab c) (k : Nat) : Tab (read_defs_n c t src k) := by
  induction k with
  | zero => rw [read_defs_n]; exact h
  | succ k ih => rw [read_defs_n, ite_eq_right (by omega)]; exact tab_def ih
theorem tab_end (h : Tab c) : Tab (read_end c t) := by
  have h' := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) h fn_tokens.LINE) fn_tokens.END) fn_tokens.LINE
  unfold read_end; dsimp only; split; exact tab_bad h'; exact h'
theorem tab_stack (h : Tab c) : Tab (read_stack c t src) := by
  have h' := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) h fn_tokens.LINE) fn_tokens.STACK) fn_tokens.OPEN
  unfold read_stack; dsimp only; split; exact tab_bad h'; exact tab_take (tab_take (h'.any _ _) _) _
theorem tab_ensures (h : Tab c) : Tab (read_ensures c t src) := by
  have h' := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) h fn_tokens.ENSURES) fn_tokens.RESULT) fn_tokens.EQUAL
  unfold read_ensures; dsimp only; split; exact ((tab_take h' _).any _ _).any _ _; exact (tab_expr h').any _ _
theorem tab_tokens (h : Tab c) : Tab (read_tokens c t src) := by
  have h' := tab_end (t := t) (tab_stack (t := t) (src := src) (tab_ensures (t := t) (src := src) (tab_head (t := t) (src := src) (tab_defs (t := t) (src := src) h 10))))
  unfold read_tokens; dsimp only; split; exact tab_bad h'; exact h'
/-- What `fn_contract` makes of a text is a table. -/
theorem tab_contract (h : Tab c) (acc : List Nat) : Tab (read_contract c acc) := by unfold read_contract; split; exact tab_bad h; exact tab_tokens h

end

/-! ## The words of the table -/

/-- Nothing has gone wrong so far. -/
def Fair (c : List Nat) : Prop := words.at c 0 = 0
instance {c : List Nat} : Decidable (Fair c) := inferInstanceAs (Decidable (words.at c 0 = 0))

/-- The table c, at token j. -/
def goto (c : List Nat) (j : Nat) : List Nat := words.put c 1 j

section
variable {t src c : List Nat}

theorem table_ext {a b : List Nat} (ha : Tab a) (hb : Tab b) (h : ∀ k, odeGet a k = odeGet b k) : a = b := by
  apply List.ext_getElem (by rw [ha.len, hb.len])
  intro k h1 h2
  have := h k
  unfold odeGet at this
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this

theorem Tab.goto (tc : Tab c) (j : Nat) : Tab (goto c j) := tc.put (by omega) j
theorem goto_goto (tc : Tab c) (i j : Nat) : goto (goto c i) j = goto c j := by
  refine table_ext ((tc.goto i).goto j) (tc.goto j) fun k => ?_
  unfold OdeVerify.goto
  rw [get_put (tc.put (by omega) i) (by omega), get_put tc (by omega), get_put tc (by omega)]; split <;> rfl
theorem at_goto (tc : Tab c) {j : Nat} (hj : j < 4096) (i : Nat) : words.at (goto c j) i = if i = 1 then j else words.at c i := by
  unfold goto; rw [at_put tc (by omega)]; split; omega; rfl
theorem here_goto (tc : Tab c) {j : Nat} (hj : j < 4096) : fn_contract.here (goto c j) = j := by
  unfold fn_contract.here; rw [show fn_contract.AT = 1 from rfl, at_goto tc hj, ite_eq_left rfl]; omega
theorem fair_goto (tc : Tab c) {j : Nat} (hj : j < 4096) : Fair (goto c j) ↔ Fair c := by unfold Fair; rw [at_goto tc hj, ite_eq_right (by omega)]
theorem not_bad (tc : Tab c) : ¬ Fair (fn_contract.bad c) := by unfold Fair fn_contract.bad fn_contract.BAD; rw [at_put tc (by omega), ite_eq_left rfl]; decide

theorem here_put (tc : Tab c) {i : Nat} (hi : i < 1024) (h1 : i ≠ 1) (v : Nat) : fn_contract.here (words.put c i v) = fn_contract.here c := by unfold fn_contract.here fn_contract.AT; rw [at_put tc hi, ite_eq_right (Ne.symm h1)]

theorem kind_far {i : Nat} (h : fn_tokens.kind t i ≠ 0) : i < 1000 := Nat.lt_of_not_le fun c => h (by unfold fn_tokens.kind fn_tokens.token; rw [ite_eq_right (by omega)])

theorem take_is (tc : Tab c) {k : Nat} (h0 : k ≠ 0) (h : Fair (fn_contract.take c t k)) : Fair c ∧ fn_tokens.kind t (fn_contract.here c) = k ∧ fn_contract.here c < 1000 ∧ fn_contract.take c t k = goto c (fn_contract.here c + 1) := by
  unfold fn_contract.take fn_contract.next at h ⊢
  split at h
  next e =>
    have lt := kind_far (by rw [e]; exact h0)
    rw [ite_eq_left e]; exact ⟨(fair_goto tc (by omega)).mp h, e, lt, rfl⟩
  next => exact absurd h (not_bad tc)

/-- From token i on the tokens are of these kinds. -/
def Kinds (t : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | i, k :: ks => fn_tokens.kind t i = k ∧ Kinds t (i + 1) ks

/-- Tokens of fixed kinds, one after another. -/
theorem takes_is : ∀ (ks : List Nat) {c : List Nat} {k : Nat}, Tab c → k ≠ 0 → (∀ k ∈ ks, k ≠ 0) → Fair (ks.foldl (fun c k => fn_contract.take c t k) (fn_contract.take c t k)) →
    Fair c ∧ Kinds t (fn_contract.here c) (k :: ks) ∧ fn_contract.here c + ks.length < 1000 ∧ ks.foldl (fun c k => fn_contract.take c t k) (fn_contract.take c t k) = goto c (fn_contract.here c + ks.length + 1)
  | [], c, k, tc, h0, _, h => by obtain ⟨h1, h2, h3, h4⟩ := take_is tc h0 h; exact ⟨h1, ⟨h2, trivial⟩, h3, h4⟩
  | k' :: ks, c, k, tc, h0, hs, h => by
    rw [List.foldl_cons] at h ⊢
    obtain ⟨g1, g2, g3, g4⟩ := takes_is ks (tab_take tc k) (hs k' List.mem_cons_self) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) h
    obtain ⟨h1, h2, h3, h4⟩ := take_is tc h0 g1
    rw [h4, here_goto tc (by omega)] at g2 g3
    rw [g4, h4, here_goto tc (by omega), goto_goto tc]
    exact ⟨h1, ⟨h2, g2⟩, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; congr 1; omega⟩

theorem take2_is (tc : Tab c) {k1 k2 : Nat} (h0 : k1 ≠ 0 ∧ k2 ≠ 0) (h : Fair (fn_contract.take (fn_contract.take c t k1) t k2)) :
    Fair c ∧ Kinds t (fn_contract.here c) [k1, k2] ∧ fn_contract.here c + 2 < 1001 ∧ fn_contract.take (fn_contract.take c t k1) t k2 = goto c (fn_contract.here c + 2) := by
  have := takes_is (t := t) [k2] (c := c) (k := k1) tc (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [List.foldl_cons, List.foldl_nil] at this
  obtain ⟨h1, h2, h3, h4⟩ := this h
  exact ⟨h1, h2, by simp only [List.length_cons, List.length_nil] at h3; omega, h4⟩
theorem take3_is (tc : Tab c) {k1 k2 k3 : Nat} (h0 : k1 ≠ 0 ∧ k2 ≠ 0 ∧ k3 ≠ 0) (h : Fair (fn_contract.take (fn_contract.take (fn_contract.take c t k1) t k2) t k3)) :
    Fair c ∧ Kinds t (fn_contract.here c) [k1, k2, k3] ∧ fn_contract.here c + 3 < 1001 ∧ fn_contract.take (fn_contract.take (fn_contract.take c t k1) t k2) t k3 = goto c (fn_contract.here c + 3) := by
  have := takes_is (t := t) [k2, k3] (c := c) (k := k1) tc (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [List.foldl_cons, List.foldl_nil] at this
  obtain ⟨h1, h2, h3, h4⟩ := this h
  exact ⟨h1, h2, by simp only [List.length_cons, List.length_nil] at h3; omega, h4⟩
theorem take4_is (tc : Tab c) {k1 k2 k3 k4 : Nat} (h0 : k1 ≠ 0 ∧ k2 ≠ 0 ∧ k3 ≠ 0 ∧ k4 ≠ 0) (h : Fair (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take c t k1) t k2) t k3) t k4)) :
    Fair c ∧ Kinds t (fn_contract.here c) [k1, k2, k3, k4] ∧ fn_contract.here c + 4 < 1001 ∧ fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take c t k1) t k2) t k3) t k4 = goto c (fn_contract.here c + 4) := by
  have := takes_is (t := t) [k2, k3, k4] (c := c) (k := k1) tc (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [List.foldl_cons, List.foldl_nil] at this
  obtain ⟨h1, h2, h3, h4⟩ := this h
  exact ⟨h1, h2, by simp only [List.length_cons, List.length_nil] at h3; omega, h4⟩
theorem take6_is (tc : Tab c) {k1 k2 k3 k4 k5 k6 : Nat} (h0 : k1 ≠ 0 ∧ k2 ≠ 0 ∧ k3 ≠ 0 ∧ k4 ≠ 0 ∧ k5 ≠ 0 ∧ k6 ≠ 0) (h : Fair (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take c t k1) t k2) t k3) t k4) t k5) t k6)) :
    Fair c ∧ Kinds t (fn_contract.here c) [k1, k2, k3, k4, k5, k6] ∧ fn_contract.here c + 6 < 1001 ∧ fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take c t k1) t k2) t k3) t k4) t k5) t k6 = goto c (fn_contract.here c + 6) := by
  have := takes_is (t := t) [k2, k3, k4, k5, k6] (c := c) (k := k1) tc (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [List.foldl_cons, List.foldl_nil] at this
  obtain ⟨h1, h2, h3, h4⟩ := this h
  exact ⟨h1, h2, by simp only [List.length_cons, List.length_nil] at h3; omega, h4⟩

/-! ## Atoms and sums -/

open Ode.ExecRead (Tok)

/-- From token i to token j the text is written with the tokens p. -/
def Prints (t src : List Nat) (i j : Nat) (p : List Tok) : Prop := ∀ l, Lex t src j l → Lex t src i (p ++ l)

theorem Prints.append {i j k : Nat} {p q : List Tok} (h1 : Prints t src i j p) (h2 : Prints t src j k q) : Prints t src i k (p ++ q) := fun l L => by rw [List.append_assoc]; exact h1 _ (h2 _ L)

def Atom.toks : Atom → List Tok
  | .num v => [.num v]
  | .ref k => [.ident (fname k), .sym "(", .sym ")"]
def Sum'.toks (s : Sum') : List Tok := s.first.toks ++ s.more.flatMap fun a => .sym (sign a.1) :: a.2.toks

/-- What `f3()` is, by the table. -/
def told_def (c : List Nat) (k : Nat) : Nat := words.at c (32 + k) - 1
/-- The definitions that the table has. -/
def known_def (c : List Nat) (k : Nat) : Prop := k < 10 ∧ words.at c (32 + k) ≠ 0

variable {m : Nat}

theorem name_f : ∀ k, k < 10 → String.ofList [Char.ofNat 102, Char.ofNat (48 + k)] = fname k := by decide
theorem name_a : ∀ k, k < 10 → String.ofList [Char.ofNat 97, Char.ofNat (48 + k)] = called k := by decide

theorem atom_is (T : Toks t src m src.length) (few : ∀ k, k < 10 → words.at c (32 + k) ≤ 4294967297) (h : fn_contract.atom c t src ≤ 4294967296) :
    ∃ a : Atom, a.worth (told_def c) = fn_contract.atom c t src ∧ (∀ k ∈ a.uses, known_def c k) ∧ fn_contract.after_atom c t < 1003 ∧
      (fn_tokens.kind t (fn_contract.after_atom c t) ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.after_atom c t) a.toks) := by
  unfold fn_contract.atom at h ⊢; dsimp only at h ⊢
  unfold fn_contract.after_atom fn_contract.next
  split at h
  next c1 =>
    rw [ite_eq_left c1]
    obtain ⟨h1, h2⟩ := T.number_is h
    have lt := kind_far (by rw [h1]; decide)
    rw [h1, ite_eq_right (by decide)]
    exact ⟨.num (fn_contract.number t src (fn_contract.here c)), rfl, (fun _ hk => by cases hk), by omega, fun hn l L => by have := T.lex_number h1 hn L; rw [h2] at this; exact this⟩
  next c1 =>
    rw [ite_eq_right c1]
    generalize hk : fn_contract.digit t src (fn_contract.here c) 102 = k at *
    have lt : k < 10 := by omega
    obtain ⟨h1, h2⟩ := digit_text hk lt
    split at h
    · exact absurd h (by decide)
    next c2 =>
      rw [ite_eq_right c2]
      simp only [not_or, Decidable.not_not, ne_eq] at c2
      obtain ⟨⟨k1, k2⟩, k3⟩ := c2
      have lt' := kind_far (t := t) (i := fn_contract.here c + 2) (by rw [k2]; decide)
      have cut : words.at c (fn_contract.DEF + k) % 8589934592 = words.at c (32 + k) := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (few k lt) (by decide))
      rw [h1, ite_eq_left rfl, cut]
      rw [cut] at k3
      refine ⟨.ref k, rfl, (fun j hj => by rw [show j = k by simpa [Atom.uses] using hj]; exact ⟨lt, k3⟩), by omega, fun _ l L => ?_⟩
      have := T.lex_open k1 (by rw [newLine_succ, h1]; decide) (T.lex_sign k2 (s := ")") (by decide) L)
      have := T.lex_text (by rw [h1]; decide) this
      rw [h2, name_f k lt] at this; exact this

theorem add_cons (D : Nat → Nat) (x : Nat) (p : Bool) (a : Atom) (l : List (Bool × Atom)) : add D x ((p, a) :: l) = if p then add D (x + a.worth D) l else if a.worth D ≤ x then add D (x - a.worth D) l else none := rfl
theorem add_append (D : Nat → Nat) : ∀ (l : List (Bool × Atom)) (x y : Nat) (r : List (Bool × Atom)), add D x l = some y → add D x (l ++ r) = add D y r
  | [], _, _, _, h => by injection h with h; rw [List.nil_append, h]
  | (p, a) :: l, x, y, r, h => by
    rw [List.cons_append, add_cons]; rw [add_cons] at h
    split at h
    next c => rw [ite_eq_left c]; exact add_append D l _ y r h
    next c =>
      rw [ite_eq_right c]
      split at h
      next c' => rw [ite_eq_left c']; exact add_append D l _ y r h
      · cases h

/-- What a sum has come to, so far. -/
structure Summed (t src c c' : List Nat) (s : Sum') : Prop where
  tab : Tab c'
  fair : Fair c
  far : fn_contract.here c' < 1003
  value : s.worth (told_def c) = some (words.at c' 2)
  small : words.at c' 2 < 4294967296
  uses : ∀ k ∈ s.uses, known_def c k
  frame : ∀ i, i ≠ 1 → i ≠ 2 → words.at c' i = words.at c i
  prints : fn_tokens.kind t (fn_contract.here c') ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.here c') s.toks

/-- The first atom. -/
theorem sum_first (T : Toks t src m src.length) (tc : Tab c) (few : ∀ k, k < 10 → words.at c (32 + k) ≤ 4294967297) (h : Fair (fn_contract.add_atom (words.put c 2 0) t src 7)) : ∃ s, Summed t src c (fn_contract.add_atom (words.put c 2 0) t src 7) s ∧ s.more.length = 0 := by
  have at0 : ∀ i, words.at (words.put c 2 0) i = if i = 2 then 0 else words.at c i := fun i => by rw [at_put tc (by omega)]
  have t0 := tc.put (i := 2) (by omega) 0
  have he : fn_contract.here (words.put c 2 0) = fn_contract.here c := by unfold fn_contract.here fn_contract.AT; rw [at0]; rfl
  have td : told_def (words.put c 2 0) = told_def c := by funext k; unfold told_def; rw [at0, ite_eq_right (by omega)]
  unfold fn_contract.add_atom at h ⊢; dsimp only at h ⊢
  rw [ite_eq_left (show 7 = fn_tokens.PLUS from rfl)] at h ⊢
  split at h
  · exact absurd h (not_bad t0)
  next c1 =>
  rw [ite_eq_right c1]
  simp only [fn_contract.SUM, fn_contract.AT, not_or, Nat.not_le, ge_iff_le] at c1 h ⊢
  obtain ⟨a, a1, a2, a3, a4⟩ := atom_is T (fun k hk => by rw [at0, ite_eq_right (by omega)]; exact few k hk) (Nat.le_of_lt c1.1)
  rw [he, td] at *
  have x0 : words.at (words.put c 2 0) 2 = 0 := by rw [at0, ite_eq_left rfl]
  rw [x0] at h ⊢
  rw [Nat.zero_add] at h ⊢
  generalize fn_contract.atom (words.put c 2 0) t src = v at *
  generalize fn_contract.after_atom (words.put c 2 0) t = j at *
  have at1 : ∀ i, words.at (words.put (words.put (words.put c 2 0) 2 v) 1 j) i = if i = 1 then j else if i = 2 then v else words.at c i := fun i => by
    rw [at_put (t0.put (by omega) v) (by omega), at_put t0 (by omega), at0]
    repeat' split
    all_goals first | rfl | omega
  have t1 := (t0.put (i := 2) (by omega) v).put (i := 1) (by omega) j
  generalize words.put (words.put (words.put c 2 0) 2 v) 1 j = c' at *
  have he' : fn_contract.here c' = j := by unfold fn_contract.here fn_contract.AT; rw [at1, ite_eq_left rfl]; omega
  refine ⟨⟨a, []⟩, ⟨t1, ?_, by rw [he']; exact a3, ?_, by rw [at1]; exact c1.1, fun k hk => ?_, fun i h1 h2 => by rw [at1, ite_eq_right h1, ite_eq_right h2], fun hn => ?_⟩, rfl⟩
  · unfold Fair at h ⊢; rwa [at1, ite_eq_right (by omega), ite_eq_right (by omega)] at h
  · rw [at1]; show some (a.worth (told_def c)) = some v; rw [a1]
  · have := a2 k (by simpa [Sum'.uses] using hk)
    unfold known_def at this ⊢; rwa [at0, ite_eq_right (by omega)] at this
  · rw [he'] at hn ⊢; have := a4 hn; rwa [show Sum'.toks ⟨a, []⟩ = a.toks by simp [Sum'.toks]]

theorem fair_put (tc : Tab c) {i : Nat} (hi : i < 1024) (h0 : i ≠ 0) (v : Nat) : Fair (words.put c i v) ↔ Fair c := by unfold Fair; rw [at_put tc hi, ite_eq_right (Ne.symm h0)]
theorem fair_atom (tc : Tab c) {k : Nat} (h : Fair (fn_contract.add_atom c t src k)) : Fair c := by
  unfold fn_contract.add_atom fn_contract.SUM fn_contract.AT at h; dsimp only at h
  have two : ∀ x y : Nat, Fair (words.put (words.put c 2 x) 1 y) → Fair c := fun x y h => (fair_put tc (by omega) (by omega) _).mp ((fair_put (tc.put (by omega) _) (by omega) (by omega) _).mp h)
  split at h
  · split at h
    · exact absurd h (not_bad tc)
    · exact two _ _ h
  · split at h
    · exact absurd h (not_bad tc)
    · exact two _ _ h

/-- One more atom, if a sign comes next. -/
theorem sum_more (T : Toks t src m src.length) {c' : List Nat} (few : ∀ k, k < 10 → words.at c (32 + k) ≤ 4294967297) {s : Sum'} (S : Summed t src c c' s) (h : Fair (fn_contract.read_more c' t src)) :
    ∃ s', Summed t src c (fn_contract.read_more c' t src) s' ∧ s'.more.length ≤ s.more.length + 1 := by
  unfold fn_contract.read_more at h ⊢; dsimp only at h ⊢
  split at h
  next c1 =>
    rw [ite_eq_left c1]
    have t0 := S.tab
    have step : ∀ {plus : Bool} {k : Nat}, fn_contract.next c' t = k → (k, plus) ∈ [(7, true), (8, false)] → Fair (fn_contract.add_atom (fn_contract.take c' t k) t src k) →
        ∃ s', Summed t src c (fn_contract.add_atom (fn_contract.take c' t k) t src k) s' ∧ s'.more.length ≤ s.more.length + 1 := by
      intro plus k hk hp h
      have k0 : k ≠ 0 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega
      have ta := tab_take (t := t) t0 k
      have fa := fair_atom ta h
      obtain ⟨f0, k1, lt, e⟩ := take_is t0 k0 fa
      rw [e] at h ⊢
      have at0 := at_goto t0 (j := fn_contract.here c' + 1) (by omega)
      have he := here_goto t0 (j := fn_contract.here c' + 1) (by omega)
      have tg := t0.goto (fn_contract.here c' + 1)
      generalize goto c' (fn_contract.here c' + 1) = d at *
      have defs : ∀ k, words.at d (32 + k) = words.at c (32 + k) := fun k => by rw [at0, ite_eq_right (by omega), S.frame _ (by omega) (by omega)]
      have td : told_def d = told_def c := by funext k; unfold told_def; rw [defs]
      have x0 : words.at d 2 = words.at c' 2 := by rw [at0, ite_eq_right (by omega)]
      have some_atom := atom_is (c := d) T (fun k hk => by rw [defs]; exact few k hk)
      unfold fn_contract.add_atom at h ⊢; dsimp only at h ⊢
      simp only [fn_contract.SUM, fn_contract.AT, x0] at h ⊢
      -- what follows is the same for both signs
      have rest : ∀ y : Nat, fn_contract.atom d t src ≤ 4294967296 → y < 4294967296 → (if plus then some (words.at c' 2 + fn_contract.atom d t src) else if fn_contract.atom d t src ≤ words.at c' 2 then some (words.at c' 2 - fn_contract.atom d t src) else none) = some y →
          Fair (words.put (words.put d 2 y) 1 (fn_contract.after_atom d t)) → ∃ s', Summed t src c (words.put (words.put d 2 y) 1 (fn_contract.after_atom d t)) s' ∧ s'.more.length ≤ s.more.length + 1 := by
        intro y small ys hy h
        obtain ⟨a, a1, a2, a3, a4⟩ := some_atom small
        rw [he, td] at *
        generalize fn_contract.atom d t src = v at *
        generalize fn_contract.after_atom d t = j at *
        have at1 : ∀ i, words.at (words.put (words.put d 2 y) 1 j) i = if i = 1 then j else if i = 2 then y else words.at c' i := fun i => by
          rw [at_put (tg.put (by omega) y) (by omega), at_put tg (by omega), at0]
          repeat' split
          all_goals first | rfl | omega
        have t1 := (tg.put (i := 2) (by omega) y).put (i := 1) (by omega) j
        generalize words.put (words.put d 2 y) 1 j = c'' at *
        have he' : fn_contract.here c'' = j := by unfold fn_contract.here fn_contract.AT; rw [at1, ite_eq_left rfl]; omega
        refine ⟨⟨s.first, s.more ++ [(plus, a)]⟩, ⟨t1, S.fair, by rw [he']; exact a3, ?_, by rw [at1]; exact ys, fun k hk => ?_, fun i h1 h2 => by rw [at1, ite_eq_right h1, ite_eq_right h2]; exact S.frame i h1 h2, fun hn => ?_⟩, by simp⟩
        · rw [at1]; show add (told_def c) (s.first.worth (told_def c)) (s.more ++ [(plus, a)]) = some y
          rw [add_append _ _ _ _ _ S.value, add_cons, a1]; exact hy
        · have hk : k ∈ s.uses ∨ k ∈ a.uses := by simpa [Sum'.uses, or_assoc] using hk
          rcases hk with hk | hk
          · exact S.uses k hk
          · have := a2 k hk; unfold known_def at this ⊢; rwa [defs] at this
        · rw [he'] at hn ⊢
          have kw : fn_tokens.kind t (fn_contract.here c') ∉ wordly := by rw [k1]; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
          have p1 := S.prints kw
          have p2 : Prints t src (fn_contract.here c') (fn_contract.here c' + 1) [.sym (sign plus)] := fun l L => T.lex_sign k1 (by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) L
          have := (p1.append p2).append (a4 hn)
          rwa [show Sum'.toks ⟨s.first, s.more ++ [(plus, a)]⟩ = s.toks ++ [.sym (sign plus)] ++ a.toks by simp [Sum'.toks]]
      have ts : words.at c' 2 < 4294967296 := S.small
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_left (show 7 = fn_tokens.PLUS from rfl)] at h ⊢
        split at h
        · exact absurd h (not_bad tg)
        next c2 => rw [ite_eq_right c2]; exact rest _ (by omega) (by omega) rfl h
      · rw [ite_eq_right (show ¬ 8 = fn_tokens.PLUS by decide)] at h ⊢
        split at h
        · exact absurd h (not_bad tg)
        next c2 => rw [ite_eq_right c2]; exact rest _ (by omega) (by omega) (by rw [ite_eq_right (by decide), ite_eq_left (by omega)]) h
    rcases c1 with c1 | c1
    · rw [c1] at h ⊢; exact step (plus := true) c1 (by decide) h
    · rw [c1] at h ⊢; exact step (plus := false) c1 (by decide) h
  next c1 => rw [ite_eq_right c1]; exact ⟨s, S, by omega⟩

theorem fair_more (tc : Tab c) (h : Fair (fn_contract.read_more c t src)) : Fair c := by
  unfold fn_contract.read_more at h; dsimp only at h
  split at h
  next c1 => exact (take_is tc (by rcases c1 with c1 | c1 <;> rw [c1] <;> decide) (fair_atom (tab_take tc _) h)).1
  · exact h

theorem fair_expr (tc : Tab c) (h : Fair (fn_contract.read_expr c t src)) : Fair c := by
  unfold fn_contract.read_expr at h
  have ta : Tab (fn_contract.add_atom (words.put c fn_contract.SUM 0) t src fn_tokens.PLUS) := tab_atom (tc.put (by decide) _) _
  have go : ∀ n, Fair (fn_contract.read_more_n (fn_contract.add_atom (words.put c fn_contract.SUM 0) t src fn_tokens.PLUS) t src n) → Fair (fn_contract.add_atom (words.put c fn_contract.SUM 0) t src fn_tokens.PLUS) := fun n => by
    induction n with
    | zero => intro h; rwa [fn_contract.read_more_n, ite_eq_left rfl] at h
    | succ n ih => intro h; rw [fn_contract.read_more_n, ite_eq_right (by omega), Nat.add_sub_cancel] at h; exact ih (fair_more (tab_mores ta n) h)
  exact (fair_put tc (by decide) (by decide) _).mp (fair_atom (tc.put (by decide) _) (go 16 h))

/-- An expression. -/
theorem sum_is (T : Toks t src m src.length) (tc : Tab c) (few : ∀ k, k < 10 → words.at c (32 + k) ≤ 4294967297) (h : Fair (fn_contract.read_expr c t src)) : ∃ s, Summed t src c (fn_contract.read_expr c t src) s ∧ s.more.length ≤ 16 := by
  unfold fn_contract.read_expr at h ⊢
  have t1 : Tab (fn_contract.add_atom (words.put c fn_contract.SUM 0) t src fn_tokens.PLUS) := tab_atom (tc.put (by decide) _) _
  have go : ∀ n, Fair (fn_contract.read_more_n (fn_contract.add_atom (words.put c fn_contract.SUM 0) t src fn_tokens.PLUS) t src n) →
      ∃ s, Summed t src c (fn_contract.read_more_n (fn_contract.add_atom (words.put c fn_contract.SUM 0) t src fn_tokens.PLUS) t src n) s ∧ s.more.length ≤ n := fun n => by
    induction n with
    | zero => intro h; rw [fn_contract.read_more_n, ite_eq_left rfl] at h ⊢; obtain ⟨s, S, h'⟩ := sum_first T tc few h; exact ⟨s, S, by omega⟩
    | succ n ih =>
      intro h
      rw [fn_contract.read_more_n, ite_eq_right (by omega), Nat.add_sub_cancel] at h ⊢
      obtain ⟨s, S, l⟩ := ih (fair_more (tab_mores t1 n) h)
      obtain ⟨s', S', l'⟩ := sum_more T few S h
      exact ⟨s', S', by omega⟩
  exact go 16 h

/-! ## Definitions -/

def DefS.toks (d : DefS) : List Tok :=
  [.ident "spec", .ident "fn", .ident (fname d.k), .sym "(", .sym ")", .sym "->", .ident (if d.nat then "nat" else "u64"), .sym "{"] ++ d.sum.toks ++ [.sym "}"]

/-- The table c has the definitions ds, and what each is. -/
structure Defined (c : List Nat) (ds : List DefS) : Prop where
  tens : ∀ d ∈ ds, d.k < 10
  distinct : (ds.map (·.k)).Nodup
  known : ∀ k, k < 10 → (words.at c (32 + k) ≠ 0 ↔ k ∈ ds.map (·.k))
  few : ∀ k, k < 10 → words.at c (32 + k) ≤ 4294967296
  each : ∀ pre d post, ds = pre ++ d :: post → (∀ k ∈ d.sum.uses, k ∈ pre.map (·.k)) ∧ d.sum.worth (told_def c) = some (told_def c d.k) ∧ d.sum.more.length ≤ 16

/-- What the definitions change in the table. -/
def inDefs (i : Nat) : Prop := i = 1 ∨ i = 2 ∨ 32 ≤ i ∧ i < 42

theorem add_same {D D' : Nat → Nat} : ∀ (l : List (Bool × Atom)) (x : Nat), (∀ k ∈ l.flatMap fun a => a.2.uses, D k = D' k) → add D x l = add D' x l
  | [], _, _ => rfl
  | (p, a) :: l, x, h => by
    have ha : a.worth D = a.worth D' := by cases a with
      | num v => rfl
      | ref k => exact h k (by simp [Atom.uses])
    have hl := fun x => add_same l x fun k hk => h k (by rw [List.flatMap_cons]; exact List.mem_append_right _ hk)
    rw [add_cons, add_cons, ha, hl, hl]
theorem worth_same {D D' : Nat → Nat} {s : Sum'} (h : ∀ k ∈ s.uses, D k = D' k) : s.worth D = s.worth D' := by
  unfold Sum'.worth
  have : s.first.worth D = s.first.worth D' := by
    cases e : s.first with
    | num v => rfl
    | ref k => exact h k (by simp [Sum'.uses, e, Atom.uses])
  rw [this]; exact add_same _ _ fun k hk => h k (List.mem_append_right _ hk)

/-- The tokens before a definition's value. -/
theorem Toks.lex_def (T : Toks t src m src.length) {i k : Nat} {nat : Bool} (hk : Kinds t i [12, 13, 22, 1, 2, 10]) (hk' : Kinds t (i + 6) [if nat then 20 else 19, 25, 3, 25]) (name : textOf src (fn_tokens.start t (i + 2)) (fn_tokens.length t (i + 2)) = fname k) :
    Prints t src i (i + 10) [.ident "spec", .ident "fn", .ident (fname k), .sym "(", .sym ")", .sym "->", .ident (if nat then "nat" else "u64"), .sym "{"] := fun l L => by
  simp only [Kinds, Nat.add_assoc, Nat.reduceAdd, and_true] at hk hk'
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk
  obtain ⟨b1, b2, b3, b4⟩ := hk'
  have L := T.lex_line b2 (T.lex_sign b3 (s := "{") (by decide) (T.lex_line b4 L))
  have L := T.lex_word (s := if nat then "nat" else "u64") b1 (by cases nat <;> decide) L
  have L := T.lex_open a4 (by rw [newLine_succ, a3]; decide) (T.lex_sign a5 (s := ")") (by decide) (T.lex_sign a6 (s := "->") (by decide) L))
  have L := T.lex_text (by rw [a3]; decide) L
  rw [name] at L
  exact T.lex_word a1 (s := "spec") (by decide) (T.lex_word a2 (s := "fn") (by decide) L)

/-- One more definition, if there is one. -/
theorem def_is (T : Toks t src m src.length) (tc : Tab c) (h : Fair (fn_contract.read_def c t src)) :
    Fair c ∧ ∀ ds, Defined c ds → (fn_contract.read_def c t src = c ∧ fn_tokens.kind t (fn_contract.here c) ≠ 12 ∨
      ∃ d, Defined (fn_contract.read_def c t src) (ds ++ [d]) ∧ (∀ i, ¬ inDefs i → words.at (fn_contract.read_def c t src) i = words.at c i) ∧ fn_contract.here (fn_contract.read_def c t src) < 1003 ∧
        Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_def c t src)) d.toks) := by
  unfold fn_contract.read_def at h ⊢
  split at h
  next c1 => rw [ite_eq_left c1]; exact ⟨h, fun _ _ => .inl ⟨rfl, c1⟩⟩
  next c1 =>
  rw [ite_eq_right c1]
  -- inside out: the name and what comes before the value, the value, what comes after it, and the entry in the table
  have t1 := tab_def_name (t := t) tc
  have t2 := tab_def_value (t := t) (src := src) t1
  generalize hk : fn_contract.digit t src (fn_contract.here c + 2) 102 = k at h ⊢
  unfold fn_contract.define at h ⊢; dsimp only [fn_contract.SUM, fn_contract.DEF] at h ⊢
  split at h
  · exact absurd h (not_bad t2)
  next c2 =>
  rw [ite_eq_right c2]
  simp only [not_or, Nat.not_le, Decidable.not_not, ge_iff_le, ne_eq] at c2
  obtain ⟨⟨k10, v32⟩, free⟩ := c2
  have fv := (fair_put t2 (by omega) (by omega) _).mp h
  unfold fn_contract.read_def_value at fv t2 v32 free ⊢; dsimp only at fv t2 v32 free ⊢
  have ty0 : ∀ k, fn_contract.def_type k ≠ 0 := fun k => by unfold fn_contract.def_type; split <;> decide
  have t3 := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) (tab_take (t := t) t1 (fn_contract.def_type (fn_contract.next (fn_contract.read_def_name c t) t))) fn_tokens.LINE) fn_tokens.BEGIN) fn_tokens.LINE
  obtain ⟨f4, k4, l4, e4⟩ := take4_is (tab_expr t3) ⟨by decide, by decide, by decide, by decide⟩ fv
  rw [e4] at t2 v32 free ⊢
  clear fv h
  -- the value
  generalize hv0 : fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.take (fn_contract.read_def_name c t) t (fn_contract.def_type (fn_contract.next (fn_contract.read_def_name c t) t))) t fn_tokens.LINE) t fn_tokens.BEGIN) t fn_tokens.LINE = v0 at *
  have f3 := fair_expr t3 f4
  rw [← hv0] at f3
  obtain ⟨f2, k3, l3, e3⟩ := take4_is t1 ⟨ty0 _, by decide, by decide, by decide⟩ f3
  unfold fn_contract.read_def_name at f2 k3 l3 e3 hv0
  obtain ⟨f1, k1, l1, e1⟩ := take6_is tc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ f2
  rw [e1, here_goto tc (by omega)] at l3 k3
  rw [e1, here_goto tc (by omega), goto_goto tc] at e3
  rw [e1, e3] at hv0
  refine ⟨f1, fun ds D => .inr ?_⟩
  have at0 : ∀ i, i ≠ 1 → words.at v0 i = words.at c i := fun i h => by rw [← hv0, at_goto tc (by omega), ite_eq_right h]
  have h0 : fn_contract.here v0 = fn_contract.here c + 10 := by rw [← hv0, here_goto tc (by omega)]
  have td : told_def v0 = told_def c := by funext k; unfold told_def; rw [at0 _ (by omega)]
  obtain ⟨s, S, l16⟩ := sum_is T t3 (fun k hk => by rw [at0 _ (by omega)]; exact Nat.le_succ_of_le (D.few k hk)) f4
  have sv := S.value
  rw [td] at sv
  have old : ∀ i, i ≠ 1 → i ≠ 2 → words.at (goto (fn_contract.read_expr v0 t src) (fn_contract.here (fn_contract.read_expr v0 t src) + 4)) i = words.at c i := fun i h1 h2 => by
    rw [at_goto S.tab (by omega), ite_eq_right h1, S.frame i h1 h2, at0 i h1]
  have sum2 : words.at (goto (fn_contract.read_expr v0 t src) (fn_contract.here (fn_contract.read_expr v0 t src) + 4)) 2 = words.at (fn_contract.read_expr v0 t src) 2 := by rw [at_goto S.tab (by omega), ite_eq_right (by omega)]
  have hE : fn_contract.here (goto (fn_contract.read_expr v0 t src) (fn_contract.here (fn_contract.read_expr v0 t src) + 4)) = fn_contract.here (fn_contract.read_expr v0 t src) + 4 := here_goto S.tab (by omega)
  have pr := S.prints
  have us := S.uses
  rw [h0] at pr
  rw [sum2] at v32 ⊢
  rw [old _ (by omega) (by omega)] at free
  generalize fn_contract.here (fn_contract.read_expr v0 t src) = e at *
  generalize words.at (fn_contract.read_expr v0 t src) 2 = v at *
  generalize goto (fn_contract.read_expr v0 t src) (e + 4) = V at *
  have at1 : ∀ i, words.at (words.put V (32 + k) (v + 1)) i = if i = 32 + k then v + 1 else words.at V i := fun i => by rw [at_put t2 (by omega), Nat.mod_eq_of_lt (show v + 1 < 18446744073709551616 by omega)]
  have hR : fn_contract.here (words.put V (32 + k) (v + 1)) = e + 4 := by rw [← hE]; unfold fn_contract.here fn_contract.AT; rw [at1, ite_eq_right (by omega)]
  generalize words.put V (32 + k) (v + 1) = R at *
  have k2 : fn_tokens.kind t (fn_contract.here c + 2) = 22 := k1.2.2.1
  have name := (digit_text hk k10).2
  rw [name_f k k10] at name
  have notin : k ∉ ds.map (·.k) := fun h => (D.known k k10).mpr h free
  have keep : ∀ j ∈ ds.map (·.k), told_def R j = told_def c j := fun j hj => by
    unfold told_def; rw [at1, ite_eq_right (fun e => notin (by rw [show k = j by omega]; exact hj)), old _ (by omega) (by omega)]
  refine ⟨⟨k, decide (fn_tokens.kind t (fn_contract.here c + 6) = 20), s⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, by omega, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact D.tens d hd
    · rw [List.mem_singleton.mp hd]; exact k10
  · rw [List.map_append, List.nodup_append]
    exact ⟨D.distinct, by simp, fun a ha b hb e => notin (by rw [← show b = k by simpa using hb, ← e]; exact ha)⟩
  · intro j hj
    rw [at1, List.map_append, List.mem_append]
    by_cases e : j = k
    · subst e; rw [ite_eq_left rfl]; exact ⟨fun _ => .inr (by simp), fun _ => by omega⟩
    · rw [ite_eq_right (by omega), old _ (by omega) (by omega), D.known j hj]; exact ⟨.inl, fun h => h.resolve_right (by simpa using e)⟩
  · intro j hj
    rw [at1]; split
    · omega
    · rw [old _ (by omega) (by omega)]; exact D.few j hj
  · intro pre d post split
    rcases List.eq_nil_or_concat post with rfl | ⟨post', d', rfl⟩
    · obtain ⟨h1, h2⟩ := List.append_inj' split rfl
      injection h2 with h2
      subst h1 h2
      have mine : ∀ j ∈ s.uses, j ∈ ds.map (·.k) := fun j hj => by
        have := us j hj; unfold known_def at this; rw [at0 _ (by omega)] at this; exact (D.known j this.1).mp this.2
      refine ⟨mine, ?_, l16⟩
      show s.worth (told_def R) = some (told_def R k)
      rw [worth_same fun j hj => keep j (mine j hj), sv]; unfold told_def; rw [at1, ite_eq_left rfl]; rfl
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
      obtain ⟨h1, -⟩ := List.append_inj' split rfl
      subst h1
      obtain ⟨u1, u2, u3⟩ := D.each pre d post' rfl
      have inside : ∀ j ∈ pre.map (·.k), j ∈ (pre ++ d :: post').map (·.k) := fun j hj => by rw [List.map_append]; exact List.mem_append_left _ hj
      refine ⟨u1, ?_, u3⟩
      rw [worth_same fun j hj => keep j (inside j (u1 j hj)), u2, keep _ (List.mem_map.mpr ⟨d, by simp, rfl⟩)]
  · intro i hi
    unfold inDefs at hi
    rw [at1, ite_eq_right (by omega), old _ (by omega) (by omega)]
  · rw [hR]
    have k3' : Kinds t (fn_contract.here c + 6) [if decide (fn_tokens.kind t (fn_contract.here c + 6) = 20) then 20 else 19, 25, 3, 25] := by
      have : fn_contract.def_type (fn_contract.next (goto c (fn_contract.here c + 6)) t) = if decide (fn_tokens.kind t (fn_contract.here c + 6) = 20) then 20 else 19 := by
        unfold fn_contract.def_type fn_contract.next; rw [here_goto tc (by omega)]; simp only [decide_eq_true_eq]
      rwa [this] at k3
    simp only [Kinds, Nat.add_assoc, Nat.reduceAdd, and_true] at k4
    obtain ⟨b1, b2, b3, b4⟩ := k4
    have tail : Prints t src e (e + 4) [.sym "}"] := fun l L => T.lex_line b1 (T.lex_sign b2 (s := "}") (by decide) (T.lex_line b3 (T.lex_line b4 L)))
    have := ((T.lex_def k1 k3' name).append (pr (by rw [b1]; decide))).append tail
    rwa [show [Tok.ident "spec", .ident "fn", .ident (fname k), .sym "(", .sym ")", .sym "->", .ident (if decide (fn_tokens.kind t (fn_contract.here c + 6) = 20) then "nat" else "u64"), .sym "{"] ++ s.toks ++ [.sym "}"] =
      DefS.toks ⟨k, decide (fn_tokens.kind t (fn_contract.here c + 6) = 20), s⟩ from rfl] at this

theorem Prints.none (i : Nat) : Prints t src i i [] := fun _ L => L

/-- All the definitions. -/
theorem defs_are (T : Toks t src m src.length) (tc : Tab c) (D : Defined c []) (low : fn_contract.here c < 1003) : ∀ n, Fair (fn_contract.read_defs_n c t src n) →
    Fair c ∧ ∃ ds, Defined (fn_contract.read_defs_n c t src n) ds ∧ (∀ i, ¬ inDefs i → words.at (fn_contract.read_defs_n c t src n) i = words.at c i) ∧ fn_contract.here (fn_contract.read_defs_n c t src n) < 1003 ∧
      Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_defs_n c t src n)) (ds.flatMap DefS.toks) ∧ ds.length ≤ n
  | 0, h => by rw [fn_contract.read_defs_n, ite_eq_left rfl] at h ⊢; exact ⟨h, [], D, fun _ _ => rfl, low, .none _, Nat.le_refl _⟩
  | n + 1, h => by
    rw [fn_contract.read_defs_n, ite_eq_right (by omega), Nat.add_sub_cancel] at h ⊢
    have tn := tab_defs (t := t) (src := src) tc n
    have now := def_is T tn h
    obtain ⟨f, ds, D1, fr, lo, pr, le⟩ := defs_are T tc D low n now.1
    rcases now.2 ds D1 with ⟨e, -⟩ | ⟨d, D2, fr2, lo2, pr2⟩
    · rw [e]; exact ⟨f, ds, D1, fr, lo, pr, by omega⟩
    · refine ⟨f, ds ++ [d], D2, fun i hi => by rw [fr2 i hi, fr i hi], lo2, ?_, by simp; omega⟩
      have := pr.append pr2
      rwa [show (ds ++ [d]).flatMap DefS.toks = ds.flatMap DefS.toks ++ d.toks by simp]

/-! ## Types -/

def rangeToks : Option (Nat × Nat) → List Tok
  | none => []
  | some (lo, hi) => [.ident "in", .num lo, .sym "..", .num hi]
def modeToks (vartime : Bool) : List Tok := if vartime then [.ident "vartime"] else []
def TypeS.toks (y : TypeS) : List Tok := modeToks y.vartime ++ (.ident (if y.usize then "usize" else "u64") :: rangeToks y.range)

/-- The words from o + 1 on have this range. -/
def RangeAt (c : List Nat) (o : Nat) (r : Option (Nat × Nat)) : Prop := match r with
  | none => words.at c (o + 1) = 0
  | some (lo, hi) => words.at c (o + 1) = 1 ∧ words.at c (o + 2) = lo ∧ words.at c (o + 3) = hi - 1 ∧ lo < hi ∧ hi ≤ 4294967296
/-- The words from o on have the type y. -/
def TypeAt (c : List Nat) (o : Nat) (y : TypeS) : Prop := words.at c o = (if y.vartime then 1 else 0) ∧ RangeAt c o y.range

theorem mode_is (T : Toks t src m src.length) (tc : Tab c) {o : Nat} (h1 : 1 < o) (h2 : o < 1000) (h : Fair (fn_contract.read_mode c t o)) :
    Fair c ∧ ∃ v : Bool, words.at (fn_contract.read_mode c t o) o = (if v then 1 else words.at c o) ∧ (∀ i, i ≠ 1 → i ≠ o → words.at (fn_contract.read_mode c t o) i = words.at c i) ∧
      Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_mode c t o)) (modeToks v) := by
  unfold fn_contract.read_mode at h ⊢
  split at h
  next e =>
    rw [ite_eq_left e]
    have tk := tab_take (t := t) tc fn_tokens.VARTIME
    obtain ⟨f, k1, lt, e1⟩ := take_is tc (by decide) ((fair_put tk (by omega) (by omega) _).mp h)
    rw [e1]
    have tg := tc.goto (fn_contract.here c + 1)
    have at1 : ∀ i, words.at (words.put (goto c (fn_contract.here c + 1)) o 1) i = if i = o then 1 else if i = 1 then fn_contract.here c + 1 else words.at c i := fun i => by rw [at_put tg (by omega), at_goto tc (by omega)]
    refine ⟨f, true, by rw [at1, ite_eq_left rfl]; rfl, fun i h1 h2 => by rw [at1, ite_eq_right h2, ite_eq_right h1], ?_⟩
    rw [here_put tg (by omega) (by omega), here_goto tc (by omega)]; exact fun l L => T.lex_word k1 (s := "vartime") (by decide) L
  next e => rw [ite_eq_right e]; exact ⟨h, false, by simp, fun _ _ _ => rfl, .none _⟩

theorem range_is (T : Toks t src m src.length) (tc : Tab c) {o : Nat} (h1 : 1 < o) (h2 : o < 1000) (h : Fair (fn_contract.read_range c t src o)) :
    Fair c ∧ ∃ r, RangeAt (fn_contract.read_range c t src o) o r ∧ (∀ i, i ≠ 1 → i ≠ o + 1 → i ≠ o + 2 → i ≠ o + 3 → words.at (fn_contract.read_range c t src o) i = words.at c i) ∧ (fn_contract.here c < 1003 → fn_contract.here (fn_contract.read_range c t src o) < 1003) ∧
      (fn_tokens.kind t (fn_contract.here (fn_contract.read_range c t src o)) ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_range c t src o)) (rangeToks r)) := by
  unfold fn_contract.read_range at h ⊢
  split at h
  next e =>
    rw [ite_eq_left e]
    have at1 := at_put tc (i := o + 1) (by omega) 0
    refine ⟨(fair_put tc (by omega) (by omega) _).mp h, none, by unfold RangeAt; dsimp only; rw [at1, ite_eq_left rfl], fun i _ h _ _ => by rw [at1, ite_eq_right h], ?_⟩
    rw [here_put tc (by omega) (by omega)]; exact ⟨id, fun _ => .none _⟩
  next e =>
    rw [ite_eq_right e]
    dsimp only at h ⊢
    split at h
    · exact absurd h (not_bad tc)
    next c2 =>
    rw [ite_eq_right c2]
    simp only [not_or, Nat.not_lt, Decidable.not_not, ge_iff_le, Nat.not_le, ne_eq, gt_iff_lt] at c2 e
    unfold fn_contract.next at e
    obtain ⟨⟨d, h32⟩, lt⟩ := c2
    obtain ⟨n1, v1⟩ := T.number_is (i := fn_contract.here c + 1) (by omega)
    obtain ⟨n2, v2⟩ := T.number_is (i := fn_contract.here c + 3) h32
    have far := kind_far (by rw [n2]; decide)
    have pr : fn_tokens.kind t (fn_contract.here c + 4) ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.here c + 4) (rangeToks (some (fn_contract.number t src (fn_contract.here c + 1), fn_contract.number t src (fn_contract.here c + 3)))) := fun hn l L => by
      have L := T.lex_dots d n2 (T.lex_number n2 hn L)
      have L := T.lex_word e (s := "in") (by decide) (T.lex_number n1 (by rw [d]; decide) L)
      rw [v1, v2] at L; exact L
    generalize fn_contract.number t src (fn_contract.here c + 1) = lo at *
    generalize fn_contract.number t src (fn_contract.here c + 3) = hi at *
    unfold fn_contract.AT at h ⊢
    have t1 := tc.put (i := o + 1) (by omega) 1
    have t2 := t1.put (i := o + 2) (by omega) lo
    have t3 := t2.put (i := o + 3) (by omega) (hi - 1)
    have at1 : ∀ i, words.at (words.put (words.put (words.put (words.put c (o + 1) 1) (o + 2) lo) (o + 3) (hi - 1)) 1 (fn_contract.here c + 4)) i =
        if i = 1 then fn_contract.here c + 4 else if i = o + 3 then hi - 1 else if i = o + 2 then lo else if i = o + 1 then 1 else words.at c i := fun i => by
      rw [at_put t3 (by omega), at_put t2 (by omega), at_put t1 (by omega), at_put tc (by omega)]
      repeat' split
      all_goals first | rfl | omega
    have he : fn_contract.here (words.put (words.put (words.put (words.put c (o + 1) 1) (o + 2) lo) (o + 3) (hi - 1)) 1 (fn_contract.here c + 4)) = fn_contract.here c + 4 := by
      generalize fn_contract.here c = b at *
      unfold fn_contract.here fn_contract.AT; rw [at1, ite_eq_left rfl]; omega
    generalize words.put (words.put (words.put (words.put c (o + 1) 1) (o + 2) lo) (o + 3) (hi - 1)) 1 (fn_contract.here c + 4) = c' at *
    refine ⟨?_, some (lo, hi), ⟨?_, ?_, ?_, lt, h32⟩, fun i a1 a2 a3 a4 => by rw [at1, ite_eq_right a1, ite_eq_right a4, ite_eq_right a3, ite_eq_right a2], fun _ => by rw [he]; omega, by rw [he]; exact pr⟩
    · unfold Fair at h ⊢; rwa [at1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
    · rw [at1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · rw [at1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · rw [at1, ite_eq_right (by omega), ite_eq_left rfl]

theorem TypeAt.keep {c c' : List Nat} {o : Nat} {y : TypeS} (h : TypeAt c o y) (e : ∀ i, o ≤ i → i ≤ o + 3 → words.at c' i = words.at c i) : TypeAt c' o y := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [e o (by omega) (by omega)]; exact h1, ?_⟩
  unfold RangeAt at h2 ⊢
  split
  next r => rw [r] at h2; dsimp only at h2; rw [e _ (by omega) (by omega)]; exact h2
  next lo hi r => rw [r] at h2; dsimp only at h2; rw [e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega)]; exact h2

/-- The type of a parameter. -/
theorem type_is (T : Toks t src m src.length) (tc : Tab c) {o : Nat} (h1 : 1 < o) (h2 : o < 1000) (h : Fair (fn_contract.read_type (fn_contract.read_mode c t o) t src o fn_tokens.USIZE)) :
    Fair c ∧ ∃ y : TypeS, (words.at c o = 0 → TypeAt (fn_contract.read_type (fn_contract.read_mode c t o) t src o fn_tokens.USIZE) o y) ∧ (y.usize = true → y.range = none) ∧
      (∀ i, i ≠ 1 → i ≠ o → i ≠ o + 1 → i ≠ o + 2 → i ≠ o + 3 → words.at (fn_contract.read_type (fn_contract.read_mode c t o) t src o fn_tokens.USIZE) i = words.at c i) ∧ fn_contract.here (fn_contract.read_type (fn_contract.read_mode c t o) t src o fn_tokens.USIZE) < 1003 ∧
      (fn_tokens.kind t (fn_contract.here (fn_contract.read_type (fn_contract.read_mode c t o) t src o fn_tokens.USIZE)) ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_type (fn_contract.read_mode c t o) t src o fn_tokens.USIZE)) y.toks) := by
  have tm := tab_mode (t := t) tc o
  unfold fn_contract.read_type at h ⊢
  split at h
  next e =>
    rw [ite_eq_left e]
    have tk := tab_take (t := t) tm fn_tokens.USIZE
    obtain ⟨f, k1, lt, e1⟩ := take_is tm (by decide) ((fair_put tk (by omega) (by omega) _).mp h)
    obtain ⟨f0, v, v1, fr, pr⟩ := mode_is T tc h1 h2 f
    have tg := tm.goto (fn_contract.here (fn_contract.read_mode c t o) + 1)
    have at1 := fun i => at_put tg (i := o + 1) (by omega) 0 i
    rw [e1, here_put tg (by omega) (by omega), here_goto tm (by omega)]
    refine ⟨f0, ⟨true, v, none⟩, fun zero => ⟨?_, ?_⟩, fun _ => rfl, fun i a1 a2 a3 _ _ => ?_, by omega, fun _ => ?_⟩
    · rw [at1, ite_eq_right (by omega), at_goto tm (by omega), ite_eq_right (by omega), v1, zero]
    · unfold RangeAt; dsimp only; rw [at1, ite_eq_left rfl]
    · rw [at1, ite_eq_right a3, at_goto tm (by omega), ite_eq_right a1]; exact fr i a1 a2
    · exact pr.append (q := [.ident "usize"]) fun l L => T.lex_word k1 (s := "usize") (by decide) L
  next e =>
    rw [ite_eq_right e]
    have tk := tab_take (t := t) tm fn_tokens.U64
    obtain ⟨f1, r, r1, r2, r3, r4⟩ := range_is T tk h1 h2 h
    obtain ⟨f, k1, lt, e1⟩ := take_is tm (by decide) f1
    obtain ⟨f0, v, v1, fr, pr⟩ := mode_is T tc h1 h2 f
    rw [e1] at r1 r2 r3 r4 ⊢
    rw [here_goto tm (by omega)] at r3 r4
    have at1 := at_goto tm (j := fn_contract.here (fn_contract.read_mode c t o) + 1) (by omega)
    refine ⟨f0, ⟨false, v, r⟩, fun zero => ⟨?_, r1⟩, (fun h => by cases h), fun i a1 a2 a3 a4 a5 => ?_, r3 (by omega), fun hn => ?_⟩
    · rw [r2 o (by omega) (by omega) (by omega) (by omega), at1, ite_eq_right (by omega), v1, zero]
    · rw [r2 i a1 a3 a4 a5, at1, ite_eq_right a1]; exact fr i a1 a2
    · have p2 : Prints t src (fn_contract.here (fn_contract.read_mode c t o)) (fn_contract.here (fn_contract.read_mode c t o) + 1) [.ident "u64"] := fun l L => T.lex_word k1 (s := "u64") (by decide) L
      exact pr.append (p2.append (r4 hn))

/-! ## Parameters -/

/-- The parameters from number k on. -/
def paramsToks : Nat → List TypeS → List Tok
  | _, [] => []
  | k, y :: ys => (if k = 0 then [] else [.sym ","]) ++ (.ident (called k) :: .sym ":" :: y.toks) ++ paramsToks (k + 1) ys

theorem params_append : ∀ (k : Nat) (ys zs : List TypeS), paramsToks k (ys ++ zs) = paramsToks k ys ++ paramsToks (k + ys.length) zs
  | _, [], _ => rfl
  | k, y :: ys, zs => by
    rw [List.cons_append, paramsToks, paramsToks, params_append (k + 1) ys zs, List.length_cons, show k + 1 + ys.length = k + (ys.length + 1) by omega, List.append_assoc, List.append_assoc, List.append_assoc]

/-- What the parameters change in the table. -/
def inParams (i : Nat) : Prop := i = 1 ∨ i = 6 ∨ 12 ≤ i ∧ i < 28

/-- The parameters ps, as the table c' has them. -/
structure Params (t src c c' : List Nat) (n : Nat) (ps : List TypeS) : Prop where
  few : ps.length ≤ n
  count : words.at c' 6 = ps.length
  each : ∀ k (h : k < ps.length), TypeAt c' (12 + 4 * k) ps[k]
  usize : ∀ y ∈ ps, y.usize = true → y.range = none
  frame : ∀ i, ¬ inParams i → words.at c' i = words.at c i
  rest : ∀ i, 12 + 4 * ps.length ≤ i → words.at c' i = words.at c i
  far : fn_contract.here c' < 1003
  prints : ps = [] ∨ fn_tokens.kind t (fn_contract.here c') ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.here c') (paramsToks 0 ps)
  last : ps.length < n → fn_tokens.kind t (fn_contract.here c') = 2

/-- One more parameter. -/
theorem param_is (T : Toks t src m src.length) (tc : Tab c) {n : Nat} (le : n < 4) (more : fn_tokens.kind t (fn_contract.here c) ≠ 2) (h : Fair (fn_contract.read_param c t src n)) :
    Fair c ∧ (n ≠ 0 → fn_tokens.kind t (fn_contract.here c) = 5) ∧ ∃ y : TypeS, (words.at c (12 + 4 * n) = 0 → TypeAt (fn_contract.read_param c t src n) (12 + 4 * n) y) ∧ (y.usize = true → y.range = none) ∧ words.at (fn_contract.read_param c t src n) 6 = n + 1 ∧
      (∀ i, i ≠ 1 → i ≠ 6 → (i < 12 + 4 * n ∨ 12 + 4 * n + 4 ≤ i) → words.at (fn_contract.read_param c t src n) i = words.at c i) ∧ fn_contract.here (fn_contract.read_param c t src n) < 1003 ∧
      (fn_tokens.kind t (fn_contract.here (fn_contract.read_param c t src n)) ∉ wordly → Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_param c t src n)) ((if n = 0 then [] else [.sym ","]) ++ (.ident (called n) :: .sym ":" :: y.toks))) := by
  unfold fn_contract.read_param at h ⊢
  rw [ite_eq_right (show ¬ fn_contract.next c t = fn_tokens.CLOSE from more)] at h ⊢
  dsimp only at h ⊢
  -- the comma
  have t0 : Tab (if n = 0 then c else fn_contract.take c t fn_tokens.COMMA) := by split; exact tc; exact tab_take tc _
  have comma : Fair (if n = 0 then c else fn_contract.take c t fn_tokens.COMMA) → Fair c ∧ (n ≠ 0 → fn_tokens.kind t (fn_contract.here c) = 5) ∧ ∃ j, j ≤ 1000 ∧ (if n = 0 then c else fn_contract.take c t fn_tokens.COMMA) = (if n = 0 then c else goto c j) ∧
      (n ≠ 0 → fn_contract.here (if n = 0 then c else fn_contract.take c t fn_tokens.COMMA) = j) ∧ Prints t src (fn_contract.here c) (fn_contract.here (if n = 0 then c else fn_contract.take c t fn_tokens.COMMA)) (if n = 0 then [] else [.sym ","]) := fun f => by
    by_cases z : n = 0
    · simp only [ite_eq_left z] at f ⊢; exact ⟨f, (fun h => absurd z h), 0, by omega, trivial, (fun h => absurd z h), .none _⟩
    · simp only [ite_eq_right z] at f ⊢
      obtain ⟨f, k1, lt, e1⟩ := take_is tc (by decide) f
      rw [e1, here_goto tc (by omega)]
      refine ⟨f, fun _ => k1, fn_contract.here c + 1, by omega, rfl, fun _ => rfl, ?_⟩
      intro l L; exact T.lex_sign (k := 5) (s := ",") k1 (by decide) L
  generalize hv0 : (if n = 0 then c else fn_contract.take c t fn_tokens.COMMA) = v0 at *
  split at h
  · exact absurd h (not_bad t0)
  next dg =>
  rw [ite_eq_right dg]
  simp only [Decidable.not_not, ne_eq] at dg
  unfold fn_contract.PARAMS fn_contract.PARAM at h ⊢
  have t6 := t0.put (i := 6) (by omega) (n + 1)
  have t2 := tab_take (t := t) (tab_take (t := t) t6 fn_tokens.NAME) fn_tokens.COLON
  obtain ⟨f2, y, y1, y2, y3, y4, y5⟩ := type_is T t2 (o := 12 + 4 * n) (by omega) (by omega) h
  obtain ⟨f1, k2, l2, e2⟩ := take2_is t6 ⟨by decide, by decide⟩ f2
  rw [here_put t0 (by omega) (by omega)] at k2 l2 e2
  obtain ⟨f0, k5, j, j1, e0, hj, pr0⟩ := comma ((fair_put t0 (by omega) (by omega) _).mp f1)
  rw [e2] at y1 y3 y4 y5 ⊢
  have at0 : ∀ i, i ≠ 1 → words.at v0 i = words.at c i := fun i h => by
    rw [e0]; split; rfl; rw [at_goto tc (by omega), ite_eq_right h]
  have at1 : ∀ i, i ≠ 1 → words.at (goto (words.put v0 6 (n + 1)) (fn_contract.here v0 + 2)) i = if i = 6 then n + 1 else words.at c i := fun i h => by
    rw [at_goto t6 (by omega), ite_eq_right h, at_put t0 (by omega), at0 i h]; split; omega; rfl
  rw [here_goto t6 (by omega)] at y5
  refine ⟨f0, k5, y, fun z => y1 (by rw [at1 _ (by omega), ite_eq_right (by omega)]; exact z), y2, by rw [y3 6 (by omega) (by omega) (by omega) (by omega) (by omega), at1 _ (by omega), ite_eq_left rfl],
    fun i a1 a2 a3 => by rw [y3 i a1 (by omega) (by omega) (by omega) (by omega), at1 _ a1, ite_eq_right a2], y4, fun hn => ?_⟩
  simp only [Kinds, and_true] at k2
  obtain ⟨h1, h2⟩ := digit_text dg (by omega)
  rw [name_a n (by omega)] at h2
  refine pr0.append fun l L => ?_
  have L := T.lex_text (by rw [h1]; decide) (T.lex_sign k2.2 (s := ":") (by decide) (y5 hn l L))
  rw [h2] at L; exact L

theorem params_are (T : Toks t src m src.length) (tc : Tab c) (low : fn_contract.here c < 1003) (none : words.at c 6 = 0) (zero : ∀ k, k < 4 → words.at c (12 + 4 * k) = 0) : ∀ n, n ≤ 4 → Fair (fn_contract.read_params_n c t src n) →
    Fair c ∧ ∃ ps, Params t src c (fn_contract.read_params_n c t src n) n ps
  | 0, _, h => by
    rw [fn_contract.read_params_n, ite_eq_left rfl] at h ⊢
    exact ⟨h, [], ⟨Nat.le_refl _, none, (fun k h => by cases h), (fun _ h => by cases h), fun _ _ => rfl, fun _ _ => rfl, low, fun _ => .none _, fun h => by cases h⟩⟩
  | n + 1, le, h => by
    rw [fn_contract.read_params_n, ite_eq_right (by omega), Nat.add_sub_cancel] at h ⊢
    have tn := tab_params (t := t) (src := src) tc n
    by_cases e : fn_tokens.kind t (fn_contract.here (fn_contract.read_params_n c t src n)) = 2
    · have same : fn_contract.read_param (fn_contract.read_params_n c t src n) t src n = fn_contract.read_params_n c t src n := by unfold fn_contract.read_param; exact ite_eq_left e
      rw [same] at h ⊢
      obtain ⟨f, ps, P⟩ := params_are T tc low none zero n (by omega) h
      exact ⟨f, ps, ⟨by have := P.few; omega, P.count, P.each, P.usize, P.frame, P.rest, P.far, P.prints, fun _ => e⟩⟩
    · obtain ⟨f1, y0, y, y1, y2, y3, y4, y5, y6⟩ := param_is T tn (by omega) e h
      obtain ⟨f, ps, P⟩ := params_are T tc low none zero n (by omega) f1
      have full : ps.length = n := by have := P.few; have := P.last; omega
      have z : words.at (fn_contract.read_params_n c t src n) (12 + 4 * n) = 0 := by rw [P.rest _ (by omega)]; exact zero n (by omega)
      generalize fn_contract.read_params_n c t src n = c1 at *
      generalize fn_contract.read_param c1 t src n = c2 at *
      refine ⟨f, ps ++ [y], ⟨by simp; omega, by rw [y3]; simp; omega, fun k hk => ?_, fun y' hy => ?_, fun i hi => ?_, fun i hi => ?_, y5, fun hn => ?_, fun h => by simp at h; omega⟩⟩
      · by_cases c : k < ps.length
        · rw [List.getElem_append_left c]; exact (P.each k c).keep fun i a b => y4 i (by omega) (by omega) (by omega)
        · obtain rfl : k = n := by simp at hk; omega
          rw [List.getElem_append_right (by omega)]; simpa using y1 z
      · rcases List.mem_append.mp hy with hy | hy
        · exact P.usize y' hy
        · rw [List.mem_singleton.mp hy]; exact y2
      · unfold inParams at hi; rw [y4 i (by omega) (by omega) (by omega)]; exact P.frame i hi
      · rw [List.length_append, List.length_singleton] at hi; rw [y4 i (by omega) (by omega) (by omega)]; exact P.rest i (by omega)
      · rw [params_append, Nat.zero_add, full, show paramsToks n [y] = (if n = 0 then [] else [.sym ","]) ++ (.ident (called n) :: .sym ":" :: y.toks) by simp [paramsToks]]
        refine (P.prints ?_).append (y6 (hn.resolve_left (by simp)))
        by_cases c : n = 0
        · exact .inl (List.length_eq_zero_iff.mp (by omega))
        · exact .inr (by rw [y0 c]; decide)

theorem fair_params (T : Toks t src m src.length) (tc : Tab c) : ∀ n, n ≤ 4 → Fair (fn_contract.read_params_n c t src n) → Fair c
  | 0, _, h => by rwa [fn_contract.read_params_n, ite_eq_left rfl] at h
  | n + 1, le, h => by
    rw [fn_contract.read_params_n, ite_eq_right (by omega), Nat.add_sub_cancel] at h
    refine fair_params T tc n (by omega) ?_
    by_cases e : fn_tokens.kind t (fn_contract.here (fn_contract.read_params_n c t src n)) = 2
    · unfold fn_contract.read_param at h; rwa [ite_eq_left (show fn_contract.next _ t = fn_tokens.CLOSE from e)] at h
    · exact (param_is T (tab_params tc n) (by omega) e h).1

/-! ## The contract itself -/

/-- What the first line says, by the table c'; from c on. -/
structure Head (t src c c' : List Nat) (ps : List TypeS) (ret : TypeS) : Prop where
  few : ps.length ≤ 4
  count : words.at c' 6 = ps.length
  each : ∀ k (h : k < ps.length), TypeAt c' (12 + 4 * k) ps[k]
  usize : ∀ y ∈ ps, y.usize = true → y.range = none
  result : TypeAt c' 8 ret
  u64 : ret.usize = false
  frame : ∀ i, ¬ inParams i → i < 8 ∨ 11 < i → words.at c' i = words.at c i
  rest : ∀ i, 12 + 4 * ps.length ≤ i → words.at c' i = words.at c i
  far : fn_contract.here c' < 1003
  prints : Prints t src (fn_contract.here c) (fn_contract.here c') ([.ident "contract", .sym "("] ++ paramsToks 0 ps ++ [.sym ")", .sym "->"] ++ ret.toks ++ [.sym "{"])

theorem head_is (T : Toks t src m src.length) (tc : Tab c) (h : Fair (fn_contract.read_head c t src)) :
    Fair c ∧ (words.at c 6 = 0 → (∀ k, k < 4 → words.at c (12 + 4 * k) = 0) → words.at c 8 = 0 → ∃ ps ret, Head t src c (fn_contract.read_head c t src) ps ret) := by
  unfold fn_contract.read_head at h ⊢; dsimp only at h ⊢
  unfold fn_contract.RESULT at h ⊢
  -- which tables these are
  have ta := tab_take (t := t) (tab_take (t := t) tc fn_tokens.CONTRACT) fn_tokens.OPEN
  have tb := tab_params (t := t) (src := src) ta 4
  have tb' := tab_take (t := t) (tab_take (t := t) tb fn_tokens.CLOSE) fn_tokens.ARROW
  have te := tab_mode (t := t) tb' 8
  have te' := tab_take (t := t) te fn_tokens.U64
  have tf := tab_range (t := t) (src := src) te' 8
  -- from the last back to the first: nothing has gone wrong
  obtain ⟨f5, k5, l5, e5⟩ := take2_is tf ⟨by decide, by decide⟩ h
  obtain ⟨f4, r, r1, r2, r3, r4⟩ := range_is T te' (by omega) (by omega) f5
  obtain ⟨f3, k3, l3, e3⟩ := take_is te (by decide) f4
  obtain ⟨f2, v, v1, v2, v3⟩ := mode_is T tb' (by omega) (by omega) f3
  obtain ⟨f1, k1, l1, e1⟩ := take2_is tb ⟨by decide, by decide⟩ f2
  have fa := fair_params T ta 4 (Nat.le_refl _) f1
  obtain ⟨f0, k0, l0, e0⟩ := take2_is tc ⟨by decide, by decide⟩ fa
  refine ⟨f0, fun none zero zero8 => ?_⟩
  -- and forward: what each has left in the table
  have at0 := at_goto tc (j := fn_contract.here c + 2) (by omega)
  have h0 := here_goto tc (j := fn_contract.here c + 2) (by omega)
  rw [← e0] at at0 h0
  obtain ⟨-, ps, P⟩ := params_are T ta (by omega) (by rw [at0, ite_eq_right (by omega)]; exact none) (fun k hk => by rw [at0, ite_eq_right (by omega)]; exact zero k hk) 4 (Nat.le_refl _) f1
  have p1 := P.prints
  rw [h0] at p1
  have at1 := at_goto tb (j := fn_contract.here (fn_contract.read_params_n (fn_contract.take (fn_contract.take c t fn_tokens.CONTRACT) t fn_tokens.OPEN) t src 4) + 2) (by omega)
  have h1 := here_goto tb (j := fn_contract.here (fn_contract.read_params_n (fn_contract.take (fn_contract.take c t fn_tokens.CONTRACT) t fn_tokens.OPEN) t src 4) + 2) (by omega)
  rw [← e1] at at1 h1
  rw [h1] at v3
  generalize fn_contract.take (fn_contract.take c t fn_tokens.CONTRACT) t fn_tokens.OPEN = A at *
  generalize fn_contract.read_params_n A t src 4 = B at *
  generalize fn_contract.take (fn_contract.take B t fn_tokens.CLOSE) t fn_tokens.ARROW = E at *
  generalize fn_contract.read_mode E t 8 = M at *
  have at3 := at_goto te (j := fn_contract.here M + 1) (by omega)
  have h3 := here_goto te (j := fn_contract.here M + 1) (by omega)
  rw [← e3] at at3 h3
  rw [h3] at r3 r4
  generalize fn_contract.take M t fn_tokens.U64 = U at *
  generalize fn_contract.read_range U t src 8 = R at *
  have at5 := at_goto tf (j := fn_contract.here R + 2) (by omega)
  have h5 := here_goto tf (j := fn_contract.here R + 2) (by omega)
  rw [e5]
  generalize goto R (fn_contract.here R + 2) = F at *
  have thru : ∀ i, i ≠ 1 → i < 8 ∨ 11 < i → words.at F i = words.at B i := fun i h1 h2 => by
    rw [at5, ite_eq_right h1, r2 i h1 (by omega) (by omega) (by omega), at3, ite_eq_right h1, v2 i h1 (by omega), at1, ite_eq_right h1]
  have eight : words.at B 8 = 0 := by rw [P.frame 8 (by unfold inParams; omega), at0, ite_eq_right (by omega)]; exact zero8
  have eight' : words.at E 8 = 0 := by rw [at1, ite_eq_right (by omega), eight]
  simp only [Kinds, and_true] at k0 k1 k5
  refine ⟨ps, ⟨false, v, r⟩, ⟨P.few, by rw [thru 6 (by omega) (by omega)]; exact P.count, fun k hk => (P.each k hk).keep fun i a b => thru i (by omega) (by omega), P.usize, ⟨?_, ?_⟩, rfl, fun i h1 h2 => ?_, fun i hi => ?_, by omega, ?_⟩⟩
  · rw [at5, ite_eq_right (by omega), r2 8 (by omega) (by omega) (by omega) (by omega), at3, ite_eq_right (by omega), v1, eight']
  · unfold RangeAt at r1 ⊢
    dsimp only
    split
    next => dsimp only at r1; rw [at5, ite_eq_right (by omega)]; exact r1
    next => dsimp only at r1; rw [at5, at5, at5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact r1
  · rw [thru i (fun e => h1 (.inl e)) h2, P.frame i h1, at0, ite_eq_right (fun e => h1 (.inl e))]
  · rw [thru i (by omega) (by omega), P.rest i hi, at0, ite_eq_right (by omega)]
  · rw [h5]
    have q0 : Prints t src (fn_contract.here c) (fn_contract.here c + 2) [.ident "contract", .sym "("] := fun l L => T.lex_word k0.1 (s := "contract") (by decide) (T.lex_open k0.2 (by rw [newLine_succ, k0.1]; decide) L)
    have q1 : Prints t src (fn_contract.here B) (fn_contract.here B + 2) [.sym ")", .sym "->"] := fun l L => T.lex_sign k1.1 (s := ")") (by decide) (T.lex_sign k1.2 (s := "->") (by decide) L)
    have q2 : Prints t src (fn_contract.here M) (fn_contract.here M + 1) [.ident "u64"] := fun l L => T.lex_word k3 (s := "u64") (by decide) L
    have q3 : Prints t src (fn_contract.here R) (fn_contract.here R + 2) [.sym "{"] := fun l L => T.lex_sign k5.1 (s := "{") (by decide) (T.lex_line k5.2 L)
    have := (((q0.append (p1 (.inr (by rw [k1.1]; decide)))).append q1).append ((v3.append q2).append (r4 (by rw [k5.1]; decide)))).append q3
    rwa [show TypeS.toks ⟨false, v, r⟩ = modeToks v ++ [.ident "u64"] ++ rangeToks r by simp [TypeS.toks]]

def EnsuresS.toks : EnsuresS → List Tok
  | .param k => [.ident (called k)]
  | .sum s => s.toks

/-- What the contract says of the result, as the table c has it: with the parameters and definitions of c'. -/
def EnsuresAt (c c' : List Nat) (e : EnsuresS) : Prop := match e with
  | .param k => words.at c 3 = 1 ∧ words.at c 4 = k ∧ k < words.at c' 6 ∧ k < 10
  | .sum s => words.at c 3 = words.at c' 3 ∧ s.worth (told_def c') = some (words.at c 4) ∧ words.at c 4 < 4294967296 ∧ (∀ k ∈ s.uses, known_def c' k) ∧ s.more.length ≤ 16

theorem ensures_is (T : Toks t src m src.length) (tc : Tab c) (h : Fair (fn_contract.read_ensures c t src)) :
    Fair c ∧ ((∀ k, k < 10 → words.at c (32 + k) ≤ 4294967297) → words.at c 6 ≤ 4 → ∃ e, EnsuresAt (fn_contract.read_ensures c t src) c e ∧ (∀ i, i = 0 ∨ 4 < i → words.at (fn_contract.read_ensures c t src) i = words.at c i) ∧ fn_contract.here (fn_contract.read_ensures c t src) < 1003 ∧
      (fn_tokens.kind t (fn_contract.here (fn_contract.read_ensures c t src)) ∉ wordly →
        Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_ensures c t src)) ([.ident "ensures", .ident "result", .sym "=="] ++ e.toks))) := by
  unfold fn_contract.read_ensures at h ⊢; dsimp only at h ⊢
  unfold fn_contract.PARAMS fn_contract.KIND fn_contract.VALUE fn_contract.SUM at h ⊢
  have ta := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) tc fn_tokens.ENSURES) fn_tokens.RESULT) fn_tokens.EQUAL
  have three : Fair (fn_contract.take (fn_contract.take (fn_contract.take c t fn_tokens.ENSURES) t fn_tokens.RESULT) t fn_tokens.EQUAL) → _ := take3_is tc ⟨by decide, by decide, by decide⟩
  generalize fn_contract.take (fn_contract.take (fn_contract.take c t fn_tokens.ENSURES) t fn_tokens.RESULT) t fn_tokens.EQUAL = A at *
  generalize dg : fn_contract.digit t src (fn_contract.here A) 97 = k at h ⊢
  -- the three tokens
  have q0 : Kinds t (fn_contract.here c) [fn_tokens.ENSURES, fn_tokens.RESULT, fn_tokens.EQUAL] → Prints t src (fn_contract.here c) (fn_contract.here c + 3) [.ident "ensures", .ident "result", .sym "=="] := fun k0 l L => by
    simp only [Kinds, Nat.add_assoc, Nat.reduceAdd, and_true] at k0
    exact T.lex_word k0.1 (s := "ensures") (by decide) (T.lex_word k0.2.1 (s := "result") (by decide) (T.lex_sign k0.2.2 (s := "==") (by decide) L))
  split at h
  next lt =>
    rw [ite_eq_left lt]
    have tb := tab_take (t := t) ta fn_tokens.NAME
    obtain ⟨f1, k1, l1, e1⟩ := take_is ta (by decide) ((fair_put tb (by omega) (by omega) _).mp ((fair_put (tb.put (by omega) _) (by omega) (by omega) _).mp h))
    obtain ⟨f0, k0, l0, e0⟩ := three f1
    have at0 := at_goto tc (j := fn_contract.here c + 3) (by omega)
    have h0 := here_goto tc (j := fn_contract.here c + 3) (by omega)
    rw [← e0] at at0 h0
    rw [at0, ite_eq_right (by omega)] at lt
    have at1 := at_goto ta (j := fn_contract.here A + 1) (by omega)
    have h1 := here_goto ta (j := fn_contract.here A + 1) (by omega)
    rw [← e1] at at1 h1
    have at2 := fun i => at_put (tb.put (i := 3) (by omega) 1) (i := 4) (by omega) k i
    have at3 := fun i => at_put tb (i := 3) (by omega) 1 i
    have h2 : fn_contract.here (words.put (words.put (fn_contract.take A t fn_tokens.NAME) 3 1) 4 k) = fn_contract.here A + 1 := by rw [here_put (tb.put (by omega) _) (by omega) (by omega), here_put tb (by omega) (by omega), h1]
    refine ⟨f0, fun _ four => ⟨.param k, ⟨?_, ?_, lt, by omega⟩, fun i hi => ?_, by omega, fun _ => ?_⟩⟩
    · rw [at2, ite_eq_right (by omega), at3, ite_eq_left rfl]
    · rw [at2, ite_eq_left rfl]; omega
    · rw [at2, ite_eq_right (by omega), at3, ite_eq_right (by omega), at1, ite_eq_right (by omega), at0, ite_eq_right (by omega)]
    · rw [h2]
      obtain ⟨d1, d2⟩ := digit_text dg (by omega)
      rw [name_a k (by omega)] at d2
      rw [h0] at d1 d2 ⊢
      exact (q0 k0).append fun l L => by have := T.lex_text (by rw [d1]; decide) L; rw [d2] at this; exact this
  next lt =>
    rw [ite_eq_right lt]
    have te := tab_expr (t := t) (src := src) ta
    have f2 := (fair_put te (by omega) (by omega) _).mp h
    have f1 := fair_expr ta f2
    obtain ⟨f0, k0, l0, e0⟩ := three f1
    refine ⟨f0, fun few _ => ?_⟩
    have at0 := at_goto tc (j := fn_contract.here c + 3) (by omega)
    have h0 := here_goto tc (j := fn_contract.here c + 3) (by omega)
    rw [← e0] at at0 h0
    have defs : ∀ k, words.at A (32 + k) = words.at c (32 + k) := fun k => by rw [at0, ite_eq_right (by omega)]
    obtain ⟨s, S, s16⟩ := sum_is T ta (fun k hk => by rw [defs]; exact few k hk) f2
    have td : told_def A = told_def c := by funext k; unfold told_def; rw [defs]
    have at2 := fun i => at_put te (i := 4) (by omega) (words.at (fn_contract.read_expr A t src) 2) i
    have cut := Nat.mod_eq_of_lt (Nat.lt_trans S.small (show 4294967296 < 18446744073709551616 by decide))
    rw [here_put te (by omega) (by omega)]
    refine ⟨.sum s, ⟨?_, ?_, ?_, fun k hk => ?_, s16⟩, fun i hi => ?_, S.far, fun hn => ?_⟩
    · rw [at2, ite_eq_right (by omega), S.frame 3 (by omega) (by omega), at0, ite_eq_right (by omega)]
    · rw [at2, ite_eq_left rfl, cut, ← td]; exact S.value
    · rw [at2, ite_eq_left rfl, cut]; exact S.small
    · have := S.uses k hk; unfold known_def at this ⊢; rwa [defs] at this
    · rw [at2, ite_eq_right (by omega), S.frame i (by omega) (by omega), at0, ite_eq_right (by omega)]
    · have := S.prints hn; rw [h0] at this; exact (q0 k0).append this

theorem stack_is (T : Toks t src m src.length) (tc : Tab c) (h : Fair (fn_contract.read_stack c t src)) :
    Fair c ∧ fn_tokens.kind t (fn_contract.here c) = 25 ∧ ∃ N, N ≤ 1048576 ∧ words.at (fn_contract.read_stack c t src) 5 = N + 1 ∧ (∀ i, i ≠ 1 → i ≠ 5 → words.at (fn_contract.read_stack c t src) i = words.at c i) ∧ fn_contract.here (fn_contract.read_stack c t src) < 1003 ∧
      Prints t src (fn_contract.here c) (fn_contract.here (fn_contract.read_stack c t src)) [.ident "stack", .sym "(", .num N, .sym ")"] := by
  unfold fn_contract.read_stack at h ⊢; dsimp only at h ⊢
  have ta := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) tc fn_tokens.LINE) fn_tokens.STACK) fn_tokens.OPEN
  have three : Fair (fn_contract.take (fn_contract.take (fn_contract.take c t fn_tokens.LINE) t fn_tokens.STACK) t fn_tokens.OPEN) → _ := take3_is tc ⟨by decide, by decide, by decide⟩
  generalize fn_contract.take (fn_contract.take (fn_contract.take c t fn_tokens.LINE) t fn_tokens.STACK) t fn_tokens.OPEN = A at *
  unfold fn_contract.STACK at h ⊢
  generalize hN : fn_contract.number t src (fn_contract.here A) = N at h ⊢
  split at h
  · exact absurd h (not_bad ta)
  next le =>
  rw [ite_eq_right le]
  have tb := ta.put (i := 5) (by omega) (N + 1)
  obtain ⟨f2, k2, l2, e2⟩ := take2_is tb ⟨by decide, by decide⟩ h
  obtain ⟨f0, k0, l0, e0⟩ := three ((fair_put ta (by omega) (by omega) _).mp f2)
  rw [here_put ta (by omega) (by omega)] at k2 l2 e2
  have at0 := at_goto tc (j := fn_contract.here c + 3) (by omega)
  have h0 := here_goto tc (j := fn_contract.here c + 3) (by omega)
  rw [← e0] at at0 h0
  rw [e2, here_goto tb (by omega)]
  have at2 : ∀ i, words.at (goto (words.put A 5 (N + 1)) (fn_contract.here A + 2)) i = if i = 1 then fn_contract.here A + 2 else if i = 5 then N + 1 else words.at A i := fun i => by
    rw [at_goto tb (by omega), at_put ta (by omega), Nat.mod_eq_of_lt (show N + 1 < 18446744073709551616 by omega)]
  simp only [Kinds, Nat.add_assoc, Nat.reduceAdd, and_true] at k0 k2
  obtain ⟨n1, n2⟩ := T.number_is (t := t) (i := fn_contract.here A) (by omega)
  refine ⟨f0, k0.1, N, by omega, by rw [at2, ite_eq_right (by omega), ite_eq_left rfl], fun i a1 a2 => by rw [at2, ite_eq_right a1, ite_eq_right a2, at0, ite_eq_right a1], by omega, fun l L => ?_⟩
  have L := T.lex_number n1 (by rw [k2.2]; decide) (T.lex_sign k2.2 (s := ")") (by decide) L)
  rw [n2, hN, h0] at L
  exact T.lex_line k0.1 (T.lex_word k0.2.1 (s := "stack") (by decide) (T.lex_open k0.2.2 (by rw [show fn_contract.here c + 2 = fn_contract.here c + 1 + 1 from rfl, newLine_succ, k0.2.1]; decide) L))

theorem end_is (T : Toks t src m src.length) (tc : Tab c) (h : Fair (fn_contract.read_end c t)) :
    Fair c ∧ (∀ i, i ≠ 1 → words.at (fn_contract.read_end c t) i = words.at c i) ∧ fn_contract.result_fits (fn_contract.read_end c t) ≠ 0 ∧ Lex t src (fn_contract.here c) [.sym "}"] := by
  unfold fn_contract.read_end at h ⊢; dsimp only at h ⊢
  have ta := tab_take (t := t) (tab_take (t := t) (tab_take (t := t) tc fn_tokens.LINE) fn_tokens.END) fn_tokens.LINE
  have three : Fair (fn_contract.take (fn_contract.take (fn_contract.take c t fn_tokens.LINE) t fn_tokens.END) t fn_tokens.LINE) → _ := take3_is tc ⟨by decide, by decide, by decide⟩
  generalize fn_contract.take (fn_contract.take (fn_contract.take c t fn_tokens.LINE) t fn_tokens.END) t fn_tokens.LINE = A at *
  split at h
  · exact absurd h (not_bad ta)
  next no =>
  rw [ite_eq_right no]
  simp only [not_or, Decidable.not_not, ne_eq] at no
  obtain ⟨f0, k0, l0, e0⟩ := three h
  have at0 := at_goto tc (j := fn_contract.here c + 3) (by omega)
  have h0 := here_goto tc (j := fn_contract.here c + 3) (by omega)
  rw [← e0] at at0 h0
  refine ⟨f0, fun i hi => by rw [at0, ite_eq_right hi], no.2, ?_⟩
  simp only [Kinds, Nat.add_assoc, Nat.reduceAdd, and_true] at k0
  -- the last token that there is
  have last : fn_contract.here c + 3 = m := by
    have a := T.has (i := fn_contract.here c + 2) (by rw [k0.2.2]; decide)
    have b : ¬ fn_contract.here c + 3 < m := fun b => (T.each _ b).2.2.1.is.2.2.2.2.1 (by have := no.1; unfold fn_contract.next at this; rwa [h0] at this)
    omega
  have L := T.lex_end
  rw [← last] at L
  exact T.lex_line k0.1 (T.lex_sign k0.2.1 (s := "}") (by decide) (T.lex_line k0.2.2 L))

theorem Defined.keep {c c' : List Nat} {ds : List DefS} (D : Defined c ds) (e : ∀ k, k < 10 → words.at c' (32 + k) = words.at c (32 + k)) : Defined c' ds := by
  have td : ∀ k, k < 10 → told_def c' k = told_def c k := fun k hk => by unfold told_def; rw [e k hk]
  refine ⟨D.tens, D.distinct, fun k hk => by rw [e k hk]; exact D.known k hk, fun k hk => by rw [e k hk]; exact D.few k hk, fun pre d post split => ?_⟩
  obtain ⟨u1, u2, u3⟩ := D.each pre d post split
  have tens : ∀ d' ∈ ds, d'.k < 10 := D.tens
  refine ⟨u1, ?_, u3⟩
  rw [worth_same fun j hj => td j (by
    obtain ⟨d', h1, h2⟩ := List.mem_map.mp (u1 j hj)
    rw [← h2]; exact tens d' (by rw [split]; exact List.mem_append_left _ h1)), u2, td d.k (tens d (by rw [split]; simp))]

/-! ## The whole -/

def ContractS.toks (x : ContractS) : List Tok :=
  x.defs.flatMap DefS.toks ++ ([.ident "contract", .sym "("] ++ paramsToks 0 x.params ++ [.sym ")", .sym "->"] ++ x.ret.toks ++ [.sym "{"]) ++ ([.ident "ensures", .ident "result", .sym "=="] ++ x.ensures.toks) ++ [.ident "stack", .sym "(", .num x.stack, .sym ")"] ++ [.sym "}"]

/-- The table c says what the contract x says. -/
structure Tells (c : List Nat) (x : ContractS) : Prop where
  defs : Defined c x.defs
  ten : x.defs.length ≤ 10
  four : x.params.length ≤ 4
  count : words.at c 6 = x.params.length
  each : ∀ k (h : k < x.params.length), TypeAt c (12 + 4 * k) x.params[k]
  usize : ∀ y ∈ x.params, y.usize = true → y.range = none
  rest : ∀ i, 12 + 4 * x.params.length ≤ i → i < 28 → words.at c i = 0
  result : TypeAt c 8 x.ret
  u64 : x.ret.usize = false
  ensures : match x.ensures with
    | .param k => words.at c 3 = 1 ∧ words.at c 4 = k ∧ k < x.params.length
    | .sum s => words.at c 3 = 0 ∧ s.worth (told_def c) = some (words.at c 4) ∧ words.at c 4 < 4294967296 ∧ (∀ k ∈ s.uses, known_def c k) ∧ s.more.length ≤ 16
  stack : words.at c 5 = x.stack + 1
  small : x.stack ≤ 1048576
  fits : fn_contract.result_fits c ≠ 0

end

/-- **What `fn_contract` accepts is a contract of this syntax**: its text has the tokens of x, and the table says what x says. -/
theorem told_is {src : List Nat} (h : Fair (fn_contract.read_contract words.clear src)) :
    ∃ t m x, Toks t src m src.length ∧ Lex t src 0 (ContractS.toks x) ∧ Tells (fn_contract.read_contract words.clear src) x := by
  unfold fn_contract.read_contract at h ⊢
  split at h
  · exact absurd h (not_bad tab_clear)
  next small =>
  rw [ite_eq_right small]
  unfold fn_contract.read_tokens at h ⊢; dsimp only at h ⊢
  have tD := tab_defs (t := fn_tokens.read_n words.clear src src.length) (src := src) tab_clear 10
  have tH := tab_head (t := fn_tokens.read_n words.clear src src.length) (src := src) tD
  have tE := tab_ensures (t := fn_tokens.read_n words.clear src src.length) (src := src) tH
  have tS := tab_stack (t := fn_tokens.read_n words.clear src src.length) (src := src) tE
  have tZ := tab_end (t := fn_tokens.read_n words.clear src src.length) tS
  split at h
  · exact absurd h (not_bad tZ)
  next good =>
  rw [ite_eq_right good]
  obtain ⟨m, T⟩ := toks (by omega) (Decidable.not_not.mp good)
  generalize fn_tokens.read_n words.clear src src.length = t at *
  obtain ⟨fS, zS, fits, L⟩ := end_is T tS h
  obtain ⟨fE, k25, N, N1, N2, N3, N4, N5⟩ := stack_is T tE fS
  obtain ⟨fH, nE⟩ := ensures_is T tH fE
  obtain ⟨fD, nH⟩ := head_is T tD fH
  have none : Defined words.clear [] := ⟨(fun d h => by cases h), List.nodup_nil, fun k _ => by rw [at_clear]; simp, fun k _ => by rw [at_clear]; omega, fun pre d post h => by simp at h⟩
  obtain ⟨-, ds, D, D1, D2, D3, D4⟩ := defs_are T tab_clear none (by unfold fn_contract.here fn_contract.AT; rw [at_clear]; decide) 10 fD
  have z : ∀ i, ¬ inDefs i → words.at (fn_contract.read_defs_n words.clear t src 10) i = 0 := fun i hi => by rw [D1 i hi, at_clear]
  obtain ⟨ps, ret, H⟩ := nH (z 6 (by unfold inDefs; omega)) (fun k hk => z _ (by unfold inDefs; omega)) (z 8 (by unfold inDefs; omega))
  have defsH : ∀ k, k < 10 → words.at (fn_contract.read_head (fn_contract.read_defs_n words.clear t src 10) t src) (32 + k) = words.at (fn_contract.read_defs_n words.clear t src 10) (32 + k) := fun k hk => H.frame _ (by unfold inParams; omega) (by omega)
  obtain ⟨e, E, E1, E2, E3⟩ := nE (fun k hk => by rw [defsH k hk]; exact Nat.le_succ_of_le (D.few k hk)) (by rw [H.count]; exact H.few)
  have start : fn_contract.here words.clear = 0 := by unfold fn_contract.here fn_contract.AT; rw [at_clear]
  rw [start] at D3
  have whole := (((D3.append H.prints).append (E3 (by rw [k25]; decide))).append N5) _ L
  have atE : ∀ i, 4 < i → i ≠ 5 → words.at (fn_contract.read_end (fn_contract.read_stack (fn_contract.read_ensures (fn_contract.read_head (fn_contract.read_defs_n words.clear t src 10) t src) t src) t src) t) i =
      words.at (fn_contract.read_head (fn_contract.read_defs_n words.clear t src 10) t src) i := fun i h1 h2 => by rw [zS i (by omega), N3 i (by omega) h2, E1 i (.inr h1)]
  have atD : ∀ k, k < 10 → words.at (fn_contract.read_end (fn_contract.read_stack (fn_contract.read_ensures (fn_contract.read_head (fn_contract.read_defs_n words.clear t src 10) t src) t src) t src) t) (32 + k) =
      words.at (fn_contract.read_defs_n words.clear t src 10) (32 + k) := fun k hk => by rw [atE _ (by omega) (by omega), defsH k hk]
  refine ⟨t, m, ⟨ds, ps, ret, e, N⟩, T, ?_, ⟨D.keep atD, D4, H.few, by rw [atE 6 (by omega) (by omega)]; exact H.count, fun k hk => (H.each k hk).keep fun i a b => atE i (by omega) (by omega), H.usize, fun i a b => ?_, H.result.keep fun i a b => atE i (by omega) (by omega), H.u64,
    ?_, by rw [zS 5 (by omega)]; exact N2, N1, fits⟩⟩
  · simpa [ContractS.toks] using whole
  · have := H.few
    rw [atE i (by omega) (by omega), H.rest i a]; exact z i (by unfold inDefs; omega)
  · have low : ∀ i, 1 < i → i ≤ 4 → words.at (fn_contract.read_end (fn_contract.read_stack (fn_contract.read_ensures (fn_contract.read_head (fn_contract.read_defs_n words.clear t src 10) t src) t src) t src) t) i =
        words.at (fn_contract.read_ensures (fn_contract.read_head (fn_contract.read_defs_n words.clear t src 10) t src) t src) i := fun i h1 h2 => by rw [zS i (by omega), N3 i (by omega) (by omega)]
    dsimp only
    rw [low 3 (by omega) (by omega), low 4 (by omega) (by omega)]
    unfold EnsuresAt at E
    cases e with
    | param k => dsimp only at E ⊢; exact ⟨E.1, E.2.1, by rw [← H.count]; exact E.2.2.1⟩
    | sum s =>
      dsimp only at E ⊢
      obtain ⟨a1, a2, a3, a4, a5⟩ := E
      have known : ∀ k ∈ s.uses, k < 10 := fun k hk => (a4 k hk).1
      refine ⟨by rw [a1, H.frame 3 (by unfold inParams; omega) (by omega)]; exact z 3 (by unfold inDefs; omega), ?_, a3, fun k hk => ?_, a5⟩
      · rw [← a2]; exact worth_same fun k hk => by unfold told_def; rw [atD k (known k hk), defsH k (known k hk)]
      · have := a4 k hk; unfold known_def at this ⊢; rw [atD k this.1]; rwa [defsH k this.1] at this

end OdeVerify
