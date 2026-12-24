import Agree
/-!
# From the bytes that `./ode-verify` reads

The tables that `fn_contract` and `fn_prog` make are tables, whatever they read. So an object that `ode_verify` accepts is one whose code, as a program of operations, keeps the contract that its text says.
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
  | succ k ih => rw [read_params_n, ite_eq_right (by omega), dite_eq_left (by omega)]; exact tab_param ih _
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
  | succ k ih => rw [read_more_n, ite_eq_right (by omega), dite_eq_left (by omega)]; exact tab_more ih
theorem tab_expr (h : Tab c) : Tab (read_expr c t src) := by unfold read_expr; exact tab_mores (tab_atom (h.any _ _) _) _
theorem tab_def_value (h : Tab c) : Tab (read_def_value c t src) := by
  unfold read_def_value; dsimp only
  exact tab_take (tab_take (tab_take (tab_take (tab_expr (tab_take (tab_take (tab_take (tab_type h _ _) _) _) _)) _) _) _) _
theorem tab_def_name (h : Tab c) : Tab (read_def_name c t) := by unfold read_def_name; exact tab_take (tab_take (tab_take (tab_take (tab_take (tab_take h _) _) _) _) _) _
theorem tab_def (h : Tab c) : Tab (read_def c t src) := by unfold read_def; split; exact h; exact tab_define (tab_def_value (tab_def_name h)) _
theorem tab_defs (h : Tab c) (k : Nat) : Tab (read_defs_n c t src k) := by
  induction k with
  | zero => rw [read_defs_n]; exact h
  | succ k ih => rw [read_defs_n, ite_eq_right (by omega), dite_eq_left (by omega)]; exact tab_def ih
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

/-! ## The code -/

/-- A function, as `ode_verify` takes it from the bytes of its code and its relocations; `own` and `cal` are the tables of its contract and of that of the function it calls. -/
def made (code rel own cal : List Nat) (mach : Nat) : Fn :=
  let o := fn_prog.scan_n words.clear code mach code.length
  let n := words.at o fn_prog.COUNT
  ⟨mach, fn_prog.lower_n words.clear o code rel (rel.length / 24) mach n n, n, own, cal⟩

theorem tab_lower {t o code rel : List Nat} {nrel mach n : Nat} (h : Tab t) (k : Nat) : Tab (fn_prog.lower_n t o code rel nrel mach n k) := by
  induction k with
  | zero => rw [fn_prog.lower_n]; exact h
  | succ k ih => rw [fn_prog.lower_n, ite_eq_right (by omega), dite_eq_left (by omega)]; unfold fn_prog.lower_one; exact ih.any _ _

theorem starts_at_le (o : List Nat) (n pos k : Nat) (h : k ≤ n) : fn_prog.starts_at o n pos k ≤ n := by
  induction k with
  | zero => rw [fn_prog.starts_at]; exact Nat.le_refl _
  | succ k ih =>
    rw [fn_prog.starts_at, ite_eq_right (by omega), dite_eq_left (by omega)]
    split
    · omega
    · exact ih (by omega)

theorem code_keeps {code rel own cal pb : List Nat} {mach : Nat} (h : fn_verify.verify_code code rel own cal pb mach = 0) (to : Tab own) (hs : 0 < stack1 own) (hm : mach < W64) :
    Keeps (made code rel own cal mach) ∧ fn_prog.count_calls (made code rel own cal mach).prog (made code rel own cal mach).n = rel.length / 24 := by
  unfold fn_verify.verify_code at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  next c =>
    unfold fn_verify.follow at h
    dsimp only at h
    split at h
    · cases h
    next calls =>
    split at h
    next v =>
      have few : words.at (fn_prog.scan_n words.clear code mach code.length) fn_prog.COUNT ≤ 240 := by omega
      exact ⟨cfg_sound (tab_lower tab_clear _) to (by omega) hm (Nat.lt_of_le_of_lt (starts_at_le _ _ _ _ (Nat.le_refl _)) (by omega)) hs v, Decidable.not_not.mp calls⟩
    · omega

/-! ## The object -/

/-- The parts of an object: it has them where `ode pack` puts them, and `fn_object` compares every other byte of it with what `pack` writes. -/
structure Parts where
  mach : Nat              -- e_machine: 62 or 183
  code : List Nat         -- `.text`
  rel : List Nat          -- `.rela.text`
  acc : List Nat          -- `.accord`: the text of its contract
  at' : Nat               -- where that is

/-- `called`: the text of the contract of the function it calls; empty: it calls none. -/
def partsOf (obj called : List Nat) : Parts :=
  let c := if called.length = 0 then 0 else 1
  let sh := obj.length - 512 - 64 * c
  let t := elf.rd_u64 obj (sh + 96)
  let r := if c = 0 then 0 else elf.rd_u64 obj (sh + 224)
  let a := elf.rd_u64 obj (sh + 416 + 64 * c)
  let ro := fn_object.up8 (64 + t)
  let ao := fn_object.acc_at t r c
  ⟨elf.rd_u16 obj 18, odeSlice obj 64 (64 + t), odeSlice obj ro (ro + r), odeSlice obj ao (ao + a), ao⟩

/-- What the text of a contract says, as `fn_contract` records it. -/
abbrev told (acc : List Nat) : List Nat := fn_contract.read_contract words.clear acc

/-- The function in an object, as `ode_verify` takes it. -/
def Parts.fn (P : Parts) (called : List Nat) : Fn := made P.code P.rel (told P.acc) (if called.length = 0 then words.clear else told called) P.mach

/-- **What `ode_verify` accepts keeps the contract whose text the object has**; and that text has the name that was asked for. -/
theorem object_keeps {obj called want : List Nat} (h : fn_verify.verify_object obj called want = 0) (hs : 0 < stack1 (told (partsOf obj called).acc)) :
    ((partsOf obj called).mach = 62 ∨ (partsOf obj called).mach = 183) ∧ acc_cid_gate.acc_cid_ok obj (partsOf obj called).at' (partsOf obj called).acc.length want = 1 ∧ Keeps ((partsOf obj called).fn called) ∧
      fn_prog.count_calls ((partsOf obj called).fn called).prog ((partsOf obj called).fn called).n = (partsOf obj called).rel.length / 24 := by
  have hcal : (if (if called.length = 0 then 0 else 1) = 0 then words.clear else fn_contract.read_contract words.clear called) = if called.length = 0 then words.clear else told called := by split <;> simp
  unfold fn_verify.verify_object at h
  unfold Parts.fn; unfold partsOf at hs ⊢
  dsimp only at h hs ⊢
  rw [hcal] at h
  generalize (if called.length = 0 then words.clear else told called) = cal at h ⊢
  generalize hc : (if called.length = 0 then 0 else 1) = c at h hs ⊢
  generalize (if c = 0 then 0 else elf.rd_u64 obj (obj.length - 512 - 64 * c + 224)) = r at h hs ⊢
  split at h
  · cases h
  split at h
  · cases h
  next lims =>
  split at h
  · cases h
  next at' =>
  split at h
  · cases h
  unfold fn_verify.verify_sized at h
  dsimp only at h
  rw [hc] at h
  split at h
  · cases h
  next mach =>
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  next named =>
  unfold fn_verify.verify_parts at h
  dsimp only at h
  split at h
  · cases h
  have size : (odeSlice obj (fn_object.acc_at (elf.rd_u64 obj (obj.length - 512 - 64 * c + 96)) r c) (fn_object.acc_at (elf.rd_u64 obj (obj.length - 512 - 64 * c + 96)) r c + elf.rd_u64 obj (obj.length - 512 - 64 * c + 416 + 64 * c))).length =
      elf.rd_u64 obj (obj.length - 512 - 64 * c + 416 + 64 * c) := by
    unfold fn_object.up8 at at'
    unfold odeSlice; rw [List.length_take, List.length_drop]; omega
  refine ⟨by omega, ?_, code_keeps h (tab_contract tab_clear _) hs (by omega)⟩
  rw [size]
  unfold acc_cid_gate.acc_cid_ok at named ⊢
  dsimp only at named ⊢
  split at named
  · rw [ite_eq_left (by assumption)]
  · exact absurd rfl named

/-! ## What the answer means -/

/-- `./ode-verify` writes `1 00` only if `verify_object` accepts: the object that stands in its input, with the text before it, and the name in the first line. -/
theorem answer_is {inp : List Nat} (h : fn_verify.answer inp = [49, 32, 48, 48, 10]) :
    ∃ o, fn_verify.verify_object (odeSlice inp o inp.length) (odeSlice inp 53 o) (fn_verify.copy52 inp 0) = 0 := by
  have v : fn_verify.verdict_of inp = 0 := by
    have first : (if fn_verify.verdict_of inp = 0 then 49 else 48) = 49 := (List.cons.inj h).1
    split at first
    · assumption
    · cases first
  unfold fn_verify.verdict_of at v; dsimp only at v
  split at v
  · cases v
  split at v
  · cases v
  · exact ⟨_, v⟩

theorem no_calls {prog : List Nat} : ∀ {n : Nat}, fn_prog.count_calls prog n = 0 → ∀ pc, pc < n → words.at prog pc % 256 ≠ 23
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, pc, hpc => by
    rw [fn_prog.count_calls, ite_eq_right (by omega), dite_eq_left (by omega)] at h
    have h : fn_prog.count_calls prog n + (if words.at prog n % 256 = 23 then 1 else 0) = 0 := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hpc with c | c
    · exact no_calls (by omega) pc c
    · subst c; intro e; rw [ite_eq_left e] at h; omega

theorem cal_is (P : Parts) (called : List Nat) : (P.fn called).cal = if called.length = 0 then words.clear else told called := rfl

/-- An object that is accepted without another's contract calls nothing. -/
theorem object_leaf {obj want : List Nat} (h : fn_verify.verify_object obj [] want = 0) (hs : 0 < stack1 (told (partsOf obj []).acc)) :
    ∀ pc, pc < ((partsOf obj []).fn []).n → ((partsOf obj []).fn []).op pc ≠ 23 := by
  obtain ⟨-, -, -, cc⟩ := object_keeps h hs
  have none : (partsOf obj []).rel.length = 0 := by
    show (odeSlice obj _ (_ + (if (if ([] : List Nat).length = 0 then 0 else 1) = 0 then 0 else _))).length = 0
    simp [odeSlice]
  rw [none] at cc; exact no_calls cc

open Ode (Program Contract Def Piece Meets TraceOk)

/-- **One object.** `ode_verify` accepts it; `odeverify` reads the same program in its code, and the same contract in its text. Then the program meets the contract, and its trace shows no more than it may, if this holds of the function it calls. -/
theorem one_object {obj called want : List Nat} (h : fn_verify.verify_object obj called want = 0) {arm : Bool} {p : Program} {at' : Nat → Nat} {callee : String} {c : Contract} {defs : List Def} {fuel : Nat}
    (hc : codeOk ((partsOf obj called).fn called) arm p.code at' callee = true) (hs : says arm (told (partsOf obj called).acc) c defs fuel = true) {world : List Program} {pieces : List Piece}
    (C : (∃ pc, pc < ((partsOf obj called).fn called).n ∧ ((partsOf obj called).fn called).op pc = 23) → CalleeMeets ((partsOf obj called).fn called) arm world pieces callee) :
    Meets world pieces c defs p ∧ TraceOk world pieces c defs p := by
  obtain ⟨-, -, T, -⟩ := says_is hs
  exact keeps_means (object_keeps h T.stack).2.2.1 hc hs C

/-- **Two objects, checked apart.** Bob's function calls Alice's. His object was accepted with the text of her contract, before there was anything else of hers; and her object by itself. Then in every program that has both functions where they are named,
each meets its contract, and its trace shows no more than it may. -/
theorem two_objects {bob alice text nameB nameA : List Nat} (hB : fn_verify.verify_object bob text nameB = 0) (hA : fn_verify.verify_object alice [] nameA = 0) (hers : (partsOf alice []).acc = text)
    {arm : Bool} {p q : Program} {at1 at2 : Nat → Nat} {callee other : String} {c d : Contract} {defs1 defs2 : List Def} {fuel1 fuel2 : Nat}
    (hc1 : codeOk ((partsOf bob text).fn text) arm p.code at1 callee = true) (hs1 : says arm (told (partsOf bob text).acc) c defs1 fuel1 = true)
    (hc2 : codeOk ((partsOf alice []).fn []) arm q.code at2 other = true) (hs2 : says arm (told (partsOf alice []).acc) d defs2 fuel2 = true)
    {world : List Program} {pieces : List Piece} (found : Ode.findProgram world callee = some q) (fits : q.fits) :
    (Meets world pieces c defs1 p ∧ TraceOk world pieces c defs1 p) ∧ Meets world pieces d defs2 q ∧ TraceOk world pieces d defs2 q := by
  obtain ⟨-, -, T1, -⟩ := says_is hs1
  obtain ⟨-, -, T2, -⟩ := says_is hs2
  have A := one_object (world := world) (pieces := pieces) hA hc2 hs2 fun ⟨pc, h1, h2⟩ => absurd h2 (object_leaf hA T2.stack pc h1)
  refine ⟨one_object hB hc1 hs1 fun ⟨pc, h1, h2⟩ => ⟨q, d, defs2, fuel2, found, fits, ?_, A.1, A.2⟩, A⟩
  by_cases z : text.length = 0
  · cases List.length_eq_zero_iff.mp z; exact absurd h2 (object_leaf hB T1.stack pc h1)
  · rw [cal_is, ite_eq_right z, ← hers]; exact hs2

end OdeVerify
