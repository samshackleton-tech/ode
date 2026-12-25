import Slices
import Traces
import ReadSyntax
/-!
# From the bytes that `./ode-verify` reads

The tables that `fn_contract` and `fn_prog` make are tables, whatever they read. So an object that `ode_verify` accepts is one whose code, as a program of operations, keeps the contract that its text says.
-/

namespace OdeVerify

/-! ## The code -/

/-- A function, as `ode_verify` takes it from the bytes of its code and its relocations; `own` and `cal` are the tables of its contract and of that of the function it calls. -/
def made (code rel own cal : List Nat) (mach : Nat) : Fn :=
  let o := fn_prog.scan_n words.clear code mach code.length
  let n := words.at o fn_prog.COUNT
  ⟨mach, fn_prog.lower_n words.clear o code rel (rel.length / 24) mach n n, n, own, cal⟩

theorem tab_lower {t o code rel : List Nat} {nrel mach n : Nat} (h : Tab t) (k : Nat) : Tab (fn_prog.lower_n t o code rel nrel mach n k) := by
  induction k with
  | zero => rw [fn_prog.lower_n]; exact h
  | succ k ih => rw [fn_prog.lower_n, ite_eq_right (by omega)]; unfold fn_prog.lower_one; exact ih.any _ _

theorem starts_at_le (o : List Nat) (n pos k : Nat) (h : k ≤ n) : fn_prog.starts_at o n pos k ≤ n := by
  induction k with
  | zero => rw [fn_prog.starts_at]; exact Nat.le_refl _
  | succ k ih =>
    rw [fn_prog.starts_at, ite_eq_right (by omega)]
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

/-- The parts of an object, which `ode_verify` looks for where `ode pack` puts them. `called`: the text of the contract of the function it calls; empty: it calls none. -/
structure Parts where
  mach : Nat              -- e_machine: 62 or 183
  code : List Nat         -- `.text`
  rel : List Nat          -- `.rela.text`
  acc : List Nat          -- `.accord`: the text of its contract
  prf : List Nat          -- `.accord.proof`
  other : List Nat        -- the 52 characters of the name of the contract of the function it calls

/-- The sizes of code, relocations, contract and proof; whether another function is called; and where the headers of the sections start. -/
def callsOne (called : List Nat) : Nat := if called.length = 0 then 0 else 1
def headersAt (obj called : List Nat) : Nat := obj.length - 512 - 64 * callsOne called
def sizeT (obj called : List Nat) : Nat := elf.rd_u64 obj (headersAt obj called + 96)
def sizeR (obj called : List Nat) : Nat := if callsOne called = 0 then 0 else elf.rd_u64 obj (headersAt obj called + 224)
def sizeA (obj called : List Nat) : Nat := elf.rd_u64 obj (headersAt obj called + 416 + 64 * callsOne called)
def sizeP (obj called : List Nat) : Nat := elf.rd_u64 obj (headersAt obj called + 480 + 64 * callsOne called)

def accAt (obj called : List Nat) : Nat := fn_object.acc_at (sizeT obj called) (sizeR obj called) (callsOne called)
def nameAt (obj called : List Nat) : Nat := fn_object.called_at (sizeT obj called) (sizeR obj called)

def partsOf (obj called : List Nat) : Parts where
  mach := elf.rd_u16 obj 18
  code := odeSlice obj 64 (64 + sizeT obj called)
  rel := odeSlice obj (fn_object.up8 (64 + sizeT obj called)) (fn_object.up8 (64 + sizeT obj called) + sizeR obj called)
  acc := odeSlice obj (accAt obj called) (accAt obj called + sizeA obj called)
  prf := odeSlice obj (accAt obj called + sizeA obj called) (accAt obj called + sizeA obj called + sizeP obj called)
  other := odeSlice obj (nameAt obj called) (nameAt obj called + 52)

theorem other_is (obj called : List Nat) : (partsOf obj called).other = odeSlice obj (nameAt obj called) (nameAt obj called + 52) := by simp only [partsOf]

/-- What the text of a contract says, as `fn_contract` records it. -/
abbrev told (acc : List Nat) : List Nat := fn_contract.read_contract words.clear acc

/-- The table of the contract of the function called. -/
def toldOther (called : List Nat) : List Nat := if called.length = 0 then words.clear else told called

/-- The function in an object, as `ode_verify` takes it. -/
def Parts.fn (P : Parts) (called : List Nat) : Fn := made P.code P.rel (told P.acc) (toldOther called) P.mach

/-- What `ode_verify` has found, when it accepts. -/
structure Accepts (obj called want : List Nat) : Prop where
  long : 768 ≤ obj.length
  mach : (partsOf obj called).mach = 62 ∨ (partsOf obj called).mach = 183
  few : sizeT obj called ≤ 960
  ends : fn_object.up8 (accAt obj called + sizeA obj called + sizeP obj called) = headersAt obj called
  some_ : called.length ≠ 0 → sizeR obj called ≠ 0
  file : fn_object.object_ok obj want (partsOf obj called).mach (callsOne called) (sizeT obj called) (sizeR obj called) (sizeA obj called) (sizeP obj called) (headersAt obj called) ≠ 0
  theirs : called.length ≠ 0 → acc_cid_gate.acc_cid_ok called 0 called.length (fn_verify.copy52 obj (nameAt obj called)) ≠ 0
  name : acc_cid_gate.acc_cid_ok obj (accAt obj called) (sizeA obj called) want ≠ 0
  other : called.length ≠ 0 → Fair (told called)
  own : Fair (told (partsOf obj called).acc)
  code : fn_verify.verify_code (partsOf obj called).code (partsOf obj called).rel (told (partsOf obj called).acc) (toldOther called) (fn_proof.read_proof words.clear (partsOf obj called).prf (partsOf obj called).mach) (partsOf obj called).mach = 0

theorem accepts {obj called want : List Nat} (h : fn_verify.verify_object obj called want = 0) : Accepts obj called want := by
  have hcal : (if (if called.length = 0 then 0 else 1) = 0 then words.clear else fn_contract.read_contract words.clear called) = toldOther called := by unfold toldOther; split <;> simp
  have next : ∀ {q : Prop} [Decidable q] {k x : Nat}, (if q then k else x) = 0 → k ≠ 0 → ¬q ∧ x = 0 := by intro q _ k x h k0; by_cases c : q; rw [ite_eq_left c] at h; exact absurd h k0; rw [ite_eq_right c] at h; exact ⟨c, h⟩
  unfold fn_verify.verify_object at h
  dsimp only at h
  rw [hcal] at h
  obtain ⟨long, h⟩ := next h (by decide)
  obtain ⟨lims, h⟩ := next h (by decide)
  obtain ⟨ends, h⟩ := next h (by decide)
  obtain ⟨cb, h⟩ := next h (by decide)
  unfold fn_verify.verify_sized at h
  dsimp only at h
  obtain ⟨mach, h⟩ := next h (by decide)
  obtain ⟨file, h⟩ := next h (by decide)
  obtain ⟨theirs, h⟩ := next h (by decide)
  obtain ⟨named, h⟩ := next h (by decide)
  unfold fn_verify.verify_parts at h
  dsimp only at h
  obtain ⟨own, h⟩ := next h (by decide)
  have one : called.length ≠ 0 → (if called.length = 0 then 0 else 1) = 1 := fun h => ite_eq_right h
  refine ⟨by omega, by show elf.rd_u16 obj 18 = 62 ∨ elf.rd_u16 obj 18 = 183; omega, ?_, Decidable.not_not.mp ends, fun z => ?_, file, fun z e => theirs ⟨one z, e⟩, named, fun z => ?_, Decidable.not_not.mp own, h⟩
  · unfold sizeT headersAt callsOne; omega
  · unfold sizeR headersAt callsOne; omega
  · have := Decidable.not_not.mp cb; unfold toldOther at this; rwa [ite_eq_right z] at this

/-- **What `ode_verify` accepts keeps the contract whose text the object has.** -/
theorem Accepts.keeps {obj called want : List Nat} (h : Accepts obj called want) (hs : 0 < stack1 (told (partsOf obj called).acc)) :
    Keeps ((partsOf obj called).fn called) ∧ fn_prog.count_calls ((partsOf obj called).fn called).prog ((partsOf obj called).fn called).n = (partsOf obj called).rel.length / 24 :=
  code_keeps h.code (tab_contract tab_clear _) hs (by rcases h.mach with e | e <;> rw [e] <;> decide)

/-! ## What was asked -/

/-- What `verdict_of` finds in its input, when it accepts: a line with one name, and the object; or a line with two names, the text that has the second one, which is not empty, and the object. -/
def Asked (inp : List Nat) : Prop :=
  (inp = fn_verify.copy52 inp 0 ++ [10] ++ odeSlice inp 53 inp.length ∧ fn_verify.verify_object (odeSlice inp 53 inp.length) [] (fn_verify.copy52 inp 0) = 0) ∨
  ∃ p, 106 < p ∧ p < inp.length ∧ inp = fn_verify.copy52 inp 0 ++ [32] ++ fn_verify.copy52 inp 53 ++ [10] ++ odeSlice inp 106 p ++ odeSlice inp p inp.length ∧
    acc_cid_gate.acc_cid_ok inp 106 (p - 106) (fn_verify.copy52 inp 53) ≠ 0 ∧ fn_verify.verify_object (odeSlice inp p inp.length) (odeSlice inp 106 p) (fn_verify.copy52 inp 0) = 0

theorem elf_from (b : List Nat) : ∀ (d o : Nat), b.length - o = d → o ≤ b.length → o ≤ fn_verify.elf_at b o := by
  intro d
  induction d with
  | zero => intro o h le; rw [fn_verify.elf_at, ite_eq_left (by omega)]; exact le
  | succ d ih =>
    intro o h le
    rw [fn_verify.elf_at]
    split
    · exact le
    · split
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (o + 1) (by omega) (by omega))

/-- `./ode-verify` writes `1 00` only if `verdict_of` accepts. -/
theorem answer_is {inp : List Nat} (h : fn_verify.answer inp = [49, 32, 48, 48, 10]) : Asked inp := by
  have v : fn_verify.verdict_of inp = 0 := by
    have first : (if fn_verify.verdict_of inp = 0 then 49 else 48) = 49 := (List.cons.inj h).1
    split at first
    · assumption
    · cases first
  have next : ∀ {q : Prop} [Decidable q] {k x : Nat}, (if q then k else x) = 0 → k ≠ 0 → ¬q ∧ x = 0 := by intro q _ k x h k0; by_cases c : q; rw [ite_eq_left c] at h; exact absurd h k0; rw [ite_eq_right c] at h; exact ⟨c, h⟩
  have cut : ∀ {i j : Nat}, i ≤ j → inp.drop i = odeSlice inp i j ++ inp.drop j := fun {i j} h => by
    have := (List.take_append_drop (j - i) (inp.drop i)).symm
    rw [List.drop_drop, Nat.add_sub_cancel' h] at this; exact this
  have byte : ∀ {i : Nat}, i < inp.length → inp.drop i = [odeGet inp i] ++ inp.drop (i + 1) := fun {i} h => by
    rw [List.drop_eq_getElem_cons h]; unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have id_ : ∀ {i : Nat}, i + 52 ≤ inp.length → fn_verify.copy52 inp i = odeSlice inp i (i + 52) := copy_is
  have end_ : ∀ {i : Nat}, inp.drop i = odeSlice inp i inp.length := fun {i} => by unfold odeSlice; rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
  unfold fn_verify.verdict_of at v
  obtain ⟨long, v⟩ := next v (by decide)
  by_cases one : odeGet inp 52 = 10
  · rw [ite_eq_left one] at v
    refine .inl ⟨?_, by rwa [show odeSlice inp 53 53 = [] by simp [odeSlice]] at v⟩
    rw [id_ (by omega), ← one, ← end_, List.append_assoc, ← byte (by omega), ← cut (by omega)]; rfl
  · rw [ite_eq_right one] at v
    obtain ⟨line, v⟩ := next v (by decide)
    rw [not_or, not_or, Decidable.not_not, Decidable.not_not] at line
    obtain ⟨⟨len, space⟩, nl⟩ := line
    have from_ := elf_from inp _ 107 rfl (by omega)
    generalize fn_verify.elf_at inp 107 = p at v from_
    unfold fn_verify.verdict_of_two at v
    obtain ⟨lt, v⟩ := next v (by decide)
    obtain ⟨named, v⟩ := next v (by decide)
    refine .inr ⟨p, by omega, by omega, ?_, named, v⟩
    rw [id_ (by omega), id_ (by omega), ← end_, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, ← cut (by omega), ← nl, ← byte (by omega), ← cut (by omega), ← space, ← byte (by omega), ← cut (by omega)]; rfl

theorem no_calls {prog : List Nat} : ∀ {n : Nat}, fn_prog.count_calls prog n = 0 → ∀ pc, pc < n → words.at prog pc % 256 ≠ 23
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, pc, hpc => by
    rw [fn_prog.count_calls, ite_eq_right (by omega)] at h
    have h : fn_prog.count_calls prog n + (if words.at prog n % 256 = 23 then 1 else 0) = 0 := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hpc with c | c
    · exact no_calls (by omega) pc c
    · subst c; intro e; rw [ite_eq_left e] at h; omega

/-- An object without another's contract has no relocations. -/
theorem no_relocs (obj : List Nat) : (partsOf obj []).rel = [] := by
  show odeSlice obj _ (_ + sizeR obj []) = []
  rw [show sizeR obj [] = 0 from rfl]; simp [odeSlice]

end OdeVerify
