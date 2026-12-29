import ReadFunction
import ReadObject
import SoundObject
/-!
# What `1 00` means

From the bytes that `./accord-verify-ode` reads to the runs of the processor, in the words of `proof-core/`: the file is one that `Object.file` writes, its contract is what `readFunction` reads in its text, its instructions are those that the tables give
for its bytes, and `Meets` and `TraceOk` are what it is to keep a contract.
-/

namespace OdeVerify

open Ode (Program Instr Contract Def Meets TraceOk Object findProgram)
open Ode.Blake3 (contractId contractName)
open Ode.FnRead (readFunction)
open Ode.FnReader (byName)
open Ode.Object (join)
open Ode.SoundFn (Kept)
open Ode.SoundObject (Writes)

/-! ## The object -/

/-- The contracts that a function requires, which calls one other or none. -/
def textsOf (called : ByteArray) : List ByteArray := if called.size = 0 then [] else [called]

variable {file called : ByteArray} {want : List Nat}

theorem few_ (A : Accepts (nums file) (nums called) want) : (partsOf (nums file) (nums called)).code.length ≤ 960 := by
  have := A.few
  show ((nums file).extract 64 (64 + sizeT (nums file) (nums called))).length ≤ 960
  rw [List.length_take]; omega

theorem has_stack (A : Accepts (nums file) (nums called) want) : 0 < stack1 (told (partsOf (nums file) (nums called)).acc) := by
  have b := nums_bytesOf (l := (partsOf (nums file) (nums called)).acc) fun x hx => nums_lt x (of_slice hx)
  obtain ⟨-, -, -, T, -⟩ := read_is (b := bytesOf (partsOf (nums file) (nums called)).acc) true (by rw [b]; exact A.own)
  rw [b] at T; exact T.stack

theorem needs_are : (objectOf file called).needs = (textsOf called).map contractName := by
  show (if called.size = 0 then none else some (contractName called)).toList = _
  unfold textsOf; split <;> rfl

/-! ## What is shown -/

/-- The text is a contract, and the function that has its name keeps it: what `accord-verify-lean` reads in the text is `c`, with the definitions `defs`, and the function `p` meets it, and its trace shows no more than it may. -/
def IsKept (world : List Program) (arm : Bool) (text : ByteArray) : Prop :=
  ∃ defs c p, readFunction arm text = .ok (defs, c) ∧ findProgram world (contractName text) = some p ∧ p.fits ∧ Meets world c defs p ∧ TraceOk world c defs p ∧
    ∀ others, c.resultHidden = some others → TraceOk world (c.forResult others) defs p

/-- Each of these functions is there under its name, with these instructions at these places. -/
def Placed (world : List Program) (fns : List (String × List (Nat × Instr))) : Prop := ∀ f ∈ fns, ∃ p, findProgram world f.1 = some p ∧ p.code = f.2 ∧ p.fits

/-- What a verifier says of an object with these functions: wherever they are and the contracts `texts` are kept, `contract` is kept. -/
def Shown (arm : Bool) (texts : List ByteArray) (contract : ByteArray) (fns : List (String × List (Nat × Instr))) : Prop :=
  ∀ world : List Program, Placed world fns → (∀ t ∈ texts, IsKept world arm t) → IsKept world arm contract

theorem kept_of {world : List Program} {arm : Bool} {texts : List ByteArray} (h : ∀ t ∈ texts, IsKept world arm t) : Kept world arm (byName texts) := fun name text m defs c rd => by
  obtain ⟨t, inside, e⟩ := List.mem_map.mp m
  cases e
  obtain ⟨defs', c', p, rd', rest⟩ := h _ inside
  cases rd.symm.trans rd'
  exact ⟨p, rest⟩

/-- What `verify_object` has shown when it accepts, of the object that these parts make. -/
theorem of_object (A : Accepts (nums file) (nums called) want) : ∃ code : List (Nat × Instr),
    (∀ x ∈ code, ∃ n, Writes (table (objectOf file called).arm) (objectOf file called).arm ((objectOf file called).calledAt 0) (bytesOf (partsOf (nums file) (nums called)).code) x.1 x.2 n) ∧
    Shown (objectOf file called).arm (textsOf called) (objectOf file called).contract [(contractName (objectOf file called).contract, code)] := by
  obtain ⟨k, count⟩ := A.keeps (has_stack A)
  obtain ⟨arm, hm⟩ : ∃ arm, (partsOf (nums file) (nums called)).mach = machine arm := by rcases A.mach with m | m; exact ⟨false, m⟩; exact ⟨true, m⟩
  have ha : (objectOf file called).arm = arm := by show ((partsOf (nums file) (nums called)).mach == 183) = arm; rw [hm]; cases arm <;> rfl
  have bt := nums_bytesOf (l := (partsOf (nums file) (nums called)).acc) fun x hx => nums_lt x (of_slice hx)
  have bc := nums_bytesOf (l := (partsOf (nums file) (nums called)).code) fun x hx => nums_lt x (of_slice hx)
  rw [ha]
  -- the contract
  obtain ⟨defs, e, rd, T, -, V⟩ := read_is (b := bytesOf (partsOf (nums file) (nums called)).acc) arm (by rw [bt]; exact A.own)
  rw [bt] at rd T V
  -- the instructions
  have none_ : called.size = 0 → (partsOf (nums file) (nums called)).rel = [] := fun z => by
    rw [List.length_eq_zero_iff.mp (show (nums called).length = 0 by rw [nums_length]; exact z)]; exact no_relocs _
  have at_ : ∀ k, (objectOf file called).calledAt 0 k = ((callsIn (partsOf (nums file) (nums called)).rel).lookup k).bind fun i => ((objectOf file called).fns.map Prod.fst ++ (objectOf file called).needs)[i]? := fun k => by
    unfold Object.calledAt; rw [Nat.zero_add]; rfl
  obtain ⟨l, wr, codes⟩ : ∃ l : List (Nat × Instr), (∀ x ∈ l, ∃ n, Writes (table arm) arm ((objectOf file called).calledAt 0) (bytesOf (partsOf (nums file) (nums called)).code) x.1 x.2 n) ∧
      ∀ p : Program, p.code = l → ∃ at', Code ((partsOf (nums file) (nums called)).fn (nums called)) arm p at' (contractName called) := by
    have E : (partsOf (nums file) (nums called)).fn (nums called) = made (nums (bytesOf (partsOf (nums file) (nums called)).code)) (partsOf (nums file) (nums called)).rel (told (partsOf (nums file) (nums called)).acc) (toldOther (nums called)) (machine arm) := by
      unfold Parts.fn; rw [bc, hm]
    rw [E] at count ⊢
    refine code_is (by rw [← nums_length, bc]; exact few_ A) count (fun k h => ?_) (fun k h => ?_)
    · have z : called.size ≠ 0 := fun z => by obtain ⟨j, hj, -⟩ := h; rw [none_ z] at hj; exact absurd hj (Nat.not_lt_zero _)
      rw [at_, calls_some h]
      show ((objectOf file called).fns.map Prod.fst ++ (if called.size = 0 then none else some (contractName called)).toList)[1]? = _
      rw [ite_eq_right z]; rfl
    · rw [at_, calls_none h]; rfl
  refine ⟨l, wr, fun world place kept => ?_⟩
  obtain ⟨p, found, hp, fits⟩ := place _ (List.mem_singleton.mpr rfl)
  have kept := kept_of kept
  refine ⟨defs, _, p, rd, found, fits, ?_⟩
  clear rd found fits place
  obtain ⟨at', K⟩ := codes p hp
  have own : ((partsOf (nums file) (nums called)).fn (nums called)).own = fn_contract.read_contract words.clear (partsOf (nums file) (nums called)).acc := rfl
  have cal : ((partsOf (nums file) (nums called)).fn (nums called)).cal = toldOther (nums called) := rfl
  have none : called.size = 0 → ∀ pc, pc < ((partsOf (nums file) (nums called)).fn (nums called)).n → ((partsOf (nums file) (nums called)).fn (nums called)).op pc ≠ 23 := fun z => by
    rw [none_ z] at count; exact no_calls count
  rw [← own] at T V ⊢
  have other := A.other
  generalize (partsOf (nums file) (nums called)).fn (nums called) = E at *
  -- the function called
  have full : (∃ pc, pc < E.n ∧ E.op pc = 23) → ∃ q defs' e', Callee E arm world defs' (contractName called) q e' ∧ TraceOk world (asContract arm E.cal e') defs' q := fun ⟨pc, h1, h2⟩ => by
    have z : called.size ≠ 0 := fun z => none z pc h1 h2
    have z' : (nums called).length ≠ 0 := by rw [nums_length]; exact z
    obtain ⟨defs', e', rd', T', small', V'⟩ := read_is (b := called) arm (other z')
    rw [toldOther, ite_eq_right z'] at cal
    rw [show fn_contract.read_contract words.clear (nums called) = E.cal from cal.symm] at rd' T' small' V'
    obtain ⟨q, q1, q2, q3, q4, -⟩ := kept (contractName called) called (by unfold textsOf; rw [ite_eq_right z]; exact List.mem_singleton.mpr rfl) defs' _ rd'
    exact ⟨q, defs', e', ⟨q1, q2, T', V', q3, small'⟩, q4⟩
  refine ⟨meets k K T V fun h => ?_, ?_, fun _ h => by cases h⟩
  · obtain ⟨q, defs', e', h1, -⟩ := full h; exact ⟨q, defs', e', h1⟩
  · by_cases h : ∃ pc, pc < E.n ∧ E.op pc = 23
    · obtain ⟨q, defs', e', h1, h2⟩ := full h
      exact traces (q := q) (e' := e') (defs' := defs') k K T fun _ => ⟨h1, h2⟩
    · exact traces (q := p) (e' := .nil) (defs' := []) k K T fun h' => absurd h' h

/-! ## The input -/

theorem joined (a b : List Nat) : String.ofList (a.map Char.ofNat) ++ String.ofList (b.map Char.ofNat) = String.ofList ((a ++ b).map Char.ofNat) := by rw [List.map_append, String.ofList_append]
theorem low_append {a b : List Nat} (ha : ∀ c ∈ a, c < 128) (hb : ∀ c ∈ b, c < 128) : ∀ c ∈ a ++ b, c < 128 := fun c h => (List.mem_append.mp h).elim (ha c) (hb c)

/-- The bytes of a line with one name, and of one with two. -/
theorem line_one {a : List Nat} (ha : ∀ c ∈ a, c < 128) : nums (" ".intercalate [String.ofList (a.map Char.ofNat)] ++ "\n").toUTF8 = a ++ [10] := by
  have e : " ".intercalate [String.ofList (a.map Char.ofNat)] ++ "\n" = String.ofList ((a ++ [10]).map Char.ofNat) := joined a [10]
  rw [e]; exact ascii (low_append ha (by decide))
theorem line_two {a b : List Nat} (ha : ∀ c ∈ a, c < 128) (hb : ∀ c ∈ b, c < 128) : nums (" ".intercalate [String.ofList (a.map Char.ofNat), String.ofList (b.map Char.ofNat)] ++ "\n").toUTF8 = a ++ [32] ++ b ++ [10] := by
  have e : " ".intercalate [String.ofList (a.map Char.ofNat), String.ofList (b.map Char.ofNat)] ++ "\n" = String.ofList ((a ++ [32] ++ b ++ [10]).map Char.ofNat) := by
    rw [← joined, ← joined, ← joined]; rfl
  rw [e]; exact ascii (low_append (low_append (low_append ha (by decide)) hb) (by decide))

/-- What `1 00` says of what was read. It is a line, the texts of contracts, and an object. The object is the file that Ode writes for its parts: one function, and the names of those that it requires. The line has the hash of its contract and of each
contract that it requires, whose texts these are. `accord-verify-lean` can read its contract. Each instruction of `code` is by the tables what the bytes of the function say at that place. And with this code the function keeps its contract, wherever the
required ones are kept. (`code` may lack an instruction that is never run. Where it is run, `Meets` would not hold.) -/
def Verified (input : ByteArray) : Prop :=
  ∃ (o : Object) (texts : List ByteArray) (bytes : ByteArray) (code : List (Nat × Instr)),
    input = (" ".intercalate ((o.contract :: texts).map contractId) ++ "\n").toUTF8 ++ join texts ++ o.file ∧
    o.fns = [(contractName o.contract, bytes)] ∧ o.needs = texts.map contractName ∧
    (∀ x ∈ code, ∃ n, Writes (table o.arm) o.arm (o.calledAt 0) bytes x.1 x.2 n) ∧ Shown o.arm texts o.contract [(contractName o.contract, code)]

/-- **What `1 00` means.** -/
theorem one_object {input : ByteArray} (h : fn_verify.answer (nums input) = nums "1 00\n".toUTF8) : Verified input := by
  unfold Verified
  have slice : ∀ i j, (nums input).extract i j = nums (input.extract i j) := fun i j => (nums_extract input i j).symm
  have n52 : ∀ i, (fn_verify.copy52 (nums input) i).length = 52 := fun i => by unfold fn_verify.copy52; exact length_map _ _
  rcases answer_is (h.trans (by decide +kernel)) with ⟨whole, v⟩ | ⟨p, h1, h2, whole, named, v⟩
  · -- one name
    rw [slice, show ([] : List Nat) = nums .empty from rfl] at v
    rw [slice] at whole
    have A := accepts v
    obtain ⟨code, wr, shown⟩ := of_object A
    obtain ⟨name, low, -, -⟩ := names_are (n52 0) A
    refine ⟨objectOf (input.extract 53 (nums input).length) .empty, [], _, code, ?_, rfl, rfl, wr, shown⟩
    apply nums_inj
    rw [object_of (n52 0) A (has_stack A), nums_append, nums_append]
    show nums input = nums (" ".intercalate [contractId (bytesOf (partsOf (nums (input.extract 53 (nums input).length)) (nums .empty)).acc)] ++ "\n").toUTF8 ++ nums (join []) ++ _
    rw [name, line_one low]
    conv => lhs; rw [whole]
    show _ = _ ++ [10] ++ [] ++ _
    rw [List.append_nil]
  · -- two
    have size : (input.extract 106 p).size = p - 106 := by rw [← nums_length, ← slice, length_slice (by omega) (by omega)]
    have some_ : (input.extract 106 p).size ≠ 0 := by omega
    rw [slice, slice] at v whole
    have A := accepts v
    obtain ⟨code, wr, shown⟩ := of_object A
    obtain ⟨name, low, -, -⟩ := names_are (n52 0) A
    have small := fair_small (A.other (by rw [nums_length]; exact some_))
    rw [nums_length] at small
    rw [← size] at named
    obtain ⟨name', low'⟩ := name_is (b := input.extract 106 p) (by omega) (by rw [size]; omega) (fun i hi => by rw [Nat.zero_add, ← get_nums, ← slice, get_slice (by omega)]) (n52 53) named
    have texts : textsOf (input.extract 106 p) = [input.extract 106 p] := by unfold textsOf; exact ite_eq_right some_
    rw [texts] at shown
    refine ⟨objectOf (input.extract p (nums input).length) (input.extract 106 p), [input.extract 106 p], _, code, ?_, rfl, ?_, wr, shown⟩
    · apply nums_inj
      rw [object_of (n52 0) A (has_stack A), nums_append, nums_append]
      show nums input = nums (" ".intercalate [contractId (bytesOf (partsOf (nums (input.extract p (nums input).length)) (nums (input.extract 106 p))).acc), contractId (input.extract 106 p)] ++ "\n").toUTF8 ++ nums (join [input.extract 106 p]) ++ _
      rw [name, name', line_two low low', nums_join, List.flatMap_singleton]
      exact whole
    · rw [needs_are, texts]

/-! ## Objects that were accepted one by one -/

/-- `accord-verify-lean` says the same of an object that it accepts. -/
theorem by_lean_verifier {table : Ode.MachineTable} {id : String} {file : ByteArray} {texts : List ByteArray} {a : Ode.FnReader.Accepted} (h : Ode.FnReader.verifyObject table id file texts = .ok a) :
    Shown (table.rows.any fun r => r.name == "svc0") texts a.contract (a.fns.map fun f => (f.name, f.code)) := fun world place kept => by
  obtain ⟨o, defs, c, codes, f, _, arm, _, same, _, rd, _, _, inside, name_, all⟩ := Ode.SoundObject.verifyObject_sound h
  rw [arm] at kept ⊢
  rw [same]
  obtain ⟨p, found, fits, -, rest⟩ := all world (fun f hf => place (f.name, f.code) (List.mem_map.mpr ⟨f, hf, rfl⟩)) (kept_of kept)
  exact ⟨defs, c, p, rd, name_ ▸ found, fits, rest⟩

/-- Objects, the last one first: each requires only contracts of those before it. -/
inductive Delivered (arm : Bool) : (contracts : List ByteArray) → (fns : List (String × List (Nat × Instr))) → Prop
  | nothing : Delivered arm [] []
  | also {contracts fns texts contract own} (before : Delivered arm contracts fns) (shown : Shown arm texts contract own) (required : ∀ t ∈ texts, t ∈ contracts) : Delivered arm (contract :: contracts) (own ++ fns)

/-- **Objects add up.** Each was accepted by itself, by one verifier or the other. In every program that has their functions under their names, every one of the contracts is kept. -/
theorem add_up {arm : Bool} {contracts : List ByteArray} {fns : List (String × List (Nat × Instr))} (h : Delivered arm contracts fns) {world : List Program} (place : Placed world fns) : ∀ t ∈ contracts, IsKept world arm t := by
  induction h with
  | nothing => exact fun _ m => absurd m List.not_mem_nil
  | also _ shown required ih =>
    have before := ih fun f m => place f (List.mem_append_right _ m)
    intro t m
    rcases List.mem_cons.mp m with rfl | m
    · exact shown world (fun f m => place f (List.mem_append_left _ m)) fun t m => before t (required t m)
    · exact before t m

end OdeVerify
