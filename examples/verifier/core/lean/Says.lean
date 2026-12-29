import Program
/-!
# What is proved

The theorems of this folder, and before each what the words in it mean: first every definition that is not of `proof-core/`, spelled out. `test_lean.py` has Lean verify this page.
-/

open OdeVerify Ode Blake3 FnReader SoundObject

/-! ## One object -/

example (b : ByteArray) : nums b = b.data.toList.map UInt8.toNat := rfl
example (arm : Bool) : table arm = if arm then arm64 else x86 := rfl

example (world : List Program) (arm : Bool) (text : ByteArray) :
    IsKept world arm text = ∃ defs c p, FnRead.readFunction arm text = .ok (defs, c) ∧ findProgram world (contractName text) = some p ∧ p.fits ∧
      Meets world c defs p ∧ TraceOk world c defs p ∧ ∀ others, c.resultHidden = some others → TraceOk world (c.forResult others) defs p := rfl

example (world : List Program) (fns : List (String × List (Nat × Instr))) :
    Placed world fns = ∀ f ∈ fns, ∃ p, findProgram world f.1 = some p ∧ p.code = f.2 ∧ p.fits := rfl

example (arm : Bool) (texts : List ByteArray) (contract : ByteArray) (fns : List (String × List (Nat × Instr))) :
    Shown arm texts contract fns = ∀ world : List Program, Placed world fns → (∀ t ∈ texts, IsKept world arm t) → IsKept world arm contract := rfl

example (input : ByteArray) :
    Verified input = ∃ (o : Object) (texts : List ByteArray) (bytes : ByteArray) (code : List (Nat × Instr)),
      input = (" ".intercalate ((o.contract :: texts).map contractId) ++ "\n").toUTF8 ++ Object.join texts ++ o.file ∧
      o.fns = [(contractName o.contract, bytes)] ∧ o.needs = texts.map contractName ∧
      (∀ x ∈ code, ∃ n, Writes (table o.arm) o.arm (o.calledAt 0) bytes x.1 x.2 n) ∧ Shown o.arm texts o.contract [(contractName o.contract, code)] := rfl

example : ∀ {input : ByteArray}, fn_verify.answer (nums input) = nums "1 00\n".toUTF8 → Verified input := one_object

example : ∀ {table : MachineTable} {id : String} {file : ByteArray} {texts : List ByteArray} {a : Accepted}, verifyObject table id file texts = .ok a →
    Shown (table.rows.any fun r => r.name == "svc0") texts a.contract (a.fns.map fun f => (f.name, f.code)) := by_lean_verifier

/-! ## Objects that were accepted one by one -/

example (arm : Bool) : Delivered arm [] [] := .nothing
example (arm : Bool) (contracts texts : List ByteArray) (contract : ByteArray) (fns own : List (String × List (Nat × Instr))) :
    Delivered arm contracts fns → Shown arm texts contract own → (∀ t ∈ texts, t ∈ contracts) → Delivered arm (contract :: contracts) (own ++ fns) := .also

example : ∀ {arm : Bool} {contracts : List ByteArray} {fns : List (String × List (Nat × Instr))}, Delivered arm contracts fns →
    ∀ {world : List Program}, Placed world fns → ∀ t ∈ contracts, IsKept world arm t := OdeVerify.add_up

/-! ## The program, from the file it is in -/

example (l : List Nat) : bytesOf l = ⟨(l.map UInt8.ofNat).toArray⟩ := rfl

example (input : List Byte) (code : Nat) (io : IoState) :
    Answers input code io = if io.failed then 1 ≤ code ∧ code < 256
      else code = 0 ∧ io.stdin = [] ∧ (io.stdout.map (·.val) = nums "1 00\n".toUTF8 → Verified (bytesOf (input.map (·.val)))) := rfl

example (arm : Bool) : order arm = { arm64 := arm, stack := 1118208, maxStdin := some 1048576, outExpr := .call "f252" (.cons (.name "stdin") .nil), needs := [] } := rfl

example (file : ByteArray) : Except String (PLift (∀ {table id a}, ExecReader.verifyFile table id file [] = .ok a →
    Receipt.Program table file (order (Object.glance file).1) Answers)) := receive file

#print axioms one_object
#print axioms by_lean_verifier
#print axioms OdeVerify.add_up
#print axioms receive
