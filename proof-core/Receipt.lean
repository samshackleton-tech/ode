import SoundProgram
/-!
# What an answer of `odeverify` says to somebody who has understood the contract

`shown` says that the code in a file keeps the contract in it. What that means is for the reader of the contract to find out: he proves what its
equations come to (`means` below). Whether a file has this contract can be seen in its text alone, with no look at its code or its proof
(`Object.glance`). A receipt is both together. For every file it gives a theorem or says why there is none, and the theorem says what the answer `shown`
comes to for this file.
-/
namespace Ode

deriving instance DecidableEq for Kind
deriving instance DecidableEq for Ensure
deriving instance DecidableEq for EnsureW
deriving instance DecidableEq for StackBits
deriving instance DecidableEq for Contract
deriving instance DecidableEq for Def
deriving instance DecidableEq for ExecSpec

namespace Receipt

open FnRead SoundFn SoundObject SoundProgram

/-! ## Programs -/

/-- The program in a file, as the system loads it, does this with every input that its contract allows: `Says input code io` where it has ended with
the exit status `code`, and has written, or met an error, as `io` says. -/
def Program (table : MachineTable) (file : ByteArray) (spec : ExecSpec) (Says : List Byte → Nat → IoState → Prop) : Prop :=
  ∃ (o : Object) (codes : List Code) (p : Ode.Program), o.file = file ∧ CodesOf table o codes ∧ p ∈ loaded o codes ∧ p.name = "_start" ∧
    ∀ (input : List Byte) (s : State), (∀ m, spec.maxStdin = some m → input.length ≤ m) → ExecClear (loaded o codes) [] spec.stack s → ExecEntry spec.stack p s →
      RunsExec (loaded o codes) [] spec.arm64 (execPerm spec.stack [] s) p (Says input) s { stdin := input, stdout := [], failed := false }

/-- **What `shown` says of a program**, `defs` and `spec` being what the text of its contract says. -/
theorem of_program {file text : ByteArray} {arm : Bool} (look : Object.glance file = (arm, text)) {defs : List Def} {spec : ExecSpec}
    (read : ExecRead.parseExecOcl arm text = .ok (defs, spec)) {Says : List Byte → Nat → IoState → Prop}
    (means : ∀ input code io, (∀ m, spec.maxStdin = some m → input.length ≤ m) → ExecPost spec defs input code io → Says input code io)
    {table : MachineTable} {id : String} {a : ExecReader.Accepted}
    (accepted : ExecReader.verifyFile table id file [] = .ok a) : Blake3.contractId text = id ∧ Program table file spec Says := by
  obtain ⟨o, defs', spec', codes, same, _, made, look', read', code, alone⟩ := program_sound accepted
  cases look.symm.trans look'
  cases read.symm.trans read'
  obtain ⟨p, inside, name, meets⟩ := alone rfl
  exact ⟨made, o, codes, p, same, code, inside, name, fun input s most clear enter =>
    RunsExec.weaken (means input · · most) (meets input s most (fun _ _ m => by simp at m) clear enter)⟩

/-- The program writes `f` of its input: it reads all of it, writes this and ends with the status 0; or it ends with another status, after an error of the
system. -/
def Writes (f : List Nat → List Nat) (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  if io.failed then 1 ≤ code ∧ code < 256 else code = 0 ∧ io.stdin = [] ∧ io.stdout.map (·.val) = f (input.map (·.val))

/-- For somebody who has shown that what the contract says of the output is `f` of the input. -/
theorem writes {spec : ExecSpec} {defs : List Def} {input : List Byte} {code : Nat} {io : IoState} {f : List Nat → List Nat}
    (is : ∀ {out}, (∀ b ∈ input.map (·.val), b < 256) → Value defs [("stdin", .bytes (input.map (·.val)))] spec.outExpr (.bytes out) → out = f (input.map (·.val)))
    (post : ExecPost spec defs input code io) : Writes f input code io := by
  unfold ExecPost at post
  unfold Writes
  split
  · rwa [ite_eq_left ‹_›] at post
  · rw [ite_eq_right ‹_›] at post
    obtain ⟨ended, read, out, value, wrote⟩ := post
    refine ⟨ended, read, wrote.trans (is (fun b there => ?_) value)⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp there
    exact b.isLt

/-- The expressions that an expression is made of. -/
def parts : SExpr → List SExpr
  | .num _ | .name _ | .nil => []
  | .call _ a | .list a | .record _ a | .field a _ => [a]
  | .bin _ a b | .index a b | .cons a b | .letx _ a b | .withx a b => [a, b]
  | .ifx a b c | .each a _ b c | .slice a b c => [a, b, c]

/-- Which name of theirs stands where I have one of mine: found by reading two expressions side by side, and then the definitions that both use.
Nothing relies on it. What the definitions say is compared (`Assumed.same`). -/
partial def names (mine theirs : List Def) : List (SExpr × SExpr) → List (String × String) → List (String × String)
  | [], found => found
  | (e, e') :: more, found =>
    let more := (parts e).zip (parts e') ++ more
    match e, e' with
    | .call f _, .call f' _ =>
      if native f || (found.lookup f).isSome then names mine theirs more found
      else match findDef mine f, findDef theirs f' with
        | some d, some d' => names mine theirs ((d.body, d'.body) :: more) ((f, f') :: found)
        | _, _ => names mine theirs more ((f, f') :: found)
    | _, _ => names mine theirs more found

/-- What is proved of definitions with names of one's own holds for the contract, which has others. -/
theorem post_mine {r : String → String} {mine theirs : List Def} (known : Assumed.same r theirs mine = true) (spec : ExecSpec)
    (closed : ExecVerify.closedDefs mine spec.outExpr = true) {input : List Byte} {code : Nat} {io : IoState}
    (post : ExecPost { spec with outExpr := spec.outExpr.rename r } theirs input code io) : ExecPost spec mine input code io := by
  unfold ExecVerify.closedDefs at closed
  simp only [Bool.and_eq_true] at closed
  unfold ExecPost at post ⊢
  split
  · rwa [ite_eq_left ‹_›] at post
  · rw [ite_eq_right ‹_›] at post
    obtain ⟨ended, read, out, value, wrote⟩ := post
    exact ⟨ended, read, out, (SoundAssumed.value_rename known closed.2 closed.1 _ _).mp value, wrote⟩

/-- The receipt for programs with this contract: `order` for each processor and the definitions `mine`, by whatever names the contract has for them. -/
def program (order : Bool → ExecSpec) (mine : List Def) (Says : List Byte → Nat → IoState → Prop)
    (means : ∀ {arm input code io}, (∀ m, (order arm).maxStdin = some m → input.length ≤ m) → ExecPost (order arm) mine input code io → Says input code io)
    (file : ByteArray) :
    Except String (PLift (∀ {table id a}, ExecReader.verifyFile table id file [] = .ok a → Program table file (order (Object.glance file).1) Says)) :=
  match look : Object.glance file with
  | (arm, text) =>
    match read : ExecRead.parseExecOcl arm text with
    | .error why => .error why
    | .ok (theirs, spec) =>
      let found := names mine theirs [((order arm).outExpr, spec.outExpr)] []
      let r := fun f => (found.lookup f).getD f
      if known : Assumed.same r theirs mine = true ∧ ExecVerify.closedDefs mine (order arm).outExpr = true then
        if same : spec = { order arm with outExpr := (order arm).outExpr.rename r } then
          .ok ⟨fun {_ _ _} accepted => (of_program (spec := { order arm with outExpr := (order arm).outExpr.rename r }) look (same ▸ read)
            (fun _ _ _ most post => means most (post_mine known.1 (order arm) known.2 post)) accepted).2⟩
        else .error "another order"
      else .error "other equations"

/-! ## Functions -/

/-- The function in a file, in every program that has it, does this where its contract allows the call: `Says s s'` when it was called in the state `s`
and has returned in `s'`. What its trace and its result may depend on is as its contract says. -/
def Function (table : MachineTable) (file : ByteArray) (name : String) (c : Contract) (defs : List Def) (Says : State → State → Prop) : Prop :=
  ∃ (o : Object) (codes : List Code) (fns : List Fn), o.file = file ∧ CodesOf table o codes ∧
    fns.map (fun f => (f.name, f.code)) = named name ((o.fns.map Prod.fst).zip codes) ∧
    ∀ world : List Ode.Program, Linked world fns → ∃ p, findProgram world name = some p ∧ p.fits ∧ TraceOk world [] c defs p ∧
      (∀ others, c.resultHidden = some others → TraceOk world [] (c.forResult others) defs p) ∧ ∀ s, c.clear world [] s → c.pre p s → RunsPlain world (c.perm [] s) p (Says s) s

/-- **What `shown` says of a function**, `defs` and `c` being what the text of its contract says. -/
theorem of_function {file text : ByteArray} {arm : Bool} (look : Object.glance file = (arm, text)) {defs : List Def} {c : Contract}
    (read : readFunction arm text = .ok (defs, c)) {Says : State → State → Prop} (means : ∀ p s s', c.pre p s → c.post defs s s' → Says s s')
    {table : MachineTable} {id : String} {a : FnReader.Accepted} (accepted : FnReader.verifyObject table id file [] = .ok a) :
    Blake3.contractId text = id ∧ Function table file (Blake3.contractName text) c defs Says := by
  obtain ⟨o, defs', c', codes, f, same, _, made, _, look', read', code, which, _, name, all⟩ := verifyObject_sound accepted
  cases look.symm.trans look'
  cases read.symm.trans read'
  refine ⟨made, o, codes, a.fns, same, code, which, fun world place => ?_⟩
  obtain ⟨p, at_, fits, _, meets, trace, result⟩ := all world place fun _ _ m => by simp [FnReader.byName] at m
  exact ⟨p, name ▸ at_, fits, trace, result, fun s clear pre =>
    RunsPlain.weaken (meets s (fun _ _ m => by simp at m) clear pre) fun s' post => means p s s' pre post⟩

/-- The receipt for functions with this contract. -/
def function (order : Bool → Contract) (shape : List Def → Bool) (Says : Bool → State → State → Prop)
    (means : ∀ {arm defs p s s'}, shape defs = true → (order arm).pre p s → (order arm).post defs s s' → Says arm s s') (file : ByteArray) :
    Except String (PLift (∀ {table id a}, FnReader.verifyObject table id file [] = .ok a →
      ∃ defs, Function table file (Blake3.contractName (Object.glance file).2) (order (Object.glance file).1) defs (Says (Object.glance file).1))) :=
  match look : Object.glance file with
  | (arm, text) =>
    match read : readFunction arm text with
    | .error why => .error why
    | .ok (defs, c) =>
      if known : shape defs = true then
        if same : c = order arm then .ok ⟨fun accepted => ⟨defs, (of_function look (same ▸ read) (fun _ _ _ => means known) accepted).2⟩⟩
        else .error "another order"
      else .error "other equations"

/-! ## The end of a Lean file with receipts -/

/-- A receipt with its name. -/
structure Named where
  name : String
  Means : ByteArray → Prop
  of : (file : ByteArray) → Except String (PLift (Means file))

/-- Says of each file which receipts have a theorem for it, and why the others have none. -/
def answer (receipts : List Named) (files : List String) : IO UInt32 := do
  let mut all := !files.isEmpty
  for f in files do
    let file ← IO.FS.readBinFile f
    let mut one := false
    for r in receipts do
      match r.of file with
      | .ok _ => IO.println s!"{f}: {r.name}: this contract"; one := true
      | .error why => IO.println s!"{f}: {r.name}: {why}"
    all := all && one
  return if all then 0 else 1

/-- `receipts A, B` is the last line of a file in which `A` and `B` are receipts: it prints the axioms that each of them rests on, and makes the program that
says of files which of them holds. -/
macro "receipts " names:ident,+ : command => do
  let named ← names.getElems.mapM fun (n : Lean.Ident) => `({ name := $(Lean.quote (toString n.getId)), Means := _, of := $n })
  let axioms ← names.getElems.mapM fun (n : Lean.Ident) => `(command| #print axioms $n)
  let program ← `(command| def $(Lean.mkIdent `main) := Ode.Receipt.answer [$named,*])
  return ⟨Lean.mkNullNode (#[program.raw] ++ axioms.map (·.raw))⟩

end Receipt

end Ode
