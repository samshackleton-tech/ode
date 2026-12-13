import SessionProtocol

/-! Connect the two decoded callers to the open verdict, the external
order and the actual sequence of calls, before there are any bodies
for the three operations. -/
namespace SessionCaller
open Ode Ode.Arithmetic SessionOrder SessionMeaning SessionProtocol CallDiary

variable {arm : Bool} {d : Bodies} {w : List Program} {p : Program} {s t : State} {a b c : B}

/-- Exchanging the two stores exchanges the arguments to the feeds.
Keep every call instruction and relocation. -/
def crossed (arm : Bool) :=
  let off := if arm then 8 else 4
  let source := fun (pc : Nat) => if pc == off then (if arm then "x2" else "rdx")
                                else (if arm then "x1" else "rsi")
  (code arm).map fun (pc,i) =>
    if pc == off || pc == off + 4 then
      (pc, { i with bind := i.bind.map fun (k,v) => (k, if k == "S" then source pc else v) })
    else (pc,i)

private def other (arm : Bool) (d : Bodies) (f : Features) :=
  { ctx d arm f with code := crossed arm }

private def alternative (arm : Bool) :=
  schedule (Lin.var (ra arm)) (Lin.var 2) (Lin.var (rb arm))
    (response arm 1) (response arm 2) (response arm 3) (response arm 4)

theorem swapped : ∀ (arm : Bool) (d : Bodies) (f : Features),
    rows (other arm d f) (argRegs arm) (crossed arm).length (entrySym (other arm d f)) 0 =
      some (alternative arm, response arm 4) := by
  intro arm
  cases arm <;> kernel_refl

/-- No completed execution of the changed caller on distinct b and c
can honor the promised schedule. This is not an execution claim. -/
theorem separates {log : List (Turn Nat)} (service : Supplied w d arm)
    (body : p.code = crossed arm) (clear : (order arm).clear w [] s)
    (legal : (order arm).pre p s) (input : Inputs arm s a b c) (diff : b ≠ c)
    (observed : Records w p (argRegs arm) s.plain t log) :
    ∀ x y z, log ≠ schedule a.toNat b.toNat c.toNat x y z (t.reg 0) := by
  let k := other arm d []
  have answers : CalleesMeet w k := by
    intro n j h
    obtain ⟨q,find,fit,_,run,_⟩ := service n j h
    exact ⟨q,find,fit,run⟩
  have apart : (localGoal arm).clear w [] s := by cases arm <;> exact clear
  have pre := (ready false arm p s).mpr ((ready true arm p s).mp legal)
  have reg : Readable k (argRegs arm) := by
    intro n r h
    have nr : k.nreg = if arm then 32 else 16 := rfl
    rw [nr]
    have mem : r = ra arm ∨ r = rb arm := by unfold argRegs at h; split at h <;> simp_all
    rcases mem with rfl | rfl <;> cases arm <;> simp [ra, rb, CallKeeps, RSP, LINK]
  have load : Loaded [] s := by simp [Loaded]
  obtain ⟨_,δ,orig,seen,_⟩ := actual body answers reg (swapped arm d []) load apart pre observed
  have at2 : 2 < k.nreg := by change 2 < if arm then 32 else 16; cases arm <;> decide
  intro x y z eq
  have notSame := congrArg (fun l : List (Turn Nat) => (l[1]?.map (·.2.1[1]?))) (seen.symm.trans eq)
  have bad : c.toNat = b.toNat := by
    simpa [alternative, schedule, CallDiary.values, CallDiary.eval, orig 2 at2, input.2.2]
      using notSame
  exact diff (BitVec.eq_of_toNat_eq bad.symm)

/-- Substitute *only* bodies. The open verdict, the resulting service
and the caller's obligation all refer to the same decoded function. -/
def Claim (arm : Bool) (imports : List (String × Contract)) (fn : Fn)
    (defs : List Def) (wanted : Contract) :=
  ∀ d : Bodies, let ds := defs ++ (dictionary d).tail
    verdictFrom [] ds imports [fn] = none ∧
    ∀ (world : List Program) (R : B → B → Prop), Laws d R →
    (∀ n k, imports.lookup n = some k → Selected.Entry world [] ds n k) →
    (Linked world [fn] → Selected.Entry world [] defs fn.name wanted) ∧
    ∀ p : Program, p.code = fn.code → ∀ s, wanted.clear world [] s → wanted.pre p s →
    ∀ a b c, Inputs arm s a b c → ∀ t log, Records world p (argRegs arm) s.plain t log →
      ∃ x y z : B, R x a ∧ R y (a ^^^ b) ∧ R z (a ^^^ b ^^^ c) ∧
        log = schedule a.toNat b.toNat c.toNat x.toNat y.toNat z.toNat (t.reg 0) ∧
        t.reg 0 = (a ^^^ b ^^^ c).toNat

theorem freeze (arm : Bool) (f : Features) :
    Claim arm (promises arm) (client arm f) [goal] (order arm) := by
  intro d
  dsimp only
  rw [show [goal] ++ (dictionary d).tail = dictionary d from rfl]
  refine ⟨parametric d arm f, ?_⟩
  intro world R law supply
  refine ⟨fun linked => commission ⟨R, law⟩ supply linked, ?_⟩
  intro p body s clear legal a b c args t log record
  exact (protocol law supply body clear legal args record f).2

open HelperDelivery (confirm)
open Substitution (exportsOf)

private def report (arm : Bool) (deps : List Fn) (fn : Fn) (wanted : Contract) (defs : List Def)
    (_ : Claim arm (exportsOf deps []) fn defs wanted) : String :=
  s!"{fn.name} {fn.code.length} instructions, {deps.length} declarations, {fn.proof.length} items"

private def decl (f : Features) (a : Fn) : Bool :=
  decide (a = {name := a.name, contract := a.contract, features := f})

private def inspect (arm : Bool) (tab : MachineTable) (root label symbol : String) : IO String := do
  let stem := root ++ "/" ++ label
  let j ← IO.ofExcept (← Job.readPair tab (stem ++ ".statement") (stem ++ ".proof"))
  IO.ofExcept (j.checkSections (some "client"))
  unless j.pieces.isEmpty && j.defs.isEmpty && j.sections.size == 1 do
    throw (IO.userError "extra material")
  let [a,b,c,fn] := j.fns | throw (IO.userError "missing declaration")
  let deps := [a,b,c]
  unless deps.all (decl tab.features) do throw (IO.userError "not just declarations")
  let same := (← confirm (exportsOf deps [] = promises arm) "different promises").down
  let chosen ← IO.ofExcept (← Job.readFile tab false {} (root ++ "/order.statement"))
  let chosen ← IO.ofExcept chosen.finishChecked
  let [g] := chosen.fns | throw (IO.userError "expected one order")
  unless chosen.pieces.isEmpty && g.name == symbol && decl tab.features g do
    throw (IO.userError "different order")
  let outside := (← confirm (g.contract = order arm) "different contract").down
  let defs := (← confirm (chosen.defs = [goal]) "different formula").down
  let exactFn := (← confirm (fn = client arm tab.features) "different caller").down
  pure (report arm deps fn g.contract chosen.defs (by
    rw [same, exactFn, defs, outside]
    exact freeze arm tab.features))

private def controls : List (String × String) :=
  [("swap", "different caller"), ("route01", "different caller"),
   ("route02", "different caller"), ("route03", "different caller"),
   ("route13", "different caller"), ("route23", "different caller"),
   ("drop-start", "missing declaration"), ("drop-feed", "missing declaration"),
   ("drop-readout", "missing declaration"), ("permute", "different promises"),
   ("budget", "different promises"), ("compose", "different caller"),
   ("extra", "different caller"), ("duplicate", "refused: duplicate `for client`"),
   ("missing", "refused: no proof section `for client`"),
   ("wrong", "refused: no proof section `for client`")]

def replay (args : List String) : IO Unit := do
  let [dir,symbol] := args | throw (IO.userError "expected DIRECTORY SYMBOL")
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"), (true,"arm64","../arm64/arm64.tab")] do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let root := dir ++ "/" ++ arch
    let check := fun label => inspect arm tab root label symbol
    let original ← check "client"
    IO.println s!"{arch} {original}"
    for (label,why) in controls do
      let outcome ← try check label catch e => pure e.toString
      unless outcome == why do throw (IO.userError s!"{label}: {outcome}, expected {why}")
      IO.println s!"{arch} {label}: {why}"
    let swap ← IO.ofExcept (← Job.readPair tab (root ++ "/swap.statement") (root ++ "/swap.proof"))
    let [_,_,_,changed] := swap.fns | throw (IO.userError "different control")
    unless decide (changed = { client arm tab.features with code := crossed arm }) do
      throw (IO.userError "missed the exchange of b and c")
    unless (← check "crlf") == original && (← check "client") == original do
      throw (IO.userError "repeat differs")
    IO.println s!"{arch} exact exchanged caller, same records after CRLF and repeat"

end SessionCaller

#print axioms SessionCaller.freeze
#print axioms SessionCaller.swapped
#print axioms SessionCaller.separates
