import SessionLink

/-! The entry comes first in memory but last in verification order.
Use one program world for all three questions. -/
namespace SessionImage
open Ode SessionOrder SessionMeaning SessionOffer SessionLink
open Reduction (Slot imageAt placedOK placed_link)

def physical (job : Job) := { job with fns := job.fns.drop 4 ++ job.fns.take 4 }

def slots (arm start readout : Bool) : List Slot :=
  let size := fun flip : Bool => if flip then (if arm then 12 else 10) else 4
  [⟨symbol, 0, if arm then 4 else 5⟩, ⟨"start", 16, size start⟩,
   ⟨"feed", 32, if arm then 8 else 7⟩, ⟨"readout", 48, size readout⟩,
   ⟨"client", 64, if arm then 52 else 56⟩]

def image (job : Job) (arm i k : Bool) := imageAt (physical job) (slots arm i k)

/-- i, j, k select start, feed and readout. The last choice m selects
the object that supplies the jump and mathematical definitions. -/
structure Result (w : List Program) (job : Job) (arm i j k m : Bool) (f : Features) : Prop where
  link : Linked w job.fns
  verdict : verdictAll job.pieces job.defs job.fns = none ↔ i = m ∧ k = m
  selection : ∀ pick, Linked w (group arm pick pick pick f) ↔ i = pick ∧ j = pick ∧ k = pick
  execution : ∃ p, findProgram w symbol = some p ∧
    (Meets w [] (order arm) [goal] p ↔ i = k) ∧
    (∃ t, Run w arm p 0 0 0 t ∧ t.reg 0 = (if i = k then 0 else 255)) ∧
    (i = k → Delivers w arm i j f p)

/-- No verdict premise. Compare every decoded field to the proved
family and put the functions in the observed slots. -/
theorem classify {job : Job} {arm i j k m : Bool} {f : Features}
    (empty : job.pieces = []) (terms : job.defs = defs m m m)
    (code : job.fns = group arm i j k f)
    (fits : placedOK (physical job) (slots arm i k) = true) :
    Result (image job arm i k) job arm i j k m f := by
  let w := image job arm i k
  have actual : Linked w job.fns := by
    intro fn member
    apply placed_link fits fn
    rw [← List.take_append_drop 4 job.fns] at member
    exact List.mem_append.mpr (List.mem_append.mp member).symm
  have high : HelperDelivery.High w := HelperDelivery.above _ _
  have link : Linked w (group arm i j k f) := by rw [← code]; exact actual
  refine ⟨actual, ?_, chosen link, ?_⟩
  · rw [empty, terms, code, acceptance]; simp
  · obtain ⟨p,find,_,_⟩ := (components link).2.2 _ (List.mem_singleton_self _)
    change findProgram w symbol = some p at find
    refine ⟨p,find,behavior high link find,zeroRun high link find,?_⟩
    rintro rfl; exact release high link find

variable {job : Job} {arm i j k m : Bool} {f : Features} {w : List Program}

theorem reference {p : Program} {t : State} (result : Result w job arm i j k m f)
    (find : findProgram w symbol = some p) (ok : i = k) (run : Run w arm p 0 0 0 t) :
    ∀ a b c u, Run w arm p a b c u → u.trace = t.trace := by
  obtain ⟨q,found,_,_,works⟩ := result.execution
  rw [find] at found
  cases found
  obtain ⟨_,_,_,_,all⟩ := works ok
  intro a b c u h
  exact ((all a b c).2 u h).1.trans ((all 0 0 0).2 t run).1.symm

private def events {p : Program} (label : String) (t : State)
    (_ : ∀ a b c u, Run w arm p a b c u → u.trace = t.trace) : IO Unit := do
  let steps := t.trace.map fun (x,n) => s!"{x}:{n}"
  IO.println s!"events {label} {String.intercalate " " steps}"

/-- Compare executable observations with the three proved criteria.
This replay is not a premise of the classification. -/
private def report (label : String) (result : Result w job arm i j k m f) : IO Unit := do
  let ok := (verdictAll job.pieces job.defs job.fns).isNone
  let chosen := Reduction.binds w (group arm m m m f)
  unless ok == (i == m && k == m) && chosen == (i == m && j == m && k == m) do
    throw (IO.userError "decision or choice differs")
  let [_,update,_,_,_] := job.fns | throw (IO.userError "expected five routines")
  let count := (job.fns.map (·.code.length)).sum + update.code.length
  match atEntry : findProgram w symbol with
  | none => throw (IO.userError "missing entry")
  | some p =>
    let initial ← HelperDelivery.sample w p (entry arm p 0 0 0) count
    let got := initial.state.reg 0
    unless got == (if i == k then 0 else 255) do throw (IO.userError "wrong model result")
    IO.println s!"{label} verdict {ok} selected {chosen} zero {got} steps {count}"
    if h : i = k then
      events (w := w) (arm := arm) (p := p) label initial.state
        (reference result atEntry h initial.proof)

private def bit (x : Bool) := if x then "1" else "0"

private def trial (dir arch : String) (table : MachineTable) (arm i j k m : Bool) : IO Unit := do
  let label := bit i ++ bit j ++ bit k ++ bit m
  let base := dir ++ "/" ++ arch ++ "/" ++ label
  let job ← HelperDelivery.readJob table base ".statement" ".proof" none
  let f := table.features
  let empty := (← HelperDelivery.confirm (job.pieces.isEmpty = true) "expected no data").down
  let math := (← HelperDelivery.confirm (job.defs = defs m m m) "different definitions").down
  let exactFns := (← HelperDelivery.confirm (job.fns = group arm i j k f) "different routines").down
  let placed := (← HelperDelivery.confirm (placedOK (physical job) (slots arm i k) = true)
    "placement differs").down
  report (arch ++ " " ++ label) (classify (List.isEmpty_iff.mp empty) math exactFns placed)

private def machines := [(false,"x86_64","../core/x86.tab"), (true,"arm64","../arm64/arm64.tab")]

/-- Repeat the same checks on one chosen object without the matrix or
any of the input objects. Both modes consume the same decoded jobs. -/
def replay (args : List String) : IO Unit := do
  match args with
  | [dir,arch,variant] =>
    let some (arm,_,path) := machines.find? (fun m => m.2.1 == arch)
      | throw (IO.userError "expected x86_64 or arm64")
    unless variant == "direct" || variant == "flip" do throw (IO.userError "expected direct or flip")
    let m := variant == "flip"
    let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
    trial dir arch table arm m m m m
  | [dir] =>
    let bits := [false,true]
    for (arm,arch,path) in machines do
      let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
      for i in bits do
        for j in bits do
          for k in bits do
            for m in bits do trial dir arch table arm i j k m
  | _ => throw (IO.userError "expected DIRECTORY or DIRECTORY ARCH CHOICE")

end SessionImage

#print axioms SessionImage.classify
#print axioms SessionImage.reference
