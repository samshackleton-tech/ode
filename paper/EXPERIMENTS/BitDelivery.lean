import BitClient

/-! Each leaf arrives with its own verdict. Neither supplier is a premise
of the other. The separate argument below uses one linked world for both
leaves and the frozen client. -/
namespace BitDelivery
open Ode BitClient
open HelperDelivery (start High Execution above confirm readJob sample)
open Reduction (Slot imageAt placedOK placed_link)

variable {o : Order} {l r b f : Fn} {w : List Program} {p : Program} {j : Job}
  {arm : Bool} {plan : List Slot} {name : String} {c : Contract} {n : Nat} {t u : State}

structure Leaf (name : String) (c : Contract) (f : Fn) : Prop where
  id : f.name = name
  claim : f.contract = c
  verdict : verdictAll [] [] [f] = none

theorem Leaf.provides (leaf : Leaf name c f) (link : Linked w [f]) :
    Selected.Entry w [] [] name c := by
  rw [← leaf.id, ← leaf.claim]
  exact Selected.provide (done := []) (fun _ _ h => by simp [List.lookup] at h)
    link leaf.verdict (List.mem_singleton_self _) (Selected.same _ _)

/-- Compare whole functions, including call targets and proof items. -/
def matchesFiles (j : Job) (l r b : Fn) :=
  j.pieces.isEmpty && j.defs.isEmpty && decide (j.fns = [l,r,b])

/-- Physical order starts with the caller. Verification ends with it. -/
def physical (j : Job) (l r b : Fn) : Job := { j with fns := [b,l,r] }

structure Bound (o : Order) (w : List Program) (p : Program) (b : Fn) (j : Job) : Prop where
  high : High w
  link : Linked w j.fns
  found : findProgram w o.name = some p
  code : p.code = b.code
  fit : p.fits
  close : fits o.s o.r = true → Service w o.arm p

/-- Discharge both promises of the caller. No verdict on a list of two
or three functions occurs among the premises of this theorem. -/
theorem bind (first : Leaf o.first (emit o.arm o.s) l) (second : Leaf o.second (read o.arm o.r) r)
    (caller : Trial o b) (same : matchesFiles j l r b = true)
    (placed : placedOK (physical j l r b) plan = true)
    (hit : findProgram (imageAt (physical j l r b) plan) o.name = some p) :
    Bound o (imageAt (physical j l r b) plan) p b j := by
  let world := imageAt (physical j l r b) plan
  have whole : Linked world [b,l,r] := placed_link placed
  have single (f : Fn) (h : f ∈ [b,l,r]) : Linked world [f] := by
    intro g mem
    cases List.mem_singleton.mp mem
    exact whole _ h
  have client := single b (by simp)
  have left := first.provides (single l (by simp))
  have right := second.provides (single r (by simp))
  obtain ⟨q, found, code, fit⟩ := client _ (List.mem_singleton_self _)
  rw [caller.name, hit] at found
  cases found
  refine ⟨above _ _, ?_, hit, code, fit, ?_⟩
  · have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp same).2
    rw [eq]
    intro g m
    apply whole
    simpa only [List.mem_cons, or_left_comm, or_assoc, or_comm] using m
  · intro good
    obtain ⟨u, hu, _, service⟩ := conditional caller ((agreement _ _).mpr good) client left right
    rw [hit] at hu
    cases hu
    exact service

/-- At this name, in this world and with empty lists of data and
definitions, could *any* complete list of functions carry a proof? -/
def Possible (w : List Program) (arm : Bool) (name : String) : Prop :=
  ∃ fs, Linked w fs ∧ verdictAll [] [] fs = none ∧
    ∃ f ∈ fs, f.name = name ∧ f.contract = echo arm

theorem possible_meets (found : findProgram w name = some p) (possible : Possible w arm name) :
    Meets w [] (echo arm) [] p := by
  obtain ⟨fs, link, ok, g, mem, target, same⟩ := possible
  obtain ⟨q, selected, correct⟩ := verify_all_sound w [] [] fs link ok g mem
  rw [target, found] at selected
  cases selected
  rwa [same] at correct

/-- One legal counterexample also rules out a different proof, different
annotations and a different order or choice of helpers in the same world. -/
theorem excludes (found : findProgram w name = some p) (high : High w) (fit : p.fits)
    (small : n < 2) (run : Execution w arm p n t) (bad : t.reg 0 ≠ n) :
    ¬Meets w [] (echo arm) [] p ∧ ¬Possible w arm name := by
  have no := wrong high fit small run bad
  exact ⟨no, fun h => no (possible_meets found h)⟩

/-- Compare both model returns with the mathematics of the commissions. -/
abbrev Observed (o : Order) (t u : State) : Prop :=
  t.reg 0 = (receive o.r (send o.s false)).toNat ∧
  u.reg 0 = (receive o.r (send o.s true)).toNat

private theorem criterion (seen : Observed o t u) :
    t.reg 0 = 0 ∧ u.reg 0 = 1 ↔ fits o.s o.r = true := by
  rw [seen.1, seen.2]
  cases o.s <;> cases o.r <;> decide

/-- This equivalence does not use a combined verdict. For the reverse
direction use the two independently verified leaves, not sampled results. -/
theorem correct (bound : Bound o w p b j) (zero : Execution w o.arm p 0 t)
    (one : Execution w o.arm p 1 u) (seen : Observed o t u) :
    Meets w [] (echo o.arm) [] p ↔ fits o.s o.r = true := by
  refine ⟨fun ok => (criterion seen).mp ?_, fun good => (bound.close good).meets⟩
  have legal := fun n => domain (n := n) (arm := o.arm) bound.high bound.fit
  exact ⟨(answer (arm := o.arm) ok ((legal 0).mpr (by decide)) zero).1,
    (answer (arm := o.arm) ok ((legal 1).mpr (by decide)) one).1⟩

/-- For the additional file result, check the two suppliers as a prefix.
Use the frozen client verdict and the cut theorem, not another search. -/
theorem evidence (first : Leaf o.first (emit o.arm o.s) l) (second : Leaf o.second (read o.arm o.r) r)
    (caller : Trial o b) (same : matchesFiles j l r b = true) (bound : Bound o w p b j)
    (prefixOK : verdictAll [] [] [l,r] = none)
    (meaning : Meets w [] (echo o.arm) [] p ↔ fits o.s o.r = true) :
    (verdictAll j.pieces j.defs j.fns = none ↔ fits o.s o.r = true) ∧
    (Possible w o.arm o.name ↔ fits o.s o.r = true) := by
  simp only [matchesFiles, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at same
  obtain ⟨⟨pieces, defs⟩, fs⟩ := same
  have order : Substitution.exportsOf [l,r] [] = o.imports := by
    change [(r.name,r.contract), (l.name,l.contract)] = _
    rw [first.id, first.claim, second.id, second.claim]
    rfl
  have full : verdictAll [] [] j.fns = none ↔ fits o.s o.r = true := by
    rw [fs]
    change verdictFrom [] [] [] ([l,r] ++ [b]) = none ↔ _
    unfold verdictAll at prefixOK
    rw [Substitution.cut, order, and_iff_right prefixOK]
    exact caller.verdict
  rw [pieces, defs]
  exact ⟨full, fun poss => meaning.mp (possible_meets bound.found poss),
    fun good => ⟨j.fns, bound.link, full.mpr good, b, by simp [fs], caller.name, caller.spec⟩⟩

/-- In the selected entry family the inputs are exactly the two bits.
The ordered trace at zero applies to every run of either input. -/
def Behavior (w : List Program) (arm : Bool) (p : Program) (events : List (Nat × Nat)) :=
  ∀ n, (Legal w arm p n ↔ n < 2) ∧ (n < 2 → (∃ v, Execution w arm p n v) ∧
    ∀ v, Execution w arm p n v → Answer n v ∧ v.trace = events)

theorem serves (bound : Bound o w p b j) (good : fits o.s o.r = true)
    (ref : Execution w o.arm p 0 t) : Behavior w o.arm p t.trace := by
  have service := bound.close good
  intro n
  refine ⟨domain bound.high bound.fit, fun hn => ?_⟩
  obtain ⟨v, ran, _⟩ := (returns service bound.high).mpr hn
  exact ⟨⟨v, ran⟩, fun _ run => common service bound.high ref hn run⟩

/-! File replay. The leaf jobs and the assembled job are read separately.
The expected slot sizes refer to this experiment, not to an interface. -/

private def leaf (table : MachineTable) (dir name : String) (c : Contract) :
    IO { f : Fn // Leaf name c f } := do
  let job ← readJob table dir "leaf.statement" "leaf.proof" none
  let [f] := job.fns | throw (IO.userError "expected one supplier function")
  unless job.defs.isEmpty && job.pieces.isEmpty && job.sections.size == 1 &&
      f.places.isEmpty && f.checks.isEmpty && f.piece.isNone &&
      decide (f.features = table.features) &&
      f.code.all (fun i => i.2.need.isNone && (callTarget i.2).isNone && (tailTarget i.2).isNone) do
    throw (IO.userError "expected a scalar leaf")
  let ⟨id⟩ ← confirm (f.name = name) "different supplier name"
  let ⟨claim⟩ ← confirm (f.contract = c) "different supplier contract"
  let ⟨ok⟩ ← confirm (verdictAll [] [] [f] = none) "supplier proof failed"
  return ⟨f, id, claim, ok⟩

private def slots (o : Order) : List Slot :=
  let offset := if o.arm then 48 else 32
  let left := match o.s with
    | .neither => if o.arm then 8 else 7
    | .zero => 8
    | .one => if o.arm then 12 else 10
    | .both => if o.arm then 12 else 11
  let right := match o.r with
    | .neither => if o.arm then 20 else 15
    | .zero => if o.arm then 24 else 18
    | .one => 12
    | .both => if o.arm then 8 else 7
  [⟨o.name, 0, if o.arm then 44 else 31⟩, ⟨o.first, offset, left⟩, ⟨o.second, offset+16, right⟩]

private structure Runs (w : List Program) (arm : Bool) (p : Program) where
  zero : State
  one : State
  atZero : Execution w arm p 0 zero
  atOne : Execution w arm p 1 one

private def counter (label : String) (n : Nat) (t : State) (_ : Legal w arm p n)
    (_ : Execution w arm p n t) (_ : ¬Meets w [] (echo arm) [] p ∧ ¬Possible w arm name) : IO Unit :=
  IO.println s!"wrong {label} {n} {t.reg 0}"

private def observe (label : String) (o : Order) (w : List Program) (p : Program) (fuel : Nat)
    (high : High w) (fit : p.fits) (found : findProgram w o.name = some p) :
    IO (Runs w o.arm p) := do
  let a ← sample w p (start o.arm p 0) fuel
  let b ← sample w p (start o.arm p 1) fuel
  if bad : a.state.reg 0 ≠ 0 then
    counter label 0 a.state ((domain high fit).mpr (by decide)) a.proof
      (excludes found high fit (by decide) a.proof bad)
  if bad : b.state.reg 0 ≠ 1 then
    counter label 1 b.state ((domain high fit).mpr (by decide)) b.proof
      (excludes found high fit (by decide) b.proof bad)
  unless a.state.trace == b.state.trace do throw (IO.userError "different measured traces")
  let events := a.state.trace.map fun (addr, width) => s!"{addr}:{width}"
  IO.println s!"runs {label} {a.state.reg 0} {b.state.reg 0} {fuel} {String.intercalate " " events}"
  return ⟨a.state, b.state, a.proof, b.proof⟩

private def outcome (label : String) (o : Order) (w : List Program) (p : Program) (j : Job)
    (runs : Runs w o.arm p) (_ : Observed o runs.zero runs.one)
    (_ : Meets w [] (echo o.arm) [] p ↔ fits o.s o.r = true)
    (_ : (verdictAll j.pieces j.defs j.fns = none ↔ fits o.s o.r = true) ∧
      (Possible w o.arm o.name ↔ fits o.s o.r = true))
    (_ : fits o.s o.r = true → Behavior w o.arm p runs.zero.trace) : IO Unit := do
  IO.println s!"{if fits o.s o.r then "closed" else "contrary"} {label}"

/-- Set both calls to one name. The object driver also compares the
original code bytes and requires exactly one relocation index to change. -/
private def twice (b : Fn) (name : String) : Fn :=
  { b with code := b.code.map fun (pc,i) =>
    match callTarget i with
    | none => (pc, i)
    | some old => (pc, { i with bind := i.bind.map fun (k,v) => (k, if v == old then name else v) }) }

local instance (p : Program) : Decidable p.fits := by unfold Program.fits; infer_instance

private def redirected (table : MachineTable) (dir label side : String) (o : Order) (l r b f : Fn) :
    IO Unit := do
  let j ← readJob table dir (side ++ ".statement") "raw.proof" none
  let other := twice b f.name
  unless other.name == o.name && matchesFiles j l r other && decide (other ≠ b) do
    throw (IO.userError "wrong redirected call")
  let job := physical j l r other
  unless placedOK job (slots o) do throw (IO.userError "different control placement")
  let world := imageAt job (slots o)
  match hit : findProgram world o.name with
  | none => throw (IO.userError "no control caller")
  | some p =>
    let ⟨fit⟩ ← confirm p.fits "control too large"
    let fuel := other.code.length + 2*f.code.length
    let _ ← observe (label ++ "/" ++ side) o world p fuel (above _ _) fit hit

private def trial (table : MachineTable) (arch client root : String) (o : Order) : IO Unit := do
  let ⟨b, caller⟩ ← BitClient.load table (client ++ "/" ++ arch) o
  let base := root ++ "/" ++ arch ++ "/"
  let dir := base ++ o.label ++ "/"
  let label := arch ++ "/" ++ o.label
  let ⟨l, first⟩ ← leaf table (base ++ "s" ++ digit o.s ++ "/") o.first (emit o.arm o.s)
  let ⟨r, second⟩ ← leaf table (base ++ "r" ++ digit o.r ++ "/") o.second (read o.arm o.r)
  let j ← readJob table dir "echo.statement" "raw.proof" none
  let ⟨same⟩ ← confirm (matchesFiles j l r b = true) "the three functions differ"
  let job := physical j l r b
  let ⟨placed⟩ ← confirm (placedOK job (slots o) = true) "different placement"
  let world := imageAt job (slots o)
  match hit : findProgram world o.name with
  | none => throw (IO.userError "no caller")
  | some p =>
    have bound := bind first second caller same placed hit
    let runs ← observe label o world p (b.code.length + l.code.length + r.code.length)
      bound.high bound.fit hit
    let ⟨seen⟩ ← confirm (Observed o runs.zero runs.one) "model differs from the two commissions"
    have meaning := correct bound runs.atZero runs.atOne seen
    let ⟨prefixOK⟩ ← confirm (verdictAll [] [] [l,r] = none) "supplier order failed"
    outcome label o world p j runs seen meaning (evidence first second caller same bound prefixOK meaning)
      (fun good => serves bound good runs.atZero)
    if fits o.s o.r then
      redirected table dir label "receiver" o l r b r
      redirected table dir label "sender" o l r b l

def replay (args : List String) : IO Unit := do
  let client :: root :: syms := args | throw (IO.userError "expected callers and deliveries")
  let ids ← names syms
  for (arm, arch, tab) in [(false, "x86_64", "../core/x86.tab"), (true, "arm64", "../arm64/arm64.tab")] do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
    for s in choices do
      for r in choices do
        trial table arch client root (order ids arm s r)

end BitDelivery

#print axioms BitDelivery.Leaf.provides
#print axioms BitDelivery.bind
#print axioms BitDelivery.possible_meets
#print axioms BitDelivery.excludes
#print axioms BitDelivery.correct
#print axioms BitDelivery.evidence
#print axioms BitDelivery.serves
