import Selected
import ContractFirst
import Substitution
import ReductionMeaning

/-! Close the original two calls in a world with or without a local helper.
The caller proves the same conditional statement in both cases. -/
namespace HelperDelivery
open Ode ContractFirst

/-- The doubling commission needs no definition from the supplier.
The only expression in its postcondition adds its one argument to itself. -/
theorem independent (arm : Bool) (ds : List Def) : Selected.Reading (demand arm) ds [] := by
  constructor
  · intro s t post
    obtain ⟨pc, sp, saved, mem, ret, small, _, vec, bound, outs⟩ := post
    refine ⟨pc, sp, saved, mem, ?_, small, ?_, vec, bound, outs⟩
    · intro e he
      cases he
      have val (defs : List Def) : Value defs ((demand arm).env s)
          (.bin "+" (.name "a0") (.name "a0")) (.int (↑(input arm s) + ↑(input arm s))) :=
        ⟨2, by cases arm <;> rfl⟩
      rw [(ret _ rfl).unique (val ds)]
      exact val []
    · simp [demand]
  · simp [Contract.traceAgree, demand]

variable {w : List Program} {arm : Bool} {p : Program} {x : Nat}

def start (arm : Bool) (p : Program) (x : Nat) : State :=
  { rip := p.base, zf := false, cf := false,
    reg := fun r => if r = RSP then (if arm then 2048 else 2040) else
      if r = LINK then 3072 else if r = (if arm then 0 else 7) then x else 0,
    mem := store (fun _ => 0) 2040 3072 8, data := fun _ => 0, vec := fun _ _ => 0 }

def High (w : List Program) := ∀ q ∈ w, 4096 ≤ q.base

def Legal (w : List Program) (arm : Bool) (p : Program) (x : Nat) :=
  let s := start arm p x
  Loaded [] s ∧ (offer arm).clear w [] s ∧ (offer arm).pre p s

theorem site (arm : Bool) (p : Program) (x : Nat) :
    let s := start arm p x
    input arm s = x ∧ (offer arm).backTo s = 3072 ∧
    s.reg RSP = (if arm then 2048 else 2040) ∧ s.reg RSP + (offer arm).slot = 2048 := by
  cases arm
  · have slot : (start false p x).reg RSP = 2040 := rfl
    refine ⟨rfl, ?_, slot, ?_⟩
    · change load (start false p x).mem ((start false p x).reg RSP) 8 = 3072
      rw [slot]
      exact load_store_same (fun _ => 0) 2040 3072 8 (by decide)
    · rw [slot]; rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- The same physical stack and register assignment works for every
promised input, and the precondition rejects every larger input. -/
theorem domain (high : High w) (fit : p.fits) : Legal w arm p x ↔ x < 2^62 := by
  let s := start arm p x
  let c := offer arm
  have arg : c.regOf "a0" = some (if arm then 0 else 7) := by cases arm <;> rfl
  have bound : c.bounds = [("a0", 2^62)] := rfl
  have regions : c.regions = [] := by cases arm <;> rfl
  have outs : c.outs = [] := by cases arm <;> rfl
  have fixed : c.fixeds = [] := by cases arm <;> rfl
  have vals : c.valArrays = [] := by cases arm <;> rfl
  have size : c.stackAt s = 16 := rfl
  obtain ⟨value, _, sp, top⟩ := site arm p x
  unfold input at value
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, hi, _⟩
    rw [← value]
    exact hi "a0" _ (List.mem_singleton_self _) _ arg
  intro ok
  have small (r : Nat) : s.reg r < M64 := by
    simp only [s, start, M64] at ok ⊢
    repeat' first | split | omega
  change Loaded [] s ∧ c.clear w [] s ∧ c.pre p s
  refine ⟨by simp [Loaded], ?_, rfl, small, ?_, ?_, fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a footprint
    have above : 4096 ≤ a := by
      rcases footprint with h | ⟨q, h, _, _, low, _⟩
      · simp [inPieces] at h
      · have := high q h; omega
    have endAt : s.reg RSP + c.slot = 2048 := top
    simp [Contract.inFrame, Contract.inOut, size, outs, endAt]
    omega
  · change 16 ≤ (start arm p x).reg RSP
    rw [sp]; split <;> decide
  · rw [show s.reg RSP + c.slot = 2048 from top]; decide
  · simp [regions]
  · simp [outs]
  · simp [outs]
  · simp [fixed]
  · rw [bound]
    rintro _ _ h r reg
    cases List.mem_singleton.mp h
    rw [arg] at reg
    cases reg
    rwa [show s.reg (if arm then 0 else 7) = x from value]
  · simp [fixed]
  · simp [Contract.tableAt, fixed]
  · simp [show c.atLeast = [] from rfl]
  · change (start arm p x).reg RSP % (if arm then 16 else 8) = 0
    rw [sp]; cases arm <;> decide
  · simp [show c.preLines = [] from rfl]
  · simp [vals]
  · simp [show c.aligns = [] from rfl]
  · simp [show c.disjoint = [] from rfl]
  · simp [show c.regBounds = [] from rfl]

/-- Only the data value varies between these entries. -/
theorem compare (arm : Bool) (p : Program) (x y : Nat) :
    (offer arm).traceAgree [] (start arm p x) (start arm p y) := by
  obtain ⟨_, bx, sx, _⟩ := site arm p x
  obtain ⟨_, by', sy, _⟩ := site arm p y
  have sp := sx.trans sy.symm
  refine ⟨rfl, rfl, rfl, sp, bx.trans by'.symm, ?_, ?_, ?_, ?_⟩
  · have regs : (offer arm).cleanAtEntry = [RSP] := by cases arm <;> rfl
    simpa [regs] using sp
  · have empty : (offer arm).regions = [] := by cases arm <;> rfl
    simp [empty]
  · have empty : (offer arm).fixeds = [] := by cases arm <;> rfl
    simp [empty]
  · simp [offer, goal]

abbrev Execution (w : List Program) (arm : Bool) (p : Program) (x : Nat) (t : State) :=
  EndsP w p (start arm p x).plain t

theorem output (ok : Meets w [] (offer arm) [] p) (legal : Legal w arm p x)
    {t : State} (run : Execution w arm p x t) :
    t.reg 0 = 4*x ∧ t.rip = 3072 ∧ t.reg RSP = 2048 := by
  obtain ⟨load, clear, pre⟩ := legal
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP (ok _ load clear pre) run
  obtain ⟨arg, back, _, sp⟩ := site arm p x
  exact ⟨(four post).trans (congrArg (4 * ·) arg), post.1.trans back, post.2.1.trans sp⟩

/-- A bad return on one legal input disproves satisfaction, quite apart
from what the two verifiers report about the submitted proof. -/
theorem wrong (high : High w) (fit : p.fits) {t : State}
    (run : Execution w arm p 1 t) (bad : t.reg 0 ≠ 4) : ¬Meets w [] (offer arm) [] p := by
  intro ok
  exact bad (output ok ((domain high fit).mpr (by decide)) run).1

def Delivers (w : List Program) (arm : Bool) (p : Program) : Prop :=
  Meets w [] (offer arm) [] p ∧ TraceOk w [] (offer arm) [] p ∧
  ∃ trace, ∀ n, (Legal w arm p n ↔ n < 2^62) ∧ (n < 2^62 →
    (∃ t, Execution w arm p n t) ∧ ∀ t, Execution w arm p n t →
      t.trace = trace ∧ t.reg 0 = 4*n ∧ t.rip = 3072 ∧ t.reg RSP = 2048)

theorem works (high : High w) (fit : p.fits)
    (ok : Meets w [] (offer arm) [] p) (quiet : TraceOk w [] (offer arm) [] p) :
    Delivers w arm p := by
  have valid : ∀ n, Legal w arm p n ↔ n < 2^62 := fun _ => domain high fit
  have actual : ∀ n, Legal w arm p n → ∃ t, Execution w arm p n t := by
    rintro n ⟨l, c, pre⟩
    obtain ⟨t, _, ran⟩ := Reduction.returns (ok _ l c pre)
    exact ⟨t.plain, ran⟩
  have zero := (valid 0).mpr (by decide)
  obtain ⟨t, first⟩ := actual 0 zero
  refine ⟨ok, quiet, t.trace, fun n => ⟨valid n, ?_⟩⟩
  intro bound
  have good := (valid n).mpr bound
  refine ⟨actual n good, fun u run => ⟨?_, output ok good run⟩⟩
  exact (quiet _ _ good.1 good.2.1 good.2.2 zero.1 zero.2.1 zero.2.2
    (compare arm p n 0) _ _ run first).1

open Reduction (Slot imageAt placedOK placed_link)

theorem above (job : Job) (slots : List Slot) : High (imageAt job slots) := by
  unfold imageAt
  generalize job.fns = fs
  induction fs generalizing slots with
  | nil => simp [High]
  | cons f fs ih =>
    cases slots with
    | nil => simp [High]
    | cons h hs =>
      intro q m
      rcases List.mem_cons.mp m with rfl | later
      · exact Nat.le_add_right _ _
      · exact ih hs q later

/-- With a helper, the ordered-list premise of the earlier cut cannot
be the singleton premise of the frozen caller. -/
theorem extra (fs : List Fn) (more : 1 < fs.length) (dep : String) (c : Contract) :
    Substitution.exportsOf fs [] ≠ [(dep, c)] := by
  have length (xs : List Fn) (done : List (String × Contract)) :
      (Substitution.exportsOf xs done).length = xs.length + done.length := by
    induction xs generalizing done with
    | nil => simp [Substitution.exportsOf]
    | cons f xs ih =>
      change (Substitution.exportsOf xs ((f.name, f.contract) :: done)).length = _
      rw [ih, List.length_cons, List.length_cons]; omega
  intro eq
  have h := length fs []
  rw [eq] at h
  simp at h
  omega

/-- Check the supplier separately. Compare every decoded function,
including its proof. No call to verdictAll on the concatenation. -/
def matchesJob (arm : Bool) (dep : String) (b : Fn) (lib joined : Job) : Bool :=
  lib.pieces.isEmpty && joined.pieces.isEmpty &&
    (verdictAll lib.pieces lib.defs lib.fns).isNone &&
    decide (joined.fns = lib.fns ++ [b] ∧ joined.defs = lib.defs ∧
      ∃ f ∈ lib.fns, f.name = dep ∧ f.contract = demand arm)

/-- The verification order ends with the client. The physical layout
begins with it. The next slots are in the supplier's order. -/
def physical (b : Fn) (lib : Job) : Job := { lib with fns := b :: lib.fns }

def Closed (world : List Program) (arm : Bool) (joined : Job) (name : String) (b : Fn) : Prop :=
  joined.pieces = [] ∧ Linked world joined.fns ∧
    ∃ p, findProgram world name = some p ∧ p.code = b.code ∧ Delivers world arm p

theorem assembled {original lib joined : Job} {a b : Fn} {dep name : String} {slots : List Slot}
    (first : accepts original arm dep name = true) (pair : original.fns = [a,b])
    (same : matchesJob arm dep b lib joined = true)
    (placed : placedOK (physical b lib) slots = true) :
    Closed (imageAt (physical b lib) slots) arm joined name b := by
  obtain ⟨x, y, old, _, _, depEq, need, nameEq, promise, proved, _⟩ := caller _ _ _ _ first
  rw [pair] at old
  obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := by simpa using old
  unfold conditional at proved
  rw [depEq, need] at proved
  simp only [matchesJob, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none,
    decide_eq_true_eq] at same
  obtain ⟨⟨⟨data, empty⟩, ok⟩, eq, defs, f, present, selected, contract⟩ := same
  rw [data, ← defs] at ok
  let world := imageAt (physical b lib) slots
  have link : Linked world (b :: lib.fns) := placed_link placed
  have supplier : Linked world lib.fns := fun g m => link g (List.mem_cons_of_mem _ m)
  have client : Linked world [b] := by
    intro g h
    cases List.mem_singleton.mp h
    exact link _ (List.mem_cons_self ..)
  have gives := Selected.close proved ok (by
    intro n c lookup
    rw [List.lookup_cons] at lookup
    split at lookup
    next eqn =>
      have hn : n = dep := by simpa using eqn
      cases lookup
      exact ⟨f, present, selected.trans hn.symm, contract, independent arm joined.defs⟩
    next => cases lookup) supplier client b (List.mem_singleton_self _)
  obtain ⟨p, found, code, fit⟩ := client b (List.mem_singleton_self _)
  obtain ⟨q, hit, _, _, meets, trace, _⟩ := gives
  rw [found] at hit
  cases hit
  rw [promise] at meets trace
  rw [nameEq] at found
  refine ⟨empty, ?_, p, found, code, works (above _ _) fit meets trace⟩
  rw [eq]
  intro g mem
  exact (List.mem_append.mp mem).elim (supplier g) (client g)

/-- One execution at zero supplies the actual list of events for the
whole input domain. No limit on the other runs appears in the claim. -/
theorem shared {joined : Job} {name : String} {b : Fn} {t : State}
    (ok : Closed w arm joined name b) (atName : findProgram w name = some p)
    (first : Execution w arm p 0 t) :
    ∀ n, n < 2^62 → ∀ u, Execution w arm p n u → u.trace = t.trace := by
  obtain ⟨_, _, q, found, _, _, _, events, all⟩ := ok
  rw [atName] at found
  cases found
  have eq := ((all 0).2 (by decide)).2 t first
  exact fun n hn u run => (((all n).2 hn).2 u run).1.trans eq.1.symm

/-! Replay on the decoded files. The reader independently specifies every
symbol offset and size. The file driver compares these with the ELF tables. -/

private def slots (arm : Bool) (dep name variant : String) : List Slot :=
  let caller : Slot := ⟨name, 0, if arm then 44 else 31⟩
  let off := if arm then 48 else 32
  let leaf := if arm then 8 else 7
  let size := if variant == "portable" then (if arm then 12 else 11) else 8
  if variant == "shift" then [caller, ⟨dep, off, leaf⟩]
  else [caller, ⟨"h0", off, leaf⟩, ⟨dep, off + 16, size⟩]

def confirm (claim : Prop) [Decidable claim] (why : String) : IO (PLift claim) := do
  if h : claim then return ⟨h⟩ else throw (IO.userError why)

def readJob (table : MachineTable) (path st pf : String) (only : Option String) : IO Job := do
  let j ← IO.ofExcept (← Job.readPair table (path ++ st) (path ++ pf))
  IO.ofExcept (j.checkSections only)
  return j

/-- Exact fetch count, return PC and stack for the scalar studies. -/
def sample (w : List Program) (p : Program) (s : State) (fuel : Nat) :
    IO (Reduction.Run w p s.plain fuel) := do
  let run := Reduction.sample w (fun _ => 0) p s.plain
  let some r := run fuel | throw (IO.userError "no complete model run")
  unless r.left == 0 && (run (fuel - 1)).isNone && r.state.reg RSP == 2048 && r.state.rip == 3072 do
    throw (IO.userError "fetch count or return state differs")
  return r

private def ordered (label : String) (fuel : Nat) (t : State)
    (_ : ∀ n, n < 2^62 → ∀ u, Execution w arm p n u → u.trace = t.trace) : IO Unit := do
  let events := t.trace.map fun (a, n) => s!"{a}:{n}"
  IO.println s!"closed {label} {fuel} {String.intercalate " " events}"

private def report (label : String) (world : List Program) (arm : Bool) (joined : Job)
    (name : String) (b : Fn) (ok : Closed world arm joined name b) : IO Unit := do
  match found : findProgram world name with
  | none => throw (IO.userError "absent client")
  | some p =>
    let fuel := b.code.length + 2 * ((joined.fns.dropLast.map (·.code.length)).sum)
    let reference ← sample world p (start arm p 0) fuel
    unless reference.state.reg 0 == 0 do throw (IO.userError "wrong answer on zero")
    for x in [1, 2^62 - 1] do
      let r ← sample world p (start arm p x) fuel
      unless r.state.reg 0 == 4*x && r.state.trace == reference.state.trace do
        throw (IO.userError "model observation differs")
    ordered label fuel reference.state (shared ok found reference.proof)

private def notOld (label : String) (fs : List Fn) (dep : String) (arm : Bool)
    (_ : Substitution.exportsOf fs [] ≠ [(dep, demand arm)]) : IO Unit :=
  IO.println s!"extra {label}"

private def refuted (label : String) (w : List Program) (p : Program) (arm : Bool)
    (name : String) (t : State) (_ : findProgram w name = some p)
    (_ : Execution w arm p 1 t) (_ : ¬Meets w [] (offer arm) [] p) : IO Unit :=
  IO.println s!"bypass {label} {t.reg 0}"

local instance (p : Program) : Decidable p.fits := by unfold Program.fits; infer_instance

private def bypass (label : String) (arm : Bool) (name : String) (lib changed : Job)
    (plan : List Slot) : IO Unit := do
  let [h, f] := lib.fns | throw (IO.userError "expected delegation")
  let [u, v, b] := changed.fns | throw (IO.userError "expected a changed client")
  unless changed.pieces.isEmpty && decide (u = h ∧ v = f ∧ changed.defs = lib.defs) do
    throw (IO.userError "bypass changed the supplier")
  let job := physical b lib
  unless placedOK job plan do throw (IO.userError "bypass changed placement")
  let world := imageAt job plan
  match hit : findProgram world name with
  | none => throw (IO.userError "no client")
  | some p =>
    let n := b.code.length + f.code.length + 2*h.code.length
    let r ← sample world p (start arm p 1) n
    if fit : p.fits then
      if bad : r.state.reg 0 ≠ 4 then
        refuted label world p arm name r.state hit r.proof (wrong (above job plan) fit r.proof bad)
      else throw (IO.userError "no counterexample")
    else throw (IO.userError "program too large")

private def trial (arm : Bool) (arch tab dep name root directory : String) : IO Unit := do
  let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
  let original ← readJob table (root ++ "/" ++ arch ++ "/") "caller.statement" "caller.proof" (some name)
  match pair : original.fns with
  | [_a, b] =>
    if first : accepts original arm dep name = true then
      IO.println s!"caller {arch}"
      for variant in ["shift", "plus", "reverse", "portable"] do
        let label := variant ++ "/" ++ arch
        let dir := directory ++ "/" ++ label ++ "/"
        let lib ← readJob table dir "x.statement" "s.proof" none
        let joined ← readJob table dir "quad.statement" "raw.proof" none
        let plan := slots arm dep name variant
        if ok : matchesJob arm dep b lib joined = true then
          if ready : placedOK (physical b lib) plan = true then
            report label _ arm joined name b (assembled first pair ok ready)
          else throw (IO.userError "entry positions differ")
        else throw (IO.userError "binding, contract or supplier proof differs")
        if variant == "shift" then
          unless lib.defs.isEmpty && decide (Substitution.exportsOf lib.fns [] = [(dep, demand arm)]) do
            throw (IO.userError "expected the original premise")
        else
          unless lib.defs.length == 1 do throw (IO.userError "expected one helper definition")
          if many : 1 < lib.fns.length then notOld label lib.fns dep arm (extra _ many _ _)
          else throw (IO.userError "no extra entry")
          for change in ["first", "second"] do
            let other ← readJob table dir (change ++ ".statement") "raw.proof" none
            if other.fns = lib.fns ++ [b] then throw (IO.userError "bypass matched the caller")
            bypass (label ++ "/" ++ change) arm name lib other plan
    else throw (IO.userError "conditional proof failed")
  | _ => throw (IO.userError "expected the commission and client")

def replay (args : List String) : IO Unit := do
  let [dep, name, root, directory] := args | throw (IO.userError "expected DEP NAME CALLERS PAIRS")
  trial false "x86_64" "../core/x86.tab" dep name root directory
  trial true "arm64" "../arm64/arm64.tab" dep name root directory

end HelperDelivery

#print axioms HelperDelivery.independent
#print axioms HelperDelivery.domain
#print axioms HelperDelivery.compare
#print axioms HelperDelivery.output
#print axioms HelperDelivery.wrong
#print axioms HelperDelivery.works
#print axioms HelperDelivery.above
#print axioms HelperDelivery.extra
#print axioms HelperDelivery.assembled
#print axioms HelperDelivery.shared
