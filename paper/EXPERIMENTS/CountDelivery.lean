import CountIndex

/-! Close a saved count caller with a separately proved index function.
Check the ordered evidence, then intersect the caller's numerical needs
with what both deliveries can supply. -/
namespace CountDelivery
open Ode CountClient
open BlakeClient (limit)
open BitPromise (Gives AtWord)
open CountIndex (spare Shared)
open BitDelivery (Leaf)
open HelperDelivery (High Execution start confirm sample)
open Reduction (Slot imageAt placedOK placed_link)

variable {arm cpu : Bool} {d : Nat} {dep name : String} {w v : List Program}
  {b f : Fn} {j : Job} {p : Program} {plan : List Slot}

/-- Let the parties propose an input prefix and an exact result expression.
Ask both suppliers to meet it, and ask that the numerical plan works for
every answer it permits at every index the plan chooses. -/
def Joint (w v : List Program) (arm cpu : Bool) (dep : String) (d : Nat) :=
  ∀ m e, (Gives w arm dep m e ∧ Gives v cpu dep m e) ∧
    BlakeCount.Serves d (fun i y => i < m ∧ AtWord e i y) ↔
    m = spare ∧ ∀ i, i < spare → AtWord e i (i/d)

theorem agreement (pos : 0 < d) (both : Shared w v arm cpu dep d) : Joint w v arm cpu dep d := by
  intro m e
  rw [both, BlakeCount.precise pos]
  constructor
  · rintro ⟨⟨upper, same⟩, need⟩
    have lower : spare ≤ m := by
      apply Nat.le_of_not_gt
      intro missing
      exact Nat.lt_irrefl m ((need m missing (m/d)).mpr rfl).1
    have eq := Nat.le_antisymm upper lower
    exact ⟨eq, eq ▸ same⟩
  · rintro ⟨rfl, same⟩
    refine ⟨⟨Nat.le_refl _, same⟩, fun i small y => ?_⟩
    constructor
    · rintro ⟨_, got⟩
      exact Int.ofNat_inj.mp (Val.int.inj (got.unique (same i small)))
    · rintro rfl; exact ⟨small, same i small⟩

/-- The whole functions, including their proofs, agree in verification order. -/
def matchesFiles (j : Job) (f b : Fn) :=
  j.pieces.isEmpty && j.defs.isEmpty && decide (j.fns = [f, b])

def physical (j : Job) (f b : Fn) : Job := { j with fns := [b, f] }

structure Bound (w : List Program) (arm : Bool) (d : Nat) (dep name : String)
    (p : Program) (b : Fn) (j : Job) : Prop where
  high : High w
  linked : Linked w j.fns
  certificate : verdictAll j.pieces j.defs j.fns = none
  index : Selected.Entry w [] [] dep (required arm d)
  found : findProgram w name = some p
  code : p.code = b.code
  service : Service w arm d p

/-- Neither the service nor the combined verdict is a premise. -/
theorem bind (supplier : Leaf dep (required arm d) f) (caller : Trial arm d dep name b)
    (same : matchesFiles j f b = true) (placed : placedOK (physical j f b) plan = true)
    (hit : findProgram (imageAt (physical j f b) plan) name = some p) :
    Bound (imageAt (physical j f b) plan) arm d dep name p b j := by
  let world := imageAt (physical j f b) plan
  have together : Linked world [b,f] := placed_link placed
  have one (g : Fn) (h : g ∈ [b,f]) : Linked world [g] := by
    intro x mem
    cases List.mem_singleton.mp mem
    exact together _ h
  have index := supplier.provides (one f (by simp))
  obtain ⟨q, found, code, service⟩ := conditional caller (one b (by simp)) index
  rw [hit] at found
  cases found
  simp only [matchesFiles, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at same
  obtain ⟨⟨pieces, defs⟩, order⟩ := same
  refine ⟨HelperDelivery.above _ _, ?_, ?_, index, hit, code, service⟩
  · rw [order]
    intro g h; apply together
    simpa only [List.mem_cons, or_comm, or_assoc, or_left_comm] using h
  · rw [pieces, defs, order]
    apply (Substitution.cut [] [] [] [f] [b]).mpr
    refine ⟨supplier.verdict, ?_⟩
    change verdictFrom [] [] [(f.name, f.contract)] [b] = none
    rw [supplier.id, supplier.claim]
    exact caller.ok

/-- One placement, one count run and a separate model run of the index
function at the excluded word. Both deliveries use the same caller b. -/
structure Delivery (arm : Bool) (d : Nat) (dep name : String) (b : Fn) where
  world : List Program
  file : Job
  program : Program
  checked : Bound world arm d dep name program b file
  zero : State
  ref : Execution world arm program 0 zero
  provider : Program
  found : findProgram world dep = some provider
  edge : State
  ran : Execution world arm provider spare edge

def Behavior (a : Delivery arm d dep name b) : Prop :=
  ∀ x, (Legal a.world arm d a.program x ↔ x < limit) ∧
    (x < limit → (∃ u, Execution a.world arm a.program x u) ∧
      ∀ u, Execution a.world arm a.program x u → Answer d x u ∧ u.trace = a.zero.trace)

theorem serves (pos : 0 < d) (a : Delivery arm d dep name b) : Behavior a := by
  have high := a.checked.high
  have ok := a.checked.service
  intro x
  exact ⟨domain high ok.fit, fun small =>
    ⟨available high ok small, fun _ run => common pos high ok a.ref small run⟩⟩

/-- The same argument works for every length. The two results agree
although the two instruction traces differ at the chosen placements. -/
theorem exchange (pos : 0 < d) (a z : Delivery arm d dep name b)
    (spareDiff : a.edge.reg 0 ≠ z.edge.reg 0) (pathDiff : a.zero.trace ≠ z.zero.trace) :
    Joint a.world z.world arm arm dep d ∧ Behavior a ∧ Behavior z ∧
    ∀ x, x < limit → ∀ s t, Execution a.world arm a.program x s → Execution z.world arm z.program x t →
      s.reg 0 = t.reg 0 ∧ s.trace ≠ t.trace := by
  have shared := CountIndex.frontier pos a.checked.high z.checked.high a.found z.found
    a.checked.index z.checked.index a.ran z.ran spareDiff
  have left := serves pos a
  have right := serves pos z
  refine ⟨agreement pos shared, left, right, ?_⟩
  intro x small s t one two
  obtain ⟨out1, tr1⟩ := ((left x).2 small).2 s one
  obtain ⟨out2, tr2⟩ := ((right x).2 small).2 t two
  exact ⟨out1.1.trans out2.1.symm, by rwa [tr1, tr2]⟩

private def receive (table : MachineTable) (index folder : String) (direct : Bool)
    (caller : Trial arm d dep name b) : IO (Delivery arm d dep name b) := do
  let how := if direct then "direct/" else "end/"
  let ⟨f, provider⟩ ← BitDelivery.leaf table (index ++ how) dep (required arm d)
  let job ← HelperDelivery.readJob table (folder ++ how) "count.statement" "raw.proof" none
  let ⟨same⟩ ← confirm (matchesFiles job f b = true) "delivery differs from the separate functions"
  let phys := physical job f b
  let size := if direct then 8 else if arm then 36 else 49
  let plan : List Slot := [⟨name, 0, if arm then 56 else 49⟩, ⟨dep, 64, size⟩]
  let ⟨placed⟩ ← confirm (placedOK phys plan = true) "wrong placement"
  let world := imageAt phys plan
  match hit : findProgram world name, locate : findProgram world dep with
  | some p, some q =>
    have bound := bind provider caller same placed hit
    let fuel := b.code.length + f.code.length
    let zero ← sample world p (start arm p 0) fuel
    unless zero.state.reg 0 == 1 do throw (IO.userError "empty message needs one unit")
    for x in [1, d-1, d, d+1, limit-d, limit-d+1, spare] do
      let r ← sample world p (start arm p x) fuel
      unless r.state.reg 0 == BlakeCount.count d x && r.state.trace == zero.state.trace do
        throw (IO.userError "count or trace differs")
    -- An independent start at the index entry, not a call by the counter.
    let edge ← sample world q (start arm q spare) f.code.length
    unless edge.state.reg 0 == (if direct then spare/d else spare) do
      throw (IO.userError "different reply outside the commission")
    return ⟨world, job, p, bound, zero.state, zero.proof, q, locate, edge.state, edge.proof⟩
  | _, _ => throw (IO.userError "expected the counter and its supplier")

private def report (label : String) (a : Delivery arm d dep name b) (_ : Behavior a) : IO Unit := do
  let events := a.zero.trace.map fun (pc, n) => s!"{pc}:{n}"
  let fetches := a.zero.trace.countP fun e => e.2 == 0
  IO.println s!"closed {label} {fetches} {String.intercalate " " events}"

/-- Use the same decoded functions, placements and proof comparison for
each observation of the two deliveries. -/
def each (args : List String)
    (visit : ∀ {arm d dep name b}, MachineTable → String → (a : Delivery arm d dep name b) →
      Behavior a → IO Unit) : IO Unit := do
  let [client, index, pairs, left, block, right, chunk] := args
    | throw (IO.userError "expected three folders and four names")
  for (arm, arch, tab) in targets do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
    for (d, dep, name) in [(64, left, block), (1024, right, chunk)] do
      let label := arch ++ "/" ++ toString d ++ "/"
      let path := "/" ++ label
      let ⟨_, proof⟩ ← CountClient.load table (client ++ path) arm d dep name
      let ⟨pos⟩ ← confirm (0 < d) "zero width"
      let a ← receive table (index ++ path) (pairs ++ path) true proof
      let z ← receive table (index ++ path) (pairs ++ path) false proof
      let ⟨diff⟩ ← confirm (a.edge.reg 0 ≠ z.edge.reg 0) "same reply on the spare word"
      let ⟨pathDiff⟩ ← confirm (a.zero.trace ≠ z.zero.trace) "same trace across suppliers"
      have both := exchange pos a z diff pathDiff
      visit table (label ++ "direct") a both.2.1
      visit table (label ++ "end") z both.2.2.1

def replay (args : List String) : IO Unit := each args (fun _ => report)

end CountDelivery

#print axioms CountDelivery.agreement
#print axioms CountDelivery.bind
#print axioms CountDelivery.serves
#print axioms CountDelivery.exchange
