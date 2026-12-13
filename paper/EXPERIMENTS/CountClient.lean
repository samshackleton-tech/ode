import BlakeCount
import BitPromise

/-! Two count callers. The caller supplies an index; the only numerical
fact it imports is the quotient at that index. The two operations have
separate file identities. -/
namespace CountClient
open Ode BlakeCount
open BlakeClient (limit)
open ContractFirst (input)
open HelperDelivery (High start Execution)
open Reduction (lit literal add quot branch)
open BitPromise (AtWord)

variable {d n : Nat} {arm : Bool} {w : List Program} {p : Program} {b : Fn}
  {dep name : String} {s t : State}

private abbrev arg := SExpr.name "a0"

def quotient (d : Nat) : SExpr := .bin "/" arg (lit d)

def required (arm : Bool) (d : Nat) : Contract :=
  BitClient.scalar arm (limit-1) 0 (quotient d)

def rounding (d : Nat) : SExpr :=
  .ifx (.bin "==" arg (lit 0)) (lit 1) (.bin "/" (.bin "+" arg (lit (d-1))) (lit d))

def offered (arm : Bool) (d : Nat) : Contract :=
  { args := [("a0", .number)], returns := some (rounding d), stack := 16,
    hidden := ["a0"], arm64 := arm }

theorem requested (pos : 0 < d) (i : Nat) : AtWord (quotient d) i (i/d) :=
  quot (show AtWord arg i i from Value.name (by rfl)) d pos

/-- The decoded supplier expression gives precisely the numerical promise
needed at the reachable indices. No condition on its code appears here. -/
theorem appropriate (pos : 0 < d) : Serves d (AtWord (quotient d)) := by
  apply (precise pos _).mpr
  intro i _ y
  constructor
  · intro g; exact Int.ofNat_inj.mp (Val.int.inj (g.unique (requested pos i)))
  · intro h; rw [h]; exact requested pos i

theorem promised (pos : 0 < d) (n : Nat) : AtWord (rounding d) n (count d n) := by
  have hx : AtWord arg n n := Value.name (by rfl)
  have proof := branch hx 0 (literal 1) (quot (add hx (literal (d-1))) d pos)
  rw [formula pos]
  simpa only [rounding, beq_iff_eq] using proof

theorem value (pos : 0 < d) (post : (offered arm d).post [] s t) :
    t.reg 0 = count d (input arm s) := by
  have got : AtWord (rounding d) (input arm s) (t.reg 0) := by
    have exactValue := post.2.2.2.2.1 _ rfl
    cases arm <;> exact exactValue
  exact Int.ofNat_inj.mp (Val.int.inj (got.unique (promised pos _)))

def Legal (w : List Program) (arm : Bool) (d : Nat) (p : Program) (n : Nat) : Prop :=
  let z := start arm p n
  Loaded [] z ∧ (offered arm d).clear w [] z ∧ (offered arm d).pre p z

/-- A legal entry for every word. In particular the lengths near the
largest word are not excluded by machine preconditions. -/
theorem domain (high : High w) (fit : p.fits) : Legal w arm d p n ↔ n < limit := by
  have value := (HelperDelivery.site arm p n).1
  unfold input at value
  constructor
  · rintro ⟨_, _, _, regs, _⟩; rw [← value]; exact regs _
  intro small
  have regs : ∀ r, (start arm p n).reg r < M64 := by
    intro r; simp only [limit, M64, start] at small ⊢
    repeat' first | split | omega
  have outs : (offered arm d).outs = [] := by cases arm <;> rfl
  have regions : (offered arm d).regions = [] := by cases arm <;> rfl
  have fixed : (offered arm d).fixeds = [] := by cases arm <;> rfl
  have vals : (offered arm d).valArrays = [] := by cases arm <;> rfl
  refine ⟨by simp [Loaded], ?_, ?_⟩
  · intro a occupied
    have above : 4096 ≤ a := by
      rcases occupied with data | ⟨q, mem, _, _, _, _⟩
      · simp [inPieces] at data
      · have := high q mem; omega
    simp only [Contract.inFrame, Contract.inOut, outs]
    cases arm <;> simp [Contract.slot, Contract.stackAt, start, offered] <;> omega
  · simp only [Contract.pre, Contract.tableAt, outs, fixed, regions, vals, regs, fit]
    cases arm <;> simp [offered, start, Contract.slot, Contract.stackAt, M64]

def Answer (d n : Nat) (t : State) : Prop :=
  t.reg 0 = count d n ∧ t.rip = 3072 ∧ t.reg RSP = 2048

theorem answer (pos : 0 < d) (meets : Meets w [] (offered arm d) [] p)
    (legal : Legal w arm d p n) (run : Execution w arm p n t) : Answer d n t := by
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP (meets _ legal.1 legal.2.1 legal.2.2) run
  obtain ⟨arg, back, _, sp⟩ := HelperDelivery.site arm p n
  exact ⟨(value pos post).trans (congrArg (count d) arg), post.1.trans back, post.2.1.trans sp⟩

structure Service (w : List Program) (arm : Bool) (d : Nat) (p : Program) : Prop where
  fit : p.fits
  meets : Meets w [] (offered arm d) [] p
  quiet : TraceOk w [] (offered arm d) [] p

theorem available (high : High w) (service : Service w arm d p) (small : n < limit) :
    ∃ u, Execution w arm p n u := by
  have ok : Legal w arm d p n := (domain high service.fit).mpr small
  obtain ⟨u, _, endAt⟩ := Reduction.returns (service.meets _ ok.1 ok.2.1 ok.2.2)
  exact ⟨_, endAt⟩

/-- A single ordered trace for the entire word domain in this entry family. -/
theorem common (pos : 0 < d) (high : High w) (service : Service w arm d p)
    {zero : State} (ref : Execution w arm p 0 zero) (small : n < limit)
    (run : Execution w arm p n t) : Answer d n t ∧ t.trace = zero.trace := by
  have first : Legal w arm d p 0 := (domain high service.fit).mpr (by decide)
  have ok : Legal w arm d p n := (domain high service.fit).mpr small
  have same : (offered arm d).traceAgree [] (start arm p n) (start arm p 0) := by
    cases arm <;> exact HelperDelivery.compare _ p n 0
  exact ⟨answer pos service.meets ok run,
    (service.quiet _ _ ok.1 ok.2.1 ok.2.2 first.1 first.2.1 first.2.2 same _ _ run ref).1⟩

/-- Use the actual return register to choose the nodes in the specified tree. -/
theorem forTree (high : High w) (service : Service w arm 1024 p)
    (key : BlakeTree.CV) (mode : Blake3.Word) (x : ByteArray) (small : x.size < limit)
    (run : Execution w arm p x.size t) :
    let nodes := BlakeFeed.chunks key mode x (t.reg 0)
    nodes.size = t.reg 0 ∧ ∀ len, Blake3.blake3 key mode x len =
      Blake3.output (Blake3.tree key mode nodes) len := by
  have got := (answer (by decide : 0 < 1024) service.meets ((domain high service.fit).mpr small) run).1
  have output (len : Nat) := (leaves key mode x len).2
  simp only [got, (leaves key mode x 0).1, output, implies_true, and_self]

/-- The two calls can be to different libraries or even on different
processors. They count the chunks and the data blocks of the same input. -/
theorem forStream {v q cpu u key mode cursor x}
    (high : High w) (chunks : Service w arm 1024 p) (other : High v) (blocks : Service v cpu 64 q)
    (rep : BlakeFeed.Represents key mode cursor x) (small : x.size < limit)
    (left : Execution w arm p x.size t) (right : Execution v cpu q x.size u) :
    t.reg 0 = cursor.count+1 ∧ u.reg 0 = Blake3.blockCount x.size ∧
    u.reg 0 = 16*cursor.count + Blake3.blockCount cursor.pending.size := by
  have a := (answer (by decide : 0 < 1024) chunks.meets ((domain high chunks.fit).mpr small) left).1
  have b := (answer (by decide : 0 < 64) blocks.meets ((domain other blocks.fit).mpr small) right).1
  rw [a, b]
  exact ⟨(together rep).1, BlakeCount.blocks _, (together rep).2⟩

/-- Exactly one imported numerical service. No supplier code is in the
function list passed to this conditional verdict. -/
structure Trial (arm : Bool) (d : Nat) (dep name : String) (b : Fn) : Prop where
  id : b.name = name
  claim : b.contract = offered arm d
  calls : b.code.filterMap (fun i => callTarget i.2) = [dep]
  ok : verdictFrom [] [] [(dep, required arm d)] [b] = none

theorem conditional (test : Trial arm d dep name b) (link : Linked w [b])
    (support : Selected.Entry w [] [] dep (required arm d)) :
    ∃ p, findProgram w name = some p ∧ p.code = b.code ∧ Service w arm d p := by
  have ready : ∀ k c, [(dep, required arm d)].lookup k = some c → Selected.Entry w [] [] k c := by
    intro k c h
    rw [List.lookup_cons] at h
    split at h <;> simp_all
  obtain ⟨p, found, code, fit⟩ := link b (List.mem_singleton_self _)
  obtain ⟨q, hit, _, _, meets, quiet, _⟩ := Selected.provide ready link test.ok
    (List.mem_singleton_self b) (Selected.same _ _)
  rw [found] at hit
  cases hit
  rw [test.claim] at meets quiet
  rw [test.id] at found
  exact ⟨p, found, code, fit, meets, quiet⟩

def load (table : MachineTable) (dir : String) (arm : Bool) (d : Nat) (dep name : String) :
    IO { b : Fn // Trial arm d dep name b } := do
  let job ← HelperDelivery.readJob table dir "caller.statement" "caller.proof" (some name)
  let [a, b] := job.fns | throw (IO.userError "expected an import and a caller")
  let expected : Fn := { name := dep, contract := required arm d, features := table.features }
  unless job.pieces.isEmpty && job.defs.isEmpty && job.sections.size == 1 &&
      b.code.all (fun i => i.2.need.isNone) && decide (a = expected ∧ dep ≠ name ∧
        b.piece = none ∧ b.places = [] ∧ b.checks = [] ∧ b.features = table.features) do
    throw (IO.userError "different import or caller profile")
  let ⟨id⟩ ← HelperDelivery.confirm (b.name = name) "different caller name"
  let ⟨claim⟩ ← HelperDelivery.confirm (b.contract = offered arm d) "different count contract"
  let ⟨calls⟩ ← HelperDelivery.confirm (b.code.filterMap (fun i => callTarget i.2) = [dep]) "wrong target"
  let ⟨ok⟩ ← HelperDelivery.confirm (verdictFrom [] [] [(dep, required arm d)] [b] = none)
    "conditional proof failed"
  return ⟨b, id, claim, calls, ok⟩

private def borrowed (arm : Bool) (d : Nat) (dep : String) (b alt : Fn) : IO Unit := do
  let other := { b with proof := alt.proof }
  let some why := verdictFrom [] [] [(dep, required arm d)] [other]
    | throw (IO.userError "another width's argument passed")
  unless why.startsWith "refused: a proof of arithmetic does not show" && why.endsWith ("in " ++ b.name) do
    throw (IO.userError why)

abbrev targets := [(false, "x86_64", "../core/x86.tab"), (true, "arm64", "../arm64/arm64.tab")]

def replay (args : List String) : IO Unit := do
  let [root, a, b, c, d] := args | throw (IO.userError "expected callers and four names")
  for (arm, arch, tab) in targets do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
    let dir := root ++ "/" ++ arch ++ "/"
    let ⟨block, _⟩ ← load table (dir ++ "64/") arm 64 a b
    let ⟨chunk, _⟩ ← load table (dir ++ "1024/") arm 1024 c d
    borrowed arm 64 a block chunk
    borrowed arm 1024 c chunk block
    IO.println s!"conditional {arch} {block.code.length} {chunk.code.length} {block.proof.length} {chunk.proof.length}"

end CountClient

#print axioms CountClient.requested
#print axioms CountClient.appropriate
#print axioms CountClient.promised
#print axioms CountClient.value
#print axioms CountClient.domain
#print axioms CountClient.answer
#print axioms CountClient.available
#print axioms CountClient.common
#print axioms CountClient.forTree
#print axioms CountClient.forStream
#print axioms CountClient.conditional
