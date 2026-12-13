import CountEntry
import CountDelivery
import CountChoices

/-! A first visit in a complete execution of a count caller. Neither the
target nor the argument is a premise of the description of a visit. -/
namespace CountVisit
open Ode CountEntry
open CountDelivery (Delivery Behavior)
open HelperDelivery (Execution start confirm)
open ContractFirst (input)
open BlakeCount (index)
open BlakeClient (limit)

variable {w : List Program} {p q : Program} {arm : Bool} {n d j : Nat} {t : State}
  {dep name : String} {b : Fn}

/-- Follow ordinary steps from the caller's entry to a direct call. Keep
both runs, joined at the actual state returned by the called code. -/
structure Visit (w : List Program) (arm : Bool) (p : Program) (n : Nat) (t : State) where
  steps : Nat
  before : State
  instr : Instr
  target : String
  callee : Program
  reply : State
  path : FirstCall.Steps p steps (start arm p n).plain before
  fetch : p.fetch before.rip = some instr
  call : callTarget instr = some target
  found : findProgram w target = some callee
  inside : EndsP w callee (afterCallP p callee instr before) reply
  rest : EndsP w p reply t

def Visit.entry (v : Visit w arm p n t) := afterCallP p v.callee v.instr v.before

theorem Visit.whole (v : Visit w arm p n t) : Execution w arm p n t :=
  FirstCall.complete v.path v.fetch v.call v.found v.inside v.rest

theorem via (code : matchesCode p arm dep = true) (found : findProgram w dep = some q)
    (small : n < limit) : Execution w arm p n t ↔ Nonempty (Visit w arm p n t) := by
  constructor
  · intro run
    obtain ⟨s, i, r, steps, fetch, call, _, inner, rest⟩ :=
      FirstCall.entered (atCall q code small) found run
    exact ⟨distance arm, s, i, dep, q, r, steps, fetch, call, found, inner, rest⟩
  · rintro ⟨v⟩; exact v.whole

/-- The argument is read at the entry of whichever program was called. -/
def Asks (w : List Program) (arm : Bool) (p : Program) (n j : Nat) : Prop :=
  ∃ t, ∃ v : Visit w arm p n t, input arm v.entry = j

theorem first (code : matchesCode p arm dep = true) (small : n < limit)
    (v : Visit w arm p n t) : v.steps = distance arm ∧ v.target = dep ∧
    Query arm p v.callee n v.before v.instr :=
  FirstCall.only (atCall v.callee code small) v.path v.fetch v.call

section
variable (code : matchesCode p arm dep = true) (found : findProgram w dep = some q)

include code found

/-- Even without a result guarantee, a complete visit is possible at
exactly this argument if the caller has a complete execution at all. -/
theorem asked (small : n < limit) :
    Asks w arm p n j ↔ index n = j ∧ ∃ t, Execution w arm p n t := by
  have atEntry {t} (v : Visit w arm p n t) : input arm v.entry = index n := by
    obtain ⟨_, _, _, _, _, _, arg, _⟩ := first code small v
    exact arg
  constructor
  · rintro ⟨t, v, actual⟩
    exact ⟨(atEntry v).symm.trans actual, t, v.whole⟩
  · rintro ⟨rfl, t, run⟩
    obtain ⟨v⟩ := (via code found small).mp run
    exact ⟨t, v, atEntry v⟩

theorem image (total : ∀ n, n < limit → ∃ t, Execution w arm p n t) (j : Nat) :
    (∃ n, n < limit ∧ Asks w arm p n j) ↔ j < limit-1 := by
  rw [← BlakeCount.image]
  refine exists_congr fun n => and_congr_right fun small => ?_
  rw [asked code found small, and_iff_left (total n small)]

/-- Read register zero twice: on the supplier's return, then on the
caller's return. The caller continues from the first of those states. -/
theorem returns (pos : 0 < d) (high : HelperDelivery.High w)
    (service : CountClient.Service w arm d p)
    (supplier : Selected.Entry w [] [] dep (CountClient.required arm d))
    (small : n < limit) (v : Visit w arm p n t) :
    v.callee = q ∧ v.reply.rip = p.base + v.instr.next ∧ v.reply.reg RSP = 2032 ∧
    v.reply.reg 0 = input arm v.entry / d ∧ t.reg 0 = v.reply.reg 0 + 1 ∧
    CountClient.Answer d n t := by
  obtain ⟨_, id, query⟩ := first code small v
  have hit := v.found
  rw [id] at hit
  obtain ⟨pc, sp, result⟩ := CountEntry.resume pos small high service.fit supplier hit
    v.fetch query v.inside
  have legal : CountClient.Legal w arm d p n := (CountClient.domain high service.fit).mpr small
  have answer := CountClient.answer pos service.meets legal v.whole
  obtain ⟨_, _, _, _, arg, _⟩ := query
  refine ⟨Option.some.inj (hit.symm.trans found), pc, sp, ?_, ?_, answer⟩
  · rw [Visit.entry, arg, result]
  · rw [answer.1, result, BlakeCount.via_index pos]

/-- The unit start gives the same count. Exactly when did the actual
execution ask about it? -/
theorem alternative (unit : d = 64 ∨ d = 1024) (small : n < limit)
    (run : ∃ t, Execution w arm p n t) :
    CountChoices.Good d n (CountChoices.start d n) ∧
    (Asks w arm p n (CountChoices.start d n) ↔ n = 0 ∨ n % d = 1) := by
  refine ⟨((CountChoices.left unit).1 n small).2, ?_⟩
  rw [asked code found small, and_iff_left run]
  unfold CountChoices.start index
  rcases unit with rfl | rfl <;> omega

end

/-- Forget the input length, keeping just the count and the complete
ordered trace. Which argument could have occurred in such a run? -/
def Possible (w : List Program) (arm : Bool) (p : Program) (events : List (Nat × Nat))
    (c j : Nat) : Prop :=
  ∃ n, n < limit ∧ ∃ t, ∃ v : Visit w arm p n t,
    input arm v.entry = j ∧ t.reg 0 = c ∧ t.trace = events

section
variable (a : Delivery arm d dep name b) (code : matchesCode a.program arm dep = true)
  (runs : Behavior a)

include code runs

theorem possible (pos : 0 < d) (events : List (Nat × Nat)) (c j : Nat) :
    Possible a.world arm a.program events c j ↔
      events = a.zero.trace ∧ j < limit-1 ∧ j/d + 1 = c := by
  have reachable := image code a.found (fun m h => ((runs m).2 h).1) j
  have result {m t} (h : m < limit) (v : Visit a.world arm a.program m t)
      (arg : input arm v.entry = j) : t.reg 0 = j/d + 1 ∧ t.trace = a.zero.trace := by
    obtain ⟨answer, trace⟩ := ((runs m).2 h).2 _ v.whole
    have atIndex := ((asked code a.found h).mp ⟨t, v, arg⟩).1
    exact ⟨by rw [answer.1, BlakeCount.via_index pos, atIndex], trace⟩
  constructor
  · rintro ⟨n, h, t, v, arg, value, events⟩
    obtain ⟨val, trace⟩ := result h v arg
    exact ⟨events.symm.trans trace, reachable.mp ⟨n, h, t, v, arg⟩, val.symm.trans value⟩
  · rintro ⟨rfl, small, rfl⟩
    obtain ⟨n, h, t, v, arg⟩ := reachable.mpr small
    exact ⟨n, h, t, v, arg, result h v arg⟩

theorem candidates (unit : d = 64 ∨ d = 1024) (n j : Nat) :
    Possible a.world arm a.program a.zero.trace (BlakeCount.count d n) j ↔
      CountChoices.start d n ≤ j ∧ j < CountChoices.stop d n := by
  rw [possible a code runs (by omega), and_iff_right rfl]
  exact CountChoices.interval unit

end

/-- Build a witness for one choice of the free values. Stop if any
of the requested ordinary steps is a call, tail transfer or return. -/
private def walk (p : Program) (u : Nat → Nat) :
    (k : Nat) → (s : State) → Option { a : State // FirstCall.Steps p k s a }
  | 0, s => some ⟨s, rfl⟩
  | k+1, s =>
    match fetch : p.fetch s.rip with
    | none => none
    | some i =>
      match call : callTarget i, tail : tailTarget i, run : execP Perm.all p i u s with
      | none, none, some (.next t) => do
        let ⟨a, rest⟩ ← walk p u k t
        return ⟨a, i, u, t, fetch, call, tail, run, rest⟩
      | _, _, _ => none

/-- The supplier receives the actual state after the call. Its return
is the starting state for the rest of the caller. -/
private def sample (w : List Program) (arm : Bool) (p : Program) (n : Nat) (u : Nat → Nat) :
    Option ((t : State) × Visit w arm p n t) := do
  let k := distance arm
  let ⟨s, steps⟩ ← walk p u k (start arm p n).plain
  match fetch : p.fetch s.rip with
  | none => none
  | some i =>
    match call : callTarget i with
    | none => none
    | some key =>
      match found : findProgram w key with
      | none => none
      | some q => do
        let r ← Reduction.sample w u q (afterCallP p q i s) q.code.length
        let t ← Reduction.sample w u p r.state (p.code.length-k-1)
        guard (r.left == 0 && t.left == 0)
        return ⟨t.state, k, s, i, key, q, r.state, steps, fetch, call, found, r.proof, t.proof⟩

private def observe (a : Delivery arm d dep name b) (code : matchesCode a.program arm dep = true)
    (pos : 0 < d) (n z c : Nat) : IO Unit := do
  let ⟨small⟩ ← confirm (n < limit) "length does not fit"
  let some ⟨t, v⟩ := sample a.world arm a.program n (fun k => if k == 1 then z else c)
    | throw (IO.userError "expected a complete visit")
  have _ := returns code a.found pos a.checked.high a.checked.service a.checked.index small v
  unless v.target == dep && v.before.rip == (if arm then 4128 else 4125) &&
      v.before.reg RSP == 2032 && v.entry.rip == 4160 &&
      v.entry.reg RSP == (if arm then 2032 else 2024) && input arm v.entry == n-1 do
    throw (IO.userError "wrong first call or entry")
  unless arm || (v.entry.zf == (z != 0) && v.entry.cf == (c != 0)) do
    throw (IO.userError "different free flags")
  let expected := max 1 (n/d + if n%d == 0 then 0 else 1)
  unless v.reply.rip == (if arm then 4132 else 4130) && v.reply.reg RSP == 2032 &&
      v.reply.reg 0 + 1 == expected && t.reg 0 == expected && t.trace == a.zero.trace &&
      t.rip == 3072 && t.reg RSP == 2048 do
    throw (IO.userError "wrong return or trace")

private def report (label : String) (a : Delivery arm d dep name b)
    (runs : Behavior a) : IO Unit := do
  let ⟨unit⟩ ← confirm (d = 64 ∨ d = 1024) "different unit"
  let ⟨code⟩ ← confirm (matchesCode a.program arm dep = true) "different instruction prefix"
  have pos : 0 < d := by omega
  have _ := image code a.found (fun n small => ((runs n).2 small).1)
  have _ := candidates a code runs unit
  have _ := fun n (h : n < limit) => alternative code a.found unit h (((runs n).2 h).1)
  let lengths := List.range (2*d+1) ++ List.range' (limit-d) d
  let mut visits := 0
  for n in lengths do
    observe a code pos n 0 0
    visits := visits + 1
  let edges := if arm then [] else [0, 1, d, d+1, limit-1]
  for n in edges do
    for (z, c) in [(0, 1), (1, 0), (1, 1)] do
      observe a code pos n z c
      visits := visits + 1
  IO.println s!"{label}: {lengths.length} lengths, {visits} visits"

/-- Read controls decoded from three copies of the object. Keep the
original proof. Compare the argument, reply, final answer and trace of
individual executions; no service premise is available for these copies. -/
private def controls (table : MachineTable) (pairs changes label : String)
    (a : Delivery arm d dep name b) : IO Unit := do
  let [f, caller] := a.file.fns | throw (IO.userError "expected two functions")
  let edge := a.edge.reg 0
  let trials := [("zero", [(0, limit-1, edge, (edge+1) % limit)]),
                 ("earlier", [(d+1, d-1, 0, 1), (d+2, d, 1, 2)]),
                 ("later", [(d+2, d+1, 1, 3)])]
  let mut visits := 0
  let path := "/" ++ label ++ "/"
  for (kind, examples) in trials do
    let job ← HelperDelivery.readJob table "" (changes ++ path ++ kind ++ ".statement")
      (pairs ++ path ++ "raw.proof") none
    let [_, other] := job.fns | throw (IO.userError "expected a changed caller")
    unless CountDelivery.matchesFiles job f { caller with code := other.code } &&
        !CountDelivery.matchesFiles job f caller &&
        (verdictAll job.pieces job.defs job.fns).isSome do
      throw (IO.userError "expected a difference in the code and a refusal")
    let p := { a.program with code := other.code }
    unless matchesCode p arm dep == (kind == "later") do
      throw (IO.userError "only the final addition is past the call")
    for (n, arg, reply, result) in examples do
      let some ⟨t, v⟩ := sample [p, a.provider] arm p n (fun _ => 0)
        | throw (IO.userError "expected a complete control run")
      unless input arm v.entry == arg && v.reply.reg 0 == reply && t.reg 0 == result &&
          t.trace == a.zero.trace && t.rip == 3072 && t.reg RSP == 2048 do
        throw (IO.userError s!"different model result for {kind} at {n}")
      visits := visits + 1
  IO.println s!"{label}: {visits} control visits, zero gives {(edge+1) % limit}"

def replay (args : List String) : IO Unit := do
  let root :: changes :: names := args | throw (IO.userError "expected two folders and four names")
  let pairs := root ++ "/pairs"
  let paths := [root ++ "/client", root ++ "/index", pairs]
  CountDelivery.each (paths ++ names) fun table label a runs => do
    report label a runs
    controls table pairs changes label a

end CountVisit

#print axioms CountVisit.Visit.whole
#print axioms CountVisit.via
#print axioms CountVisit.first
#print axioms CountVisit.asked
#print axioms CountVisit.image
#print axioms CountVisit.returns
#print axioms CountVisit.alternative
#print axioms CountVisit.possible
#print axioms CountVisit.candidates
