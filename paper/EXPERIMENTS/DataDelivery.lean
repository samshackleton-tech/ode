import Prepared

/-! The very same caller now invokes a supplier that may read a table.
The rights needed for that load are separate from its numerical value. -/
namespace DataDelivery
open Ode ContractFirst Prepared PieceLayout
variable {w : List Program} {arm : Bool} {p : Program} {s : State} {a : Nat}

private def fetched (p : Program) (i : Instr) (s : State) : State :=
  { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] }

/-- Look for a direct 64-bit read after k steps. Follow a call into the
callee. Stop at a return. Use the machine's own transitions with all
permissions and one choice for flags the instruction leaves free. -/
def readAt (w : List Program) (k : Nat) (p : Program) (s : State) : Option Nat :=
  match p.fetch s.rip with
  | none => none
  | some i =>
    match callTarget i with
    | some n =>
      match k, findProgram w n with
      | k+1, some q => readAt w k q (afterCall p q i s)
      | _, _ => none
    | none =>
      match exec Perm.all p i (fun _ => 0) s with
      | some (.next t) =>
        match k with
        | k+1 => readAt w k p t
        | 0 => match i.effect with
          | [.set (.name _) (.call "mem64" args)] => addrOf i.bind (fetched p i s) args
          | _ => none
      | _ => none

private theorem load_right {perm : Perm} {i : Instr} {u : Nat → Nat} {o : Outcome}
    {dst : String} {args : List Expr} (done : exec perm p i u s = some o)
    (effect : i.effect = [.set (.name dst) (.call "mem64" args)])
    (hit : addrOf i.bind (fetched p i s) args = some a) : allowed perm.read a 8 = true := by
  let t := fetched p i s
  have use : value perm i.bind t (.call "mem64" args) ≠ none := by
    intro h
    unfold exec at done
    rw [effect] at done
    change execAll perm i.bind p.base u 0 t _ = _ at done
    simp [execAll, execStmt, isUnknown, h] at done
  change addrOf i.bind t args = some a at hit
  cases eq : values perm i.bind t args with
  | none => simp [value, eq] at use
  | some vs =>
    simp only [addrOf, values_all args eq, Option.map_some, Option.some.injEq] at hit
    simpa [value, eq, show memSize "mem64" = some 8 by decide, hit] using use

/-- If this finite prefix reaches the load, every claim of safe execution
must allow that read, including when it occurs inside a nested call. -/
theorem required {perm : Perm} {Q : State → Prop} (run : RunsPlain w perm p Q s)
    {k : Nat} (seen : readAt w k p s = some a) : allowed perm.read a 8 = true := by
  induction run generalizing k with
  | step rights q post st i fetch safe _ _ next =>
    let u := fun _ : Nat => 0
    have ordinary : callTarget i = none := by
      cases h : callTarget i with
      | none => rfl
      | some n => exact (safe u (exec_call h _ _ _)).elim
    cases he : exec rights q i u st with
    | none => exact (safe u he).elim
    | some o =>
      rw [readAt, fetch] at seen
      simp only [ordinary, show exec Perm.all q i (fun _ => 0) st = some o from exec_all he] at seen
      cases o with
      | returned => cases seen
      | next t =>
        cases k with
        | succ n => exact next u t he seen
        | zero =>
          simp only at seen
          split at seen
          next _ _ h => exact load_right he h seen
          next => cases seen
  | call rights q post st i name r inner R kept fetch call found _ sub _ _ _ _ inside _ =>
    rw [readAt, fetch] at seen
    cases k with
    | zero => simp [call] at seen
    | succ n =>
      simp only [call, found] at seen
      have ok := inside (k := n) seen
      exact allowed_of _ _ _ fun x lo hi => sub x (allowed_at ok x lo hi)
  | tail rights q post st i name r inner fetch tail _ _ _ _ _ =>
    rw [readAt, fetch] at seen
    simp [tailTarget_not_call tail, exec_tail tail] at seen

variable {l : Layout} {x : Nat}

/-- Keep the right bytes in place. With just the old permissions, even a
postcondition that asks for nothing cannot make this entry safe. -/
theorem denied {k v : Nat} (ready : Ready w arm p l x s) (cell : (a, v) ∈ l.cells)
    (seen : readAt w k p s = some a) :
    Ready w arm p ⟨[], l.base⟩ x s ∧
    (∀ Q, ¬RunsPlain w ((offer arm).perm [] s) p Q s) ∧ ¬Meets w [] (offer arm) [] p := by
  have clear : (offer arm).clear w [] s := by
    intro addr h
    apply ready.clear
    rcases h with bytes | code
    · simp [inPieces] at bytes
    · exact .inr code
  have no (Q) : ¬RunsPlain w ((offer arm).perm [] s) p Q s := by
    intro run
    have must := allowed_at (required run seen) a (Nat.le_refl _) (by omega)
    rw [(permission ready cell).2.2] at must
    cases must
  have empty : Loaded [] s := by simp [Loaded]
  exact ⟨{ ready with loaded := empty, clear := clear }, no,
    fun meets => no _ (meets s empty clear ready.pre)⟩

/-- The two words used in this study have just one significant byte each. -/
def words (u v : Nat) : List Piece :=
  [⟨[u,0,0,0,0,0,0,0, v,0,0,0,0,0,0,0], 64⟩]

/-- Even when only the first word is read, loading both versions in the
same state would require the second words to agree. -/
theorem second {u v : Nat} (left : Loaded (words 1 u) s) (right : Loaded (words 1 v) s) : u = v := by
  have h : 8 < 16 := by decide
  exact ((left 0 _ rfl).2.2 8 h).symm.trans ((right 0 _ rfl).2.2 8 h)

open Reduction (Slot placedOK placed_link imageAt)
open HelperDelivery (physical above)
deriving instance DecidableEq for Ode.Piece

/-- Compare complete decoded functions including proof items. No premise
about the verdict of the combined job is needed. -/
def bound (arm : Bool) (dep : String) (b : Fn) (lib joined : Job) : Bool :=
  decide (joined.fns = lib.fns ++ [b] ∧ joined.pieces = lib.pieces ∧
    joined.defs = [] ∧ lib.defs = [] ∧ lib.fns.length = 1 ∧
    ∃ f ∈ lib.fns, f.name = dep ∧ f.contract = demand arm)

structure Delivered (w : List Program) (arm : Bool) (p : Program) (b : Fn) (joined : Job)
    (base : Nat) : Prop where
  linked : Linked w joined.fns
  code : p.code = b.code
  fit : p.fits
  meets : Meets w joined.pieces (offer arm) [] p
  trace : TraceOk w joined.pieces (offer arm) [] p
  serves : Serves w arm p ⟨joined.pieces, fun _ => base⟩

/-- Use the original client's proof and a verdict on the supplier alone. -/
theorem deliver {dep name : String} {b : Fn} {lib joined : Job} {plan : List Slot} {base : Nat}
    (client : Client arm dep name b) (same : bound arm dep b lib joined = true)
    (supplier : verdictAll lib.pieces lib.defs lib.fns = none)
    (placed : placedOK (physical b lib) plan = true)
    (found : findProgram (imageAt (physical b lib) plan) name = some p)
    (ok : fits arm ⟨joined.pieces, fun _ => base⟩ = true) :
    Delivered (imageAt (physical b lib) plan) arm p b joined base := by
  simp only [bound, decide_eq_true_eq] at same
  obtain ⟨fs, pieces, _, _, _, offers⟩ := same
  let world := imageAt (physical b lib) plan
  have link : Linked world (b :: lib.fns) := placed_link placed
  have providers : Linked world lib.fns := fun g h => link g (List.mem_cons_of_mem _ h)
  have caller : Linked world [b] := by
    intro g h
    cases List.mem_singleton.mp h
    exact link _ (List.mem_cons_self ..)
  rw [← pieces] at supplier
  obtain ⟨q, hit, code, fit, goal, tr, live⟩ :=
    Prepared.close (l := ⟨joined.pieces, fun _ => base⟩) client (above _ _) supplier offers providers caller
  rw [found] at hit
  cases hit
  refine ⟨?_, code, fit, goal, tr, live.mpr ok⟩
  rw [fs]
  intro g h
  exact (List.mem_append.mp h).elim (providers g) (caller g)

/-- A single observed list with a proof that it covers all legal runs. -/
structure Observation (w : List Program) (arm : Bool) (p : Program) (l : Layout) where
  events : List (Nat × Nat)
  all : ∀ x s, Ready w arm p l x s → ∀ t, EndsP w p s.plain t → Answer x t ∧ t.trace = events

def moves (a b : Nat) (xs ys : List (Nat × Nat)) : Bool :=
  a != b && xs.count (a, 8) == 2 && ys == xs.map (fun e => if e == (a, 8) then (b, 8) else e)

def Motion (w : List Program) (arm : Bool) (p : Program) (l r : Layout) (a b : Nat) : Prop :=
  ∀ x s t, Ready w arm p l x s → EndsP w p s.plain t →
  ∀ y u v, Ready w arm p r y u → EndsP w p u.plain v → moves a b t.trace v.trace = true

/-- Even the arguments and scratch registers may differ across placements. -/
theorem moved {r : Layout} {b : Nat} (left : Observation w arm p l) (right : Observation w arm p r)
    (ok : moves a b left.events right.events = true) : Motion w arm p l r a b := by
  intro x s t good run y u v good' run'
  rw [(left.all x s good t run).2, (right.all y u good' v run').2]
  exact ok

/-! Replay on each pair. Use the actual decoded functions and a separate
schedule of expected positions, widths, table contents and addresses. -/

private def confirm (claim : Prop) [Decidable claim] (why : String) : IO (PLift claim) := do
  if h : claim then return ⟨h⟩ else throw (IO.userError why)

private def readJob (table : MachineTable) (st pf : String) : IO Job := do
  let j ← IO.ofExcept (← Job.readPair table st pf)
  IO.ofExcept (j.checkSections none)
  return j

private def sample (w : List Program) (p : Program) (s : State) (fuel : Nat) :
    IO (Reduction.Run w p s.plain fuel) := do
  let run := Reduction.sample w (fun _ => 0) p s.plain
  let some r := run fuel | throw (IO.userError "no model return")
  unless r.left == 0 && (run (fuel - 1)).isNone && r.state.reg RSP == 2048 && r.state.rip == 3072 do
    throw (IO.userError "fetch count or return state differs")
  return r

private def lost (label : String) (w : List Program) (arm : Bool) (p : Program) (l : Layout)
    (s t : State) (a : Nat) (_ : EndsP w p s.plain t) (_ : Answer 1 t)
    (_ : readAt w 3 p s = some a)
    (_ : Ready w arm p ⟨[], l.base⟩ 1 s ∧
      (∀ Q, ¬RunsPlain w ((offer arm).perm [] s) p Q s) ∧ ¬Meets w [] (offer arm) [] p) : IO Unit :=
  IO.println s!"denied {label} {a} {t.reg 0}"

private def observe (label : String) (w : List Program) (arm : Bool) (p : Program) (b : Fn)
    (j : Job) (base offset fuel : Nat) (high : HelperDelivery.High w)
    (ok : fits arm ⟨j.pieces, fun _ => base⟩ = true) (d : Delivered w arm p b j base) :
    IO (Observation w arm p ⟨j.pieces, fun _ => base⟩) := do
  let site : Layout := ⟨j.pieces, fun _ => base⟩
  let ref ← sample w p (start arm p site 0) fuel
  have zero := supply high d.fit ok (x := 0) (by decide)
  let obs : Observation w arm p site := ⟨ref.state.trace, shared d.serves zero ref.proof⟩
  unless ref.state.reg 0 == 0 do throw (IO.userError "wrong answer on zero")
  let events := obs.events.map fun (a, n) => s!"{a}:{n}"
  IO.println s!"closed {label} {base} {fuel} {String.intercalate " " events}"
  for n in [1, 2^62 - 1] do
    let s := start arm p site n
    let r ← sample w p s fuel
    unless r.state.reg 0 == 4*n && r.state.trace == obs.events do
      throw (IO.userError "model observation differs")
    if one : n = 1 then
      if !j.pieces.isEmpty then
        have good : Ready w arm p site 1 s := one ▸ supply high d.fit ok (x := n) (by omega)
        let a := base + offset
        let ⟨read⟩ ← confirm (readAt w 3 p s = some a) "wrong read address"
        let ⟨cell⟩ ← confirm ((a, 1) ∈ site.cells) "wrong selected byte"
        lost label w arm p site s r.state a r.proof (obs.all 1 s good _ r.proof).1 read
          (denied good cell read)
  return obs

private def motion (label : String) {r : Layout} {b : Nat}
    (_ : Motion w arm p l r a b) : IO Unit := IO.println s!"moved {label} {a} {b}"

private def refuted (label : String) (w : List Program) (p : Program) (arm : Bool) (l : Layout)
    (s t : State) (a : Nat) (_ : Ready w arm p l 1 s) (_ : EndsP w p s.plain t)
    (_ : readAt w 3 p s = some a) (_ : ¬Meets w l.pieces (offer arm) [] p) : IO Unit :=
  IO.println s!"wrong {label} {a} {t.reg 0}"

private def wrongRun (label : String) (w : List Program) (arm : Bool) (p : Program) (pieces : List Piece)
    (offset fuel : Nat) (high : HelperDelivery.High w) (fit : p.fits) : IO Unit := do
  let l : Layout := ⟨pieces, fun _ => 8192⟩
  let ⟨ok⟩ ← confirm (fits arm l = true) "no legal entry"
  let s := start arm p l 1
  let r ← sample w p s fuel
  let ⟨read⟩ ← confirm (readAt w 3 p s = some (8192 + offset)) "wrong control address"
  let ⟨bad⟩ ← confirm (r.state.reg 0 ≠ 4) "no counterexample"
  have good : Ready w arm p l 1 s := supply high fit ok (by decide)
  refuted label w p arm l s r.state _ good r.proof read (wrong good r.proof bad)

local instance (p : Program) : Decidable p.fits := by unfold Program.fits; infer_instance

private def trial (arch tab dep name root directory : String) (arm : Bool) : IO Unit := do
  let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
  let ⟨b, original⟩ ← readClient table arm dep name (root ++ "/" ++ arch)
  IO.println s!"caller {arch}"
  let leaf := if arm then 8 else 7
  let cases : List (String × Nat × List Piece × Nat) :=
    [("shift", leaf, [], 0), ("sum", leaf, [], 0), ("immediate", if arm then 16 else 15, [], 0)] ++
    (if arm then [] else [("first", 18, words 1 2, 0), ("other", 18, words 1 3, 0),
      ("later", 18, words 1 1, 8), ("zero", 18, words 0 2, 0), ("redirect", 18, words 1 2, 8)])
  for (tag, size, pieces, offset) in cases do
    let label := tag ++ "/" ++ arch
    let path := directory ++ "/" ++ label ++ "/"
    let lib ← readJob table (path ++ "x.statement") (path ++ "x.proof")
    let j ← readJob table (path ++ "quad.statement") (path ++ "raw.proof")
    let piece := if pieces.isEmpty then none else some 0
    unless decide (lib.pieces = pieces ∧ lib.fns.map Fn.piece = [piece]) do
      throw (IO.userError "piece bytes, alignment or selection differ")
    let ⟨same⟩ ← confirm (bound arm dep b lib j = true) "binding differs"
    let plan : List Slot := [⟨name, 0, if arm then 44 else 31⟩, ⟨dep, if arm then 48 else 32, size⟩]
    let ⟨placed⟩ ← confirm (placedOK (physical b lib) plan = true) "entry positions differ"
    let world := imageAt (physical b lib) plan
    have high := above (physical b lib) plan
    let fuel := b.code.length + 2 * (lib.fns.map (·.code.length)).sum
    match found : findProgram world name with
    | none => throw (IO.userError "missing client")
    | some p =>
      if tag == "zero" || tag == "redirect" then
        if (verdictAll lib.pieces lib.defs lib.fns).isNone then
          throw (IO.userError "wrong supplier passed")
        let ⟨fit⟩ ← confirm p.fits "program too large"
        wrongRun label world arm p j.pieces offset fuel high fit
      else
        let ⟨ok⟩ ← confirm (verdictAll lib.pieces lib.defs lib.fns = none) "supplier proof failed"
        let addr := if pieces.isEmpty then 0 else 8192
        let ⟨room⟩ ← confirm (fits arm ⟨j.pieces, fun _ => addr⟩ = true) "bad placement"
        have d := deliver original same ok placed found room
        let left ← observe label world arm p b j addr offset fuel high room d
        if !pieces.isEmpty then
          let ⟨next⟩ ← confirm (fits arm ⟨j.pieces, fun _ => 12288⟩ = true) "bad second placement"
          let right ← observe label world arm p b j 12288 offset fuel high next
            (deliver original same ok placed found next)
          let ⟨changes⟩ ← confirm (moves (8192 + offset) (12288 + offset) left.events right.events = true)
            "trace change differs"
          motion label (moved left right changes)
        if tag == "first" then
          wrongRun "omit" world arm p [] offset fuel high d.fit

def replay (args : List String) : IO Unit := do
  let [dep, name, root, directory] := args | throw (IO.userError "expected DEP NAME CALLERS PAIRS")
  trial "x86_64" "../core/x86.tab" dep name root directory false
  trial "arm64" "../arm64/arm64.tab" dep name root directory true

end DataDelivery

#print axioms DataDelivery.required
#print axioms DataDelivery.denied
#print axioms DataDelivery.second
#print axioms DataDelivery.deliver
#print axioms DataDelivery.moved
