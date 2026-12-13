import CountClient
import BitDelivery

/-! A control that adds the rounding bias in one word. Compare the
actual result with the requested count on the entire word domain. -/
namespace CountWrap
open Ode CountClient
open BitPromise (AtWord)
open BitDelivery (Leaf)
open BlakeClient (limit)
open BlakeCount (count wrapped)
open ContractFirst (input)
open HelperDelivery (High Execution start)
open Reduction (lit literal branch add rem quot)

variable {arm : Bool} {d m : Nat} {w : List Program} {p : Program}
  {f : Fn} {s t : State} {name : String}

private abbrev arg := SExpr.name "a0"

def expr (d : Nat) : SExpr :=
  .ifx (.bin "==" arg (lit 0)) (lit 1)
    (.bin "/" (.bin "%" (.bin "+" arg (lit (d-1))) (lit limit)) (lit d))

def actual (arm : Bool) (d : Nat) : Contract :=
  { offered arm d with returns := some (expr d) }

def restricted (arm : Bool) (d m : Nat) : Contract :=
  { offered arm d with bounds := [("a0", m)] }

abbrev first (d : Nat) := limit - d + 1

theorem reading (pos : 0 < d) (n : Nat) : AtWord (expr d) n (wrapped d n) := by
  have hx : AtWord arg n n := Value.name (by rfl)
  have biased := rem (add hx (literal (d-1))) limit (by decide)
  have proof := branch hx 0 (literal 1) (quot biased d pos)
  simpa only [expr, wrapped, beq_iff_eq] using proof

theorem answer (pos : 0 < d) (post : (actual arm d).post [] s t) :
    t.reg 0 = wrapped d (input arm s) := by
  have got : AtWord (expr d) (input arm s) (t.reg 0) := by
    have h := post.2.2.2.2.1 _ rfl
    cases arm <;> exact h
  exact Int.ofNat_inj.mp (Val.int.inj (got.unique (reading pos _)))

theorem pre : (restricted arm d m).pre p s ↔ (offered arm d).pre p s ∧ input arm s < m := by
  cases arm <;> simp [Contract.pre, restricted, offered, Contract.regOf, regOfIn,
    Contract.regions, regionsIn, Contract.outs, outsIn, Contract.fixeds, fixedsIn,
    Contract.valArrays, valArraysIn, Contract.tableAt, Contract.stackAt, Contract.slot,
    Contract.argRegs, argRegsX86, argRegsArm, input, and_assoc, and_left_comm, and_comm]

/-- A singleton proof has no earlier names. With no recursive premise,
changing only the function name has no effect on its success. -/
theorem rename {c : Contract} (leaf : Leaf name c f) (plain : c.decreases = none) (key : String) :
    Leaf key c { f with name := key } := by
  refine ⟨rfl, leaf.claim, ?_⟩
  have ok := leaf.verdict
  have h : f.contract.decreases = none := by rw [leaf.claim, plain]
  simp [verdictAll, verdictFrom, h] at ok ⊢
  split at ok <;> simp_all

variable (unit : d = 64 ∨ d = 1024)

/-- The rounding control returns zero precisely in the last d-1
cases. None of them is ruled out by the caller's entry conditions. -/
def Answers (w : List Program) (arm : Bool) (d : Nat) (p : Program) :=
  ∀ x, x < limit → Legal w arm d p x ∧ (∃ u, Execution w arm p x u) ∧
    ∀ t, Execution w arm p x t → t.reg 0 = wrapped d x ∧
      (t.reg 0 ≠ count d x ↔ first d ≤ x) ∧
      (first d ≤ x → t.reg 0 = 0 ∧ count d x = limit/d)

include unit in
theorem outcomes (high : High w) (fit : p.fits) (ok : Meets w [] (actual arm d) [] p) :
    Answers w arm d p := by
  have pos : 0 < d := by omega
  have range : d ≤ limit := by unfold limit; omega
  intro x small
  have legal : Legal w arm d p x := (domain high fit).mpr small
  have valid : (actual arm d).pre p (start arm p x) := by cases arm <;> exact legal.2.2
  have go := ok _ legal.1 legal.2.1 valid
  obtain ⟨_, _, run⟩ := Reduction.returns go
  refine ⟨legal, ⟨_, run⟩, ?_⟩
  intro t ran
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP go ran
  have value := answer pos post
  rw [(HelperDelivery.site _ _ _).1] at value
  have hit : u.plain.reg 0 = wrapped d x := value
  refine ⟨hit, ?_, fun over => ?_⟩
  · rw [hit, BlakeCount.wrong pos range small]; rfl
  · exact ⟨hit.trans ((BlakeCount.wraps pos range small).trans (ite_eq_left over)),
      BlakeCount.high unit over small⟩

include unit in
private theorem convert (ok : (actual arm d).post [] s t) (word : input arm s < limit)
    (low : input arm s < first d) : (restricted arm d m).post [] s t := by
  have pos : 0 < d := by omega
  have range : d ≤ limit := by unfold limit; omega
  have h : ¬limit - d < input arm s := Nat.not_lt.mpr (Nat.le_of_lt_succ low)
  have got := answer pos ok
  rw [BlakeCount.wraps pos range word, ite_eq_right h] at got
  have value := promised pos (input arm s)
  rw [← got] at value
  obtain ⟨pc, sp, saved, mem, _, small, _, vec, below, outs⟩ := ok
  refine ⟨pc, sp, saved, mem, ?_, small, ?_, vec, below, outs⟩
  · intro e he; cases he; cases arm <;> exact value
  · simp [restricted, offered]

include unit in
theorem smaller (ok : Meets w [] (actual arm d) [] p) (bound : m ≤ first d) :
    Meets w [] (restricted arm d m) [] p := by
  intro s loaded clear legal
  obtain ⟨original, low⟩ := pre.mp legal
  have valid : (actual arm d).pre p s := by cases arm <;> exact original
  have post := fun t h => convert (m := m) (t := t) unit h (original.2.1 _) (Nat.lt_of_lt_of_le low bound)
  cases arm <;> exact runsPlain_mono post (ok s loaded clear valid)

include unit in
theorem threshold (ok : Meets w [] (actual arm d) [] p) (quiet : TraceOk w [] (actual arm d) [] p)
    (runs : Answers w arm d p) :
    Meets w [] (restricted arm d m) [] p ∧ TraceOk w [] (restricted arm d m) [] p ↔ m ≤ first d := by
  constructor
  · rintro ⟨right, _⟩
    apply Nat.le_of_not_gt
    intro exceeds
    have small : first d < limit := by unfold first limit; omega
    obtain ⟨legal, ⟨t, run⟩, all⟩ := runs _ small
    have low : input arm (start arm p (first d)) < m := by rwa [(HelperDelivery.site _ _ _).1]
    have precond := pre.mpr ⟨legal.2.2, low⟩
    have bad := ((all t run).2.1).mpr (Nat.le_refl _)
    obtain ⟨u, post, rfl⟩ := runsPlain_endsP (right _ legal.1 legal.2.1 precond) run
    have promised : (offered arm d).post [] (start arm p (first d)) u := by cases arm <;> exact post
    have got := value (by omega : 0 < d) promised
    rw [(HelperDelivery.site _ _ _).1] at got
    exact bad got
  · intro bound
    refine ⟨smaller unit ok bound, ?_⟩
    intro a b la ca pa lb cb pb same
    have left := (pre.mp pa).1
    have right := (pre.mp pb).1
    cases arm <;> exact quiet a b la ca left lb cb right same

/-- All choices of proofs, places, helpers and verification order in the
same linked world, with no extra definitions or data. -/
def Possible (w : List Program) (arm : Bool) (d : Nat) (name : String) : Prop :=
  ∃ fs, Linked w fs ∧ verdictAll [] [] fs = none ∧
    ∃ g ∈ fs, g.name = name ∧ g.contract = offered arm d

include unit in
theorem excludes (runs : Answers w arm d p) (found : findProgram w name = some p) :
    ¬Meets w [] (offered arm d) [] p ∧ ¬Possible w arm d name := by
  have small : first d < limit := by unfold first limit; omega
  obtain ⟨legal, ⟨t, run⟩, all⟩ := runs _ small
  have bad := ((all t run).2.1).mpr (Nat.le_refl _)
  have no : ¬Meets w [] (offered arm d) [] p := fun ideal =>
    bad (CountClient.answer (by omega) ideal legal run).1
  refine ⟨no, ?_⟩
  rintro ⟨fs, link, yes, g, mem, target, claim⟩
  obtain ⟨q, hit, holds⟩ := verify_all_sound _ _ _ _ link yes g mem
  rw [target, found] at hit
  cases hit
  rw [claim] at holds
  exact no holds

structure Limits (w : List Program) (arm : Bool) (d : Nat) (name : String) (p : Program) : Prop where
  actualRuns : Answers w arm d p
  quiet : TraceOk w [] (offered arm d) [] p
  sharp : ∀ m, Meets w [] (restricted arm d m) [] p ∧
    TraceOk w [] (restricted arm d m) [] p ↔ m ≤ first d
  falseClaim : ¬Meets w [] (offered arm d) [] p
  noProof : ¬Possible w arm d name

include unit in
/-- The good proof is for a different promise. Use it in the placement
of the negative control, whose complete function differs only in the
contract and symbol. Do not infer the wrong answer from a refusal. -/
theorem classify {wordName : String} {bad : Fn}
    (word : Leaf wordName (actual arm d) f)
    (same : bad = { f with name := name, contract := offered arm d })
    (high : High w) (link : Linked w [bad]) (found : findProgram w name = some p) :
    Limits w arm d name p := by
  have located : Linked w [{ f with name := name }] := by
    have atName := link bad (List.mem_singleton_self _)
    rw [same] at atName
    intro g mem
    cases List.mem_singleton.mp mem
    exact atName
  have entry := (rename word rfl name).provides located
  obtain ⟨q, hit, fit, _, holds, quiet, _⟩ := entry
  rw [found] at hit
  cases hit
  have results := outcomes unit high fit holds
  have no := excludes unit results found
  exact ⟨results, by cases arm <;> exact quiet, fun _ => threshold unit holds quiet results, no.1, no.2⟩

private def report (label : String) (arm : Bool) (d : Nat) (name : String) (p : Program)
    (_ : Limits [p] arm d name p) : IO Unit := do
  let run := fun x => HelperDelivery.sample [p] p (start arm p x) p.code.length
  let zero ← run 0
  unless zero.state.reg 0 == 1 do throw (IO.userError "empty message differs")
  for x in [1, d-1, d, d+1, limit-d] do
    let r ← run x
    unless r.state.reg 0 == count d x && r.state.trace == zero.state.trace do
      throw (IO.userError "a reply or trace below the boundary differs")
  for k in [:d-1] do
    let x := first d + k
    let r ← run x
    unless x < limit && r.state.reg 0 == 0 && count d x == limit/d && r.state.trace == zero.state.trace do
      throw (IO.userError "a contrary return or trace differs")
  IO.println s!"wrong {label} {d} from {first d} to {limit-1}: {d-1} zeros instead of {limit/d}"

private def trial (tab : MachineTable) (arch : String) (arm : Bool) (dir : String) (d : Nat)
    (name wordName shortName : String) : IO Unit := do
  let ⟨unit⟩ ← HelperDelivery.confirm (d = 64 ∨ d = 1024) "different width"
  let ⟨word, proof⟩ ← BitDelivery.leaf tab (dir ++ "word/") wordName (actual arm d)
  let ⟨short, _⟩ ← BitDelivery.leaf tab (dir ++ "short/") shortName (restricted arm d (first d))
  let job ← HelperDelivery.readJob tab (dir ++ "wrong/") "leaf.statement" "leaf.proof" none
  let [bad] := job.fns | throw (IO.userError "expected one function")
  unless job.pieces.isEmpty && job.defs.isEmpty && job.sections.size == 1 &&
      decide (short.code = word.code) && (verdictAll [] [] [bad]).isSome do
    throw (IO.userError "different instructions or a different verdict")
  let ⟨same⟩ ← HelperDelivery.confirm
    (bad = { word with name := name, contract := offered arm d }) "control differs beyond name or promise"
  let p := Substitution.place bad 0
  let ⟨placed⟩ ← HelperDelivery.confirm (Reduction.binds [p] [bad] = true) "control does not fit"
  have high : High [p] := by simp [High, p, Substitution.place]
  have found : findProgram [p] name = some p := by simp [findProgram, p, Substitution.place, same]
  report arch arm d name p (classify unit proof same high ((Reduction.binds_iff _ _).mp placed) found)

def replay (args : List String) : IO Unit := do
  let [root, a, b, c, x, y, z] := args
    | throw (IO.userError "expected a directory and three names per width")
  for (arm, arch, table) in targets do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
    let dir := root ++ "/" ++ arch ++ "/"
    trial tab arch arm (dir ++ "64/") 64 a b c
    trial tab arch arm (dir ++ "1024/") 1024 x y z

end CountWrap

#print axioms CountWrap.reading
#print axioms CountWrap.answer
#print axioms CountWrap.pre
#print axioms CountWrap.rename
#print axioms CountWrap.outcomes
#print axioms CountWrap.smaller
#print axioms CountWrap.threshold
#print axioms CountWrap.excludes
#print axioms CountWrap.classify
