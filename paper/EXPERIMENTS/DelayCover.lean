import TraceCover
import DelayCaller

/-! A common start for the two local proofs. The claim about the program
comes entirely from the local obligations, not a proof of its code. -/
namespace DelayCover
open Ode CallGuard DelayCaller TraceCover

variable {arm i : Bool} {w : List Program} {p : Program} {s t : State}

def slice (arm i : Bool) : Contract :=
  { wait arm with bounds := if i then [] else [("a0", 2)],
                  atLeast := if i then [("a0", 1)] else [] }

def part (arm i : Bool) (s : State) :=
  if i then 1 ≤ s.reg (arg arm) else s.reg (arg arm) < 2

def view (arm : Bool) (s : State) :=
  (s.rip, s.data, s.trace, s.reg RSP, (wait arm).backTo s)

def starts (w : List Program) (p : Program) (arm : Bool) : Family State Bool (Nat × (Nat → Nat) × List (Nat × Nat) × Nat × Nat) :=
  ⟨fun s => Loaded [] s ∧ (wait arm).clear w [] s ∧ (wait arm).pre p s,
    view arm, part arm⟩

theorem agree : (wait arm).traceAgree [] s t ↔ view arm s = view arm t := by
  let c := wait arm
  have clean : c.cleanAtEntry = [RSP] := by cases arm <;> rfl
  have cells : c.regions = [] := by cases arm <;> rfl
  have fixed : c.fixeds = [] := by cases arm <;> rfl
  change c.traceAgree [] s t ↔ _
  simp only [Contract.traceAgree, view, clean, cells, fixed, show c.traceExprs = [] from rfl,
    List.mem_singleton, List.not_mem_nil, false_implies, forall_const, and_true,
    forall_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨pc, data, past, sp, back, _⟩
    exact ⟨pc, data, past, sp, back⟩
  · rintro ⟨pc, data, past, sp, back⟩
    exact ⟨pc, data, past, sp, back, sp⟩

def shape (arm : Bool) (p : Program) (s : State) :=
  s.rip = p.base ∧ (∀ r, s.reg r < M64) ∧ 32 ≤ s.reg RSP ∧
  s.reg RSP + (wait arm).slot < M64 ∧ p.fits ∧ s.reg RSP % (if arm then 16 else 8) = 0

private theorem entry (c : Contract) (same : c = wait arm ∨ ∃ i, c = slice arm i) :
    c.pre p s ↔ shape arm p s ∧
      (∀ x b, (x,b) ∈ c.bounds → ∀ r, c.regOf x = some r → s.reg r < b) ∧
      (∀ x k, (x,k) ∈ c.atLeast → ∀ r, c.regOf x = some r → k ≤ s.reg r) := by
  have fields : c.regions = [] ∧ c.outs = [] ∧ c.fixeds = [] ∧ c.valArrays = [] ∧
      c.preLines = [] ∧ c.aligns = [] ∧ c.disjoint = [] ∧ c.regBounds = [] ∧
      c.stackAt s = 32 ∧ c.slot = (wait arm).slot ∧ c.arm64 = arm := by
    rcases same with rfl | ⟨i,rfl⟩ <;> cases arm <;> repeat' first | constructor | rfl
  obtain ⟨a,b,d,e,f,g,h,j,k,l,m⟩ := fields
  simp only [Contract.pre, shape, a,b,d,e,f,g,h,j,k,l,m, Contract.tableAt]
  simp [and_assoc, and_left_comm, and_comm]

theorem base : (wait arm).pre p s ↔ shape arm p s := by
  rw [entry _ (Or.inl rfl)]
  simp [show (wait arm).bounds = [] from rfl, show (wait arm).atLeast = [] from rfl]

theorem restrictPre : (slice arm i).pre p s ↔ (wait arm).pre p s ∧ part arm i s := by
  rw [entry _ (Or.inr ⟨i,rfl⟩), base]
  have reg : (slice arm i).regOf "a0" = some (arg arm) := by cases arm <;> rfl
  rw [show (slice arm i).bounds = (if i then [] else [("a0", 2)]) from rfl,
    show (slice arm i).atLeast = (if i then [("a0", 1)] else []) from rfl]
  cases i <;> simp [reg, part]

theorem permissions : (slice arm i).perm [] s = (wait arm).perm [] s := by
  cases arm <;> rfl

theorem clearance : (slice arm i).clear w [] s = (wait arm).clear w [] s := by
  cases arm <;> rfl

theorem comparison : (slice arm i).traceAgree [] s t ↔ (wait arm).traceAgree [] s t := by
  cases arm <;> rfl

theorem result : (slice arm i).post [] s = (wait arm).post [] s := by
  cases arm <;> rfl

def middle (arm : Bool) (s : State) :=
  { s with reg := fun r => if r = arg arm then 1 else s.reg r }

theorem sameAccess : (wait arm).perm [] (middle arm s) = (wait arm).perm [] s := by
  let c := wait arm
  have sp : (middle arm s).reg RSP = s.reg RSP := by cases arm <;> rfl
  have fields : c.regions = [] ∧ c.fixeds = [] ∧ c.inouts = [] ∧ c.tables = [] ∧
      c.valArrays = [] ∧ c.outs = [] := by cases arm <;> repeat' first | constructor | rfl
  obtain ⟨a,b,d,e,f,g⟩ := fields
  change c.perm [] _ = c.perm [] _
  simp [Contract.perm, Contract.inFrame, Contract.inFixed, Contract.inLane,
    Contract.inValArray, Contract.inOut, a,b,d,e,f,g,sp, show ∀ x, c.stackAt x = 32 from fun _ => rfl,
    inPieces]

theorem shared (h : (starts w p arm).legal s) :
    (starts w p arm).legal (middle arm s) ∧ view arm s = view arm (middle arm s) := by
  obtain ⟨loaded, clear, enter⟩ := h
  refine ⟨⟨loaded, ?_, base.mpr ?_⟩, ?_⟩
  · cases arm <;> exact clear
  · obtain ⟨pc,small,lo,hi,fit,al⟩ := base.mp enter
    refine ⟨pc, ?_, ?_, ?_, fit, ?_⟩
    · intro r; unfold middle; dsimp only; split
      · decide
      · exact small r
    · cases arm <;> exact lo
    · cases arm <;> exact hi
    · cases arm <;> exact al
  · cases arm <;> rfl

theorem connected (w : List Program) (p : Program) (arm : Bool) :
    Connected (starts w p arm) := by
  apply (bridge _).mpr
  constructor
  · intro s h
    by_cases low : s.reg (arg arm) < 2
    · exact ⟨false, h, low⟩
    · exact ⟨true, h, by change 1 ≤ s.reg (arg arm); omega⟩
  intro i s t left _ _
  obtain ⟨legal,eq⟩ := shared left.1
  have both (j : Bool) : (starts w p arm).inCase j (middle arm s) := by
    refine ⟨legal, ?_⟩
    change part arm j (middle arm s)
    cases j <;> simp [part, middle]
  exact ⟨_, both i, both (!i), eq⟩

def good (w : List Program) (p : Program) (arm : Bool) (s : State) :=
  RunsPlain w ((wait arm).perm [] s) p ((wait arm).post [] s) s

def observed (w : List Program) (p : Program) (s : State) (events : List (Nat × Nat)) :=
  ∃ t, EndsP w p s.plain t ∧ t.trace = events

def Service (w : List Program) (p : Program) (c : Contract) :=
  Meets w [] c [] p ∧ TraceOk w [] c [] p

theorem withinCase (h : Service w p (slice arm i)) :
    Law (starts w p arm) ((starts w p arm).inCase i) (good w p arm) (observed w p) := by
  constructor
  · rintro s ⟨⟨loaded, clear, pre⟩, side⟩
    have run := h.1 s loaded (clearance.symm ▸ clear) (restrictPre.mpr ⟨pre,side⟩)
    rw [permissions, result] at run
    obtain ⟨t, _, path⟩ := Reduction.returns run
    exact ⟨run, _, t.plain, path, rfl⟩
  · rintro a b ⟨⟨la,ca,pa⟩,ia⟩ ⟨⟨lb,cb,pb⟩,ib⟩ eq _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (h.2 a b la (by rw [clearance]; exact ca) (restrictPre.mpr ⟨pa,ia⟩)
      lb (by rw [clearance]; exact cb) (restrictPre.mpr ⟨pb,ib⟩)
      (comparison.mpr (agree.mpr eq)) x y hx hy).1

/-- The low case alone supplies a run at the overlap for each legal start.
The choice of run need not depend on the other endpoint. -/
theorem middleRun (h : Service w p (slice arm false)) (enter : (starts w p arm).legal s) :
    let z := middle arm s
    z.reg (arg arm) = 1 ∧ (wait arm).traceAgree [] s z ∧
    (wait arm).perm [] z = (wait arm).perm [] s ∧
    ∃ t, EndsP w p z.plain t ∧ (wait arm).post [] z t := by
  obtain ⟨legal,eq⟩ := shared enter
  have one : (middle arm s).reg (arg arm) = 1 := by simp [middle]
  have low : part arm false (middle arm s) := by simp [part, one]
  have run := ((withinCase h).each _ ⟨legal, low⟩).1
  obtain ⟨t, post, path⟩ := Reduction.returns run
  refine ⟨one, agree.mpr eq, sameAccess, t.plain, path, ?_⟩
  exact post

/-- No statement about the instructions or any supplier is needed here. -/
theorem liftCases (h : ∀ i, Service w p (slice arm i)) : Service w p (wait arm) := by
  have globalLaw := combine (connected w p arm) (fun i => withinCase (h i))
  constructor
  · intro s l c e
    exact (globalLaw.each s ⟨l,c,e⟩).1
  · intro a b la ca ea lb cb eb eq x y hx hy
    exact ⟨globalLaw.equal a b ⟨la,ca,ea⟩ ⟨lb,cb,eb⟩ (agree.mp eq) _ _
      ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩, fun bad => Bool.noConfusion bad⟩

end DelayCover

#print axioms DelayCover.agree
#print axioms DelayCover.restrictPre
#print axioms DelayCover.permissions
#print axioms DelayCover.clearance
#print axioms DelayCover.comparison
#print axioms DelayCover.result
#print axioms DelayCover.sameAccess
#print axioms DelayCover.shared
#print axioms DelayCover.connected
#print axioms DelayCover.withinCase
#print axioms DelayCover.middleRun
#print axioms DelayCover.liftCases
