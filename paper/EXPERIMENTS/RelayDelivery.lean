import RelayClient
import SessionDelivery

/-! Both services must be available at once. Use the existing leaf
proofs with a new placement and one shared feed, then apply the frozen
caller. The external dispatch and its physical addresses remain a test. -/
namespace Session
open Ode

/-- In slot order: start A, start B, common feed, query A, query B. -/
structure Five where
  a : Fn
  b : Fn
  u : Fn
  f : Fn
  g : Fn

def Five.world (v : Five) : List Program :=
  [(entryOf v.a 4096).p, (entryOf v.b 4224).p, (entryOf v.u 4352).p,
   (entryOf v.f 4480).p, (entryOf v.g 4608).p]

def Five.atIndex (v : Five) (arm i : Bool) : Kit :=
  ⟨arm, v.world, if i then entryOf v.b 4224 else entryOf v.a 4096,
    entryOf v.u 4352, if i then entryOf v.g 4608 else entryOf v.f 4480⟩

def Fits (world : List Program) : Prop :=
  ∀ p ∈ world, ∀ oi ∈ p.code, oi.1 < oi.2.next ∧ oi.2.next ≤ 128

local instance (world : List Program) : Decidable (Fits world) := by unfold Fits; infer_instance

def Five.accept (v : Five) (arm inv : Bool) : Bool :=
  decide [v.a.name, v.b.name, v.u.name, v.f.name, v.g.name].Nodup && decide (Fits v.world) &&
  accepts arm (.start inv) v.a && accepts arm (.start (!inv)) v.b && accepts arm .feed v.u &&
  accepts arm (.query inv) v.f && accepts arm (.query (!inv)) v.g

variable {v : Five} {arm inv : Bool}

/-- Every instruction interval lies in its own slot. Each slot ends
before or at the start of every later slot. -/
theorem slots (ok : v.accept arm inv = true) :
    Fits v.world ∧ v.world.Pairwise (fun p q => p.base + 128 ≤ q.base) := by
  simp only [Five.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1.1.2, ?_⟩
  simp [Five.world, entryOf, List.pairwise_cons]

/-- Each application of `verified` looks up its program in the full
five-entry world. The shared operation has one name and one address. -/
theorem service (ok : v.accept arm inv = true) (i : Bool) :
    let k := v.atIndex arm i
    Delivery k ∧ Implements k (raw (if i then !inv else inv)) := by
  simp only [Five.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨names, _⟩, a⟩, b⟩, u⟩, f⟩, g⟩ := ok
  simp [List.nodup_cons] at names
  obtain ⟨⟨ab, au, af, ag⟩, ⟨bu, bf, bg⟩, ⟨uf, ug⟩, fg⟩ := names
  have high : High v.world := by simp [High, Five.world, entryOf]
  have feed := verified (k := v.atIndex arm i) (op := .feed) v.u 4352 u high (by decide)
    (by simp [Five.atIndex, Five.world, entryOf, findProgram, au, bu])
  cases i
  · have start := verified (k := v.atIndex arm false) (op := .start inv) v.a 4096 a high (by decide)
      (by simp [Five.atIndex, Five.world, entryOf, findProgram])
    have query := verified (k := v.atIndex arm false) (op := .query inv) v.f 4480 f high (by decide)
      (by simp [Five.atIndex, Five.world, entryOf, findProgram, af, bf, uf])
    exact ⟨complete start feed query, implement start feed query⟩
  · have start := verified (k := v.atIndex arm true) (op := .start (!inv)) v.b 4224 b high (by decide)
      (by simp [Five.atIndex, Five.world, entryOf, findProgram, ab])
    have query := verified (k := v.atIndex arm true) (op := .query (!inv)) v.g 4608 g high (by decide)
      (by simp [Five.atIndex, Five.world, entryOf, findProgram, ag, bg, ug, fg])
    exact ⟨complete start feed query, implement start feed query⟩

theorem connected (ok : v.accept arm inv = true) : Deployment (v.atIndex arm) :=
  deploy (fun _ _ => ⟨rfl, rfl⟩) (fun i => (service ok i).1)

/-- The original two worlds do not themselves form one deployment. -/
def Five.separate (v : Five) (arm i : Bool) : Kit :=
  if i then kit arm v.b v.u v.g else kit arm v.a v.u v.f

theorem apart (ok : v.accept arm inv = true) :
    (∀ i, Delivery (v.separate arm i)) ∧ ¬ Deployment (v.separate arm) := by
  simp only [Five.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨names, _⟩, a⟩, b⟩, u⟩, f⟩, g⟩ := ok
  simp [List.nodup_cons] at names
  obtain ⟨⟨ab, au, af, _⟩, ⟨bu, _, bg⟩, ⟨uf, ug⟩, _⟩ := names
  constructor
  · intro i
    cases i
    · have h : bound arm inv inv v.a v.u v.f = true := by simp [bound, au, af, uf, a, u, f]
      obtain ⟨i, j, k⟩ := from_jobs _ _ _ _ _ _ h
      exact complete i j k
    · have h : bound arm (!inv) (!inv) v.b v.u v.g = true := by simp [bound, bu, bg, ug, b, u, g]
      obtain ⟨i, j, k⟩ := from_jobs _ _ _ _ _ _ h
      exact complete i j k
  · intro common
    have eq := congrArg (List.map Program.name) (common.1 false true).2
    simp [Five.separate, kit, entryOf, ab] at eq

/-! Compare the three machine traces at fixed dispatch and cell roles.
These traces do not include the external caller's instructions. -/

def EndOf (k : Kit) (e : Entry) (a : Args) (s t : State) : Prop :=
  EndsP k.world e.p (enter k.arm e.p a s).plain t

theorem after_return {k : Kit} {e : Entry} {a : Args} {s t : State} {Q : State → Prop}
    (call : Call k e a s Q) (done : EndOf k e a s t) : Ready t ∧ t.data = s.data := by
  obtain ⟨u, ⟨⟨_, _, _, ready, _, _⟩, data⟩, rfl⟩ :=
    runsPlain_endsP (runsPlain_data call.2.2.2.2.2) done
  exact ⟨ready, data⟩

def Cross (k l : Kit) (side : Bool) (s v : State) : Prop :=
  ∃ t u, EndOf k k.query (ask side) s t ∧ EndOf l l.start begin t u ∧
    EndOf l l.feed (push false (BitVec.ofNat 8 (t.reg 0))) u v

def Quiet (k l : Kit) : Prop :=
  ∀ side s s', Ready s → Ready s' → s.data = s'.data → s.trace = s'.trace →
    ∀ v v', Cross k l side s v → Cross k l side s' v' → v.trace = v'.trace

theorem quiet {k l : Kit} {p : Checksum.Ops B} (a : Delivery k) (b : Delivery l)
    (machine : Implements k p) : Quiet k l := by
  rintro side s s' hs hs' data past v v' ⟨t, u, ask1, start1, feed1⟩ ⟨t', u', ask2, start2, feed2⟩
  have query := a.2.2.2 side s s' hs hs' data past t t' ask1 ask2
  obtain ⟨ht, dt⟩ := after_return (machine.query s side hs) ask1
  obtain ⟨ht', dt'⟩ := after_return (machine.query s' side hs') ask2
  have same := dt.trans (data.trans dt'.symm)
  have start := b.2.1 t t' ht ht' same query u u' start1 start2
  obtain ⟨hu, du⟩ := after_return (b.1 t ht .stop) start1
  obtain ⟨hu', du'⟩ := after_return (b.1 t' ht' .stop) start2
  exact b.2.2.1 false _ _ u u' hu hu' (du.trans (same.trans du'.symm)) start v v' feed1 feed2

/-- Enter 1 in the old service. Either lose the answer and feed zero,
or feed the answer but ask about the old cell after the update. -/
def Mistake (k l : Kit) (lost : Bool) : Prop :=
  ∀ s, Ready s → Call k k.start begin s fun a =>
    Call k k.feed (push false 1) a fun b =>
    Call k k.query (ask true) b fun t => t.reg 0 = 1 ∧
    Call l l.start begin t fun u =>
    Call l l.feed (push false (if lost then 0 else BitVec.ofNat 8 (t.reg 0))) u fun v =>
    Call l l.query (ask lost) v fun w => w.reg 0 = 0

theorem mistake {k l : Kit} {p : Checksum.Ops B} (a : Agreement k)
    (b : Implements l p) (correct : Checksum.Correct p) (lost : Bool) : Mistake k l lost := by
  intro s ready
  apply (a s ready (.feed 1 (.query fun _ => .stop))).bind
  intro _ _ _ feed
  rw [follows] at feed
  apply feed.bind
  intro _ _ _ query
  rw [follows] at query
  apply query.bind
  intro t ht _ reply
  refine ⟨reply.1, ?_⟩
  apply (b.start t ht).bind
  intro u hu _ seed
  let saved := if lost then (0 : B) else BitVec.ofNat 8 (t.reg 0)
  apply (b.feed u false saved hu).bind
  intro v hv frame next
  apply (b.query v lost hv).bind
  intro w _ _ answer
  have zero : p.finish (cell v lost) = 0 := by
    cases lost
    · have same : cell v false = cell u false := by
        unfold cell; rw [frame _ (by simp [push, addr])]
      rw [same, seed]
      exact correct []
    · change cell v true = p.update (cell u false) 0 at next
      rw [next, seed]
      exact correct [0]
  rw [answer, zero]; rfl

/-- Keep every program in place but select the other query. -/
def Five.crossed (v : Five) (arm i : Bool) : Kit :=
  { v.atIndex arm i with query := (v.atIndex arm (!i)).query }

theorem wrong_queries (ok : v.accept arm inv = true) (i : Bool) :
    ¬ Agreement (v.crossed arm i) := by
  simp only [Five.accept, accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_, a⟩, b⟩, _⟩, f⟩, g⟩ := ok
  cases i
  · exact incompatible inv a.1.1.1 g.1.1.1
  · apply incompatible (!inv) b.1.1.1
    rw [Bool.not_not]
    exact f.1.1.1

/-- What the replay must establish for each choice of entries. -/
structure Result (v : Five) (arm : Bool) : Prop where
  extent : Fits v.world
  order : v.world.Pairwise (fun p q => p.base + 128 ≤ q.base)
  live : Deployment (v.atIndex arm)
  trace : ∀ i j, Quiet (v.atIndex arm i) (v.atIndex arm j)
  fault : ∀ i j lost, Mistake (v.atIndex arm i) (v.atIndex arm j) lost
  swapped : ∀ i, ¬ Agreement (v.crossed arm i)
  contrast : (∀ i, Delivery (v.separate arm i)) ∧ ¬ Deployment (v.separate arm)

theorem deliver (ok : v.accept arm inv = true) : Result v arm where
  extent := (slots ok).1
  order := (slots ok).2
  live := connected ok
  trace i j := quiet (service ok i).1 (service ok j).1 (service ok i).2
  fault i j := mistake (service ok i).1.1 (service ok j).2 (law _)
  swapped := wrong_queries ok
  contrast := apart ok

end Session

#print axioms Session.slots
#print axioms Session.service
#print axioms Session.connected
#print axioms Session.apart
#print axioms Session.after_return
#print axioms Session.quiet
#print axioms Session.mistake
#print axioms Session.wrong_queries
#print axioms Session.deliver

/-! Read the same leaf files used by the three-entry experiment. The
lab harness compares every role and address with the layout it used. -/
namespace Session
open Ode

/-- Test the straight-line routines with actual permissions. Choose zero
for free machine choices. The test is separate from the trace theorem. -/
private def runLeaf (k : Kit) (e : Entry) (a : Args) (prior : State) : Option State := do
  let initial := enter k.arm e.p a prior
  let perm := e.c.perm [] initial
  let mut s := initial
  for oi in e.p.code do
    guard (s.rip == e.p.base + oi.1)
    let op ← e.p.fetch s.rip
    match ← exec perm e.p op (fun _ => 0) s with
    | .next t => s := t
    | .returned t =>
      guard (t.rip == 3072 && t.reg RSP == 2048)
      return t
  none

private def observe (k l : Kit) (side : Bool) (x : B) : Option (List (Nat × Nat)) := do
  let a ← runLeaf k k.start begin (fresh (fun _ => 113))
  let b ← runLeaf k k.feed (push false x) a
  let c ← if side then some b else runLeaf k k.feed (push true 0) b
  -- Measure just the three calls, starting from the selected live cell.
  let t ← runLeaf k k.query (ask side) { c with trace := [] }
  guard (t.reg 0 == x.toNat)
  let u ← runLeaf l l.start begin t
  let v ← runLeaf l l.feed (push false (BitVec.ofNat 8 (t.reg 0))) u
  let w ← runLeaf l l.query (ask true) v
  guard (w.reg 0 == x.toNat)
  return v.trace

private def placement (label : String) (v : Five) (arm : Bool) (_ : Result v arm) : IO Unit := do
  let sites := v.world.map fun p => s!"{p.base}:{p.name}"
  IO.println (String.intercalate " " ("shown" :: label :: sites))
  for i in [false, true] do
    for j in [false, true] do
      for side in [false, true] do
        let sample := observe (v.atIndex arm i) (v.atIndex arm j) side
        let some first := sample 0 | throw (IO.userError "model call failed")
        for x in [1:256] do
          unless sample (BitVec.ofNat 8 x) == some first do throw (IO.userError "model or trace")
        let events := String.intercalate " " (first.map fun e => s!"{e.1}:{e.2}")
        IO.println s!"trace {label} {i} {j} {side} {events}"

def fiveReplay (root : String) : IO Unit := do
  for (arm, arch, path) in [(false, "x86_64", "../core/x86.tab"),
                            (true, "arm64", "../arm64/arm64.tab")] do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let a ← leaf tab root arch "clear"
    let b ← leaf tab root arch "set"
    let f ← leaf tab root arch "get"
    let g ← leaf tab root arch "invert"
    for key in ["feed", "feed2"] do
      let u ← leaf tab root arch key
      for (inv, order) in [(false, "AB"), (true, "BA")] do
        let v : Five := if inv then ⟨b, a, u, g, f⟩ else ⟨a, b, u, f, g⟩
        let label := s!"{arch}/{key}/{order}"
        if h : v.accept arm inv = true then
          placement label v arm (deliver h)
        else throw (IO.userError s!"five-entry binding failed: {label}")

end Session
