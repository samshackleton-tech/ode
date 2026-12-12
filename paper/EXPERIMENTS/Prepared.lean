import FuturePieces
import HelperDelivery
import PieceLayout

/-! Prepare the existing scalar client for a supplier with read-only data.
Use the original caller statement and proof. All positions refer to the
machine model, with code at or above 4,096 and stack top 2,048. -/
namespace Prepared
open Ode ContractFirst PieceLayout

variable {w : List Program} {l : Layout} {arm : Bool} {p : Program} {x : Nat} {s : State}

def sp (arm : Bool) := if arm then 2048 else 2040

/-- The frame ends at the stack pointer. The x86-64 return slot follows it. -/
def Apart (arm : Bool) (l : Layout) : Prop :=
  ∀ a v, (a, v) ∈ l.cells → a < sp arm - 16 ∨ 2048 ≤ a

def fits (arm : Bool) (l : Layout) : Bool :=
  l.fits && l.cells.all fun c => c.1 < sp arm - 16 || 2048 ≤ c.1

theorem fits_iff : fits arm l = true ↔ l.Compatible ∧ Apart arm l := by
  simp only [fits, Bool.and_eq_true, Layout.fits_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Apart]
  exact and_congr_right fun _ => ⟨fun h a v => h (a, v), fun h c => h c.1 c.2⟩

private theorem avoids (rsp : s.reg RSP = sp arm) (a : Nat) :
    ((offer arm).inFrame s a = false ∧ (offer arm).inOut s a = false ∧
      ¬(s.reg RSP ≤ a ∧ a < s.reg RSP + (offer arm).slot)) ↔ a < sp arm - 16 ∨ 2048 ≤ a := by
  have outs : (offer arm).outs = [] := by cases arm <;> rfl
  have sz : (offer arm).stackAt s = 16 := rfl
  have top : sp arm + (offer arm).slot = 2048 := by cases arm <;> rfl
  simp only [Contract.inFrame, Contract.inOut, outs, List.any_nil, top, rsp, sz]
  cases arm <;> simp [sp] <;> omega

theorem clear_iff (high : HelperDelivery.High w) (rsp : s.reg RSP = sp arm) (atBase : s.data = l.base) :
    (offer arm).clear w l.pieces s ↔ Apart arm l := by
  constructor
  · intro clear a v h
    exact (avoids rsp a).mp (clear a (.inl ((l.covers atBase a).mpr ⟨v, h⟩)))
  · intro away a fixed
    apply (avoids rsp a).mpr
    rcases fixed with bytes | ⟨q, h, _, _, hlow, _⟩
    · obtain ⟨v, hv⟩ := (l.covers atBase a).mp bytes
      exact away a v hv
    · have := high q h
      right; omega

/-- The claim covers arbitrary scratch registers and memory consistent
with the given input, placement and ordinary entry conditions. -/
structure Ready (w : List Program) (arm : Bool) (p : Program) (l : Layout) (x : Nat) (s : State) : Prop where
  arg : input arm s = x
  rsp : s.reg RSP = sp arm
  back : (offer arm).backTo s = 3072
  atBase : s.data = l.base
  log : s.trace = []
  loaded : Loaded l.pieces s
  clear : (offer arm).clear w l.pieces s
  pre : (offer arm).pre p s

theorem needed (high : HelperDelivery.High w) (h : Ready w arm p l x s) :
    fits arm l = true ∧ x < 2^62 := by
  refine ⟨fits_iff.mpr ⟨l.necessary h.atBase h.loaded, (clear_iff high h.rsp h.atBase).mp h.clear⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, bound, _⟩ := h.pre
  rw [← h.arg]
  exact bound "a0" (2^62) (List.mem_cons_self ..) _ (by cases arm <;> rfl)

private theorem pre_install : (offer arm).pre p (l.install s) ↔ (offer arm).pre p s := by
  have regions : (offer arm).regions = [] := by cases arm <;> rfl
  have outs : (offer arm).outs = [] := by cases arm <;> rfl
  have fixed : (offer arm).fixeds = [] := by cases arm <;> rfl
  have vals : (offer arm).valArrays = [] := by cases arm <;> rfl
  have bounds : (offer arm).regBounds = [] := rfl
  have disjoint : (offer arm).disjoint = [] := rfl
  have lines : (offer arm).preLines = [] := rfl
  simp only [Contract.pre, regions, outs, fixed, vals, bounds, lines, disjoint, Contract.tableAt, List.not_mem_nil,
    false_implies, forall_const, List.getElem?_nil, reduceCtorEq]
  rfl

private theorem back_install (rsp : s.reg RSP = sp arm) (away : Apart arm l) :
    (offer arm).backTo (l.install s) = (offer arm).backTo s := by
  cases arm
  · change load (l.install s).mem (s.reg RSP) 8 = load s.mem (s.reg RSP) 8
    rw [show s.reg RSP = 2040 from rsp]
    apply load_congr
    intro a lo hi
    apply l.outside
    intro v hv
    have h := away a v hv
    simp [sp] at h
    omega
  · rfl

def start (arm : Bool) (p : Program) (l : Layout) (x : Nat) : State :=
  l.install (HelperDelivery.start arm p x)

theorem supply (high : HelperDelivery.High w) (fit : p.fits) (ok : fits arm l = true) (bound : x < 2^62) :
    Ready w arm p l x (start arm p l x) := by
  obtain ⟨loaded, away⟩ := fits_iff.mp ok
  obtain ⟨arg, back, rsp, _⟩ := HelperDelivery.site arm p x
  have here : (start arm p l x).reg RSP = sp arm := rsp
  have ret := (back_install (s := HelperDelivery.start arm p x) rsp away).trans back
  exact ⟨arg, here, ret, rfl, rfl, l.loaded loaded _, (clear_iff high here rfl).mpr away,
    pre_install.mpr (((HelperDelivery.domain high fit).mpr bound).2.2)⟩

theorem exact_domain (high : HelperDelivery.High w) (fit : p.fits) :
    (∃ s, Ready w arm p l x s) ↔ fits arm l = true ∧ x < 2^62 := by
  constructor
  · rintro ⟨_, h⟩; exact needed high h
  · rintro ⟨ok, bound⟩; exact ⟨_, supply high fit ok bound⟩

/-- All entries in this family agree where the trace policy asks. -/
theorem compare {y : Nat} {t : State} (a : Ready w arm p l x s) (b : Ready w arm p l y t) :
    (offer arm).traceAgree [] s t := by
  have same := a.rsp.trans b.rsp.symm
  refine ⟨a.pre.1.trans b.pre.1.symm, a.atBase.trans b.atBase.symm, a.log.trans b.log.symm,
    same, a.back.trans b.back.symm, ?_, ?_, ?_, ?_⟩
  · have regs : (offer arm).cleanAtEntry = [RSP] := by cases arm <;> rfl
    simpa [regs] using same
  · have empty : (offer arm).regions = [] := by cases arm <;> rfl
    simp [empty]
  · have empty : (offer arm).fixeds = [] := by cases arm <;> rfl
    simp [empty]
  · simp [offer, goal]

def Answer (x : Nat) (t : State) : Prop :=
  t.reg 0 = 4*x ∧ t.rip = 3072 ∧ t.reg RSP = 2048

theorem answer (ok : Meets w l.pieces (offer arm) [] p) (a : Ready w arm p l x s)
    {t : State} (run : EndsP w p s.plain t) : Answer x t := by
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP (ok s a.loaded a.clear a.pre) run
  have top : s.reg RSP + (offer arm).slot = 2048 := by rw [a.rsp]; cases arm <;> rfl
  exact ⟨(four post).trans (congrArg (4 * ·) a.arg), post.1.trans a.back, post.2.1.trans top⟩

/-- No proof of the exported contract can coexist with this wrong return. -/
theorem wrong (a : Ready w arm p l x s) {t : State} (run : EndsP w p s.plain t)
    (bad : t.reg 0 ≠ 4*x) : ¬Meets w l.pieces (offer arm) [] p :=
  fun ok => bad (answer ok a run).1

/-- Existence matters twice: a state for every input, and a returning
execution from every such state. All executions have the same trace. -/
def Serves (w : List Program) (arm : Bool) (p : Program) (l : Layout) : Prop :=
  (∀ x, (∃ s, Ready w arm p l x s) ↔ x < 2^62) ∧
  ∃ events, ∀ x s, Ready w arm p l x s → (∃ t, EndsP w p s.plain t) ∧
    ∀ t, EndsP w p s.plain t → Answer x t ∧ t.trace = events

theorem service_iff (high : HelperDelivery.High w) (fit : p.fits)
    (ok : Meets w l.pieces (offer arm) [] p) (tr : TraceOk w l.pieces (offer arm) [] p) :
    Serves w arm p l ↔ fits arm l = true := by
  constructor
  · intro service
    exact ((exact_domain high fit).mp ((service.1 0).mpr (by decide))).1
  intro possible
  have returns (x s) (good : Ready w arm p l x s) : ∃ t, EndsP w p s.plain t := by
    obtain ⟨u, _, run⟩ := Reduction.returns (ok s good.loaded good.clear good.pre)
    exact ⟨u.plain, run⟩
  have zero := supply high fit possible (x := 0) (by decide)
  obtain ⟨u, first⟩ := returns 0 _ zero
  refine ⟨fun x => (exact_domain high fit).trans (and_iff_right possible), u.trace, ?_⟩
  intro x s a
  refine ⟨returns x s a, fun t run => ⟨answer ok a run, ?_⟩⟩
  exact (tr s _ a.loaded a.clear a.pre zero.loaded zero.clear zero.pre (compare a zero) t u run first).1

theorem shared (service : Serves w arm p l) {s₀ t₀ : State} (a : Ready w arm p l 0 s₀)
    (first : EndsP w p s₀.plain t₀) : ∀ x s, Ready w arm p l x s →
    ∀ t, EndsP w p s.plain t → Answer x t ∧ t.trace = t₀.trace := by
  obtain ⟨_, trace, all⟩ := service
  have eq := ((all 0 _ a).2 _ first).2
  intro x s good t run
  exact ((all x s good).2 _ run).imp_right fun h => h.trans eq.symm

/-- The same conditional verdict is available for every future data list. -/
structure Client (arm : Bool) (dep name : String) (b : Fn) : Prop where
  entry : b.name = name
  goal : b.contract = offer arm
  proved : ∀ ps, verdictFrom ps [] [(dep, demand arm)] [b] = none

variable {dep name : String} {b : Fn}

theorem before {job : Job} {a : Fn} (ok : accepts job arm dep name = true)
    (pair : job.fns = [a,b]) (noData : b.piece = none) : Client arm dep name b := by
  obtain ⟨f, g, old, _, _, depEq, need, nameEq, promise, proof, _⟩ := caller _ _ _ _ ok
  rw [pair] at old
  obtain ⟨rfl, rfl⟩ : a = f ∧ b = g := by simpa using old
  refine ⟨nameEq, promise, ?_⟩
  unfold conditional at proof
  rw [depEq, need] at proof
  intro ps
  refine Eq.trans (FuturePieces.later ?_) proof
  intro x h
  cases List.mem_singleton.mp h
  exact noData

/-- Link only the imported promise. In the conclusion, both permissions
and legal inputs refer to the actual delivered list. -/
theorem close {defs : List Def} {lib : List Fn}
    (client : Client arm dep name b) (high : HelperDelivery.High w)
    (supplier : verdictAll l.pieces defs lib = none)
    (offers : ∃ f ∈ lib, f.name = dep ∧ f.contract = demand arm)
    (providers : Linked w lib) (linked : Linked w [b]) :
    ∃ p, findProgram w name = some p ∧ p.code = b.code ∧ p.fits ∧
      Meets w l.pieces (offer arm) [] p ∧ TraceOk w l.pieces (offer arm) [] p ∧
      (Serves w arm p l ↔ fits arm l = true) := by
  obtain ⟨f, mem, atF, goal⟩ := offers
  have gives := Selected.close (client.proved _) supplier (by
    intro n c h
    rw [List.lookup_cons] at h
    split at h
    next eq =>
      have hn : n = dep := by simpa using eq
      cases h
      exact ⟨f, mem, atF.trans hn.symm, goal, HelperDelivery.independent arm defs⟩
    next => cases h) providers linked b (List.mem_singleton_self _)
  obtain ⟨p, found, code, fit⟩ := linked b (List.mem_singleton_self _)
  obtain ⟨q, other, _, _, ok, tr, _⟩ := gives
  rw [found] at other
  cases other
  rw [client.goal] at ok tr
  rw [client.entry] at found
  exact ⟨p, found, code, fit, ok, tr, service_iff high fit ok tr⟩

/-- These bytes are readable without giving a write right. Dropping
the data list would remove their read permission for this client. -/
theorem permission (h : Ready w arm p l x s) {a v : Nat} (cell : (a, v) ∈ l.cells) :
    ((offer arm).perm l.pieces s).read a = true ∧
    ((offer arm).perm l.pieces s).write a = false ∧
    ((offer arm).perm [] s).read a = false := by
  have there := (l.covers h.atBase a).mpr ⟨v, cell⟩
  obtain ⟨frame, out, slot⟩ := h.clear a (.inl there)
  have regions : (offer arm).regions = [] := by cases arm <;> rfl
  have fixed : (offer arm).inFixed s a = false := by cases arm <;> rfl
  have lane : (offer arm).inLane s a = false := by cases arm <;> rfl
  have value : (offer arm).inValArray s a = false := by cases arm <;> rfl
  have empty : inPieces [] s a = false := rfl
  simp [Contract.perm, there, frame, out, regions, fixed, lane, value, empty]
  exact fun lo => Nat.le_of_not_lt (fun hi => slot ⟨lo, hi⟩)

def point (atByte : Nat) : Layout := ⟨[⟨[0], 1⟩], fun _ => atByte⟩

theorem one_byte (a : Nat) : fits arm (point a) = true ↔
    a + 1 < M64 ∧ (a < sp arm - 16 ∨ 2048 ≤ a) := by
  simp [fits, point, Layout.fits, Layout.cells, List.zipIdx]
  exact fun _ _ => Nat.mod_one a

/-- The model fetches from Program.code, not from State.mem. Clear
separates both from writes but does not separate them from each other. -/
theorem overlap_code (high : HelperDelivery.High w) (fit : p.fits) (base : p.base = 4096) :
    (∃ s, Ready w arm p (point 4096) 0 s) ∧
    ∀ s, Ready w arm p (point 4096) 0 s → (s.mem p.base).val = 0 := by
  constructor
  · exact (exact_domain high fit).mpr ⟨(one_byte _).mpr ⟨by decide, Or.inr (by decide)⟩, by decide⟩
  intro s h
  rw [base]
  exact (point 4096).required h.atBase h.loaded (by decide)

/-- The client used at delivery is the function that passed before
any supplier was read, not a new caller extracted from the assembly. -/
def readClient (table : MachineTable) (arm : Bool) (dep name folder : String) :
    IO { b : Fn // Client arm dep name b } := do
  let job ← IO.ofExcept (← Job.readPair table (folder ++ "/caller.statement") (folder ++ "/caller.proof"))
  IO.ofExcept (job.checkSections (some name))
  match pair : job.fns with
  | [_a, b] =>
    if ok : accepts job arm dep name = true then
      if bare : b.piece = none then return ⟨b, before ok pair bare⟩
      else throw (IO.userError "caller selects a piece")
    else throw (IO.userError "caller condition failed")
  | _ => throw (IO.userError "expected just the commission and caller")

private def describe (arch : String) {arm dep name} (b : Fn) (_ : Client arm dep name b) : IO Unit := do
  let locations := (List.range 41).filter fun k => fits arm (point (2016 + k))
  IO.println s!"{arch} {b.code.length} instructions {b.proof.length} items"
  IO.println (String.intercalate " " (locations.map fun k => toString (2016 + k)))

def replay (args : List String) : IO Unit := do
  let [dep, name, root] := args | throw (IO.userError "expected IMPORT EXPORT CALLERS")
  for (arch, arm, path) in [("x86_64", false, "../core/x86.tab"), ("arm64", true, "../arm64/arm64.tab")] do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let client ← readClient table arm dep name (root ++ "/" ++ arch)
    describe arch client.val client.property
  let allowed := (List.range 256).filter fun v => (PieceLayout.pair v).fits
  IO.println s!"common byte: {allowed}"

end Prepared

#print axioms Prepared.fits_iff
#print axioms Prepared.clear_iff
#print axioms Prepared.supply
#print axioms Prepared.exact_domain
#print axioms Prepared.answer
#print axioms Prepared.wrong
#print axioms Prepared.service_iff
#print axioms Prepared.shared
#print axioms Prepared.before
#print axioms Prepared.close
#print axioms Prepared.permission
#print axioms Prepared.one_byte
#print axioms Prepared.overlap_code
