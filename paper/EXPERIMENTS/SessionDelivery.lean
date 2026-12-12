import SessionClient
import WordMeaning  -- Contract equality and existence of a return state for RunsPlain

/-! Three ordinary, separately audited functions. Compare the complete
decoded contracts with the five equations commissioned before supply.
Use the machine theorems for the *same* world throughout the session. -/
namespace Session
open Ode

inductive Action where
  | start (invert : Bool)
  | feed
  | query (invert : Bool)

def Action.args (side : Bool) (b : B) : Action → Args
  | .start _ => begin
  | .feed => push side b
  | .query _ => ask side

def seed (inv : Bool) : B := if inv then 255 else 0

def raw (inv : Bool) : Checksum.Ops B :=
  ⟨seed inv, (· ^^^ ·), fun b => if inv then b ^^^ 255 else b⟩

theorem law (inv : Bool) : Checksum.Correct (raw inv) := by
  apply Checksum.Everywhere.correct
  cases inv with
  | false => exact ⟨rfl, fun _ _ => rfl⟩
  | true =>
    refine ⟨by decide, fun s b => ?_⟩
    change (s ^^^ b) ^^^ (255 : B) = (s ^^^ 255) ^^^ b
    rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm b]

def first (name : String) : SExpr := .index (.name name) (.num 0)

def write (v : SExpr) : Ensure := ⟨"a0", .num 0, .num 1, .list (.cons v .nil)⟩

def result (inv : Bool) : SExpr :=
  if inv then .bin "^" (first "a0") (.num 255) else first "a0"

def spec (arm : Bool) : Action → Contract
  | .start inv =>
    { arm64 := arm, args := [("a0", .out 1)], returns := none, stack := 0,
      ensures := [write (.num (seed inv).toNat)] }
  | .feed =>
    { arm64 := arm, args := [("a0", .out 1), ("a1", .bytesConst 1), ("a2", .number)],
      returns := none, stack := 0, bounds := [("a2", 256)], disjoint := [("a0", "a1", 1)],
      hidden := ["a1", "a2"], ensures := [write (.bin "^" (first "a1") (.name "a2"))] }
  | .query inv =>
    { arm64 := arm, args := [("a0", .bytesConst 1)], returns := some (result inv), stack := 0,
      hidden := ["a0"] }

variable (arm : Bool) (p : Program) (op : Action) (side : Bool) (b : B) (s : State)

theorem stack (a : Args) : (enter arm p a s).reg RSP = top arm := rfl

theorem back (a : Args) (ready : Ready s) : (spec arm op).backTo (enter arm p a s) = 3072 := by
  cases arm
  · cases op <;> exact ready.2
  · cases op <;> rfl

theorem small (h : Ready s) (r : Nat) :
    (enter arm p (op.args side b) s).reg r < M64 := by
  have u := h.1 r
  have v : b.toNat < 256 := b.isLt
  simp only [enter, M64] at u ⊢
  split
  · cases arm <;> decide
  split
  · decide
  cases op <;> cases side <;> simp only [Action.args, begin, push, ask, addr]
  all_goals repeat' first | split | omega

theorem access (op : Action) :
    let a := op.args side b
    Access arm a ((spec arm op).perm [] (enter arm p a s)) := by
  cases op <;> cases arm <;> constructor <;> intro j
  all_goals simp [Contract.perm, Contract.inFrame, Contract.stackAt, Contract.inOut, Contract.slot,
    Contract.regions, regionsIn, RegionLen.val, Contract.inFixed, Contract.fixeds, fixedsIn,
    Contract.inouts, inoutsIn, Contract.inValArray, Contract.valArrays, valArraysIn, Contract.inLane,
    Contract.tables, Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm, inPieces, spec,
    enter, Action.args, begin, push, ask, top, arg0, arg1, RSP, LINK]
  all_goals omega

theorem availableStep (h : Ready s) (fit : p.fits) :
    (spec arm op).pre p (enter arm p (op.args side b) s) := by
  refine ⟨rfl, small arm p op side b s h, ?_⟩
  have bound : b.toNat < 256 := b.isLt
  cases op <;> cases arm <;> cases side
  all_goals simp [Contract.stackAt, Contract.slot, Contract.regions, regionsIn, RegionLen.val,
    Contract.fixeds, fixedsIn, Contract.valArrays, valArraysIn, Contract.tableAt,
    Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm, Contract.regOf, regOfIn,
    Contract.bufSpan, bufSpanIn, Contract.bytesConsts, bytesConstsIn, spec, enter,
    Action.args, begin, push, ask, top, arg0, arg1, RSP, LINK, M64, addr, bound, fit]
  all_goals try constructor
  all_goals rintro _ _ _ rfl rfl rfl <;> simp <;> intros <;> omega

/-- The two calls have the same addresses. Only their data, including
both live bytes and input arguments, are allowed to differ. -/
theorem agrees (t : State) (b' : B) (hs : Ready s) (ht : Ready t)
    (data : s.data = t.data) (trace : s.trace = t.trace) :
    (spec arm op).traceAgree [] (enter arm p (op.args side b) s) (enter arm p (op.args side b') t) := by
  refine ⟨rfl, data, trace, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [back arm p op s _ hs, back arm p op t _ ht]
  all_goals cases op <;> cases arm <;>
    simp [Contract.cleanAtEntry, cleanIn, Contract.isRegionLen, Contract.hiddenAt,
      Contract.regOf, regOfIn, Contract.regions, regionsIn, Contract.fixeds, fixedsIn,
      Contract.argRegs, argRegsX86, argRegsArm, spec, enter, Action.args, begin, push,
      ask, top, arg0, arg1, RSP, LINK]
  all_goals rintro r (rfl | rfl | rfl) <;> rfl

/-- A destination never reaches the return slot or the code. -/
theorem below {j : Nat} (hi : 2040 ≤ j) : (op.args side b).dst ≠ some j := by
  cases op <;> cases side <;> simp [Action.args, push, begin, ask, addr] <;> omega

theorem noWrite {i : State} {a : Args} {c : Contract} {arm : Bool}
    (perm : Access arm a (c.perm [] i)) (j : Nat) (no : a.dst ≠ some j) :
    c.inFrame i j = false ∧ c.inOut i j = false := by
  simpa [Contract.perm] using mt (perm.2 j).mp no

def High (world : List Program) : Prop := ∀ q ∈ world, 4096 ≤ q.base

theorem clear {world : List Program} (above : High world) :
    (spec arm op).clear world [] (enter arm p (op.args side b) s) := by
  intro j fixed
  have hi : 4096 ≤ j := by
    rcases fixed with f | ⟨q, hq, i, _, fromBase, _⟩
    · simp [inPieces] at f
    · have := above q hq; omega
  have safe := noWrite (access arm p side b s op) j (below op side b (by omega))
  refine ⟨safe.1, safe.2, ?_⟩
  rw [stack]
  have slot : (spec arm op).slot ≤ 8 := by unfold Contract.slot; split <;> decide
  unfold top; split <;> omega

structure Verified (k : Kit) (e : Entry) (op : Action) : Prop where
  high : High k.world
  shape : e.c = spec k.arm op
  loc : findProgram k.world e.p.name = some e.p
  fit : e.p.fits
  meets : Meets k.world [] e.c [] e.p
  trace : ∀ a b, Loaded [] a → e.c.clear k.world [] a → e.c.pre e.p a →
    Loaded [] b → e.c.clear k.world [] b → e.c.pre e.p b → e.c.traceAgree [] a b →
    ∀ x y, EndsP k.world e.p a.plain x → EndsP k.world e.p b.plain y → x.trace = y.trace

variable {k : Kit} {e : Entry} {op : Action}

theorem Verified.quiet (h : Verified k e op) (side : Bool) (b b' : B) :
    SameTrace k e (op.args side b) (op.args side b') := by
  intro s t hs ht d tr
  apply h.trace _ _ (by simp [Loaded]) _ _ (by simp [Loaded])
  all_goals rw [h.shape]
  all_goals first | exact clear _ _ _ _ _ _ h.high | apply availableStep _ _ _ _ _ _ hs h.fit
                   | apply availableStep _ _ _ _ _ _ ht h.fit | exact agrees _ _ _ _ _ _ _ _ hs ht d tr

theorem Verified.call (h : Verified k e op) (side : Bool) (b : B) (s : State) (ready : Ready s)
    {Q : State → Prop}
    (step : ∀ t, (spec k.arm op).post [] (enter k.arm e.p (op.args side b) s) t → Q t) :
    Call k e (op.args side b) s Q := by
  let a := op.args side b
  let i := enter k.arm e.p a s
  have load0 : Loaded [] i := by simp [Loaded]
  have cl : e.c.clear k.world [] i := h.shape.symm ▸ clear k.arm e.p op side b s h.high
  have pre : e.c.pre e.p i := h.shape.symm ▸ availableStep k.arm e.p op side b s ready h.fit
  have perm : Access k.arm a (e.c.perm [] i) := h.shape.symm ▸ access k.arm e.p side b s op
  refine ⟨h.loc, load0, cl, pre, perm, runsPlain_mono ?_ (h.meets i load0 cl pre)⟩
  intro t post
  have frame (j : Nat) (no : a.dst ≠ some j) : t.mem j = s.mem j := by
    have safe := noWrite perm j no
    exact post.2.2.2.1 j safe.1 safe.2
  have slot : load t.mem 2040 8 = load s.mem 2040 8 :=
    load_congr _ _ _ _ fun j hi _ => frame j (below op side b hi)
  refine ⟨post, ?_, ?_, ⟨post.2.2.2.2.2.1, slot.trans ready.2⟩, frame, step t ?_⟩
  · rw [post.1, h.shape]; exact back _ _ _ _ _ ready
  · rw [post.2.1, h.shape, show i.reg RSP = top k.arm from rfl]
    cases k.arm <;> cases op <;> rfl
  · rw [← h.shape]; exact post

/-! Relate the actual return register or destination byte to the
mathematical transition. The input is the preceding state, not a new
memory reconstructed from the logical checksum. -/

theorem readValue {env : List (String × Val)} {name : String} {x : B}
    (h : env.lookup name = some (.bytes [x.toNat])) :
    Value [] env (first name) (.int x.toNat) :=
  Value.index (Value.name h) (Value.num (by decide : (0 : Int) ≤ 0)) (by decide) rfl

theorem xorValue {env : List (String × Val)} {a b : SExpr} {x y : B}
    (ha : Value [] env a (.int x.toNat)) (hb : Value [] env b (.int y.toNat)) :
    Value [] env (.bin "^" a b) (.int (x ^^^ y).toNat) := by
  apply Value.bin ha hb
  simp [binop, BitVec.toNat_xor]

theorem written {c : Contract} {i t : State} {v : SExpr} {x : B} {reg : Nat}
    (out : c.outs = [("a0", reg, 1)]) (vals : c.valArrays = [])
    (eq : c.ensures = [write v]) (post : c.post [] i t)
    (hv : Value [] (c.envAfter i t) v (.int x.toNat)) :
    BitVec.ofFin (w := 8) (t.mem (i.reg reg)) = x := by
  have pre : c.preVals [] i := by simp [Contract.preVals, vals]
  have holds := (post.2.2.2.2.2.2.1 pre).1 (write v) (by simp [eq])
  obtain ⟨r, n, a, _, l, mem, lo, _, value, _, _, _, bytes⟩ := holds
  rw [out, List.mem_singleton] at mem
  have regEq : r = reg := by injection mem with _ rest; exact (Prod.mk.inj rest).1
  have zero : a = 0 := Val.int.inj (lo.unique (Value.num (by decide : (0 : Int) ≤ 0)))
  have val : Value [] (c.envAfter i t) (write v).value (.bytes [x.toNat]) :=
    Value.list (Values.cons hv Values.nil) (by simp [asList])
  have same := value.unique val
  have list : l = [x.toNat] := by
    cases l with
    | nil => simp [Val.bytes] at same
    | cons a rest =>
      simp [Val.bytes] at same
      rw [Int.ofNat_inj.mp same.1, same.2]
  subst a r l
  apply BitVec.eq_of_toNat_eq
  exact bytes 0 (by simp)

theorem started (inv : Bool) (t : State)
    (post : (spec arm (.start inv)).post [] (enter arm p begin s) t) :
    cell t false = seed inv := by
  have out : (spec arm (.start inv)).outs = [("a0", arg0 arm, 1)] := by cases arm <;> rfl
  have no : (spec arm (.start inv)).valArrays = [] := by cases arm <;> rfl
  have h := written (x := seed inv) out no rfl post (Value.num (Int.natCast_nonneg _))
  cases arm <;> exact h

theorem updated (t : State)
    (post : (spec arm .feed).post [] (enter arm p (push side b) s) t) :
    cell t (!side) = cell s side ^^^ b := by
  have out : (spec arm .feed).outs = [("a0", arg0 arm, 1)] := by cases arm <;> rfl
  have no : (spec arm .feed).valArrays = [] := by cases arm <;> rfl
  let env := (spec arm .feed).envAfter (enter arm p (push side b) s) t
  have firstByte : env.lookup "a1" = some (.bytes [(cell s side).toNat]) := by cases arm <;> rfl
  have byte : env.lookup "a2" = some (.int b.toNat) := by cases arm <;> rfl
  have h := written (x := cell s side ^^^ b) out no rfl post
    (xorValue (readValue firstByte) (Value.name byte))
  cases arm <;> exact h

theorem queried (inv : Bool) (t : State)
    (post : (spec arm (.query inv)).post [] (enter arm p (ask side) s) t) :
    t.reg 0 = ((raw inv).finish (cell s side)).toNat := by
  let env := (spec arm (.query inv)).env (enter arm p (ask side) s)
  have firstByte : env.lookup "a0" = some (.bytes [(cell s side).toNat]) := by cases arm <;> rfl
  have value : Value [] env (result inv) (.int ((raw inv).finish (cell s side)).toNat) := by
    cases inv
    · exact readValue firstByte
    · exact xorValue (x := cell s side) (y := 255) (readValue firstByte) (Value.num (by decide))
  have eq := (post.2.2.2.2.1 _ rfl).unique value
  exact Int.ofNat_inj.mp (Val.int.inj eq)

/-! Discharge the client's common premises by three machine verdicts. -/

theorem implement {inv : Bool} (i : Verified k k.start (.start inv))
    (u : Verified k k.feed .feed) (f : Verified k k.query (.query inv)) : Implements k (raw inv) where
  start s ready := i.call false 0 s ready (started k.arm k.start.p s inv)
  feed s side b ready := u.call side b s ready (updated k.arm k.feed.p side b s)
  query s side ready := f.call side 0 s ready (queried k.arm k.query.p side s inv)

theorem complete {inv : Bool} (i : Verified k k.start (.start inv))
    (u : Verified k k.feed .feed) (f : Verified k k.query (.query inv)) : Delivery k :=
  ⟨close (implement i u f) (law inv), i.quiet false 0 0, u.quiet, fun side => f.quiet side 0 0⟩

def entryOf (f : Fn) (base : Nat) : Entry := ⟨⟨f.name, base, f.code⟩, f.contract⟩

def kit (arm : Bool) (i u f : Fn) : Kit :=
  let first := entryOf i 4096
  let second := entryOf u 4352
  let third := entryOf f 4608
  ⟨arm, [first.p, second.p, third.p], first, second, third⟩

/-- What each leaf must establish. There are no shared definitions or
read-only data in this experiment. -/
def accepts (arm : Bool) (op : Action) (f : Fn) : Bool :=
  decide (f.contract = spec arm op) && !f.code.isEmpty &&
    f.code.all (fun oi => decide (oi.2.next ≤ 256)) && (verdictAll [] [] [f]).isNone

theorem verified (f : Fn) (base : Nat) (ok : accepts k.arm op f = true)
    (high : High k.world) (smallBase : base ≤ 4608)
    (loc : findProgram k.world f.name = some (entryOf f base).p) :
    Verified k (entryOf f base) op := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨shape, _⟩, size⟩, pass⟩ := ok
  have fit : (entryOf f base).p.fits := by
    intro oi mem
    have limit := size oi mem
    change base + oi.2.next < M64
    unfold M64; omega
  have linked : Linked k.world [f] := by
    intro g h; rw [List.mem_singleton] at h; subst g
    exact ⟨_, loc, rfl, fit⟩
  obtain ⟨p, hp, meet⟩ := verify_all_sound _ _ _ _ linked pass f (by simp)
  obtain ⟨q, hq, quiet⟩ := verify_all_trace _ _ _ _ linked pass f (by simp)
  rw [loc] at hp hq
  cases hp; cases hq
  exact ⟨high, shape, loc, fit, meet, quiet⟩

/-- Check each leaf against its own commission. This deliberately
admits both matching and mismatched pairs of start and query. -/
def bound (arm inv obs : Bool) (i u f : Fn) : Bool :=
  decide (i.name ≠ u.name ∧ i.name ≠ f.name ∧ u.name ≠ f.name) &&
    accepts arm (.start inv) i && accepts arm .feed u && accepts arm (.query obs) f

theorem from_jobs (arm inv obs : Bool) (i u f : Fn) (h : bound arm inv obs i u f = true) :
    let k := kit arm i u f
    Verified k k.start (.start inv) ∧ Verified k k.feed .feed ∧ Verified k k.query (.query obs) := by
  simp only [bound, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨iu, if', uf⟩, hi⟩, hu⟩, hf⟩ := h
  have high : High (kit arm i u f).world := by simp [High, kit, entryOf]
  have init := verified (k := kit arm i u f) (op := .start inv) i 4096 hi high (by decide)
    (by simp [kit, entryOf, findProgram])
  have feed := verified (k := kit arm i u f) (op := .feed) u 4352 hu high (by decide)
    (by simp [kit, entryOf, findProgram, iu])
  have query := verified (k := kit arm i u f) (op := .query obs) f 4608 hf high (by decide)
    (by simp [kit, entryOf, findProgram, if', uf])
  exact ⟨init, feed, query⟩

/-- Starting with one encoding and querying with the other contradicts
an actual postcondition before the first feed. A failed test of shape
alone would not imply this. -/
theorem incompatible (inv : Bool) (i : k.start.c = spec k.arm (.start inv))
    (f : k.query.c = spec k.arm (.query (!inv))) : ¬ Agreement k := by
  intro agreement
  let m := fun _ : Nat => (0 : Ode.Byte)
  have enter0 := agreement (fresh m) (available m) (.query fun _ => .stop)
  obtain ⟨s, post, _, _, _, _, next⟩ := WordMeaning.attainable enter0.2.2.2.2.2
  rw [i] at post
  have initial := started _ _ _ _ _ post
  rw [follows] at next
  obtain ⟨t, later, _, _, _, _, wanted, _⟩ := WordMeaning.attainable next.2.2.2.2.2
  rw [f] at later
  have actual := queried _ _ _ _ _ _ later
  rw [initial, wanted] at actual
  cases inv <;> contradiction

/-- Two legal calls with a specified environment step in between.
Before any input, the answer should have been zero. -/
def WrongAnswer (k : Kit) (inv : Bool) (between : State → State) : Prop :=
  ∀ s, Ready s → Call k k.start begin s (fun t => cell t false = seed inv ∧
    Call k k.query (ask false) (between t) (fun u => u.reg 0 = 255))

theorem wrong {inv obs : Bool} (i : Verified k k.start (.start inv))
    (f : Verified k k.query (.query obs)) (between : State → State)
    (step : ∀ t, Ready t → cell t false = seed inv →
      Ready (between t) ∧ cell (between t) false = seed (!obs)) : WrongAnswer k inv between := by
  intro s ready
  apply (i.call false 0 s ready (started k.arm k.start.p s inv)).bind
  intro t ht _ init
  obtain ⟨legal, stored⟩ := step t ht init
  refine ⟨init, f.call false 0 (between t) legal ?_⟩
  intro u post
  rw [queried _ _ _ _ obs _ post, stored]
  cases obs <;> decide

/-- Change exactly the live byte after start. The stack, the other cell
and the code are all out of reach of this writer. -/
def damage (inv : Bool) (t : State) : State :=
  { t with mem := fun j => if j = addr false then (seed (!inv)).toFin else t.mem j }

theorem interference {inv : Bool} (i : Verified k k.start (.start inv))
    (f : Verified k k.query (.query inv)) : WrongAnswer k inv (damage inv) := by
  apply wrong i f
  intro t ht _
  refine ⟨⟨ht.1, ?_⟩, rfl⟩
  rw [← ht.2]
  apply load_congr
  intro j lo _
  have ne : j ≠ addr false := by simp [addr]; omega
  simp [damage, ne]

/-- For matching endpoints, prove the full delivery and exhibit the
consequence of adding a second writer. For opposite endpoints, prove
that even exclusive use gives the wrong answer on a real entry. -/
def Outcome (k : Kit) (inv obs : Bool) : Prop :=
  if inv = obs then Delivery k ∧ WrongAnswer k inv (damage inv)
  else ¬ Agreement k ∧ WrongAnswer k inv id

theorem classify (arm inv obs : Bool) (i u f : Fn) (h : bound arm inv obs i u f = true) :
    Outcome (kit arm i u f) inv obs := by
  obtain ⟨init, feed, query⟩ := from_jobs arm inv obs i u f h
  unfold Outcome
  split
  · subst obs
    exact ⟨complete init feed query, interference init query⟩
  · rename_i ne
    have flip : obs = !inv := by cases inv <;> cases obs <;> simp_all
    subst obs
    refine ⟨incompatible inv init.shape query.shape, wrong init query id ?_⟩
    intro t ht stored
    exact ⟨ht, by simpa using stored⟩

end Session

#print axioms Session.law
#print axioms Session.access
#print axioms Session.availableStep
#print axioms Session.agrees
#print axioms Session.clear
#print axioms Session.Verified.quiet
#print axioms Session.Verified.call
#print axioms Session.written
#print axioms Session.started
#print axioms Session.updated
#print axioms Session.queried
#print axioms Session.implement
#print axioms Session.complete
#print axioms Session.verified
#print axioms Session.from_jobs
#print axioms Session.incompatible
#print axioms Session.wrong
#print axioms Session.interference
#print axioms Session.classify

/-! Experimental replay, outside the theorems. Read the original proof
and the statement the recipient reconstructs from each object. Names in
the receipt are compared with the client's frozen commitments. -/
namespace Session
open Ode

private def leaf (table : MachineTable) (root arch role : String) : IO Fn := do
  let path := s!"{root}/{role}/{arch}/x."
  let read (job : Job) (proof : Bool) (ext : String) : IO Job := do
    let lines := (← IO.FS.readFile (path ++ ext)).splitOn "\n"
    IO.ofExcept (lines.foldlM (Job.line table proof) job)
  let first ← read {} false "statement"
  let job ← IO.ofExcept (← read first true "proof").finishChecked
  IO.ofExcept (job.checkSections none)
  let [fn] := job.fns | throw (IO.userError "expected one operation")
  unless job.pieces.isEmpty && job.defs.isEmpty do throw (IO.userError "extra data or definitions")
  IO.println s!"leaf {arch}/{role} {fn.name} {fn.code.length}"
  return fn

private def record (label : String) (k : Kit) (inv obs : Bool) (_ : Outcome k inv obs) : IO Unit :=
  if inv = obs then IO.println s!"{label} shown; second writer: 255"
  else IO.println s!"{label} refused with a proof; first query: 255"

def replay (root : String) : IO Unit := do
  for (arm, arch, path) in [(false, "x86_64", "../core/x86.tab"),
                            (true, "arm64", "../arm64/arm64.tab")] do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let starts := [(false, "clear"), (true, "set")]
    let feeds := ["feed", "feed2"]
    let ends := [(false, "get"), (true, "invert")]
    let is ← starts.mapM fun (inv, key) => do pure (inv, key, ← leaf tab root arch key)
    let us ← feeds.mapM fun key => do pure (key, ← leaf tab root arch key)
    let fs ← ends.mapM fun (obs, key) => do pure (obs, key, ← leaf tab root arch key)
    for (inv, a, i) in is do
      for (b, u) in us do
        for (obs, c, f) in fs do
          let label := s!"{arch}/{a}/{b}/{c}"
          if h : bound arm inv obs i u f = true then
            record label (kit arm i u f) inv obs (classify arm inv obs i u f h)
          else throw (IO.userError s!"wrong leaf or binding: {label}")

end Session
