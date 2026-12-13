import HelperDelivery
import SessionOrder

/-! One interpretation of the storage byte must work for all three
operations. Derive the answer to the client's entire conversation and
then the contract for its machine entry. -/
namespace SessionMeaning
open Ode SessionOrder

abbrev B := BitVec 8

def val (x : B) := Val.int x.toNat

/-- The body of each definition must have a value. In particular, a
membership implication alone cannot excuse a missing update. -/
structure Laws (d : Bodies) (R : B → B → Prop) : Prop where
  start : ∀ x, ∃ s, R s x ∧ Value (dictionary d) [("x", val x)] d.start (val s)
  feed : ∀ s x b, R s x → ∃ t, R t (x ^^^ b) ∧
    Value (dictionary d) [("s", val s), ("b", val b)] d.feed (val t)
  readout : ∀ s x, R s x → Value (dictionary d) [("s", val s)] d.readout (val x)

def Qualifies (d : Bodies) := ∃ R, Laws d R

variable {d : Bodies}

theorem expression (h : Qualifies d) (a b c : B) :
    Value (dictionary d) [("a", val a), ("b", val b), ("c", val c)]
      composed (val (a ^^^ b ^^^ c)) := by
  obtain ⟨R, law⟩ := h
  obtain ⟨s, x, v⟩ := law.start a
  obtain ⟨t, y, w⟩ := law.feed s a b x
  obtain ⟨u, z, r⟩ := law.feed t _ c y
  let env := [("a", val a), ("b", val b), ("c", val c)]
  let V := Value (dictionary d) env
  have first : V (initial (.name "a")) (val s) :=
    (Value.call (d := ⟨"initial", ["x"], d.start⟩) rfl rfl rfl rfl
      (Values.cons (v := val a) (Value.name rfl) Values.nil) _).mpr v
  have feed {e i : SExpr} {q k p : B} (e0 : V e (val q)) (i0 : V i (val k))
      (body : Value (dictionary d) [("s", val q), ("b", val k)] d.feed (val p)) :
      V (absorb e i) (val p) :=
    (Value.call (d := ⟨"absorb", ["s", "b"], d.feed⟩) rfl rfl rfl rfl
      (Values.cons e0 (Values.cons i0 Values.nil)) _).mpr body
  have second := feed (i := .name "b") first (Value.name rfl) w
  have third := feed (i := .name "c") second (Value.name rfl) r
  exact (Value.call (d := ⟨"answer", ["s"], d.readout⟩) rfl rfl rfl rfl
    (Values.cons third Values.nil) _).mpr (law.readout _ _ z)

variable {arm : Bool} {s t : State} {p : Program} {w : List Program}

def ra (arm : Bool) := if arm then 0 else 7
def rb (arm : Bool) := if arm then 1 else 6

def Inputs (arm : Bool) (s : State) (a b c : B) :=
  s.reg (ra arm) = a.toNat ∧ s.reg (rb arm) = b.toNat ∧ s.reg 2 = c.toNat

private theorem bxor {ds : List Def} {env : List (String × Val)} {u v : SExpr} {x y : B}
    (left : Value ds env u (val x)) (right : Value ds env v (val y)) :
    Value ds env (.bin "^" u v) (val (x ^^^ y)) := by
  apply Value.bin left right
  simp [val, binop, BitVec.toNat_xor]

variable {a b c : B}

theorem formula {ds : List Def} (found : findDef ds "f0" = some goal)
    (args : Inputs arm s a b c) {e : SExpr} (output : (order arm).returns = some e) :
    Value ds ((order arm).env s) e (val (a ^^^ b ^^^ c)) := by
  have env : (order arm).env s =
      [("a0", .int (s.reg (ra arm))), ("a1", .int (s.reg (rb arm))), ("a2", .int (s.reg 2))] := by
    cases arm <;> rfl
  rw [env, args.1, args.2.1, args.2.2]
  cases output
  let vs := [val a, val b, val c]
  refine (Value.call (vs := vs) rfl rfl found rfl ?_ _).mpr ?_
  · exact Values.cons (Value.name rfl) (Values.cons (Value.name rfl)
      (Values.cons (Value.name rfl) Values.nil))
  · exact bxor (bxor (Value.name rfl) (Value.name rfl)) (Value.name rfl)

theorem result (law : Qualifies d) (args : Inputs arm s a b c)
    (post : (localGoal arm).post (dictionary d) s t) : t.reg 0 = (a ^^^ b ^^^ c).toNat := by
  have env : (localGoal arm).env s =
      [("a", .int (s.reg (ra arm))), ("b", .int (s.reg (rb arm))), ("c", .int (s.reg 2))] := by
    cases arm <;> rfl
  have got := post.2.2.2.2.1 composed rfl
  rw [env, args.1, args.2.1, args.2.2] at got
  exact Int.ofNat_inj.mp (Val.int.inj (got.unique (expression law a b c)))

/-- The external and local contracts admit exactly the same entries. -/
def Ready (arm : Bool) (p : Program) (s : State) :=
  s.rip = p.base ∧ (∀ r, s.reg r < M64) ∧ 32 ≤ s.reg RSP ∧
  s.reg RSP + (if arm then 0 else 8) < M64 ∧ p.fits ∧
  (s.reg (ra arm) < 256 ∧ s.reg (rb arm) < 256 ∧ s.reg 2 < 256) ∧
  s.reg RSP % (if arm then 16 else 8) = 0

theorem ready (outside arm : Bool) (p : Program) (s : State) :
    (if outside then order arm else localGoal arm).pre p s ↔ Ready arm p s := by
  cases outside <;> cases arm <;>
    simp [Contract.pre, order, localGoal, scalar, Ready, ra, rb, Contract.stackAt, Contract.slot,
      Contract.regions, regionsIn, Contract.argRegs, argRegsX86, argRegsArm,
      Contract.outs, outsIn, Contract.fixeds, fixedsIn, Contract.tableAt,
      Contract.valArrays, valArraysIn, Contract.regOf, regOfIn, or_imp, forall_and]

theorem bytes (h : (order arm).pre p s) : ∃ a b c, Inputs arm s a b c := by
  have r := (ready true arm p s).mp h
  obtain ⟨ha, hb, hc⟩ := r.2.2.2.2.2.1
  exact ⟨BitVec.ofFin ⟨_,ha⟩, BitVec.ofFin ⟨_,hb⟩, BitVec.ofFin ⟨_,hc⟩, rfl, rfl, rfl⟩

theorem post (law : Qualifies d) (args : Inputs arm s a b c)
    (localPost : (localGoal arm).post (dictionary d) s t) : (order arm).post [goal] s t := by
  have eq := result law args localPost
  obtain ⟨pc, sp, regs, mem, _, small, _, vec, below, _⟩ := localPost
  refine ⟨pc, sp, regs, ?_, ?_, small, ?_, vec, below, ?_⟩
  · cases arm <;> exact mem
  · intro e output
    change Value [goal] _ _ (.int (t.reg 0))
    rw [eq]
    exact formula rfl args output
  · simp [order, scalar]
  · simp [order, scalar]

/-- The arguments are not among the values that the trace may reveal. -/
theorem view (outside arm : Bool) (defs : List Def) (s t : State) :
    (if outside then order arm else localGoal arm).traceAgree defs s t ↔
      s.rip = t.rip ∧ s.data = t.data ∧ s.trace = t.trace ∧ s.reg RSP = t.reg RSP ∧
      (order arm).backTo s = (order arm).backTo t := by
  let k := if outside then order arm else localGoal arm
  have regs : k.cleanAtEntry = [RSP] := by cases outside <;> cases arm <;> rfl
  have regions : k.regions = [] := by cases outside <;> cases arm <;> rfl
  have fixed : k.fixeds = [] := by cases outside <;> cases arm <;> rfl
  have noExpr : k.traceExprs = [] := by cases outside <;> rfl
  have back : k.backTo = (order arm).backTo := by cases outside <;> rfl
  change k.traceAgree defs s t ↔ _
  simp [Contract.traceAgree, regs, regions, fixed, noExpr, back]
  exact fun _ _ _ sp _ => sp

private theorem pre (h : (order arm).pre p s) : (localGoal arm).pre p s :=
  (ready false arm p s).mpr ((ready true arm p s).mp h)

private theorem clear (h : (order arm).clear w [] s) : (localGoal arm).clear w [] s := by
  cases arm <;> exact h

/-- Erase all three operation definitions from the conclusion. -/
theorem commission {f : Features} (law : Qualifies d)
    (supply : ∀ n k, (promises arm).lookup n = some k → Selected.Entry w [] (dictionary d) n k)
    (link : Linked w [client arm f]) : Selected.Entry w [] [goal] "client" (order arm) := by
  obtain ⟨q, chosen, fit, _, meet, trace, _⟩ := conditional supply link
  refine ⟨q, chosen, fit, rfl, ?_, ?_, fun _ h => by cases h⟩
  · intro s loaded space legal
    obtain ⟨x,y,z,args⟩ := bytes legal
    have perm : (order arm).perm [] s = (localGoal arm).perm [] s := by cases arm <;> rfl
    rw [perm]
    exact runsPlain_mono (fun _ => post law args) (meet s loaded (clear space) (pre legal))
  · intro s t ls cs ps lt ct pt agree
    have same := (view true arm [goal] s t).mp agree
    exact trace s t ls (clear cs) (pre ps) lt (clear ct) (pre pt)
      ((view false arm (dictionary d) s t).mpr same)

theorem returned (post : (order arm).post [goal] s t) (args : Inputs arm s a b c) :
    t.reg 0 = (a ^^^ b ^^^ c).toNat := by
  have got := post.2.2.2.2.1 _ rfl
  exact Int.ofNat_inj.mp (Val.int.inj (got.unique (formula rfl args rfl)))

/-! A real domain. For every triple choose an entry with the same stack
and address to return to, below all the programs in the lab image. -/
open HelperDelivery (High)

def entry (arm : Bool) (p : Program) (a b c : B) : State :=
  let s := HelperDelivery.start arm p a.toNat
  { s with reg := fun r => if r = 2 then c.toNat else if r = rb arm then b.toNat else s.reg r }

theorem registers (arm : Bool) (p : Program) (a b c : B) :
    let e := entry arm p a b c
    Inputs arm e a b c ∧ (order arm).backTo e = 3072 ∧
    e.reg RSP = (if arm then 2048 else 2040) ∧ e.reg RSP + (order arm).slot = 2048 := by
  have site := (HelperDelivery.site arm p a.toNat).2
  cases arm <;> exact ⟨⟨rfl,rfl,rfl⟩,site⟩

theorem legal (high : High w) (fit : p.fits) (arm : Bool) (a b c : B) :
    let e := entry arm p a b c
    Loaded [] e ∧ (order arm).clear w [] e ∧ (order arm).pre p e := by
  let e := entry arm p a b c
  obtain ⟨⟨x,y,z⟩, _, sp, top⟩ := registers arm p a b c
  refine ⟨by simp [Loaded], ?_, (ready true arm p e).mpr ?_⟩
  · intro k fixed
    have above : 4096 ≤ k := by
      rcases fixed with piece | ⟨q,h,_,_,low,_⟩
      · simp [inPieces] at piece
      · have := high q h; omega
    have empty : (order arm).outs = [] := by cases arm <;> rfl
    simp only [Contract.inFrame, Contract.inOut, empty, List.any_nil, top]
    rw [sp]; split <;> simp <;> omega
  · refine ⟨rfl, ?_, ?_, ?_, fit, ?_, ?_⟩
    · intro r
      simp only [e, entry, HelperDelivery.start, M64]
      repeat' first | split | omega
    · rw [sp]; split <;> decide
    · rw [show (entry arm p a b c).reg RSP + (if arm then 0 else 8) = 2048 from top]; decide
    · rw [x,y,z]; omega
    · rw [sp]; cases arm <;> decide

abbrev Run (w : List Program) (arm : Bool) (p : Program) (a b c : B) (t : State) :=
  EndsP w p (entry arm p a b c).plain t

/-- There is a complete execution for every triple. All executions for
all triples in this family have one common trace. -/
theorem allInputs (high : High w) (fit : p.fits) (meet : Meets w [] (order arm) [goal] p)
    (quiet : TraceOk w [] (order arm) [goal] p) :
    ∃ log, ∀ a b c, (∃ t, Run w arm p a b c t) ∧ ∀ t, Run w arm p a b c t →
      t.trace = log ∧ t.reg 0 = (a ^^^ b ^^^ c).toNat ∧ t.rip = 3072 ∧ t.reg RSP = 2048 := by
  have valid := legal high fit arm
  obtain ⟨l,c0,p0⟩ := valid 0 0 0
  obtain ⟨u,_,zero⟩ := Reduction.returns (meet _ l c0 p0)
  refine ⟨u.trace, ?_⟩
  intro a b c
  obtain ⟨loaded,space,ok⟩ := valid a b c
  have runs := meet _ loaded space ok
  obtain ⟨v,_,one⟩ := Reduction.returns runs
  refine ⟨⟨_, one⟩, ?_⟩
  intro t run
  obtain ⟨args,back,sp,top⟩ := registers arm p a b c
  obtain ⟨_,base,start,_⟩ := registers arm p 0 0 0
  have same := (view true arm [goal] (entry arm p a b c) (entry arm p 0 0 0)).mpr
    ⟨rfl, rfl, rfl, sp.trans start.symm, back.trans base.symm⟩
  obtain ⟨r,out,rfl⟩ := runsPlain_endsP runs run
  exact ⟨(quiet _ _ loaded space ok l c0 p0 same _ _ run zero).1,
    returned out args, out.1.trans back, out.2.1.trans top⟩

end SessionMeaning

#print axioms SessionMeaning.expression
#print axioms SessionMeaning.formula
#print axioms SessionMeaning.result
#print axioms SessionMeaning.ready
#print axioms SessionMeaning.bytes
#print axioms SessionMeaning.post
#print axioms SessionMeaning.view
#print axioms SessionMeaning.commission
#print axioms SessionMeaning.returned
#print axioms SessionMeaning.registers
#print axioms SessionMeaning.legal
#print axioms SessionMeaning.allInputs
