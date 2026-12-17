import WideCaller
import LiveReach

/-! Require only the live part of the library. The client can pass on
any full storage word in range. It never applies the map in the proof. -/
namespace WideSession
open Ode SessionOrder LawOrder LawReading LawCalls OneAnswer
open SessionMeaning (Inputs ready)
open SessionProtocol (schedule argRegs)
open CallDiary (Turn Records Served)
open WideOrder (width)
open WideCaller (context)

variable {w : List Program} {d : Bodies} {arm : Bool} {f : Features}
variable {p : Program} {s t : State} {a b c : B} {log : List (Turn Nat)}

private theorem visit {label : String} {k : Contract} {ns : List String} {xs : List Nat} {r n : Nat}
    (turn : Served w (context arm d f) (argRegs arm) (label,xs,r))
    (shape : (roles arm width).lookup label = some k) (bound : k.retRange.hi = some n)
    (reg : k.retReg = 0)
    (args : ∀ u : State, k.env u = ns.zip (((argRegs arm label).map u.reg).map (fun x : Nat => Val.int x))) :
    r < n ∧ Gives w label k (ns.zip (xs.map (fun x : Nat => Val.int x))) r := by
  obtain ⟨q,j,u,v,hit,eq,loaded,space,legal,ran,post,note⟩ := turn
  have same : j = k := Option.some.inj (eq.symm.trans shape)
  subst j
  change (label,(argRegs arm label).map u.reg,v.reg 0) = (label,xs,r) at note
  cases note
  have small := post.2.2.2.2.2.2.2.2.1.2 _ bound
  rw [reg] at small
  exact ⟨small,q,u,v.plain,hit,⟨loaded,space,legal,args u⟩,ran,rfl⟩

/-- Recover the schedule from the machine execution. The role bounds
apply to the entire word, not just the bytes the client might read. -/
theorem recover (supply : Supplied w d arm width) (body : p.code = code arm)
    (clear : (order arm).clear w [] s) (pre : (order arm).pre p s)
    (inputs : Inputs arm s a b c) (seen : Records w p (argRegs arm) s.plain t log)
    (f : Features) :
    let op := actual w arm width
    ∃ x y z : Fin width, ∃ out : B,
      log = schedule a.toNat b.toNat c.toNat x.val y.val z.val out.toNat ∧ t.reg 0 = out.toNat ∧
      op.start a x ∧ op.feed x b y ∧ op.feed y c z ∧ op.readout z out := by
  obtain ⟨valid,x,y,z,rfl⟩ := WideCaller.arguments supply body clear pre inputs seen f
  simp only [schedule,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq] at valid
  obtain ⟨i,j,k,m⟩ := valid
  obtain ⟨sx,first⟩ := visit (k := start arm width) (ns := ["x"]) i rfl rfl rfl
    (by intro u; cases arm <;> rfl)
  obtain ⟨sy,left⟩ := visit (k := feed arm width) (ns := ["s","b"]) j rfl rfl rfl
    (by intro u; cases arm <;> rfl)
  obtain ⟨sz,right⟩ := visit (k := feed arm width) (ns := ["s","b"]) k rfl rfl rfl
    (by intro u; cases arm <;> rfl)
  obtain ⟨last,read⟩ := visit (k := readout arm width) (ns := ["s"]) m rfl rfl rfl
    (by intro u; cases arm <;> rfl)
  exact ⟨⟨x,sx⟩,⟨y,sy⟩,⟨z,sz⟩,BitVec.ofFin ⟨_,last⟩,rfl,rfl,first,left,right,read⟩

variable {R : Fin width → B → Prop}

/-- Use the very same interpretation after each visit. In particular,
the two feeds take the actual states produced by preceding calls. -/
theorem protocol (supply : Supplied w d arm width)
    (det : Determined (actual w arm width)) (law : Law (actual w arm width) R)
    (body : p.code = code arm) (clear : (order arm).clear w [] s) (pre : (order arm).pre p s)
    (inputs : Inputs arm s a b c) (seen : Records w p (argRegs arm) s.plain t log)
    (f : Features) :
    ∃ x y z, R x a ∧ R y (a ^^^ b) ∧ R z (a ^^^ b ^^^ c) ∧
      log = schedule a.toNat b.toNat c.toNat x.val y.val z.val (t.reg 0) ∧
      t.reg 0 = (a ^^^ b ^^^ c).toNat := by
  obtain ⟨x,y,z,out,events,reply,i,j,k,r⟩ := recover supply body clear pre inputs seen f
  have first := LiveStates.Reached.first i
  have left := first.after j
  have right := left.after k
  have rx := LiveStates.necessary det law first
  have ry := LiveStates.necessary det law left
  have rz := LiveStates.necessary det law right
  rw [reply]
  exact ⟨x,y,z,rx,ry,rz,events,congrArg BitVec.toNat (det.readout r (law.readout _ _ rz))⟩

/-- An actual return fixes the value of the composite expression.
Every postcondition for the same entry must give that same value,
even when the machine may choose more than one execution. -/
private theorem outside {u : State} (inputs : Inputs arm s a b c)
    (one : (localGoal arm).post (dictionary d) s u) (value : u.reg 0 = (a ^^^ b ^^^ c).toNat)
    (any : (localGoal arm).post (dictionary d) s t) : (order arm).post [goal] s t := by
  obtain ⟨pc,sp,regs,mem,ret,small,_,vec,bound,_⟩ := any
  refine ⟨pc,sp,regs,?_,?_,small,?_,vec,bound,?_⟩
  · cases arm <;> exact mem
  · intro e h
    have equal : Val.int (t.reg 0) = .int (u.reg 0) :=
      (ret composed rfl).unique (one.2.2.2.2.1 composed rfl)
    change Value [goal] _ _ (.int (t.reg 0))
    rw [equal,value]
    exact SessionMeaning.formula rfl inputs h
  · simp [order,scalar]
  · simp [order,scalar]

/-- Apply the agreed law to the actual calls. The external guarantee
names neither a map nor an operation definition. -/
theorem commission (supply : Supplied w d arm width)
    (det : Determined (actual w arm width)) (law : Law (actual w arm width) R)
    (link : Linked w [client arm f]) : Selected.Entry w [] [goal] "client" (order arm) := by
  obtain ⟨q,find,fit,_,meet,quiet,_⟩ := WideCaller.conditional supply link
  obtain ⟨p,hit,body,_⟩ := link _ (List.mem_singleton_self _)
  change findProgram w "client" = some p at hit
  have same := Option.some.inj (hit.symm.trans find)
  subst q
  have clear (s : State) (h : (order arm).clear w [] s) : (localGoal arm).clear w [] s := by
    cases arm <;> exact h
  have pre (s : State) (h : (order arm).pre p s) : (localGoal arm).pre p s :=
    (ready false arm p s).mpr ((ready true arm p s).mp h)
  refine ⟨p,find,fit,rfl,?_,?_,fun _ h => by cases h⟩
  · intro s l space legal
    obtain ⟨a,b,c,args⟩ := SessionMeaning.bytes legal
    have runs := meet s l (clear s space) (pre s legal)
    obtain ⟨u,post,run⟩ := Reduction.returns runs
    obtain ⟨log,seen⟩ := (CallDiary.complete (args := argRegs arm)).mp run
    obtain ⟨_,_,_,_,_,_,_,reply⟩ := protocol supply det law body space legal args seen f
    rw [show (order arm).perm [] s = (localGoal arm).perm [] s by cases arm <;> rfl]
    exact runsPlain_mono (fun _ => outside args post reply) runs
  · intro s t ls cs ps lt ct pt same
    have view := (SessionMeaning.view true arm [goal] s t).mp same
    exact quiet s t ls (clear s cs) (pre s ps) lt (clear t ct) (pre t pt)
      ((SessionMeaning.view false arm (dictionary d) s t).mpr view)

end WideSession

#print axioms WideSession.recover
#print axioms WideSession.protocol
#print axioms WideSession.commission
