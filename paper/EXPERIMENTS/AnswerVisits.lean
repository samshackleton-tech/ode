import OneAnswer
import SessionProtocol

/-! Recover mathematical steps from completed machine calls. In the
opposite direction, SessionProtocol.protocol assumes a joint law to
interpret the replies. Here we have no such premise. -/
namespace AnswerVisits
open Ode SessionOrder SessionMeaning SessionProtocol CallDiary

def steps (d : Bodies) : OneAnswer.Steps B where
  start a s := Value (dictionary d) [("x", val a)] d.start (val s)
  feed s b t := Value (dictionary d) [("s", val s), ("b", val b)] d.feed (val t)
  readout s x := Value (dictionary d) [("s", val s)] d.readout (val x)

variable {d : Bodies} {a b c : B}

theorem byteEq (h : val a = val b) : a = b :=
  BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp (Val.int.inj h))

theorem determined (d : Bodies) : OneAnswer.Determined (steps d) :=
  ⟨fun x y => byteEq (Value.unique x y), fun x y => byteEq (Value.unique x y),
   fun x y => byteEq (Value.unique x y)⟩

theorem law (d : Bodies) (R : B → B → Prop) : OneAnswer.Law (steps d) R ↔ Laws d R := by
  have swap {P Q : B → Prop} : (∃ x, P x ∧ Q x) → ∃ x, Q x ∧ P x := by
    rintro ⟨x,p,q⟩; exact ⟨x,q,p⟩
  constructor <;> intro h <;>
    exact ⟨fun x => swap (h.start x), fun s x b r => swap (h.feed s x b r), h.readout⟩

variable {w : List Program} {arm : Bool} {f : Features} {r : Nat}

private def args (names : List String) (xs : List Nat) := names.zip (xs.map fun x : Nat => Val.int x)

/-- The reply is a byte as a full word, not just after truncation. Use
both parts of the callee's postcondition: the bound and the equation. -/
private theorem actualReply {n : String} {xs : List Nat} (names : List String) (e : SExpr)
    (seen : Served w (ctx d arm f) (argRegs arm) (n,xs,r))
    (role : (promises arm).lookup n = some (scalar arm 0 names e))
    (layout : ∀ u : State, (scalar arm 0 names e).env u = args names ((argRegs arm n).map u.reg)) :
    r < 256 ∧ Value (dictionary d) (args names xs) e (.int r) := by
  obtain ⟨_,k,u,v,_,h,_,_,_,_,post,obs⟩ := seen
  have eq := Option.some.inj (h.symm.trans role)
  subst k
  change (n, (argRegs arm n).map u.reg, v.reg 0) = (n, xs, r) at obs
  cases obs
  rw [← layout]
  exact ⟨post.2.2.2.2.2.2.2.2.1.2 _ rfl,post.2.2.2.2.1 _ rfl⟩

private theorem update {s : B}
    (seen : Served w (ctx d arm f) (argRegs arm) ("feed",[s.toNat,b.toNat],r)) :
    ∃ t, r = t.toNat ∧ (steps d).feed s b t := by
  obtain ⟨small,call⟩ := actualReply ["s","b"] (absorb (.name "s") (.name "b")) seen rfl
    (by intro u; cases arm <;> rfl)
  refine ⟨BitVec.ofFin ⟨r,small⟩,rfl,?_⟩
  exact (Value.call (d := ⟨"absorb", ["s","b"], d.feed⟩) rfl rfl rfl rfl
    (Values.cons (v := val s) (Value.name rfl)
      (Values.cons (v := val b) (Value.name rfl) Values.nil)) _).mp call

/-- The values that witness the mathematical calls are exactly the
three full words passed between calls. The final answer is the given
machine result. No claim about any other input is needed. -/
theorem recover {p : Program} {s t : State} {log : List (Turn Nat)} {y : B}
    (service : Supplied w d arm) (body : p.code = code arm)
    (clear : (order arm).clear w [] s) (legal : (order arm).pre p s)
    (inputs : Inputs arm s a b c) (record : Records w p (argRegs arm) s.plain t log)
    (reply : t.reg 0 = y.toNat) (f : Features) :
    ∃ i j k : B, log = schedule a.toNat b.toNat c.toNat i.toNat j.toNat k.toNat y.toNat ∧
      (steps d).start a i ∧ (steps d).feed i b j ∧
      (steps d).feed j c k ∧ (steps d).readout k y := by
  obtain ⟨valid,x,u,v,rfl⟩ := arguments service body clear legal inputs record f
  rw [reply] at valid ⊢
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
    forall_eq] at valid
  obtain ⟨start,first,second,read⟩ := valid
  obtain ⟨bound,call⟩ := actualReply ["x"] (initial (.name "x")) start rfl
    (by intro u; cases arm <;> rfl)
  let i : B := BitVec.ofFin ⟨x,bound⟩
  have init : (steps d).start a i :=
    (Value.call (d := ⟨"initial", ["x"], d.start⟩) rfl rfl rfl rfl
      (Values.cons (v := val a) (Value.name rfl) Values.nil) _).mp call
  obtain ⟨j,rfl,left⟩ := update (s := i) (b := b) first
  obtain ⟨k,rfl,right⟩ := update second
  obtain ⟨_,last⟩ := actualReply ["s"] (answer (.name "s")) read rfl
    (by intro u; cases arm <;> rfl)
  exact ⟨i,j,k,rfl,init,left,right,
    (Value.call (d := ⟨"answer", ["s"], d.readout⟩) rfl rfl rfl rfl
      (Values.cons (v := val k) (Value.name rfl) Values.nil) _).mp last⟩

end AnswerVisits

#print axioms AnswerVisits.byteEq
#print axioms AnswerVisits.determined
#print axioms AnswerVisits.law
#print axioms AnswerVisits.recover
