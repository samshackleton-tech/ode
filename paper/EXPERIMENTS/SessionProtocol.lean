import CallDiary
import SessionMeaning

/-! A correct XOR does not prove that Bob made the agreed calls.
Project the actual caller onto the arguments of each operation and
its reply. Then relate each reply in turn to the checksum so far. -/
namespace SessionProtocol
open SessionOrder SessionMeaning CallDiary Ode Ode.Arithmetic

def argRegs (arm : Bool) (n : String) :=
  if n == "feed" then [ra arm, rb arm] else [ra arm]

def schedule {α : Type} (a b c x y z answer : α) : List (Turn α) :=
  [("start", [a], x), ("feed", [x,b], y), ("feed", [y,c], z), ("readout", [z], answer)]

/-- The verifier allocates one variable per register after each call.
The first of those holds the reply. The extra variable at entry is
for the data base. The projection theorem checks these indices. -/
def response (arm : Bool) (n : Nat) := Lin.var ((if arm then 32 else 16) * n + 1)

def plan (arm : Bool) : List (Turn Row) × Row :=
  (schedule (Lin.var (ra arm)) (Lin.var (rb arm)) (Lin.var 2)
    (response arm 1) (response arm 2) (response arm 3) (response arm 4), response arm 4)

def projection (d : Bodies) (arm : Bool) (f : Features) :=
  let c := ctx d arm f
  rows c (argRegs arm) c.code.length (entrySym c) 0

theorem planned : ∀ (arm : Bool) (d : Bodies) (f : Features),
    projection d arm f = some (plan arm) := by
  intro arm
  cases arm <;> kernel_refl

variable {d : Bodies} {arm : Bool} {f : Features} {w : List Program} {p : Program}
  {s t : State} {log : List (Turn Nat)} {a b c : B}

private theorem small : ra arm < (ctx d arm f).nreg ∧ rb arm < (ctx d arm f).nreg ∧
    2 < (ctx d arm f).nreg := by
  have n : (ctx d arm f).nreg = (if arm then 32 else 16) := rfl
  rw [n]; cases arm <;> decide

private theorem readable : Readable (ctx d arm f) (argRegs arm) := by
  obtain ⟨x,y,_⟩ := small (d := d) (arm := arm) (f := f)
  intro n r h
  have mem : r = ra arm ∨ r = rb arm := by unfold argRegs at h; split at h <;> simp_all
  rcases mem with rfl | rfl
  · exact ⟨x, by cases arm <;> constructor <;> decide⟩
  · exact ⟨y, by cases arm <;> constructor <;> decide⟩

def Supplied (w : List Program) (d : Bodies) (arm : Bool) :=
  ∀ n k, (promises arm).lookup n = some k → Selected.Entry w [] (dictionary d) n k

theorem arguments (service : Supplied w d arm) (body : p.code = code arm)
    (clear : (order arm).clear w [] s) (legal : (order arm).pre p s)
    (inputs : Inputs arm s a b c) (record : Records w p (argRegs arm) s.plain t log)
    (f : Features) :
    (∀ v ∈ log, Served w (ctx d arm f) (argRegs arm) v) ∧
      ∃ x y z, log = schedule a.toNat b.toNat c.toNat x y z (t.reg 0) := by
  have provides : CalleesMeet w (ctx d arm f) := by
    intro n k h
    obtain ⟨q,find,fit,_,run,_⟩ := service n k h
    exact ⟨q,find,fit,run⟩
  have loaded : Loaded [] s := by simp [Loaded]
  have apart : (localGoal arm).clear w [] s := by cases arm <;> exact clear
  have pre := (ready false arm p s).mpr ((ready true arm p s).mp legal)
  obtain ⟨ok,δ,entry,valuesEq,result⟩ :=
    actual body provides readable (planned arm d f) loaded apart pre record
  obtain ⟨x,y,z⟩ := small (d := d) (arm := arm) (f := f)
  refine ⟨ok,CallDiary.eval δ (response arm 1),CallDiary.eval δ (response arm 2),
    CallDiary.eval δ (response arm 3),?_⟩
  rw [valuesEq,result]
  simp only [schedule, List.map, CallDiary.values, CallDiary.eval, ev_var,
    entry _ x, entry _ y, entry _ z, Int.toNat_natCast, inputs.1, inputs.2.1, inputs.2.2]

private theorem atCall {n : String} {xs : List Nat} {r : Nat} {k : Contract} {e : SExpr}
    (turn : Served w (ctx d arm f) (argRegs arm) (n,xs,r))
    (contract : (promises arm).lookup n = some k) (ret : k.returns = some e) (zero : k.retReg = 0) :
    ∃ u, (argRegs arm n).map u.reg = xs ∧ Value (dictionary d) (k.env u) e (.int r) := by
  obtain ⟨q,c,u,v,_,h,_,_,_,_,post,noteEq⟩ := turn
  have eq : c = k := Option.some.inj (h.symm.trans contract)
  subst c
  change (n, (argRegs arm n).map u.reg, v.reg 0) = (n, xs, r) at noteEq
  cases noteEq
  have out := post.2.2.2.2.1 e ret
  rw [zero] at out
  exact ⟨u,rfl,out⟩

private theorem unary {n x : String} {e : SExpr} {r : Nat}
    (turn : Served w (ctx d arm f) (argRegs arm) (n,[a.toNat],r))
    (contract : (promises arm).lookup n = some (scalar arm 0 [x] e))
    (one : argRegs arm n = [ra arm]) (body : Value (dictionary d) [(x,val a)] e (val b)) :
    r = b.toNat := by
  obtain ⟨u,input,actual⟩ := atCall turn contract (e := e) rfl rfl
  rw [one] at input
  have reg : u.reg (ra arm) = a.toNat := (List.cons.inj input).1
  have env : (scalar arm 0 [x] e).env u = [(x, .int (u.reg (ra arm)))] := by cases arm <;> rfl
  rw [env,reg] at actual
  exact Int.ofNat_inj.mp (Val.int.inj (actual.unique body))

variable {R : B → B → Prop}

private theorem fed {x y : B} {r : Nat} (law : Laws d R) (related : R x y)
    (turn : Served w (ctx d arm f) (argRegs arm) ("feed",[x.toNat,b.toNat],r)) :
    ∃ z, r = z.toNat ∧ R z (y ^^^ b) := by
  obtain ⟨z,h,body⟩ := law.feed x y b related
  let e := absorb (.name "s") (.name "b")
  let k := scalar arm 0 ["s", "b"] e
  obtain ⟨u,input,actual⟩ := atCall (k := k) (e := e) turn rfl rfl rfl
  have env : k.env u = [("s",.int (u.reg (ra arm))), ("b",.int (u.reg (rb arm)))] := by
    cases arm <;> rfl
  change [u.reg (ra arm), u.reg (rb arm)] = _ at input
  simp only [List.cons.injEq] at input
  rw [env,input.1,input.2.1] at actual
  have value : Value (dictionary d) [("s",val x), ("b",val b)] e (val z) :=
    (Value.call (d := ⟨"absorb", ["s", "b"], d.feed⟩) rfl rfl rfl rfl
      (Values.cons (v := val x) (Value.name rfl)
        (Values.cons (v := val b) (Value.name rfl) Values.nil)) _).mpr body
  exact ⟨z, Int.ofNat_inj.mp (Val.int.inj (actual.unique value)), h⟩

/-- For each execution, the same relation interprets all three storage
bytes, and the client returns exactly the reply from readout. -/
theorem protocol (law : Laws d R) (service : Supplied w d arm) (body : p.code = code arm)
    (clear : (order arm).clear w [] s) (legal : (order arm).pre p s)
    (inputs : Inputs arm s a b c) (record : Records w p (argRegs arm) s.plain t log)
    (f : Features) :
    (∀ v ∈ log, Served w (ctx d arm f) (argRegs arm) v) ∧
      ∃ x y z : B, R x a ∧ R y (a ^^^ b) ∧ R z (a ^^^ b ^^^ c) ∧
        log = schedule a.toNat b.toNat c.toNat x.toNat y.toNat z.toNat (t.reg 0) ∧
        t.reg 0 = (a ^^^ b ^^^ c).toNat := by
  obtain ⟨valid,i,j,k,rfl⟩ := arguments service body clear legal inputs record f
  refine ⟨valid, ?_⟩
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
    forall_eq] at valid
  obtain ⟨start, first, second, read⟩ := valid
  obtain ⟨x,hx,init⟩ := law.start a
  have startValue : Value (dictionary d) [("x",val a)] (initial (.name "x")) (val x) :=
    (Value.call (d := ⟨"initial", ["x"], d.start⟩) rfl rfl rfl rfl
      (Values.cons (v := val a) (Value.name rfl) Values.nil) _).mpr init
  have one := unary start rfl rfl startValue
  subst i
  obtain ⟨y,rfl,hy⟩ := fed law hx first
  obtain ⟨z,rfl,hz⟩ := fed law hy second
  have readValue : Value (dictionary d) [("s",val z)] (answer (.name "s"))
      (val (a ^^^ b ^^^ c)) :=
    (Value.call (d := ⟨"answer", ["s"], d.readout⟩) rfl rfl rfl rfl
      (Values.cons (v := val z) (Value.name rfl) Values.nil) _).mpr (law.readout _ _ hz)
  exact ⟨x,y,z,hx,hy,hz,rfl,unary read rfl rfl readValue⟩

/-- Every visit to a selected operation uses the same program in this
world, with the instructions from the selected library. -/
theorem selection {fs : List Fn} {op : Fn} (linked : Linked w fs) (member : op ∈ fs)
    (record : Records w p (argRegs arm) s t log) :
    ∃ q, findProgram w op.name = some q ∧ q.code = op.code ∧
      ∀ xs y, (op.name,xs,y) ∈ log → ∃ u v, EndsP w q u v ∧
        (argRegs arm op.name).map u.reg = xs ∧ v.reg 0 = y := by
  obtain ⟨q, atQ, eq, _⟩ := linked op member
  refine ⟨q, atQ, eq, ?_⟩
  intro xs y used
  obtain ⟨q',u,v,found,run,obs⟩ := visit record _ used
  cases Option.some.inj (found.symm.trans atQ)
  exact ⟨u,v,run,Prod.mk.inj (Prod.mk.inj obs).2⟩

/-- The result alone cannot distinguish the two orders. -/
theorem exchange (a b c : B) (diff : b ≠ c) :
    a ^^^ b ^^^ c = a ^^^ c ^^^ b ∧ ∀ x y z r i j k,
      schedule a.toNat b.toNat c.toNat x y z r ≠ schedule a.toNat c.toNat b.toNat i j k r := by
  constructor
  · rw [BitVec.xor_assoc, BitVec.xor_comm b c, ← BitVec.xor_assoc]
  · intro x y z r i j k eq
    simp [schedule] at eq
    rcases eq with ⟨_, ⟨⟨_, h⟩, _⟩, _⟩
    exact diff (BitVec.eq_of_toNat_eq h)

end SessionProtocol

#print axioms SessionProtocol.planned
#print axioms SessionProtocol.arguments
#print axioms SessionProtocol.protocol
#print axioms SessionProtocol.selection
#print axioms SessionProtocol.exchange
