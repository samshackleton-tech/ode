import LawReading
import SessionMeaning

/-! Connect the three mathematical operations to the actual programs
in one world. These facts do not depend on a caller or on the two
additional assertions. -/
namespace LawCalls
open Ode SessionOrder OneAnswer LawReading LawOrder
open SessionMeaning (ra rb)
open HelperDelivery (High)

variable {w : List Program} {c : Contract} {p : Program} {arm : Bool}
variable {ds : List Def} {d : Bodies} {name : String} {n : Nat}
variable {args : List (String × Val)}

def Legal (w : List Program) (c : Contract) (p : Program) (s : State)
    (args : List (String × Val)) :=
  Loaded [] s ∧ c.clear w [] s ∧ c.pre p s ∧ c.env s = args

def Admits (w : List Program) (c : Contract) (args : List (String × Val)) :=
  ∀ p : Program, p.fits → ∃ s, Legal w c p s args

private def Ready (arm : Bool) (p : Program) (s : State) :=
  s.rip = p.base ∧ (∀ r, s.reg r < M64) ∧ s.reg RSP + (if arm then 0 else 8) < M64 ∧
  p.fits ∧ s.reg RSP % (if arm then 16 else 8) = 0

private theorem domains (arm : Bool) (n : Nat) (p : Program) (s : State) :
    ((start arm n).pre p s ↔ Ready arm p s ∧ s.reg (ra arm) < 256) ∧
    ((feed arm n).pre p s ↔ Ready arm p s ∧ s.reg (ra arm) < n ∧ s.reg (rb arm) < 256) ∧
    ((readout arm n).pre p s ↔ Ready arm p s ∧ s.reg (ra arm) < n) := by
  cases arm <;> simp [Contract.pre, start, feed, readout, scalar, Ready, ra, rb,
    Contract.stackAt, Contract.slot, Contract.regions, regionsIn, Contract.argRegs,
    argRegsX86, argRegsArm, Contract.outs, outsIn, Contract.fixeds, fixedsIn,
    Contract.tableAt, Contract.valArrays, valArraysIn, Contract.regOf, regOfIn,
    or_imp, forall_and, and_assoc, and_comm, and_left_comm]

/-- Put the two arguments in ABI order. The stack and return address
are below all the programs. A one-argument role can ignore the second. -/
private theorem place (high : High w) (fit : p.fits) (arm : Bool) (x : Nat) (b : B)
    (small : x < M64) :
    ∃ s, Ready arm p s ∧ s.reg (ra arm) = x ∧ s.reg (rb arm) = b.toNat ∧
      Loaded [] s ∧ (start arm n).clear w [] s := by
  let e := HelperDelivery.start arm p x
  let s := { e with reg := fun r => if r = rb arm then b.toNat else e.reg r }
  have sp : s.reg RSP = (if arm then 2048 else 2040) := by cases arm <;> rfl
  have top : s.reg RSP + (start arm n).slot = 2048 := by rw [sp]; cases arm <;> rfl
  refine ⟨s,⟨rfl,?_,?_,fit,?_⟩,?_,?_,by simp [Loaded],?_⟩
  · intro r
    simp only [s,e,HelperDelivery.start,M64] at small ⊢
    repeat' first | split | omega
  · rw [show s.reg RSP + (if arm then 0 else 8) = 2048 from top]; decide
  · rw [sp]; cases arm <;> decide
  · cases arm <;> rfl
  · cases arm <;> rfl
  · intro k fixed
    have above : 4096 ≤ k := by
      rcases fixed with piece | ⟨q,h,_,_,low,_⟩
      · simp [inPieces] at piece
      · have := high q h; omega
    have empty : (start arm n).outs = [] := by cases arm <;> rfl
    simp only [Contract.inFrame, Contract.inOut, empty, List.any_nil, top]
    rw [sp]; split <;> simp <;> omega

theorem starts (high : High w) (arm : Bool) (n : Nat) (a : B) :
    Admits w (start arm n) (input a) := by
  intro p fit
  obtain ⟨s,h,x,_,loaded,clear⟩ := place (n := n) high fit arm a.toNat 0 (by unfold M64; omega)
  refine ⟨s,loaded,clear,(domains arm n p s).1.mpr ⟨h,by rw [x]; exact a.isLt⟩,?_⟩
  have env : (start arm n).env s = [("x",.int (s.reg (ra arm)))] := by cases arm <;> rfl
  rw [env,x]; rfl

theorem feeds (high : High w) (word : n ≤ M64) (arm : Bool) (u : Fin n) (b : B) :
    Admits w (feed arm n) (pair u.val b) := by
  intro p fit
  obtain ⟨s,h,x,y,loaded,clear⟩ := place (n := n) high fit arm u.val b (Nat.lt_of_lt_of_le u.isLt word)
  refine ⟨s,loaded,?_,(domains arm n p s).2.1.mpr ⟨h,?_⟩,?_⟩
  · cases arm <;> exact clear
  · rw [x,y]; exact ⟨u.isLt,b.isLt⟩
  · have env : (feed arm n).env s =
        [("s",.int (s.reg (ra arm))),("b",.int (s.reg (rb arm)))] := by cases arm <;> rfl
    rw [env,x,y]; rfl

private theorem readEnv (arm : Bool) (n : Nat) (s : State) :
    (readout arm n).env s = stored (s.reg (ra arm)) := by cases arm <;> rfl

theorem reads (high : High w) (word : n ≤ M64) (arm : Bool) (u : Fin n) :
    Admits w (readout arm n) (stored u.val) := by
  intro p fit
  obtain ⟨s,h,x,_,loaded,clear⟩ := place (n := n) high fit arm u.val 0 (Nat.lt_of_lt_of_le u.isLt word)
  refine ⟨s,loaded,?_,(domains arm n p s).2.2.mpr ⟨h,by rw [x]; exact u.isLt⟩,?_⟩
  · cases arm <;> exact clear
  · rw [readEnv,x]

/-- The word bound is exact for covering every readout argument. A
larger domain would have to include the first value past the register. -/
theorem limit (high : High w) (fit : p.fits) (arm : Bool) (n : Nat) :
    (∀ u : Fin n, Admits w (readout arm n) (stored u.val)) ↔ n ≤ M64 := by
  refine ⟨?_,fun word => reads high word arm⟩
  intro every
  apply Nat.le_of_not_lt
  intro past
  obtain ⟨s,_,_,legal,env⟩ := every ⟨M64,past⟩ p fit
  rw [readEnv] at env
  have eq : s.reg (ra arm) = M64 := by simpa [stored,Int.ofNat_inj] using env
  exact (Nat.ne_of_lt (legal.2.1 _)) eq

/-- All possible full register results at the given arguments. The
initial state can be any legal one. There is no definition body in
this execution test, and no assumption about determinism of execution. -/
def Gives (w : List Program) (name : String) (c : Contract) (args : List (String × Val)) (y : Nat) :=
  ∃ p s t, findProgram w name = some p ∧ Legal w c p s args ∧ EndsP w p s.plain t ∧ t.reg 0 = y

/-- A legal entry and a verified service give a result. Every actual
return meets the bound and gives the mathematical value; conversely
that value occurs, by existence and uniqueness of evaluation. -/
theorem result {e : SExpr} (site : Admits w c args) (service : Selected.Entry w [] ds name c)
    (expr : c.returns = some e) (bound : c.retRange.hi = some n) (reg : c.retReg = 0) :
    (∃ y : Fin n, Value ds args e (.int y.val)) ∧
    ∀ y, Gives w name c args y ↔ y < n ∧ Value ds args e (.int y) := by
  obtain ⟨p,found,fit,_,meet,_⟩ := service
  obtain ⟨s,whereAt⟩ := site p fit
  obtain ⟨out,_,run⟩ := Reduction.returns (meet s whereAt.1 whereAt.2.1 whereAt.2.2.1)
  have first : Gives w name c args (out.reg 0) := ⟨p,s,out.plain,found,whereAt,run,rfl⟩
  have all (y) : Gives w name c args y → y < n ∧ Value ds args e (.int y) := by
    rintro ⟨q,s,t,hit,⟨l,cl,pre,env⟩,exec,rfl⟩
    rw [found] at hit; cases hit
    obtain ⟨u,post,rfl⟩ := runsPlain_endsP (meet s l cl pre) exec
    rw [← env,← reg]
    exact ⟨post.2.2.2.2.2.2.2.2.1.2 n bound,post.2.2.2.2.1 e expr⟩
  obtain ⟨small,v⟩ := all _ first
  refine ⟨⟨⟨_,small⟩,v⟩,fun y => ⟨all y,?_⟩⟩
  rintro ⟨_,val⟩
  rw [Int.ofNat_inj.mp (Val.int.inj (val.unique v))]
  exact first

/-- The three machine services in a single world. Each uses the
same definitions. -/
def Supplied (w : List Program) (d : Bodies) (arm : Bool) (n : Nat) :=
  ∀ key k, (roles arm n).lookup key = some k → Selected.Entry w [] (dictionary d) key k

def actual (w : List Program) (arm : Bool) (n : Nat) : Steps (Fin n) where
  start a s := Gives w "start" (start arm n) (input a) s.val
  feed s b t := Gives w "feed" (feed arm n) (pair s.val b) t.val
  readout s x := Gives w "readout" (readout arm n) (stored s.val) x.toNat

/-- The same three programs supply every entry in the tables, including
values a particular caller may never pass. -/
theorem tables (high : High w) (word : n ≤ M64) (supply : Supplied w d arm n) :
    Total (ops d n) ∧ actual w arm n = ops d n := by
  have first (a : B) := result (starts high arm n a) (supply "start" _ rfl) rfl rfl rfl
  have step (s : Fin n) (b : B) := result (feeds high word arm s b) (supply "feed" _ rfl) rfl rfl rfl
  have last (s : Fin n) := result (reads high word arm s) (supply "readout" _ rfl) rfl rfl rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a
    obtain ⟨s,v⟩ := (first a).1
    exact ⟨s,(startAt d a s).mp v⟩
  · intro s b
    obtain ⟨t,v⟩ := (step s b).1
    exact ⟨t,(feedAt d s b t).mp v⟩
  · intro s
    obtain ⟨x,v⟩ := (last s).1
    exact ⟨BitVec.ofFin x,(readoutAt d s _).mp v⟩
  · simp only [actual,ops,Steps.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · funext a s
      apply propext
      rw [(first a).2, and_iff_right s.isLt]
      exact startAt d a s
    · funext s b t
      apply propext
      rw [(step s b).2, and_iff_right t.isLt]
      exact feedAt d s b t
    · funext s x
      apply propext
      rw [(last s).2, and_iff_right (show x.toNat < 256 from x.isLt)]
      exact readoutAt d s x

end LawCalls

#print axioms LawCalls.starts
#print axioms LawCalls.feeds
#print axioms LawCalls.reads
#print axioms LawCalls.limit
#print axioms LawCalls.result
#print axioms LawCalls.tables
