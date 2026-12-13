import CommonSteps
import AnswerSound

/-! The same code can come with different definitions. Can those
definitions give the operations different mathematical meanings? -/
namespace CommonWorld
open Ode SessionOrder SessionMeaning SessionProtocol AnswerImage AnswerVisits
open CommonSteps (shared)

variable {w u : List Program} {arm : Bool} {d e : Bodies}

private theorem scheduleEq {a b c n : Nat} {x y z i j k : B}
    (eq : schedule a b c x.toNat y.toNat z.toNat n = schedule a b c i.toNat j.toNat k.toNat n) :
    x = i ∧ y = j ∧ z = k := by
  simp only [schedule, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at eq
  exact ⟨BitVec.eq_of_toNat_eq eq.1, BitVec.eq_of_toNat_eq eq.2.1.2,
    BitVec.eq_of_toNat_eq eq.2.2.1.2⟩

/-- The second interpretation needs only service at the three names
in the same world. Use a single execution and a single call record,
not a determinism assumption about the machine. -/
theorem common (h : Service w d arm) (other : Supplied w e arm) (f : Features) :
    OneAnswer.Triples (shared (steps d) (steps e)) := by
  obtain ⟨p,_,jump,fit,meets,quiet⟩ := h.outside
  obtain ⟨q,toClient,body,fits⟩ := h.caller
  obtain ⟨_,runs⟩ := allInputs h.high fit meets quiet
  intro a b c
  let s := entry arm p a b c
  obtain ⟨_,clear,pre⟩ := legal h.high fit arm a b c
  obtain ⟨⟨t,run⟩,result⟩ := runs a b c
  have atClient : (order arm).pre q (afterTail q s) := by
    obtain ⟨_,regs,sp,limit,_,rest⟩ := (ready true arm p s).mp pre
    exact (ready true arm q _).mpr ⟨rfl,regs,sp,limit,fits,rest⟩
  have entered := (SessionLink.enters (s := s) jump toClient rfl).mp run
  obtain ⟨log,record⟩ := (CallDiary.complete (args := argRegs arm)).mp entered
  have path {r : Bodies} (ops : Supplied w r arm) := recover (s := afterTail q s) ops body
    clear atClient (registers arm p a b c).1 record (result t run).2.1 f
  obtain ⟨x,y,z,left,s₁,b₁,c₁,r₁⟩ := path h.operations
  obtain ⟨i,j,k,right,s₂,b₂,c₂,r₂⟩ := path other
  obtain ⟨rfl,rfl,rfl⟩ := scheduleEq (left.symm.trans right)
  exact ⟨x,y,⟨s₁,s₂⟩,⟨b₁,b₂⟩,z,⟨c₁,c₂⟩,r₁,r₂⟩

theorem same (h : Service w d arm) (other : Supplied w e arm) : steps d = steps e :=
  CommonSteps.identical (determined d) (determined e) (common h other [])

open ExtraAnswer (atDepth available evaluate)
variable {n m : Nat} {v v' : Val}

/-- Different completed answers require both a different world and a
change to the operations on byte arguments. The depths may differ. -/
theorem separate (h : Service w d arm) (other : Supplied u e arm)
    (one : atDepth d n = some v) (two : atDepth e m = some v') (diff : v ≠ v') :
    w ≠ u ∧ steps d ≠ steps e := by
  have apart : steps d ≠ steps e := by
    intro eq
    obtain ⟨k,_,p,_⟩ := available h []
    have left : Value (dictionary d) [] ExtraAnswer.question v := ⟨n,one⟩
    have right : Value (dictionary e) [] ExtraAnswer.question v' := ⟨m,two⟩
    apply diff
    exact (left.unique (evaluate p)).trans (right.unique (evaluate (eq ▸ p))).symm
  exact ⟨fun eq => apart (same h (eq.symm ▸ other)),apart⟩

private theorem changeIn {I α : Type} {x y : I → Bool} {a b : α} {field : I → Prop}
    (bound : (∀ i, field i → x i = y i) → a = b) (diff : a ≠ b) :
    ∃ i, field i ∧ x i ≠ y i := by
  apply Classical.byContradiction
  intro no
  exact diff (bound fun i inside => Classical.byContradiction fun ne => no ⟨i,inside,ne⟩)

/-- Two disjoint fields of a fixed layout. The correspondence of the
actual bytes to the decoded programs and definitions is a premise. -/
theorem twoBits {I : Type} (x y : I → Bool) (program meaning : I → Prop)
    (apart : ∀ i, program i → ¬ meaning i)
    (machine : (∀ i, program i → x i = y i) → w = u)
    (math : (∀ i, meaning i → x i = y i) → d = e)
    (h : Service w d arm) (other : Supplied u e arm)
    (one : atDepth d n = some v) (two : atDepth e m = some v') (diff : v ≠ v') :
    ∃ i j, program i ∧ meaning j ∧ i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j := by
  obtain ⟨worlds,values⟩ := separate h other one two diff
  obtain ⟨i,codeBit,first⟩ := changeIn machine worlds
  obtain ⟨j,defBit,last⟩ := changeIn math (fun eq => values (congrArg steps eq))
  have distinct : i ≠ j := fun eq => apart i codeBit (eq.symm ▸ defBit)
  exact ⟨i,j,codeBit,defBit,distinct,first,last⟩

open AnswerReceipt (Report Meaning Checked justified)
open Reduction (Slot imageAt)

def value : Report → Option Int
  | .short => none
  | .yes => some 0
  | .no z => some z

private theorem completed {r : Report} {z : Int} (claim : Meaning d n r)
    (got : value r = some z) : atDepth d n = some (.int z) := by
  cases r with
  | short => cases got
  | yes => cases got; exact claim.1
  | no => cases got; exact claim.1

private theorem faithful (eq : dictionary d = dictionary e) : d = e := by
  cases d; cases e; simpa [dictionary] using eq

/-- Apply the bound to the actual result type. A report that defers
does not have a completed answer. -/
theorem receipts {a b : Job} {s t : List Slot} {f g : Features} {r r' : Report} {z z' : Int}
    (left : Checked a s arm f n r) (right : Checked b t arm g m r')
    (seen : value r = some z) (also : value r' = some z') (diff : z ≠ z')
    {I : Type} (x y : I → Bool) (program meaning : I → Prop)
    (apart : ∀ i, program i → ¬ meaning i)
    (machine : (∀ i, program i → x i = y i) →
      imageAt (SessionImage.physical a) s = imageAt (SessionImage.physical b) t)
    (math : (∀ i, meaning i → x i = y i) → a.defs = b.defs) :
    ∃ i j, program i ∧ meaning j ∧ i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j := by
  obtain ⟨_,_,_,_,p,pa,h,answer⟩ := justified left
  obtain ⟨_,_,_,_,q,qb,k,reply⟩ := justified right
  exact twoBits x y program meaning apart machine
    (fun bound => faithful (pa.symm.trans ((math bound).trans qb))) h k.operations
    (completed answer seen) (completed reply also) (fun eq => diff (Val.int.inj eq))

end CommonWorld

#print axioms CommonWorld.common
#print axioms CommonWorld.same
#print axioms CommonWorld.separate
#print axioms CommonWorld.twoBits
#print axioms CommonWorld.receipts
