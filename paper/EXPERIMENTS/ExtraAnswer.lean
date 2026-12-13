import AnswerImage

/-! Ask one question about the expressions in the received dictionary.
Evaluation depth is a bound on this computation, not part of the law. -/
namespace ExtraAnswer
open Ode SessionOrder SessionMeaning AnswerVisits AnswerImage

def question := answer (absorb (initial (.num 0)) (.num 0))

def atDepth (d : Bodies) (depth : Nat) := evalSpec (dictionary d) depth [] question

variable {w : List Program} {d : Bodies} {arm : Bool} {k : B} {depth : Nat} {v : Val}

theorem evaluate (p : OneAnswer.Probe (steps d) k) :
    Value (dictionary d) [] question (val k) := by
  obtain ⟨s,start,t,feed,read⟩ := p
  let V := Value (dictionary d) []
  have zero : V (.num 0) (val 0) := Value.num (by decide)
  have x : V (initial (.num 0)) (val s) :=
    (Value.call (d := ⟨"initial", ["x"], d.start⟩) rfl rfl rfl rfl
      (Values.cons zero Values.nil) _).mpr start
  have y : V (absorb (initial (.num 0)) (.num 0)) (val t) :=
    (Value.call (d := ⟨"absorb", ["s","b"], d.feed⟩) rfl rfl rfl rfl
      (Values.cons x (Values.cons zero Values.nil)) _).mpr feed
  have z : V (answer (absorb (initial (.num 0)) (.num 0))) (val k) :=
    (Value.call (d := ⟨"answer", ["s"], d.readout⟩) rfl rfl rfl rfl
      (Values.cons y Values.nil) _).mpr read
  exact z

/-- The question has a byte answer. Every sufficiently deep evaluation
returns that answer, even when the joint law fails. -/
theorem available (h : Service w d arm) (f : Features) :
    ∃ k n, OneAnswer.Probe (steps d) k ∧ ∀ m ≥ n, atDepth d m = some (val k) := by
  obtain ⟨k,step,_⟩ := OneAnswer.observe (determined d) (h.triples f)
  obtain ⟨n,eval⟩ := evaluate step
  exact ⟨k,n,step,evalSpec_mono _ n eval⟩

/-- A depth limit can postpone a decision. It cannot rule out a library. -/
theorem deeper (h : Service w d arm) (f : Features) (short : atDepth d depth = none) :
    ∃ m > depth, ∃ k, OneAnswer.Probe (steps d) k ∧ atDepth d m = some (val k) := by
  obtain ⟨k,n,p,ok⟩ := available h f
  refine ⟨n,?_,k,p,ok n (Nat.le_refl _)⟩
  exact Nat.lt_of_not_ge fun ge => by rw [ok depth ge] at short; contradiction

/-- Three nested calls leave no depth to evaluate even the first
argument. This control does not depend on the operation bodies. -/
theorem shallow (d : Bodies) : atDepth d 3 = none := by rfl

/-- A single completed evaluation decides the relation question and
predicts every mathematical reply, with any number of subsequent feeds. -/
theorem predict (h : Service w d arm) (f : Features) (done : atDepth d depth = some v) :
    (Qualifies d ↔ v = val 0) ∧ ∃ k : B, v = val k ∧ ∀ a bs y,
      OneAnswer.Answer (steps d) a bs y ↔
        y = (if bs.length % 2 = 0 then 0 else k) ^^^ bs.foldl (· ^^^ ·) a := by
  obtain ⟨k,n,p,ok⟩ := available h f
  have found : Value (dictionary d) [] question v := ⟨depth,done⟩
  have eq : v = val k := found.unique ⟨n,ok n (Nat.le_refl _)⟩
  refine ⟨?_,k,eq,OneAnswer.allLengths (determined d) (h.triples f) p⟩
  rw [h.criterion f,eq]
  constructor
  · exact fun zero => congrArg val ((determined d).probe p zero)
  · intro z; exact byteEq z ▸ p

/-- Neither a machine call nor a search for an interpretation. The
computed integer is compared to zero, with no reduction modulo 256. -/
theorem criterion (h : Service w d arm) (f : Features) {n : Int}
    (done : atDepth d depth = some (.int n)) : Qualifies d ↔ n = 0 := by
  rw [(predict h f done).1]
  exact ⟨Val.int.inj, congrArg Val.int⟩

/-- When the answer is zero, readout itself supplies the relation. -/
theorem interpretation (h : Service w d arm) (f : Features)
    (done : atDepth d depth = some (val 0)) :
    ∀ R, Laws d R ↔ R = (steps d).readout := by
  have unique : ∀ R, Laws d R → R = (steps d).readout := fun R lawR =>
    funext fun s => funext fun x => propext (OneAnswer.unique (determined d)
      ((law d R).mpr lawR) s x)
  obtain ⟨R,ok⟩ := (predict h f done).1.mpr rfl
  intro T
  exact ⟨unique T, fun eq => (Eq.trans (unique R ok) eq.symm) ▸ ok⟩

/-- A nonzero reply fails on *every* pair, even though the ordinary
verdict proves the three-byte application. -/
theorem everyPair (h : Service w d arm) (f : Features) {n : Int}
    (done : atDepth d depth = some (.int n)) (nz : n ≠ 0) (a b : B) :
    ¬ OneAnswer.Answer (steps d) a [b] (a ^^^ b) := by
  obtain ⟨k,eq,answers⟩ := (predict h f done).2
  intro pair
  have wrong : a ^^^ b = k ^^^ (a ^^^ b) := (answers a [b] _).mp pair
  have zero : (0 : B) = k := (BitVec.xor_left_inj (a ^^^ b)).mp (by simpa using wrong)
  rw [← zero] at eq
  exact nz (Val.int.inj eq)

end ExtraAnswer

#print axioms ExtraAnswer.shallow
#print axioms ExtraAnswer.evaluate
#print axioms ExtraAnswer.available
#print axioms ExtraAnswer.deeper
#print axioms ExtraAnswer.predict
#print axioms ExtraAnswer.criterion
#print axioms ExtraAnswer.interpretation
#print axioms ExtraAnswer.everyPair
