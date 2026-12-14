import BoundReceipt

/-! In Toggle the high byte is a property of the first input. It
survives every update. Derive the exact replies before asking what
follows from the four entry assertions. -/
namespace Toggle
open Ode OneAnswer SessionOrder LiveStates
open WideOrder (width)
open LawReading (ops)

private def lo := SExpr.bin "%" (.name "s") (.num 256)
private def hi := SExpr.bin "/" (.name "s") (.num 256)
private def diff := SExpr.bin "-" (.num 256) (.name "x")

def terms : Bodies :=
  ⟨.bin "+" (.name "x") (.bin "&" diff (.num 256)),
   .bin "+" (.bin "^" (.bin "^" lo (.name "b")) hi) (.bin "*" (.num 256) hi), lo⟩

def p := ops terms width

def tag (a : B) : B := if a = 0 then 1 else 0

def pack (k x : B) : Fin width := ⟨x.toNat + 256*k.toNat,by unfold width; omega⟩

private theorem det : Determined p := LawReading.single terms width

private theorem mask (a : B) : (256 - a.toNat) &&& 256 = 256 * (tag a).toNat := by
  by_cases h : a = 0
  · subst a; rfl
  have nz : a.toNat ≠ 0 := fun eq => h (BitVec.eq_of_toNat_eq eq)
  rw [tag,ite_eq_right h]
  change (256 - a.toNat) &&& 2^8 = 0
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases e : 8 = i
  · subst i; rw [Nat.testBit_lt_two_pow (by omega)]; rfl
  · simp [e]

private theorem start (a : B) : p.start a (pack (tag a) a) := by
  let V := Value (dictionary terms) (LawReading.input a)
  have arg : V (.name "x") (.int a.toNat) := Value.name rfl
  have sub : V diff (.int (↑(256 - a.toNat : Nat))) := by
    apply Value.bin (Value.num (by decide)) arg
    simp [binop,Int.ofNat_sub (by omega : a.toNat ≤ 256)]; omega
  have high : V (.bin "&" diff (.num 256)) (.int (↑(256 * (tag a).toNat : Nat))) := by
    apply Value.bin sub (Value.num (by decide))
    simp [binop,mask]
  apply Value.bin arg high; simp [binop,pack]

private theorem bytes (k x : B) :
    (pack k x).val % 256 = x.toNat ∧ (pack k x).val / 256 = k.toNat := by
  simp only [pack]; omega

private theorem low {k x : B} {env : List (String × Val)}
    (arg : Value (dictionary terms) env (.name "s") (.int (pack k x).val)) :
    Value (dictionary terms) env lo (.int x.toNat) := by
  apply Value.bin arg (Value.num (by decide))
  rw [← (bytes k x).1]; simp [binop,Int.natCast_emod]

private theorem read (k x : B) : p.readout (pack k x) x := low (Value.name rfl)

private theorem feed (k x b : B) : p.feed (pack k x) b (pack k (x ^^^ b ^^^ k)) := by
  let V := Value (dictionary terms) (LawReading.pair (pack k x).val b)
  have s : V (.name "s") (.int (pack k x).val) := Value.name rfl
  have y : V (.name "b") (.int b.toNat) := Value.name rfl
  have high : V hi (.int k.toNat) := by
    apply Value.bin s (Value.num (by decide))
    rw [← (bytes k x).2]; simp [binop,Int.natCast_ediv]
  have first : V (.bin "^" lo (.name "b")) (.int (x ^^^ b).toNat) := by
    apply Value.bin (low s) y; simp [binop,BitVec.toNat_xor]
  have second : V (.bin "^" (.bin "^" lo (.name "b")) hi) (.int (x ^^^ b ^^^ k).toNat) := by
    apply Value.bin first high; simp [binop,BitVec.toNat_xor]
  have top : V (.bin "*" (.num 256) hi) (.int (256 * (k.toNat : Int))) := by
    apply Value.bin (Value.num (by decide)) high; rfl
  apply Value.bin second top; simp [binop,pack]

private theorem shift (k x : B) (bs : List B) :
    bs.foldl (· ^^^ ·) (x ^^^ k) = bs.foldl (· ^^^ ·) x ^^^ k := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [BitVec.xor_assoc,BitVec.xor_comm k b,← BitVec.xor_assoc]
    exact ih _

private theorem finish (k x : B) (bs : List B) (y : B) :
    More p (pack k x) bs y ↔ y = bs.foldl (· ^^^ ·) x ^^^ (if bs.length % 2 = 1 then k else 0) := by
  induction bs generalizing x with
  | nil =>
    simp [More]
    exact ⟨fun r => det.readout r (read _ _),by rintro rfl; exact read _ _⟩
  | cons b bs ih =>
    have step : More p (pack k x) (b::bs) y ↔ More p (pack k (x ^^^ b ^^^ k)) bs y := by
      constructor
      · rintro ⟨u,f,r⟩; cases det.feed f (feed k x b); exact r
      · exact fun r => ⟨_,feed _ _ _,r⟩
    rw [step,ih,List.foldl_cons,List.length_cons,shift]
    by_cases odd : bs.length % 2 = 1
    · simp [odd,show (bs.length+1)%2 ≠ 1 by omega,BitVec.xor_assoc]
    · simp [odd,show (bs.length+1)%2 = 1 by omega]

/-- All replies at all lengths, not a prediction from a failed check. -/
theorem replies (a : B) (bs : List B) (y : B) :
    Answer p a bs y ↔
    y = bs.foldl (· ^^^ ·) a ^^^ (if a = 0 ∧ bs.length % 2 = 1 then 1 else 0) := by
  have formula := finish (tag a) a bs y
  rw [show (if bs.length % 2 = 1 then tag a else 0) =
      (if a = 0 ∧ bs.length % 2 = 1 then (1 : B) else 0) by
        by_cases h : bs.length % 2 = 1 <;> simp [h,tag]] at formula
  rw [← formula]
  constructor
  · rintro ⟨s,i,r⟩; cases det.start i (start a); exact r
  · exact fun r => ⟨_,start _,r⟩

theorem right (a : B) (bs : List B) :
    Answer p a bs (bs.foldl (· ^^^ ·) a) ↔ a ≠ 0 ∨ bs.length % 2 = 0 := by
  have unequal (x : B) : x ≠ x ^^^ 1 := by
    intro e
    have bad : (0 : B) = 1 := (BitVec.xor_right_inj x).mp (by simpa using e)
    contradiction
  rw [replies]; split
  · next h => exact iff_of_false (unequal _) (by simp [h.1,h.2])
  · next h =>
    refine iff_of_true (by simp) ?_
    by_cases e : a = 0
    · exact Or.inr (by have : bs.length % 2 ≠ 1 := fun odd => h ⟨e,odd⟩; omega)
    · exact Or.inl e

theorem triples : Triples p := by
  intro x y z
  obtain ⟨s,i,t,f,last⟩ := (right x [y,z]).mpr (Or.inr (by simp))
  exact ⟨s,t,i,f,last⟩

theorem pair : Answer p 0 [0] 1 ∧ ¬ Answer p 0 [0] 0 := by
  simp only [replies]; decide

open LawCalls (actual)
open SessionImage (physical)
open Reduction (Slot imageAt)
open WideReceipt (inspect)
open BoundReceipt (marked)

private theorem same {d : Bodies} (eq : dictionary d = dictionary terms) : d = terms := by
  cases d
  simp [dictionary,terms] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq; rfl

theorem firstBound : WideFacts.Fits width 257 := ⟨by decide,by decide⟩
theorem secondBound : WideFacts.Fits width 256 := ⟨by decide,by decide⟩

/-- The four promised facts and all triples hold. Yet the pair is
wrong and there is no interpretation for the running checksum. -/
def Contrast (q : Steps (Fin width)) :=
  TwoBounds.Given q firstBound secondBound ∧ q = p ∧ Triples q ∧
  Answer q 0 [0] 1 ∧ ¬ Answer q 0 [0] 0 ∧ ¬ ∃ R, Law q R

variable {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {r : Bool}

theorem conflict (pass : inspect job slots arm f = .ok r) (seen : marked job 257 256 = true)
    (bodies : job.defs = dictionary terms) :
    Contrast (actual (imageAt (physical job) slots) arm width) := by
  have proofs := BoundReceipt.recover firstBound secondBound pass seen
  obtain ⟨d,description,_,ops⟩ := proofs.service
  cases same (description.symm.trans bodies)
  refine ⟨proofs.facts,ops,?_⟩
  rw [ops]
  refine ⟨triples,pair.1,pair.2,?_⟩
  rintro ⟨R,law⟩
  exact pair.2 ((correct det law 0 [0] 0).mpr rfl)

/-- No other definitions or proof records can give a positive
receipt for the same placed programs, roles, target and bound. -/
theorem impossible (wrong : Answer (actual (imageAt (physical job) slots) arm width) 0 [0] 1) :
    inspect job slots arm f ≠ .ok true := by
  intro yes
  have ok := ((WideReceipt.justified yes).2.2.2.2 rfl).1.messages
  exact absurd ((ok 0 [0] 1).mp wrong) (by decide)

/-- The same two promises may also belong to a library that works.
Use a second proof of the very same programs to establish this,
without any premise about the implementation of that library. -/
def Works (q : Steps (Fin width)) := TwoBounds.Given q firstBound secondBound ∧ Correct q

theorem alternative {other : Job} (pass : inspect job slots arm f = .ok r)
    (seen : marked job 257 256 = true) (yes : inspect other slots arm f = .ok true)
    (shared : imageAt (physical job) slots = imageAt (physical other) slots) :
    Works (actual (imageAt (physical job) slots) arm width) := by
  refine ⟨(BoundReceipt.recover firstBound secondBound pass seen).facts,?_⟩
  rw [shared]
  exact ((WideReceipt.justified yes).2.2.2.2 rfl).1.messages

theorem distinguish {q t : Steps (Fin width)} (good : Works q) (bad : Contrast t) :
    Answer q 0 [0] 0 ∧ Answer t 0 [0] 1 ∧ ¬ Answer t 0 [0] 0 :=
  ⟨(good.2 _ _ _).mpr rfl,bad.2.2.2.1,bad.2.2.2.2.1⟩

/-! Apply the results to the original controls and the new files.
The lab has already required both ordinary application verifiers. -/
deriving instance DecidableEq for Ode.Program
open HelperDelivery (confirm)

private def accepted (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (expected : Bool) :
    IO (PLift (inspect job slots arm f = .ok expected)) := do
  match pass : inspect job slots arm f with
  | .error why => throw (IO.userError why)
  | .ok b =>
    if eq : b = expected then return ⟨pass.trans (congrArg Except.ok eq)⟩
    else throw (IO.userError "different decision")

private def report (arch : String) (q t : Steps (Fin width))
    (_ : Works q) (_ : Contrast t)
    (_ : Answer q 0 [0] 0 ∧ Answer t 0 [0] 1 ∧ ¬ Answer t 0 [0] 0) : IO Unit := do
  IO.println (arch ++ ": both carry 257 and 256; on two zeros Low gives 0 and Toggle gives 1")
  IO.println "Toggle running checksum: refused with a proof"

def replay (dir : String) : IO Unit := do
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"),(true,"arm64","../arm64/arm64.tab")] do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let get := fun label => do
      let name := dir ++ "/" ++ arch ++ "-" ++ label
      IO.ofExcept (← Job.readPair tab (name ++ ".statement") (name ++ ".proof"))
    let low := WideReceipt.positions arm 4 (if arm then 16 else 13) (if arm then 12 else 10)
    let one ← get "low"
    let two ← get "mixed"
    let yes ← accepted one low arm tab.features true
    let first ← accepted two low arm tab.features false
    let marks ← confirm (marked two 257 256 = true) "different Low evidence"
    let eq ← confirm (imageAt (physical two) low = imageAt (physical one) low) "different Low code"
    have good := alternative first.down marks.down yes.down eq.down
    let slots := WideReceipt.positions arm 20 (if arm then 32 else 27) (if arm then 12 else 10)
    let job ← get "toggle"
    let pass ← accepted job slots arm tab.features false
    let seen ← confirm (marked job 257 256 = true) "different Toggle evidence"
    let bodies ← confirm (job.defs = dictionary terms) "different Toggle operations"
    let bare ← get "bounds"
    let _ ← accepted bare slots arm tab.features false
    if marked bare 257 256 then throw (IO.userError "extra entry evidence")
    let common ← confirm (imageAt (physical bare) slots = imageAt (physical job) slots)
      "different Toggle code"
    have bad : Contrast (actual (imageAt (physical bare) slots) arm width) := by
      rw [common.down]; exact conflict pass.down seen.down bodies.down
    report arch _ _ good bad (distinguish good bad)

end Toggle

#print axioms Toggle.replies
#print axioms Toggle.right
#print axioms Toggle.triples
#print axioms Toggle.pair
#print axioms Toggle.conflict
#print axioms Toggle.impossible
#print axioms Toggle.alternative
#print axioms Toggle.distinguish
