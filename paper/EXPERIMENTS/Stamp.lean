import WideSound
import LiveChoices

/-! For Stamp, the two ways of storing a checksum exhaust the
possibilities. This proof also applies when the object carries no
evidence of a common map. It uses the definitions of this one
supplier, not the application result. -/
namespace Stamp
open Ode SessionOrder OneAnswer LiveStates
open LawReading (ops Total)
open WideOrder (width)

abbrev S := Fin width

private def byte := SExpr.bin "%" (.name "s") (.num 256)

def terms : Bodies :=
  ⟨.name "x", .bin "+" (.bin "^" byte (.name "b")) (.num 256),
   .bin "^" byte (.bin "/" (.name "s") (.num 512))⟩

def p := ops terms width

def plain (x : B) : S := ⟨x.toNat, by unfold width; omega⟩
def marked (x : B) : S := ⟨x.toNat + 256, by unfold width; omega⟩

def low (s : S) : B := BitVec.ofFin ⟨s.val % 256, by omega⟩
private def high (s : S) : B :=
  BitVec.ofFin ⟨s.val / 512, by have h : s.val < 65536 := s.isLt; omega⟩

def Means (s : S) (x : B) := s.val < 512 ∧ low s = x

private theorem det : Determined p := LawReading.single terms width

private theorem rem {s : S} {env : List (String × Val)}
    (input : Value (dictionary terms) env (.name "s") (.int s.val)) :
    Value (dictionary terms) env byte (.int (low s).toNat) := by
  apply Value.bin input (Value.num (by decide))
  simp [low,binop,Int.natCast_emod]

private theorem start (x : B) : p.start x (plain x) := ⟨1,rfl⟩

private theorem feed (s : S) (b : B) : p.feed s b (marked (low s ^^^ b)) := by
  let V := Value (dictionary terms) (LawReading.pair s.val b)
  have arg : V (.name "s") (.int s.val) := Value.name rfl
  have next : V (.name "b") (.int b.toNat) := Value.name rfl
  have new : V (.bin "^" byte (.name "b")) (.int (low s ^^^ b).toNat) := by
    apply Value.bin (rem arg) next
    simp [binop,BitVec.toNat_xor]
  apply Value.bin new (Value.num (by decide))
  simp [binop,marked]

private theorem read (s : S) : p.readout s (low s ^^^ high s) := by
  let V := Value (dictionary terms) (LawReading.stored s.val)
  have arg : V (.name "s") (.int s.val) := Value.name rfl
  have quotient : V (.bin "/" (.name "s") (.num 512)) (.int (high s).toNat) := by
    apply Value.bin arg (Value.num (by decide))
    simp [high,binop,Int.natCast_ediv]
  apply Value.bin (rem arg) quotient
  simp [binop,BitVec.toNat_xor]

private theorem stores (x : B) : Means (plain x) x ∧ Means (marked x) x := by
  have eq : ∀ s : S, low s = x ↔ s.val % 256 = x.toNat := fun _ =>
    ⟨congrArg BitVec.toNat,fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [Means,eq,plain,marked]
  omega

private theorem immediate {s x} (h : Means s x) : p.readout s x := by
  have zero : high s = 0 := BitVec.eq_of_toNat_eq (Nat.div_eq_of_lt h.1)
  simpa [zero,h.2] using read s

theorem law : Law p Means := by
  refine ⟨fun x => ⟨_,start x,(stores x).1⟩,?_,fun _ _ h => immediate h⟩
  rintro s _ b ⟨_,rfl⟩
  exact ⟨_,feed s b,(stores _).2⟩

/-- Each checksum occurs in both forms. The second can already be
reached by starting with zero and feeding the desired byte. -/
theorem forms (s : S) (x : B) : Means s x ↔ s = plain x ∨ s = marked x := by
  refine ⟨?_,?_⟩
  · rintro ⟨lo,rfl⟩
    simp only [Fin.ext_iff,plain,marked,low,BitVec.toNat_ofFin]
    omega
  · rintro (rfl|rfl)
    · exact (stores _).1
    · exact (stores _).2

theorem reached : Reached p = Means := by
  funext s x; apply propext
  refine ⟨necessary det law,?_⟩
  intro h
  rcases (forms _ _).mp h with rfl | rfl
  · exact .first (start _)
  · have later := Reached.after (.first (start 0)) (feed (plain 0) x)
    rw [(stores 0).1.2] at later
    simpa using later

/-- Reading after a feed of zero gives the low byte. Reading now
gives that byte XOR the quotient by 512. For a state with a checksum
meaning the two readings must agree. -/
private theorem enters {s : S} {x : B} (r : p.readout s x) (z : Last p s 0 x) : Means s x := by
  have step : Last p s 0 (low s) := by
    refine ⟨_,feed s 0,?_⟩
    simpa using immediate (stores (low s ^^^ 0)).2
  have same := det.last step z
  have eq := det.readout r (read s)
  have cancel := congrArg (fun v => low s ^^^ v) (same.trans eq)
  have zero : high s = 0 := by simpa [← BitVec.xor_assoc] using cancel.symm
  have bound : s.val / 512 = 0 := congrArg BitVec.toNat zero
  exact ⟨by omega,same⟩

theorem future : Future p = Means := by
  funext s x; apply propext
  refine ⟨fun h => enters (now h) ?_,sufficient det law⟩
  exact (h [0] x).mpr (by simp)

theorem unique (R : S → B → Prop) : Law p R ↔ R = Means := by
  refine ⟨?_,by rintro rfl; exact law⟩
  intro ok
  funext s x; apply propext
  rw [← future]
  exact ⟨sufficient det ok,fun f => necessary det ok (by rw [reached,← future]; exact f)⟩

/-- This also describes partial maps. Each state below 512 must
stay put. All other inputs may lack a result or go anywhere below
512. Sending one of them to another high state would violate C. -/
theorem maps {P : MapOn S} (one : Single P) : Four p P ↔
    (∀ s, s.val < 512 → Keeps P s) ∧ ∀ s t, P s t → t.val < 512 := by
  constructor
  · intro yes
    constructor
    · intro s lo
      have h : Reached p s (low s) := by rw [reached]; exact ⟨lo,rfl⟩
      exact (required det yes h).1
    · intro s t edge
      obtain ⟨u,⟨v,e,f⟩,r⟩ := (yes.c s 0 (low t ^^^ high t)).mpr ⟨t,_,edge,read t,by simp⟩
      cases one edge e
      exact (enters (read t) ⟨u,f,r⟩).1
  · rintro ⟨stay,into⟩
    exact select det law (fun s _ h => stay s h.1) (fun s t e => ⟨low t,into s t e,rfl⟩)

open WideFacts (Fits cut fixed Truth)

theorem divisor {k : Nat} (h : Fits width k) : Four p (graph (cut h)) ↔ k = 512 := by
  rw [maps (P := graph (cut h)) (single _)]
  constructor
  · rintro ⟨stay,into⟩
    have lo : 511 < k := (fixed (s := ⟨511,by decide⟩) h).mp
      (((stay _ (by decide)) _).mpr rfl).symm
    have hi : ¬ 512 < k := fun lt => Nat.lt_irrefl 512
      (into ⟨512,by decide⟩ ⟨512,by decide⟩ ((fixed h).mpr lt).symm)
    omega
  · rintro rfl
    refine ⟨fun s lo t => ?_,?_⟩
    · unfold graph; rw [(fixed h).mpr lo]
    · rintro s _ rfl; exact Nat.mod_lt _ h.1

theorem facts {k : Nat} (h : Fits width k) : Truth terms width k ↔ k = 512 := by
  have all : Total p :=
    ⟨fun x => ⟨_,start x⟩,fun s b => ⟨_,feed s b⟩,fun s => ⟨_,read s⟩⟩
  exact (WideFacts.equations h all).trans (divisor h)

theorem shortcuts : ¬ Four p (graph id) ∧ ¬ Four p (LiveChoices.restart p) := by
  constructor
  · intro h
    have into := ((maps (P := graph id) (single id)).mp h).2
    exact Nat.lt_irrefl 512 (into ⟨512,by decide⟩ _ rfl)
  · intro h
    have first := ((LiveChoices.canonical det).mp h).2 (marked 0) 0
      (by rw [reached]; exact (stores _).2)
    exact absurd (det.start first (start _)) (by decide)

open WideReceipt (inspect)
open LawCalls (actual)
open SessionImage (physical)
open Reduction (Slot imageAt)

/-- The decoded jobs for this example specify the three expressions
above. Either normal decision gives the same table of actual returns.
In particular, the running law here does not require a positive report
about the four extra facts. -/
theorem received {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {r : Bool}
    (pass : inspect job slots arm f = .ok r) (bodies : job.defs = dictionary terms) :
    let w := imageAt (physical job) slots
    actual w arm width = p ∧ WideProof.Agreement w arm width := by
  obtain ⟨⟨_,ok,_,a,b,c,door,shape,_⟩,_,linked,_⟩ := WideReceipt.justified pass
  obtain ⟨empty,_,fns,roles,_⟩ := shape
  rw [empty,bodies] at ok
  have members : [a,b,c] ⊆ job.fns := by
    rw [fns]
    exact fun _ h => List.mem_append_left [client arm f,door] h
  have service := WideProof.supply linked ok members roles
  obtain ⟨all,same⟩ := LawCalls.tables (HelperDelivery.above _ _) (by decide : width ≤ M64) service
  refine ⟨same,⟨terms,service⟩,?_,?_,?_⟩
  · rw [same]; exact all
  · rw [same]; exact det
  · rw [same]; exact correct det law

/-! The experiment applies the theorem to the decoded jobs from the
object comparisons. This test is separate from the fixed recipient. -/
private def report (w : List Program) (arm : Bool) (label : String)
    (_ : actual w arm width = p ∧ WideProof.Agreement w arm width) : IO Unit :=
  IO.println s!"{label}: Stamp, running agreement and exact operations"

def replay (dir : String) : IO Unit := do
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"),(true,"arm64","../arm64/arm64.tab")] do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
    for label in ["base","laws","diff","low"] do
      let other := label == "low"
      let key := arch ++ "-" ++ label
      let root := dir ++ "/" ++ key
      let job ← IO.ofExcept (← Job.readPair table (root ++ ".statement") (root ++ ".proof"))
      let (b,c) := if other then (if arm then (16,12) else (13,10))
                   else (if arm then (20,20) else (19,17))
      let slots := WideReceipt.positions arm 4 b c
      match pass : inspect job slots arm table.features with
      | .error why => throw (IO.userError s!"{key}: {why}")
      | .ok r =>
        unless r == (other || label == "laws") do throw (IO.userError s!"{key}: different report")
        if defs : job.defs = dictionary terms then
          if other then throw (IO.userError "expected a different library")
          report _ arm key (received pass defs)
        else
          unless other do throw (IO.userError "expected Stamp")
          IO.println s!"{key}: different definitions"

end Stamp

#print axioms Stamp.law
#print axioms Stamp.forms
#print axioms Stamp.reached
#print axioms Stamp.future
#print axioms Stamp.unique
#print axioms Stamp.maps
#print axioms Stamp.divisor
#print axioms Stamp.facts
#print axioms Stamp.shortcuts
#print axioms Stamp.received
