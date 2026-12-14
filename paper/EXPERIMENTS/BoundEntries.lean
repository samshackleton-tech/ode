import TwoBounds
import WideProof

/-! The proof at start gives the bound j. The proof at feed uses k.
Derive both promises on machine calls before comparing the bounds.
The caller and the bodies of the three definitions play no part in
the comparison. -/
namespace BoundEntries
open Ode SessionOrder LawOrder LawReading LawCalls OneAnswer
open WideFacts (Fits cut fixed)
open WideOrder (fixStart readFeed fixFeed project)
open Substitution (exportsOf)

variable {d : Bodies} {n j k : Nat} {a b c : Fn} {w : List Program} {arm : Bool}

def Marks (a b : Fn) (j k : Nat) : Prop :=
  EntryFacts.present a.checks startLaw = true ∧ EntryFacts.present a.checks (fixStart j) = true ∧
  EntryFacts.present b.checks (readFeed k) = true ∧ EntryFacts.present b.checks (fixFeed k) = true

instance : Decidable (Marks a b j k) := by unfold Marks; infer_instance

/-- On a common divisor this is exactly the earlier demand. -/
theorem common : WideOrder.requiresMap n k a b = true ↔ Fits n k ∧ Marks a b k k := by
  simp [WideOrder.requiresMap,WideFacts.Fits,Marks,and_assoc]

variable {env : List (String × Val)} {s : Fin n} {e : SExpr}

private theorem residue (K : Fits n k) (v : Value (dictionary d) env e (.int s.val)) :
    Value (dictionary d) env (project k e) (.int (cut K s).val) := by
  apply Value.bin v (Value.num (Int.natCast_nonneg k))
  have pos := K.1
  simp [binop,cut,Int.natCast_emod,pos]

private theorem stays (K : Fits n k) (v : Value (dictionary d) env e (.int s.val))
    (claim : Asserts (dictionary d) env (.bin "==" (project k e) e)) : cut K s = s :=
  Fin.ext (Int.ofNat_inj.mp ((asserts_eq (residue K v) v).mp claim))

private theorem out {x : B} (v : Value (dictionary d) env e (.int s.val))
    (r : (ops d n).readout s x) : Value (dictionary d) env (answer e) (.int x.toNat) :=
  (Value.call (d := ⟨"answer",["s"],d.readout⟩) rfl rfl rfl rfl (Values.cons v Values.nil) _).mpr r

/-- Each assertion is used at arguments where both sides have values.
Do not infer existence from equality alone. -/
theorem meaning (J : Fits n j) (K : Fits n k) (all : Total (ops d n))
    (A : ∀ x : B, Asserts (dictionary d) (input x) startLaw)
    (B0 : ∀ x : B, Asserts (dictionary d) (input x) (fixStart j))
    (C : ∀ (s : Fin n) (y : B), Asserts (dictionary d) (pair s.val y) (readFeed k))
    (D : ∀ (s : Fin n) (y : B), Asserts (dictionary d) (pair s.val y) (fixFeed k)) :
    TwoBounds.Given (ops d n) J K := by
  have det := single d n
  have idem (s) : cut K (cut K s) = cut K s := (fixed K).mpr (Nat.mod_lt _ K.1)
  refine ⟨all,det,(TwoMaps.describe det (cut J) (cut K) idem (fun _ => all.readout _)).mpr ?_⟩
  constructor
  · intro x
    obtain ⟨s,i⟩ := all.start x
    obtain ⟨y,r⟩ := all.readout s
    have initial := (startAt d x s).mpr i
    have arg : Value (dictionary d) (input x) (.name "x") (.int x.toNat) := Value.name rfl
    have eq := (asserts_eq (out initial r) arg).mp (A x)
    rw [show y = x from BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp eq)] at r
    exact ⟨s,i,stays J initial (B0 x),r⟩
  · intro s x y inside r
    obtain ⟨t,f⟩ := all.feed s y
    obtain ⟨z,q⟩ := all.readout t
    let V := Value (dictionary d) (pair s.val y)
    have raw : V (.name "s") (.int s.val) := Value.name rfl
    have old : V (project k (.name "s")) (.int s.val) := by
      have v := residue K raw; rw [inside] at v; exact v
    have arg : V (.name "b") (.int y.toNat) := Value.name rfl
    have new : V (WideOrder.next k) (.int t.val) :=
      (Value.call (d := ⟨"absorb",["s","b"],d.feed⟩) rfl rfl rfl rfl
        (Values.cons old (Values.cons arg Values.nil)) _).mpr f
    have right : V (.bin "^" (answer (project k (.name "s"))) (.name "b")) (.int (x ^^^ y).toNat) := by
      apply Value.bin (out old r) arg; simp [binop,BitVec.toNat_xor]
    have eq := (asserts_eq (out new q) right).mp (C s y)
    rw [show z = x ^^^ y from BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp eq)] at q
    exact ⟨t,f,stays K new (D s y),q⟩

/-- Require the successful proof for the operations alone. The
bounds concern the entry facts, not their machine contracts: start
and feed still promise results below n, and feed and readout still
accept every stored word below n. -/
theorem operations (J : Fits n j) (K : Fits n k) (high : HelperDelivery.High w) (word : n ≤ M64)
    (link : Linked w [a,b,c]) (ok : verdictAll [] (dictionary d) [a,b,c] = none)
    (atRoles : exportsOf [a,b,c] [] = roles arm n) (marks : Marks a b j k) :
    Supplied w d arm n ∧ actual w arm n = ops d n ∧ TwoBounds.Given (actual w arm n) J K := by
  have service := WideProof.supply link ok (List.Subset.refl _) atRoles
  obtain ⟨all,same⟩ := tables high word service
  have fact {g : Fn} {e : SExpr} {args} (mem : g ∈ [a,b,c])
      (has : EntryFacts.present g.checks e = true) (site : Admits w g.contract args) :
      Asserts (dictionary d) args e := by
    obtain ⟨p,_,code,fit⟩ := link _ mem
    obtain ⟨s,l,cl,pre,env⟩ := site p fit
    rw [← env]; exact EntryFacts.extract (done := []) ok mem has code l cl pre
  simp [exportsOf,roles] at atRoles
  obtain ⟨_,⟨_,step⟩,_,init⟩ := atRoles
  have first (x) : Admits w a.contract (input x) := by rw [init]; exact starts high arm n x
  have more (s : Fin n) (y) : Admits w b.contract (pair s.val y) := by
    rw [step]; exact feeds high word arm s y
  obtain ⟨A,B0,C,D⟩ := marks
  refine ⟨service,same,?_⟩
  rw [same]
  exact meaning J K all (fun x => fact (by simp) A (first x)) (fun x => fact (by simp) B0 (first x))
    (fun s y => fact (by simp) C (more s y)) (fun s y => fact (by simp) D (more s y))

/-- The range comparison is independent of the definitions, program
bodies, placement and choice of target. The conclusion mentions no
map or intermediate representation. -/
theorem grant {J : Fits n j} {K : Fits n k} (service : Supplied w d arm n)
    (given : TwoBounds.Given (actual w arm n) J K) (le : j ≤ k) : WideProof.Agreement w arm n :=
  ⟨⟨d,service⟩,given.total,given.det,TwoBounds.covered given le⟩

end BoundEntries

#print axioms BoundEntries.common
#print axioms BoundEntries.meaning
#print axioms BoundEntries.operations
#print axioms BoundEntries.grant
