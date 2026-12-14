import StateFacts
import WideProof

/-! Look only at the assertions the supplier gave at entry. Each
candidate comes from a complete update equation, not from a search
among arithmetic expressions. -/
namespace StateEntries
open Ode SessionOrder LawOrder LawReading LawCalls StateFacts
open Substitution (exportsOf)

variable {a b c : Fn} {e : SExpr} {w : List Program} {arm : Bool} {n : Nat} {d : Bodies}

private def offered (fact : SExpr) : Option SExpr :=
  match fact with
  | .bin _ (.call _ (.cons (.call _ (.cons t _)) _)) _ =>
    if fact = update t then some t else none
  | _ => none

private theorem source (fact : SExpr) : offered fact = some e ↔ fact = update e := by
  constructor
  · intro h
    unfold offered at h
    split at h
    · split at h
      · cases Option.some.inj h; assumption
      · contradiction
    · contradiction
  · rintro rfl
    simp [offered,update,step,answer,absorb]

def candidates (b : Fn) := b.checks.flatMap fun c =>
  if c.pc == 0 && c.names.isEmpty && c.frameVars.isEmpty then c.facts.filterMap offered else []

theorem entry : e ∈ candidates b ↔ EntryFacts.present b.checks (update e) = true := by
  simp only [candidates,List.mem_flatMap,EntryFacts.present,List.any_eq_true]
  apply exists_congr; intro mark
  apply and_congr_right; intro _
  split <;> simp_all [List.mem_filterMap,source]

def Marks (a b : Fn) (e : SExpr) :=
  EntryFacts.present b.checks (update e) = true ∧ StateTerm.unary e = true ∧
  EntryFacts.present a.checks startLaw = true ∧ EntryFacts.present a.checks (fixStart e) = true ∧
  EntryFacts.present b.checks (fixFeed e) = true

def present (a b : Fn) : Bool := (candidates b).any fun t =>
  StateTerm.unary t && EntryFacts.present a.checks startLaw &&
  EntryFacts.present a.checks (fixStart t) && EntryFacts.present b.checks (fixFeed t)

theorem common : present a b = true ↔ ∃ e, Marks a b e := by
  simp only [present,List.any_eq_true,entry,Marks,Bool.and_eq_true,and_assoc]

/-- Every set of facts recognized by the single-divisor test works. -/
theorem remainder (h : WideOrder.present n a b) : present a b := by
  obtain ⟨k,checks⟩ := (WideOrder.common n a b).mp h
  simp only [WideOrder.requiresMap,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨_,A⟩,B⟩,C⟩,D⟩ := checks
  refine common.mpr ⟨WideOrder.project k (.name "s"),C,?_,A,B,D⟩
  simp [StateTerm.unary,WideOrder.project]

/-- For verified operations, existence of a true set of these assertions
is equivalent to the agreement about calls. Existence of ordinary proofs
of those assertions is a separate question. -/
theorem meaning (high : HelperDelivery.High w) (word : n ≤ M64) (service : Supplied w d arm n) :
    WideProof.Agreement w arm n ↔ ∃ e, StateTerm.unary e ∧ TrueAt d n e := by
  obtain ⟨all,same⟩ := tables high word service
  rw [StateFacts.criterion all,← same]
  refine ⟨fun h => h.messages,fun h => ⟨⟨d,service⟩,?_,?_,h⟩⟩
  · rw [same]; exact all
  · rw [same]; exact single d n

/-- Use only the verified prefix for the three roles. Each storage
value gives a legal entry, even if no message reaches it. -/
theorem direct (high : HelperDelivery.High w) (word : n ≤ M64)
    (link : Linked w [a,b,c]) (ok : verdictAll [] (dictionary d) [a,b,c] = none)
    (atRoles : exportsOf [a,b,c] [] = roles arm n) (given : present a b) :
    WideProof.Agreement w arm n := by
  have service := WideProof.supply link ok (List.Subset.refl _) atRoles
  apply (meaning high word service).mpr
  have fact {g : Fn} {q : SExpr} {args} (mem : g ∈ [a,b,c])
      (has : EntryFacts.present g.checks q = true) (site : Admits w g.contract args) :
      Asserts (dictionary d) args q := by
    obtain ⟨p,_,code,fit⟩ := link _ mem
    obtain ⟨s,l,cl,pre,env⟩ := site p fit
    rw [← env]; exact EntryFacts.extract (done := []) ok mem has code l cl pre
  simp [exportsOf,roles] at atRoles
  obtain ⟨_,⟨_,feed⟩,_,init⟩ := atRoles
  obtain ⟨t,C,valid,A,B,D⟩ := common.mp given
  refine ⟨t,valid,?_,?_⟩
  · intro x
    have first : Admits w a.contract (input x) := by rw [init]; exact starts high arm n x
    exact ⟨fact (by simp) A first,fact (by simp) B first⟩
  · intro s y
    have more : Admits w b.contract (pair s.val y) := by rw [feed]; exact feeds high word arm s y
    exact ⟨fact (by simp) C more,fact (by simp) D more⟩

end StateEntries

#print axioms StateEntries.entry
#print axioms StateEntries.common
#print axioms StateEntries.remainder
#print axioms StateEntries.meaning
#print axioms StateEntries.direct
