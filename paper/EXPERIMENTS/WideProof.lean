import WideFacts
import WideSession
import LawLibrary

/-! From the ordinary verdict for three operations, derive one
interpretation for all replies. There is no premise about a caller. -/
namespace WideProof
open Ode SessionOrder LawOrder LawReading LawCalls OneAnswer WideFacts
open Substitution (exportsOf)
open HelperDelivery (High)

variable {w : List Program} {arm : Bool} {n k : Nat} {d : Bodies} {a b c : Fn}

/-- Names and promises suffice to connect the services. The operations
may use earlier routines in the same collection. -/
theorem supply {fs : List Fn} (linked : Linked w fs) (ok : verdictAll [] (dictionary d) fs = none)
    (members : [a,b,c] ⊆ fs) (rolesAt : exportsOf [a,b,c] [] = roles arm n) :
    Supplied w d arm n := by
  have atName (f : Fn) (m : f ∈ [a,b,c]) : Selected.Entry w [] (dictionary d) f.name f.contract :=
    Selected.provide (done := []) (fun _ _ h => by simp [List.lookup] at h)
      linked ok (members m) (Selected.same _ _)
  intro key contract lookup
  rw [← rolesAt] at lookup
  have hit := lookup_mem lookup
  simp [exportsOf] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact atName c (by simp)
  · exact atName b (by simp)
  · exact atName a (by simp)

/-- Read the assertions only on their designated operations. -/
theorem extract {fs : List Fn} (high : High w) (word : n ≤ M64)
    (linked : Linked w fs) (ok : verdictAll [] (dictionary d) fs = none)
    (left : a ∈ fs) (right : b ∈ fs) (init : a.contract = start arm n) (step : b.contract = feed arm n)
    (checks : WideOrder.requiresMap n k a b = true) : Fits n k ∧ Truth d n k := by
  have fact {f : Fn} (mem : f ∈ fs) {e : SExpr} {args : List (String × Val)}
      (has : EntryFacts.present f.checks e = true) (site : Admits w f.contract args) :
      Asserts (dictionary d) args e := by
    obtain ⟨p,_,body,fit⟩ := linked _ mem
    obtain ⟨s,l,cl,pre,env⟩ := site p fit
    rw [← env]; exact EntryFacts.extract (done := []) ok mem has body l cl pre
  simp only [WideOrder.requiresMap,Bool.and_eq_true,decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨bounds,i⟩,j⟩,l⟩,m⟩ := checks
  have first (x) : Admits w a.contract (input x) := by rw [init]; exact starts high arm n x
  have more (s : Fin n) (x) : Admits w b.contract (pair s.val x) := by
    rw [step]; exact feeds high word arm s x
  exact ⟨bounds,fun x => fact left i (first x),fun x => fact left j (first x),
    fun s x => fact right l (more s x),fun s x => fact right m (more s x)⟩

/-- These consequences name no map or definition bodies. A supplier
still owes the three services, including their trace guarantees. -/
structure Agreement (w : List Program) (arm : Bool) (n : Nat) : Prop where
  services : ∃ d, Supplied w d arm n
  total : Total (actual w arm n)
  determined : Determined (actual w arm n)
  messages : LiveStates.Correct (actual w arm n)

theorem direct {fs : List Fn} (high : High w) (word : n ≤ M64)
    (linked : Linked w fs) (ok : verdictAll [] (dictionary d) fs = none)
    (members : [a,b,c] ⊆ fs) (rolesAt : exportsOf [a,b,c] [] = roles arm n)
    (checks : WideOrder.present n a b = true) :
    Agreement w arm n ∧ actual w arm n = ops d n ∧
      ∃ k, WideOrder.requiresMap n k a b = true ∧ 256 ≤ k ∧ k ≤ n ∧
        Law (actual w arm n) (Below (actual w arm n) k) := by
  have delivered := supply linked ok members rolesAt
  obtain ⟨total,agree⟩ := tables high word delivered
  obtain ⟨k,selected⟩ := (WideOrder.common n a b).mp checks
  simp [exportsOf,roles] at rolesAt
  obtain ⟨_,⟨_,step⟩,_,init⟩ := rolesAt
  obtain ⟨range,truth⟩ := extract high word linked ok (members (by simp : a ∈ [a,b,c]))
    (members (by simp : b ∈ [a,b,c])) init step selected
  have law := (segment range total).mp truth
  have det := LawReading.single d n
  refine ⟨⟨⟨d,delivered⟩,?_,?_,?_⟩,agree,k,selected,WideFacts.size det law,range.2,?_⟩
  · rw [agree]; exact total
  · rw [agree]; exact det
  · rw [agree]; exact LiveStates.correct det law
  · rw [agree]; exact law

/-- Replace the whole library. Nothing here asks the states in the
two runs to be alike, or gives anyone the right to mix operations. -/
theorem Agreement.replace {v cpu m} (first : Agreement w arm n) (second : Agreement v cpu m)
    (x : B) (bs : List B) (y : B) : Answer (actual w arm n) x bs y ↔ Answer (actual v cpu m) x bs y := by
  rw [first.messages,second.messages]

/-- The earlier full-state agreement also suffices. -/
theorem ofWhole (full : LawLibrary.Certified w d arm n) : Agreement w arm n := by
  have det := full.determined
  have total : Total (actual w arm n) := by
    rw [full.tables]
    apply (LawReading.criterion.mp ?_).1
    rw [← full.tables]; exact ⟨_,full.law⟩
  exact ⟨⟨d,full.services⟩,total,det,LiveStates.correct det full.law.1⟩

open WideOrder (width)

/-- The client works for any library meeting the agreement, however
that fact is proved. In particular, the proof need not use a modulus. -/
theorem Agreement.close {f : Features} (promise : Agreement w arm width)
    (link : Linked w [client arm f]) : Selected.Entry w [] [goal] "client" (order arm) := by
  obtain ⟨d,supplied⟩ := promise.services
  exact WideSession.commission supplied promise.determined
    (LiveStates.smallest promise.determined promise.messages) link

end WideProof

#print axioms WideProof.supply
#print axioms WideProof.extract
#print axioms WideProof.direct
#print axioms WideProof.Agreement.replace
#print axioms WideProof.ofWhole
#print axioms WideProof.Agreement.close
