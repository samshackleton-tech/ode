import FuturePieces
import DelayLocal

/-! The delay caller has one target. A different client can still be
refused just because a new binding collides with its own name. -/
namespace VerdictScope
open Ode FuturePieces DelayCaller DelayLocal

variable {arm hi : Bool} {dep : String} {xs : Imports}

theorem only (arm : Bool) (dep : String) :
    (DelayCode.code arm dep).filterMap (fun p => targetOf p.2) = [dep] := by
  cases arm <;> rfl

/-- The exact result is independent of every other binding, for every
tape. This says nothing about whether those other promises are met. -/
theorem delay (hit : xs.lookup dep = some (count arm)) (hi : Bool) :
    verdict { context arm hi dep with callees := xs } = verdict (context arm hi dep) := by
  apply scope (context arm hi dep) [] xs rfl
  intro pc i name fetch target
  have mem : (pc,i) ∈ DelayCode.code arm dep := by
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp fetch
    change (pc,i) ∈ (context arm hi dep).code
    rw [e]; simp
  have called : name ∈ (DelayCode.code arm dep).filterMap (fun p => targetOf p.2) :=
    List.mem_filterMap.mpr ⟨_,mem,target⟩
  rw [only, List.mem_singleton] at called
  subst name
  rw [hit]
  simp [context]

theorem localCheck (hit : xs.lookup dep = some (count arm)) (hi : Bool) :
    verdict { context arm hi dep with callees := xs } (DelayProofs.items arm hi) = check arm hi dep := by
  rw [delay hit]; rfl

/-- A promise may be added at the front if the clients neither define
its name nor call it. This is a statement about the clients alone. -/
theorem insert {fs : List Fn} {ps : List Piece} {defs : List Def} (extra : String × Contract)
    (fresh : ∀ f ∈ fs, extra.1 ≠ f.name)
    (outside : ∀ f ∈ fs, ∀ pc i, f.code.lookup pc = some i → targetOf i ≠ some extra.1) :
    verdictFrom ps defs (extra :: xs) fs = verdictFrom ps defs xs fs := by
  apply decision
  refine sufficient ?_ (fun _ _ => rfl)
  intro f hf
  constructor
  · simp [duplicate, fresh f hf]
  intro pc i name hit target
  have ne : name ≠ extra.1 := by
    intro eq
    exact outside f hf pc i hit (eq ▸ target)
  simp only [List.lookup, beq_eq_false_iff_ne.mpr ne]

/-- When the duplicate guard fires, no lookup or byte selection matters. -/
theorem collision {f : Fn} {fs : List Fn} {defs : List Def} {ps : List Piece}
    (hit : duplicate f xs = true) :
    verdictFrom ps defs xs (f :: fs) = some s!"refused: two functions are named {f.name}" := by
  simp only [verdictFrom, ← duplicate.eq_def, hit, ↓reduceIte]

end VerdictScope

#print axioms VerdictScope.only
#print axioms VerdictScope.delay
#print axioms VerdictScope.localCheck
#print axioms VerdictScope.insert
#print axioms VerdictScope.collision
