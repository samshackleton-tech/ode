import LeastImports

/-! From replay requirements to execution guarantees. The verifier is
not asked to compute a minimum. Any successful restriction can witness
that enough service has been established. -/
namespace RequiredService
open Ode FuturePieces LeastImports Selected

variable {w : List Program} {ps : List Piece} {src dst : List Def}
  {xs : Imports} {fs : List Fn} {f : Fn}

def client (ps : List Piece) (src : List Def) (fs : List Fn) : Test :=
  fun env => verdictFrom ps src env fs

def Supplied (w : List Program) (ps : List Piece) (src : List Def) (xs : Imports) :=
  ∀ n c, xs.lookup n = some c → Entry w ps src n c

def Enough (w : List Program) (ps : List Piece) (src : List Def) (xs : Imports) (fs : List Fn) :=
  ∀ n c, required (client ps src fs) xs n → xs.lookup n = some c → Entry w ps src n c

def Witness (w : List Program) (ps : List Piece) (src : List Def)
    (xs : Imports) (fs : List Fn) (k : Mask) :=
  verdictFrom ps src (keep xs k) fs = none ∧ Supplied w ps src (keep xs k)

theorem restrict (answered : Enough w ps src xs fs) (ok : verdictFrom ps src xs fs = none) :
    Witness w ps src xs fs (required (client ps src fs) xs) := by
  refine ⟨(criterion ok (many ok) _).mpr (fun _ h => h), ?_⟩
  intro n c hit
  rw [lookup] at hit
  split at hit
  next keep => exact answered n c keep hit
  next => cases hit

theorem criterionService (ok : verdictFrom ps src xs fs = none) :
    Enough w ps src xs fs ↔ ∃ k, Witness w ps src xs fs k := by
  refine ⟨fun enough => ⟨_, restrict enough ok⟩, ?_⟩
  rintro ⟨k,pass,answer⟩ n c need hit
  have retain := (criterion ok (many ok) k).mp pass n need
  exact answer n c (by rw [lookup, retain]; exact hit)

/-- A recipient can use the chosen restriction directly. No deletion
trials or evidence discovery are needed to draw this conclusion. -/
theorem Witness.provide {k : Mask} (h : Witness w ps src xs fs k)
    (link : Linked w fs) (member : f ∈ fs) (view : Reading f.contract src dst) :
    Entry w ps dst f.name f.contract :=
  Selected.provide h.2 link h.1 member view

theorem provide (ok : verdictFrom ps src xs fs = none) (answers : Enough w ps src xs fs)
    (link : Linked w fs) (member : f ∈ fs) (view : Reading f.contract src dst) :
    Entry w ps dst f.name f.contract :=
  (restrict answers ok).provide link member view

end RequiredService

#print axioms RequiredService.restrict
#print axioms RequiredService.criterionService
#print axioms RequiredService.Witness.provide
#print axioms RequiredService.provide
