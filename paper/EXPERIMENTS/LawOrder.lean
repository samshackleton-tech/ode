import SessionFrame
import EntryFacts

/-! A byte goes in, and the running value is a byte. The storage passed
between calls can use more of the register. The recipient fixes the
three role contracts and two equations, not their implementation. -/
namespace LawOrder
open Ode SessionOrder

def startLaw := SExpr.bin "==" (answer (initial (.name "x"))) (.name "x")

def feedLaw := SExpr.bin "==" (answer (absorb (.name "s") (.name "b")))
  (.bin "^" (answer (.name "s")) (.name "b"))

def start (arm : Bool) (n : Nat) : Contract :=
  { scalar arm 0 ["x"] (initial (.name "x")) with retRange := { hi := some n } }

def feed (arm : Bool) (n : Nat) : Contract :=
  { scalar arm 0 ["s","b"] (absorb (.name "s") (.name "b")) with
    bounds := [("s",n),("b",256)], retRange := { hi := some n } }

def readout (arm : Bool) (n : Nat) : Contract :=
  { scalar arm 0 ["s"] (answer (.name "s")) with bounds := [("s",n)] }

def roles (arm : Bool) (n : Nat) :=
  [("readout",readout arm n), ("feed",feed arm n), ("start",start arm n)]

/-- At a byte these are exactly the three declarations in the caller. -/
theorem byteRoles (arm : Bool) : roles arm 256 = promises arm := rfl

/-- Allow extra checks and deductions. Demand the two facts at the
chosen routines, in the environment of their own arguments. -/
def present (a b : Fn) : Bool :=
  EntryFacts.present a.checks startLaw && EntryFacts.present b.checks feedLaw

end LawOrder

#print axioms LawOrder.byteRoles
