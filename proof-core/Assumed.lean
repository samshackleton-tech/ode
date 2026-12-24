import Reader
import FnRead
/-!
# Contracts that functions are assumed to keep

A function may call one that is not there, and that is assumed to keep a contract. The verifier reads that contract from
its own text, as it reads the one that was chosen. The text has names of its own for its definitions (`f0`, `f1`, …), so
the statement gives the name that each has here, in their order:

    assume NAME [OURS …]

This says nothing that is relied on. The definitions are compared: under its name here, each has to say what it says in
the text, whatever names it gives to what it binds. `SoundAssumed.lean` shows that the contract then means the same.
-/
namespace Ode

/-- An expression, with other names for the definitions that it uses. -/
def SExpr.rename (r : String → String) : SExpr → SExpr
  | .num n => .num n
  | .name x => .name x
  | .nil => .nil
  | .bin op a b => .bin op (a.rename r) (b.rename r)
  | .ifx c a b => .ifx (c.rename r) (a.rename r) (b.rename r)
  | .index a i => .index (a.rename r) (i.rename r)
  | .call f args => .call (if native f then f else r f) (args.rename r)
  | .list items => .list (items.rename r)
  | .cons a rest => .cons (a.rename r) (rest.rename r)
  | .letx x e rest => .letx x (e.rename r) (rest.rename r)
  | .each e x a b => .each (e.rename r) x (a.rename r) (b.rename r)
  | .slice a lo hi => .slice (a.rename r) (lo.rename r) (hi.rename r)
  | .withx a puts => .withx (a.rename r) (puts.rename r)
  | .record names items => .record names (items.rename r)
  | .field e x => .field (e.rename r) x

def Contract.rename (r : String → String) (c : Contract) : Contract :=
  { c with
    returns := c.returns.map (·.rename r)
    postFacts := c.postFacts.map (·.rename r)
    ensures := c.ensures.map fun e => { e with lo := e.lo.rename r, hi := e.hi.rename r, value := e.value.rename r }
    ensuresW := c.ensuresW.map fun e => { e with value := e.value.rename r }
    traceExprs := c.traceExprs.map (·.rename r) }

namespace Assumed

/-- The same expression there and here: with other names for the definitions that it uses, and for what it binds. `xs`:
the names that are bound around it, there and here. (No text has a record.) -/
def alike (r : String → String) : List (String × String) → SExpr → SExpr → Bool
  | _, .num m, .num n => m == n
  | _, .nil, .nil => true
  | xs, .name x, .name y => (xs.find? fun p => p.1 == x || p.2 == y) == some (x, y)
  | xs, .bin o a b, .bin o' a' b' => o == o' && alike r xs a a' && alike r xs b b'
  | xs, .ifx c a b, .ifx c' a' b' => alike r xs c c' && alike r xs a a' && alike r xs b b'
  | xs, .index a i, .index a' i' => alike r xs a a' && alike r xs i i'
  | xs, .call f args, .call f' args' => f' == (if native f then f else r f) && alike r xs args args'
  | xs, .list a, .list a' => alike r xs a a'
  | xs, .cons a b, .cons a' b' => alike r xs a a' && alike r xs b b'
  | xs, .letx x e b, .letx x' e' b' => alike r xs e e' && alike r ((x, x') :: xs) b b'
  | xs, .each e x a b, .each e' x' a' b' => alike r ((x, x') :: xs) e e' && alike r xs a a' && alike r xs b b'
  | xs, .slice a b c, .slice a' b' c' => alike r xs a a' && alike r xs b b' && alike r xs c c'
  | xs, .withx a b, .withx a' b' => alike r xs a a' && alike r xs b b'
  | _, _, _ => false

/-- Each definition says here, under the name it has here, what it says there. -/
def same (r : String → String) (here there : List Def) : Bool :=
  there.all fun d => !native (r d.name) && match findDef here (r d.name) with
    | some e => e.params.length == d.params.length && alike r (d.params.zip e.params) d.body e.body
    | none => false

/-- The contract in this text. `ours`: the names that its definitions have here. -/
def contract (table : MachineTable) (here : List Def) (ours : List String) (text : ByteArray) : Except String Contract := do
  let (there, c) ← FnRead.readFunction (table.rows.any fun r => r.name == "svc0") text
  if ours.length != there.length then throw s!"refused: a contract that is assumed has {there.length} definitions, not {ours.length}"
  let r := fun f => (((there.map Def.name).zip ours).lookup f).getD f
  if !same r here there then throw "refused: a definition of a contract that is assumed says something else here"
  if !c.stackBitsOk then throw "refused: the stack of a function that is assumed to keep a contract"
  if c.resultHidden.isSome && c.result.isNone then throw "refused: the result of a function that is assumed to keep a contract"
  return c.rename r

/-- The functions that are assumed to keep a contract, in the order of their `assume` lines and of the texts. -/
def contracts (table : MachineTable) (here : List Def) :
    List (String × List String) → List ByteArray → Except String (List (String × Contract))
  | [], [] => .ok []
  | (name, ours) :: more, text :: texts => do
    let c ← contract table here ours text
    let rest ← contracts table here more texts
    return (name, c) :: rest
  | _, _ => .error "refused: one `assume` line is needed for each contract that is assumed"

end Assumed

end Ode
