import Std.Data.HashMap
import Arithmetic
import Contract
/-!
# The verifier: a function's instructions run on symbols, by the table, with a proof

`verify` goes through every path of a function from its entry, doing each instruction's effect as the
table says it (`symInstr`), and holds at each point of a path what is in `Sym`. It searches for nothing.
Where something has to be known that it cannot see at once, the proof says it, in the order the verifier
comes to need it:

  * that some whole numbers satisfy an inequality: a proof of arithmetic (`Arithmetic.refutes`);
  * which of two numbers is the greater, or that they are equal (`lt`, `eq`, `gt`), then the proofs;
  * that a way a jump can go is taken by no input (`dead`, then the proof), or is to be gone (`live`);
  * which use of a definition to open (`open N`) on the way to a fact of the specification;
  * at a shift to the left, whether the number shifted is shown to be small enough that no bit is lost
    (`exact`, then the proof) or only its low part is doubled (`wrap`).

A loop is taken once, from a place the proof names: what holds there (`Place`), and a number that is less
at each coming back and never below zero.

Where the proof has run out, the answer is `need …` and what is needed (so a prover can be written as: ask,
answer, ask again). Any other answer but yes is `refused: …`.

It is written to be reasoned about: plain recursion, no loops, one small monad.
-/
namespace Ode
open Arithmetic (Row Step)

/-! ## Sums of unknowns with whole multiples (rows without their `≥ 0`) -/
namespace Lin

def lastIsZero : List Int → Bool
  | [] => false
  | [c] => c == 0
  | _ :: cs => lastIsZero cs

def stripGo : List Int → List Int
  | [] => []
  | c :: cs =>
    match stripGo cs with
    | [] => if c == 0 then [] else [c]
    | d :: ds => c :: d :: ds

def strip (l : List Int) : List Int := if lastIsZero l then stripGo l else l

def diffCoeff : List Int → List Int → List Int
  | [], ys => Arithmetic.scale (-1) ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: diffCoeff xs ys

def const (k : Int) : Row := ⟨[], k⟩
def var (x : Nat) : Row := ⟨List.replicate x 0 ++ [1], 0⟩
def add (a b : Row) : Row :=
  if a.coeff.isEmpty then ⟨b.coeff, a.constant + b.constant⟩
  else if b.coeff.isEmpty then ⟨a.coeff, a.constant + b.constant⟩
  else ⟨strip (Arithmetic.sum a.coeff b.coeff), a.constant + b.constant⟩
def scale (n : Int) (a : Row) : Row :=
  if n == 0 then const 0
  else if n == 1 then a
  else if a.coeff.isEmpty then ⟨[], n * a.constant⟩
  else ⟨strip (Arithmetic.scale n a.coeff), n * a.constant⟩
def sub (a b : Row) : Row :=
  if b.coeff.isEmpty then ⟨a.coeff, a.constant - b.constant⟩
  else ⟨strip (diffCoeff a.coeff b.coeff), a.constant - b.constant⟩
def isConst (a : Row) : Option Int := if a.coeff.isEmpty then some a.constant else none
def coeffOf (a : Row) (x : Nat) : Int := a.coeff.getD x 0

/-- Whether two lists of multiples are the same but for zeros at their ends: the difference of the two
rows is then a number alone. (Asked without making the difference.) -/
def sameCoeff : List Int → List Int → Bool
  | [], ys => Arithmetic.allZero ys
  | x :: xs, [] => Arithmetic.allZero (x :: xs)
  | x :: xs, y :: ys => x == y && sameCoeff xs ys

/-- Whether two lists of multiples sum to zero everywhere: their sum is a constant alone (zero-alloc). -/
def negCoeff : List Int → List Int → Bool
  | [], ys => Arithmetic.allZero ys
  | x :: xs, [] => Arithmetic.allZero (x :: xs)
  | x :: xs, y :: ys => x + y == 0 && negCoeff xs ys

/-- The same list of numbers, one by one. -/
def sameList : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && sameList xs ys
  | _, _ => false

/-- The same row: what `==` says of two rows, asked number by number (which is faster). -/
def same (a b : Row) : Bool := a.constant == b.constant && sameList a.coeff b.coeff

/-- Is the second list `c` times the first, number by number, but for zeros at their ends? -/
def timesCoeff (c : Int) : List Int → List Int → Bool
  | [], ys => Arithmetic.allZero ys
  | x :: xs, [] => c * x == 0 && timesCoeff c xs []
  | x :: xs, y :: ys => y == c * x && timesCoeff c xs ys

/-- `g` less `c` times `f`, where that is a number alone. (What `isConst (sub g (scale c f))` gives, asked
without making the rows.) -/
def lessTimes (g : Row) (c : Int) (f : Row) : Option Int :=
  if timesCoeff c f.coeff g.coeff then some (g.constant - c * f.constant) else none

end Lin

/-- Is the row one of the facts? -/
def among (facts : List Row) (g : Row) : Bool := facts.any fun f => Lin.same f g

/-! ## The proof, and asking it -/

inductive Item where
  | tag (name : String) (n : Nat)
  | proof (starts : List Row) (steps : List Step) -- of arithmetic: the rows it starts from, given explicitly (independent of fact order)
  | know (g : Row)                                  -- a row for the verifier to show from the facts, and then to keep among them
  | clear (pc : Nat) (reg : Nat) (e : SExpr)        -- at `pc`, prove register `reg` equals `e` (allowed by `traceClean`) and clear its mark
  deriving Inhabited

/-- The proof's lines as the verifier takes them: by their numbers, and the number of the next one. (By
number, so that a prover's program can hand a line over when the verifier first comes to it.) -/
structure Items where
  line : Nat → Option Item
  next : Nat := 0

def Items.ofList (l : List Item) : Items :=
  let a := l.toArray
  { line := fun n => a[n]? }

/-- A step of the verifier: it takes what it needs from the front of the proof, and gives an answer and the
rest of the proof, or stops with the reason. -/
def V (α : Type) := Items → Except String (α × Items)

namespace V
def pure (a : α) : V α := fun items => .ok (a, items)
def bind (x : V α) (f : α → V β) : V β := fun items =>
  match x items with
  | .ok (a, rest) => f a rest
  | .error why => .error why
instance : Monad V where
  pure := V.pure
  bind := V.bind
end V

def refuse (why : String) : V α := fun _ => .error ("refused: " ++ why)

/-- Sparse row wire format `<constant> <idx>:<coeff> ...` (omits zero coefficients) for `need` protocol messages. -/
def showRowSparse (r : Row) : String :=
  let rec go (cs : List Int) (i : Nat) (acc : List String) : List String :=
    match cs with
    | [] => acc.reverse
    | c :: rest => go rest (i + 1) (if c == 0 then acc else s!"{i}:{c}" :: acc)
  let terms := go r.coeff 0 []
  if terms.isEmpty then toString r.constant
  else toString r.constant ++ " " ++ " ".intercalate terms

def need (what : String) (facts goals : List Row) : V α := fun _ =>
  .error ("need " ++ what ++ "\n" ++ String.join (facts.map fun f => "fs " ++ showRowSparse f ++ "\n")
    ++ String.join (goals.map fun g => "gs " ++ showRowSparse g ++ "\n"))

def pop : V (Option Item) := fun items =>
  match items.line items.next with
  | none => .ok (none, items)
  | some i => .ok (some i, { items with next := items.next + 1 })

def finished : V Bool := fun items => .ok ((items.line items.next).isNone, items)

def each (f : α → V Unit) : List α → V Unit
  | [] => pure ()
  | a :: rest => do f a; each f rest

def fold (f : β → α → V β) : β → List α → V β
  | b, [] => pure b
  | b, a :: rest => do let b ← f b a; fold f b rest

/-- `-g - 1 ≥ 0`: that `g ≥ 0` does not hold. -/
def negation (g : Row) : Row := Lin.sub (Lin.const (-1)) g

/-- Seen at once: a number not below zero, or a fact plus such a number. -/
def plain (facts : List Row) (g : Row) : Bool :=
  match Lin.isConst g with
  | some k => decide (0 ≤ k)
  -- (the two constants are compared first: that is one step, and comparing the multiples is one for every unknown)
  | none => facts.any fun f => decide (f.constant ≤ g.constant) && Lin.sameCoeff g.coeff f.coeff

/-- Seen at once to equal a constant `k`: either `r` is already a constant row, or `facts`
contains a lower bound `f` with the same variable coefficients (`ev r ≥ k`) and `plain` sees
the matching upper bound `k - r ≥ 0`. Lets loop-hoisted mask/shift registers work seamlessly. -/
def constOf (facts : List Row) (r : Row) : Option Int :=
  match Lin.isConst r with
  | some k => some k
  | none =>
    facts.findSome? fun f =>
      if Lin.sameCoeff r.coeff f.coeff then
        let k := r.constant - f.constant
        if plain facts (Lin.sub (Lin.const k) r) then some k else none
      else none

/-- `g ≥ 0` follows from the facts. `what`: the word by which a proof that has no step for it is asked for
one. -/
def entailAs (what : String) (facts : List Row) (g : Row) : V Unit :=
  if plain facts g then pure () else do
    match ← pop with
    | some (.proof starts steps) =>
      if Arithmetic.refutes (negation g :: facts) starts steps then pure ()
      else refuse "a proof of arithmetic does not show what is to be shown"
    | some _ => refuse "a proof of arithmetic is expected"
    | none => need what facts [g]

/-- `g ≥ 0` follows from the facts. -/
def entail (facts : List Row) (g : Row) : V Unit := entailAs "entail" facts g

inductive Cmp where
  | lt | eq | gt

def Cmp.isEq : Cmp → Bool
  | .eq => true
  | _ => false

/-- Which of the two is the greater, by the facts. -/
def compare (facts : List Row) (a b : Row) : V Cmp :=
  if Lin.sameCoeff a.coeff b.coeff then
    let k := a.constant - b.constant
    pure (if k < 0 then .lt else if k == 0 then .eq else .gt)
  else do
    match ← pop with
    | some (.tag name _) =>
      if name == "eq" then do entail facts (Lin.sub a b); entail facts (Lin.sub b a); pure .eq
      else if name == "lt" then do entail facts (Lin.sub (Lin.sub b a) (Lin.const 1)); pure .lt
      else if name == "gt" then do entail facts (Lin.sub (Lin.sub a b) (Lin.const 1)); pure .gt
      else refuse "lt, eq or gt is expected"
    | some _ => refuse "lt, eq or gt is expected"
    | none => need "compare" facts [Lin.sub a b]

/-- Whether `a` is below `b`, by the facts: the proof says which, `lt` (below) or `ge` (not below). -/
def isBelow (facts : List Row) (a b : Row) : V Bool :=
  if Lin.sameCoeff a.coeff b.coeff then
    pure (decide (a.constant - b.constant < 0))
  else do
    match ← pop with
    | some (.tag name _) =>
      if name == "lt" then do entail facts (Lin.sub (Lin.sub b a) (Lin.const 1)); pure true
      else if name == "ge" then do entail facts (Lin.sub a b); pure false
      else refuse "lt or ge is expected"
    | some _ => refuse "lt or ge is expected"
    | none => need "below" facts [Lin.sub a b]

/-- At a shift to the left: is the number shown to stay below `m`, so that no doubling is lost? Seen at once;
or the proof says which: `exact`, and a proof of arithmetic follows, or `wrap`. -/
def staysBelow (facts : List Row) (x : Row) (m : Int) : V Bool :=
  if plain facts (Lin.sub (Lin.const (m - 1)) x) then pure true
  else do
    match ← pop with
    | some (.tag name _) =>
      if name == "exact" then do entail facts (Lin.sub (Lin.const (m - 1)) x); pure true
      else if name == "wrap" then pure false
      else refuse "exact or wrap is expected"
    | some _ => refuse "exact or wrap is expected"
    | none => need "shift" facts [Lin.sub (Lin.const (m - 1)) x]

/-! ## What is held at a point of a path -/

inductive Flag where
  | unknown
  | equal (a b : Row)      -- set exactly when a = b
  | below (a b : Row)      -- set exactly when a < b
  deriving Inhabited

/-- A value of the specification, on symbols. -/
inductive SVal where
  | lin (r : Row)
  | region (k : Nat)
  | slice (k : Nat) (off len : Row)
  | bool (b : Bool)
  | seq (len : Nat) (f : String) (args : List (Option SVal)) (eb : Nat)
  | inRun (w : Nat)
  | put (base : SVal) (o v : Row) (clean : Bool)
  | mutCall (len : Nat) (f : String) (args : List SVal)
  deriving Inhabited

mutual
  def SVal.decEq : (a b : SVal) → Decidable (a = b)
    | .lin r1, .lin r2 => if h : r1 = r2 then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
    | .region k1, .region k2 => if h : k1 = k2 then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
    | .slice k1 o1 l1, .slice k2 o2 l2 =>
      if h1 : k1 = k2 then if h2 : o1 = o2 then if h3 : l1 = l2 then isTrue (by subst h1 h2 h3; rfl)
        else isFalse (by intro e; cases e; exact h3 rfl)
        else isFalse (by intro e; cases e; exact h2 rfl)
        else isFalse (by intro e; cases e; exact h1 rfl)
    | .bool b1, .bool b2 => if h : b1 = b2 then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
    | .seq n1 f1 a1 e1, .seq n2 f2 a2 e2 =>
      if h1 : n1 = n2 then if h2 : f1 = f2 then if h4 : e1 = e2 then
        match SVal.decEqArgs a1 a2 with
        | isTrue h3 => isTrue (by subst h1 h2 h3 h4; rfl)
        | isFalse h3 => isFalse (by intro e; cases e; exact h3 rfl)
        else isFalse (by intro e; cases e; exact h4 rfl)
        else isFalse (by intro e; cases e; exact h2 rfl)
        else isFalse (by intro e; cases e; exact h1 rfl)
    | .inRun w1, .inRun w2 =>
      if h : w1 = w2 then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
    | .put b1 o1 v1 c1, .put b2 o2 v2 c2 =>
      match SVal.decEq b1 b2 with
      | isTrue hb =>
        if ho : o1 = o2 then if hv : v1 = v2 then if hc : c1 = c2 then
          isTrue (by subst hb ho hv hc; rfl)
        else isFalse (by intro e; cases e; exact hc rfl)
        else isFalse (by intro e; cases e; exact hv rfl)
        else isFalse (by intro e; cases e; exact ho rfl)
      | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
    | .mutCall n1 f1 a1, .mutCall n2 f2 a2 =>
      if h1 : n1 = n2 then if h2 : f1 = f2 then
        match SVal.decEqList a1 a2 with
        | isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
        | isFalse h3 => isFalse (by intro e; cases e; exact h3 rfl)
        else isFalse (by intro e; cases e; exact h2 rfl)
        else isFalse (by intro e; cases e; exact h1 rfl)
    | .lin _, .region _ | .lin _, .slice _ _ _ | .lin _, .bool _ | .lin _, .seq _ _ _ _ | .lin _, .inRun _ | .lin _, .put _ _ _ _ | .lin _, .mutCall _ _ _
    | .region _, .lin _ | .region _, .slice _ _ _ | .region _, .bool _ | .region _, .seq _ _ _ _ | .region _, .inRun _ | .region _, .put _ _ _ _ | .region _, .mutCall _ _ _
    | .slice _ _ _, .lin _ | .slice _ _ _, .region _ | .slice _ _ _, .bool _ | .slice _ _ _, .seq _ _ _ _ | .slice _ _ _, .inRun _ | .slice _ _ _, .put _ _ _ _ | .slice _ _ _, .mutCall _ _ _
    | .bool _, .lin _ | .bool _, .region _ | .bool _, .slice _ _ _ | .bool _, .seq _ _ _ _ | .bool _, .inRun _ | .bool _, .put _ _ _ _ | .bool _, .mutCall _ _ _
    | .seq _ _ _ _, .lin _ | .seq _ _ _ _, .region _ | .seq _ _ _ _, .slice _ _ _ | .seq _ _ _ _, .bool _ | .seq _ _ _ _, .inRun _ | .seq _ _ _ _, .put _ _ _ _ | .seq _ _ _ _, .mutCall _ _ _
    | .inRun _, .lin _ | .inRun _, .region _ | .inRun _, .slice _ _ _ | .inRun _, .bool _ | .inRun _, .seq _ _ _ _ | .inRun _, .put _ _ _ _ | .inRun _, .mutCall _ _ _
    | .put _ _ _ _, .lin _ | .put _ _ _ _, .region _ | .put _ _ _ _, .slice _ _ _ | .put _ _ _ _, .bool _ | .put _ _ _ _, .seq _ _ _ _ | .put _ _ _ _, .inRun _ | .put _ _ _ _, .mutCall _ _ _
    | .mutCall _ _ _, .lin _ | .mutCall _ _ _, .region _ | .mutCall _ _ _, .slice _ _ _ | .mutCall _ _ _, .bool _ | .mutCall _ _ _, .seq _ _ _ _ | .mutCall _ _ _, .inRun _ | .mutCall _ _ _, .put _ _ _ _ =>
      isFalse (by intro e; cases e)

  def SVal.decEqOpt : (a b : Option SVal) → Decidable (a = b)
    | none, none => isTrue rfl
    | some x, some y => match SVal.decEq x y with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    | none, some _ | some _, none => isFalse (by intro e; cases e)

  def SVal.decEqArgs : (a b : List (Option SVal)) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      match SVal.decEqOpt x y, SVal.decEqArgs xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)

  def SVal.decEqList : (a b : List SVal) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      match SVal.decEq x y, SVal.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq SVal := SVal.decEq

/-- A use of a definition. -/
structure SCall where
  f : String
  args : List SVal
  deriving DecidableEq, Inhabited

inductive SFact where
  | same (a b : SCall)                      -- the two have the same value, or neither has one
  | value (c : SCall) (v : Row)             -- the use has this value
  | neq (r : Row)                           -- this linear expression is not zero (`ev ρ r ≠ 0`)
  | definedNat (c : SCall) (hi : Option Nat) -- `c` evaluates to a Nat (and `< n` when `hi = some n`)
  deriving DecidableEq, Inhabited

/-- Combine two optional strict upper bounds (`some x` means `< x`). -/
def mergeHi : Option Nat → Option Nat → Option Nat
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

/-- If `c` is recorded as a defined `Nat` in `sf`, return its strongest known optional upper bound. -/
def knownDefinedNat : List SFact → SCall → Option (Option Nat)
  | [], _ => none
  | .definedNat c' hi :: more, c =>
    if c' == c then
      match knownDefinedNat more c with
      | some hi' => some (mergeHi hi hi')
      | none => some hi
    else knownDefinedNat more c
  | _ :: more, c => knownDefinedNat more c

/-! ## Words

A word is 32 bits. What a vector register holds is not followed as arithmetic on unknowns (a sum that wraps
is no row): each word is a term, and the terms are kept in a table, a term being named by its number
there. Two words are known to be the same where their numbers are; a term made again gets the number it has
(where the table's advice finds it: see `Tab`). A sum is kept as the list of what is summed, in order of
number: `(a + m) + b` and `(a + b) + m` are one term. -/

def W32i : Int := 4294967296

inductive Node where
  | atom (r : Row)              -- a number the verifier holds as a row: as a word, its remainder by 2^32
  | input (run k : Nat)         -- word `k` of a run of words given to read, as it was at entry
  | add (xs : List (Nat × Nat)) -- linear combination of terms (sorted unique ids, nonzero coeffs mod 2^32), wrapping
  | xor (a b : Nat)
  | band (a b : Nat)
  | rotr (a n : Nat)            -- the term turned right by `n` bits
  | shl (a n : Nat)             -- the term shifted left by `n` bits, what passes 32 bits dropped
  | shr (a n : Nat)             -- the term shifted right by `n` bits
  | ult (a b : Nat)             -- 1 where the term `a` is below the term `b`, else 0 (a bit of a mask register)
  | sel (m a b : Nat)           -- the term `a` where the term `m` is not zero, else the term `b`
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The terms a term is made of, by their numbers. -/
def Node.parts : Node → List Nat
  | .atom _ => []
  | .input _ _ => []
  | .add xs => xs.map Prod.fst
  | .xor a b => [a, b]
  | .band a b => [a, b]
  | .rotr a _ => [a]
  | .shl a _ => [a]
  | .shr a _ => [a]
  | .ult a b => [a, b]
  | .sel m a b => [m, a, b]

/-- The table of words. `arr`: the terms, each named by its number there. `idx`: where a term may be found,
so that one is looked up at once. The second is advice, and nothing that is shown rests on it: `intern` takes
a number from it only where that term stands at that number, and puts the term at the end otherwise. -/
structure Tab where
  arr : Array Node := #[]
  idx : Std.HashMap Node Nat := ∅
  deriving Inhabited

/-- The table's terms in order: what the reasoning speaks of. (The verifier's own steps read `arr`.) -/
def Tab.list (t : Tab) : List Node := t.arr.toList

/-- Where a term is in the table, looked up at once: the number the table's index gives, taken only where
that term stands at that number. (So what is found is right whatever the index holds; a term the index
does not have is not found.) -/
def Tab.find (t : Tab) (n : Node) : Option Nat :=
  match t.idx[n]? with
  | some i => if t.arr[i]? = some n then some i else none
  | none => none

/-- The number of a term in the table; a term that is not found there is put at the end. (Marked so that a
proof opens it only by asking to: what is reasoned of it is `intern_list` in SoundWord.lean.) -/
@[irreducible] def intern (n : Node) (t : Tab) : Nat × Tab :=
  match t.idx[n]? with
  | some i =>
    if t.arr[i]? = some n then (i, t)
    else (t.arr.size, { arr := t.arr.push n, idx := t.idx.insert n t.arr.size })
  | none => (t.arr.size, { arr := t.arr.push n, idx := t.idx.insert n t.arr.size })

def mergeAdd : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | xs, [] => xs
  | (a, ca) :: xs, (b, cb) :: ys =>
    if a < b then (a, ca) :: mergeAdd xs ((b, cb) :: ys)
    else if b < a then (b, cb) :: mergeAdd ((a, ca) :: xs) ys
    else
      let c := (ca + cb) % W32
      if c = 0 then mergeAdd xs ys else (a, c) :: mergeAdd xs ys

/-- A row with each of its numbers reduced to the remainder by 2^32: as a word it is the same word. -/
def Lin.word (r : Row) : Row := ⟨Lin.strip (r.coeff.map (· % W32i)), r.constant % W32i⟩

/-- The row of the quotients by 2^32: `r` is `Lin.word r` and 2^32 times this. -/
def Lin.high (r : Row) : Row := ⟨Lin.strip (r.coeff.map (· / W32i)), r.constant / W32i⟩

/-- The row has, as it is written, a part that is a multiple of 2^32: a low word and something above it. -/
def Lin.hasHigh (r : Row) : Bool := r.coeff.any fun c => c != 0 && c % W32i == 0

def wAtom (r : Row) (t : Tab) : Nat × Tab := intern (.atom (Lin.word r)) t

/-- Expose the addends of one term before merging two sums. A zero
    word contributes no terms. Keep a scaled term with its coefficient. -/
def addends (t : Tab) : List (Nat × Nat) → List (Nat × Nat)
  | [(a, 1)] =>
    match t.arr[a]? with
    | some (.add xs) => xs
    | some (.atom r) => if r == Lin.const 0 then [] else [(a, 1)]
    | _ => [(a, 1)]
  | xs => xs

/-- Only a sum that needs its own term gets one. `idOf` looks it up. -/
def wSum (xs : List (Nat × Nat)) (t : Tab) : Nat × Tab :=
  match xs with
  | [] => wAtom (Lin.const 0) t
  | [(i, 1)] => (i, t)
  | _ => intern (.add xs) t

def wAdd (a b : Nat) (t : Tab) : Nat × Tab :=
  wSum (mergeAdd (addends t [(a, 1)]) (addends t [(b, 1)])) t

def wXor (a b : Nat) (t : Tab) : Nat × Tab := intern (.xor (min a b) (max a b)) t

def wAnd (a b : Nat) (t : Tab) : Nat × Tab := intern (.band (min a b) (max a b)) t

def wRotr (a n : Nat) (t : Tab) : Nat × Tab := intern (.rotr a n) t

def wShl (a n : Nat) (t : Tab) : Nat × Tab := intern (.shl a n) t

def wShr (a n : Nat) (t : Tab) : Nat × Tab := intern (.shr a n) t

/-- Is the one term below the other: 1 or 0. A term is not below itself. -/
def wUlt (a b : Nat) (t : Tab) : Nat × Tab := if a = b then wAtom (Lin.const 0) t else intern (.ult a b) t

/-- The term `a` where the term `m` is not zero, else the term `b`. Where `m` is the number 0 it is `b`. -/
def wSel (m a b : Nat) (t : Tab) : Nat × Tab :=
  if t.arr[m]? = some (.atom (Lin.word (Lin.const 0))) then (b, t) else intern (.sel m a b) t

/-- A term and a number of the table summed, wrapping. With the number 0 it is the term; where the term is
the word of a row, it is the word of that row and the number. -/
def wAddConst (a k : Nat) (t : Tab) : Nat × Tab :=
  if k = 0 then (a, t)
  else match t.arr[a]? with
    | some (.atom r) => wAtom (Lin.add r (Lin.const k)) t
    | _ => wAdd a (wAtom (Lin.const k) t).1 (wAtom (Lin.const k) t).2

/-- The or of two terms that is a turn: one is a term shifted left by `32 - n` bits, the other the same term
shifted right by `n`. (The term turned, and by how much.) -/
def orTurn (T : List Node) (a b : Nat) : Option (Nat × Nat) :=
  match T[a]?, T[b]? with
  | some (.shl x k), some (.shr y n) => if x = y ∧ k + n = 32 ∧ 0 < n ∧ 0 < k then some (x, n) else none
  | some (.shr y n), some (.shl x k) => if x = y ∧ k + n = 32 ∧ 0 < n ∧ 0 < k then some (x, n) else none
  | _, _ => none

def orTurns (T : List Node) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (a, b) :: more =>
    match orTurn T a b, orTurns T more with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- The numbers that terms are, where each is a number of the table. -/
def constWords (T : List Node) : List Nat → Option (List Int)
  | [] => some []
  | a :: more =>
    match T[a]?, constWords T more with
    | some (.atom r), some ks => (Lin.isConst r).map fun k => k :: ks
    | _, _ => none

/-- A byte shuffle rotates each word by the same amount when all sixteen
selectors name the corresponding bytes. Bits 4 to 6 have no effect. -/
def shuffleTurn (ks : List Int) : Option Nat :=
  let b := ks.map fun k => (k % W32i).toNat
  let d := byteOf b 0 % 4
  if (List.range 16).all fun j =>
      decide (byteOf b j < 128 ∧ byteOf b j % 16 = 4 * (j / 4) + (j + d) % 4)
  then some (8 * d) else none

def byteTurn (n a : Nat) (t : Tab) : Nat × Tab :=
  if n = 0 then (a, t) else wRotr a n t

/-! ## Numbers that are no rows

A row is a sum of multiples of unknowns. Some numbers the verifier follows are none: eight bytes of memory
as one number, two numbers' bits put together, the words a definition gives of what it is used with. Each
is held as an unknown (or as terms of the table) of which it is known what it is. -/

/-- A thing a definition is used with, as the verifier holds it: a number, the counter of a number, a list
of words by their terms, the blocks an address of a table points to, or what another use of a definition
gives, that use being known by a number of its own. -/
inductive Key where
  | num (r : Row)
  | counter (r : Row)
  | words (ids : List Nat)
  | wbytes (ids : List Nat)       -- the bytes of the words of these terms, four a word, the lowest first
  | lane (j c l : Nat)            -- the blocks that the address at place `c` of the table `j` points to (as many as register `l` held at entry)
  | span (r : Nat) (off len : Row)    -- `len` bytes from place `off` on of the run of bytes at the address register `r` held at entry, as they were at entry
  | use (h : Nat)                 -- what the use of a definition that has the number `h` gives (`Known.use`)
  deriving DecidableEq, Repr, Inhabited

/-- A field of a serialized record layout in memory (`statement.py`'s `record_words`):
`words`: `n` 32-bit words; `bytes`: `n` bytes (`n % 4 = 0`); `u64`: 8 bytes (2 words) holding an unsigned
integer strictly below `bound` (`bound ≤ 2^64`). -/
inductive RecField where
  | words (name : String) (n : Nat)
  | bytes (name : String) (n : Nat)
  | u64 (name : String) (bound : Nat)
  deriving DecidableEq, Repr, Inhabited

def RecField.name : RecField → String
  | .words x _ => x
  | .bytes x _ => x
  | .u64 x _ => x

def RecField.nwords : RecField → Nat
  | .words _ n => n
  | .bytes _ n => n / 4
  | .u64 _ _ => 2

/-- What is known beyond the facts. -/
inductive Known where
  | load (v j c : Nat)            -- the unknown `v` is the eight bytes at place `c` of the run `j` (of a fixed count, given to read) as they were at entry: one number, the lowest byte first
  | or (v : Nat) (x y : Row)      -- the unknown `v` is `x | y`: the bits of both
  | and (v : Nat) (x y : Row)     -- the unknown `v` is `x & y` on non-negative values
  | xor (v : Nat) (x y : Row)     -- the unknown `v` is `x ^ y` on non-negative values
  | mul64 (v : Nat) (x y : Row)   -- the unknown `v` is `(x * y) % 2^64` on non-negative values
  | held (f : String) (keys : List Key) (ids : List Nat)    -- the definition `f`, used with these things, is the list of the words of these terms
  | heldB (f : String) (keys : List Key) (ids : List Nat)   -- the definition `f`, used with these things, is the list of the bytes of the words of these terms, four a word, the lowest first
  | div (x : Row) (m : Int) (q : Nat)   -- the unknown `q` is `x` divided by `m` (a number above zero) rounded down, and the unknown after it is the remainder
  | block (j c : Nat) (off : Row) (vs : List Nat)   -- the sixteen unknowns `vs` are the sixteen words at byte `off` of the blocks that the address at place `c` of the table `j` points to, as they were at entry
  | use (f : String) (keys : List Key) (h : Nat)    -- the definition `f`, used with these things, gives something; `h` is that use's own number (an unknown's number, which no row speaks of)
  | record (h : Nat) (fields : List RecField) (ids : List Nat) -- the value decoded from `h` is a record with exact `fields`, whose serialized 32-bit words are `ids`
  | word32 (lo hi : Nat)          -- every unknown `v` with `lo ≤ v < hi` lies in `[0, 2^32)`
  | termVal (v id : Nat)          -- the unknown `v` is the 32-bit word `den (inpOf ctx s0) ρ T id` (in `[0, 2^32)`)
  deriving DecidableEq, Repr, Inhabited

/-- What is known NOT to be marked (not to depend on values kept out of the trace): general registers, the two flags, and
cells of the frame (eight bytes each, by how far they are from where the stack pointer was at entry).
Of anything not named here nothing is known: it may be marked. `lowq`: the general registers whose lowest
byte is known not to be marked, whatever the rest of the register is. -/
structure SMarks where
  regq : List Nat := []
  zq : Bool := false
  cq : Bool := false
  fq : List Int := []
  frq : List (Int × Nat × Nat) := []
  lowq : List Nat := []
  deriving Inhabited

/-- What a loop has written so far, as a place says it: each element `j` (`elemBytes ∈ {1,2,4,8}` bytes each)
of the run `w` (a run given to write, by its number), from element `lo` on (or `0..lo` when `fromStart`),
holds thing `j` of the list that the definition `f` gives of the things `args`. -/
structure RangeF where
  w : Nat
  lo : Row
  f : String
  args : List SVal
  fromStart : Bool := false
  elemBytes : Nat := 1
  bounds : List (Nat × Nat) := []
  deriving DecidableEq, Inhabited

/-- A uniform strided run stored in the caller's stack frame by a byte-ensuring call: `len` elements of
`elemBytes ∈ {1,2,4,8}` bytes each (`len * elemBytes` bytes total at `[off, off + len * elemBytes)`),
where element `0 ≤ k < len` at `s0.reg RSP + off + k * elemBytes` equals `f(args[none := k])`. -/
structure FrameRun where
  off : Int
  len : Nat
  f : String
  args : List (Option SVal)
  elemBytes : Nat := 1
  bounds : List (Nat × Nat) := []
  deriving DecidableEq, Inhabited

abbrev FrameRun.byteLen (fr : FrameRun) : Nat := fr.len * fr.elemBytes

/-- Where a tracked mutable byte array lives: either an external caller `mut [N]u8` run
(`out w`, `ctx.contract.outs[w]`) or an initialized local stack frame arena (`frame cw n`,
entry-relative offset `cw`, positive byte length `n`). -/
inductive MutKey where
  | out (w : Nat)
  | frame (cw : Int) (n : Nat)
  deriving BEq, Repr, Inhabited

structure Sym where
  reg : Nat → Row                 -- the sixteen registers
  zf : Flag
  cf : Flag
  frame : List (Int × Row)        -- eight bytes at so many bytes from where the stack pointer was at entry
  facts : List Row                -- each `≥ 0`
  bytes : List (Nat × Nat × Row)  -- (unknown, run, place): the unknown is the byte at that place of that run
  spec : List SFact
  nvars : Nat                     -- unknowns in use: 0 to 15 are the registers at entry
  wrote : List (Nat × Row × Row)  -- (run given to write, place, byte): what that place of that run now holds
  tab : Tab := {}                 -- the table of words
  vec : List (Nat × List Nat) := []   -- (vector register, known low lanes as term numbers); the first entry for each register counts
  intact : List Nat := []         -- the runs given to write that nothing has been written to yet (by their numbers): they hold what they held at entry
  vecIntact : List Nat := []      -- the callee-saved vector registers still holding their entry values
  wroteW : List (Nat × Nat × Nat) := []   -- (run given to write, which word of it, the term): that word of that run now holds that term
  frameW : List (Int × Nat) := [] -- (entry-relative offset, term id): 4 bytes of the frame holding that 32-bit word term
  frameB : List (Int × Row) := [] -- (entry-relative offset, row in 0..255): 1 byte of the frame holding that scalar value
  frameRuns : List FrameRun := [] -- byte runs written into the frame by byte-ensuring calls
  spill : List (Row × List Nat) := []  -- the aligned vector spills still known: each one's entry-relative offset and lane terms
  known : List Known := []        -- what is known of numbers that are no rows
  q : SMarks := {}                -- what is known not to be marked
  range : Option RangeF := none   -- what a place says a loop has written so far, where one says so
  muts : List (MutKey × (SVal × Bool)) := []  -- byte-mode mutable byte arrays: caller `mut [N]u8` (`.out w`) and initialized local stack arenas (`.frame cw n`)
  mutBytes : List (Nat × SVal × Row) := []  -- (unknown, base byte-list SVal, offset): memoized byte of `.inRun` or `.mutCall`
  stackAt : Option (Row × List (Int × Row) × List (Row × List Nat)) := none   -- the stack pointer, the frame's cells and the spills as they were when `settle` last showed the stack's facts: advice, and nothing rests on it
  deriving Inhabited

/-- Number of terms in the table in O(1) (equal to `t.list.length` by `Array.length_toList`). -/
abbrev Tab.size (t : Tab) : Nat := t.arr.size

/-- The terms of the table of words, in order. -/
abbrev Sym.terms (s : Sym) : List Node := s.tab.list

/-- What a place says of vector registers: for each lane `x` from 0 to 15, the words in that lane of the
registers `regs`, in their order, are the list of words the definition `f` gives of the things `args` (in
which `x` is the lane's number). -/
structure PlaceLanes where
  regs : List Nat
  x : String
  f : String
  args : SExpr
  deriving Inhabited

/-- What a place says of a cell of the frame that a vector was stored to: of the sixty-four bytes that lie
`off` bytes above the stack pointer, word `x` (from 0 to 15) is the word `e` (in which `x` is the word's
number). -/
structure PlaceCell where
  off : Nat
  x : String
  e : SExpr
  deriving Inhabited

structure Place where
  pc : Nat
  names : List (String × Nat)     -- a name for what a register holds there
  keep : List Nat                 -- registers that hold there what they held when the path first came there
  facts : List SExpr
  decreases : SExpr
  lanes : List PlaceLanes := []   -- what the vector registers hold there
  cells : List PlaceCell := []    -- what cells of the frame hold there
  marked : List Nat := []         -- registers that may depend on values kept out of the trace on a later coming there (they need not on the first)
  markedResult : List Nat := []   -- the same, for the `result depends on` pass (empty by default)
  wrote : Option (String × SExpr × String × SExpr × Bool) := none
                                  -- (run, bound, f, args, fromStart): suffix [bound..hi) or prefix [0..bound) of `run` holds `f(args)`
  isJoin : Bool := false          -- true for an acyclic mid-function join place (no `decreases`, shared across sibling paths)
  frameVars : List (String × Int) := []        -- named 8-byte stack slots (entry-relative offsets)
  frameKeep : List Int := []                   -- named stack slots kept equal to first arrival (others generalize to [0, 2^64))
  frameDrop : List Int := []                   -- dead/branch-local stack slots dropped from `first.frame`
  dropWrote : Bool := false                    -- true when a join drops branch-local `wrote`/`range` back to `base`
  keepVec : List Nat := []                     -- vector registers kept equal to first arrival across join/loop places
  markedFrame : List Int := []                 -- stack slots that may depend on values kept out of the trace on a later coming
  markedFrameResult : List Int := []           -- the same, for the `result depends on` pass
  muts : List (String × SExpr × Bool) := []    -- (run, expr, quiet): mutable byte-array invariants at this place
  deriving Inhabited

/-- A non-generalizing assertion checked at `pc` before executing the instruction there: registers, flags,
stack slots, trace marks, and written ranges stay intact while each `fact` is shown from the current state. -/
structure Check where
  pc : Nat
  names : List (String × Nat)
  facts : List SExpr
  frameVars : List (String × Int) := []
  deriving Inhabited

/-- What a prover's helper may say where a proof that is still being written has run out: the rows it
would try to show next, before an `ensures` of a run of words and before a call. The verifier's program
gives none. Nothing is concluded from these rows: they are only printed (`popKnow`). -/
structure Advice where
  ensures : Sym → EnsureW → List Row := fun _ _ => []
  call : Sym → Contract → List Row := fun _ _ => []
  sameByte : Sym → Nat → Row → Bool := fun _ _ _ => false
  specMeta : Sym → SFact → List SCall → String := fun _ _ _ => ""
  needMeta : Sym → String → String := fun _ _ => ""
  heldMeta : Sym → SCall → String := fun _ _ => ""
  inputMeta : Sym → Contract → Option (Int × Nat) → String := fun _ _ _ => ""
  deriving Inhabited

structure Ctx where
  code : List (Nat × Instr)
  contract : Contract
  defs : List Def
  places : List Place := []                     -- the maker's: where the paths of loops are cut
  checks : List Check := []                     -- non-generalizing assertions checked before the instruction at `pc`
  callees : List (String × Contract) := []      -- the functions this one calls, each with its contract
  selfName : Option String := none              -- this function's name when direct self-recursion is allowed
  advice : Advice := {}                         -- a prover's helper's; the verifier's program leaves it empty
  pieces : List Piece := []                     -- the read-only data of the program's object files, by number
  piece : Option Nat := none                    -- the file this function is of, where it takes an address in
                                                -- that file's read-only data
  features : List (String × List String) := []  -- declared processor feature order from the instruction table
  resultPass : Bool := false                    -- true during the second pass for `result depends on`
  deriving Inhabited

/-- Does this function contain any conditional select (`cmov*` / `csel`) instruction? -/
def hasSelect (code : List (Nat × Instr)) : Bool :=
  code.any fun p =>
    match p.2.effect with
    | [.set (.name _) (.call "select" [.name _, _, _])] => true
    | _ => false

/-- Append optional diagnostic provenance (`Advice.needMeta`) on error; identity when `needMeta` is empty. -/
def withMeta (ctx : Ctx) (s : Sym) (m : V α) : V α := fun st =>
  match m st with
  | .ok r => .ok r
  | .error msg =>
    let extra := ctx.advice.needMeta s msg
    .error (if extra.isEmpty then msg else msg ++ extra)

/-- The bytes of the read-only data of the function's own file, where the function takes an address there. -/
def Ctx.data (ctx : Ctx) : List Nat :=
  match ctx.piece with
  | some k =>
    match ctx.pieces[k]? with
    | some pc => pc.bytes
    | none => []
  | none => []

def RegionLen.row : RegionLen → Row
  | .reg r => Lin.var r
  | .const n => Lin.const n

def symEnvIn (c : Contract) : List (String × Kind) → List Nat → Nat → Nat → List (String × SVal)
  | (n, .number) :: args, r :: regs, k, w => (n, .lin (Lin.var r)) :: symEnvIn c args regs k w
  | (n, .bytes len) :: args, _ :: regs, k, w =>
    match c.regOf len with
    | some _ => (n, .region k) :: symEnvIn c args regs (k + 1) w
    | none => symEnvIn c args regs k w
  | (n, .bytesConst _) :: args, _ :: regs, k, w => (n, .region k) :: symEnvIn c args regs (k + 1) w
  | (_, .out _) :: args, _ :: regs, k, w => symEnvIn c args regs k (w + 1)
  | (_, .fixed _) :: args, _ :: regs, k, w => symEnvIn c args regs k w
  | (n, .inout _) :: args, _ :: regs, k, w => (n, .inRun w) :: symEnvIn c args regs k (w + 1)
  | (_, .valArray _ _ _) :: args, _ :: regs, k, w => symEnvIn c args regs k w
  | _, _, _, _ => []

/-- The contract's names on symbols: a number is its register at entry; a run of bytes is a run by its number. -/
def symEnv (c : Contract) : List (String × SVal) := symEnvIn c c.args c.argRegs 0 0

/-- Whether output run `w` is tracked as a byte-mode mutable array (`in-out` with full-run byte
`ensures`, no `ensuresW`, no `outBounds`, and no partial-range `ensures` on that run). -/
def mutRun (ctx : Ctx) (w : Nat) : Bool :=
  match ctx.contract.outs[w]? with
  | some (nm, r, n) =>
    ctx.contract.inouts.contains (nm, r, n) &&
    ctx.contract.ensuresW.all (fun e => e.run != nm) &&
    ctx.contract.outBounds.all (fun b => b.1 != nm) &&
    ctx.contract.ensures.any (fun e => e.run == nm) &&
    ctx.contract.ensures.all (fun e => e.run != nm || (e.lo == .num 0 && e.hi == .num (n : Int)))
  | none => false

/-- Byte length of a mutable byte-list `SVal` (`.inRun`, `.mutCall`, or `.put` chain over them). -/
def mutValLen (ctx : Ctx) : SVal → Option Nat
  | .inRun w => (ctx.contract.outs[w]?).map fun (_, _, n) => n
  | .mutCall len _ _ => some len
  | .put base _ _ _ => mutValLen ctx base
  | _ => none

/-- Whether a `MutKey` is a local stack arena overlapping the entry-relative frame span `[lo, lo + len)`. -/
def MutKey.overlapsFrame (lo : Int) (len : Nat) : MutKey → Bool
  | .out _ => false
  | .frame cw n => !(decide (cw + (n : Int) ≤ lo) || decide (lo + (len : Int) ≤ cw))

/-- Whether a `MutKey` survives stack pointer offset `sp` (all external runs, plus frame arenas at or above `sp`). -/
def MutKey.survivesSp (sp : Int) : MutKey → Bool
  | .out _ => true
  | .frame cw _ => decide (sp ≤ cw)

/-- Whether a `MutKey` is an external caller output run (not a stack frame arena). -/
def MutKey.isOut : MutKey → Bool
  | .out _ => true
  | .frame _ _ => false

/-- Set or update the tracked byte-list `SVal` and base cleanliness for mutable byte array `k`. -/
def setMut (muts : List (MutKey × (SVal × Bool))) (k : MutKey) (mv : SVal) (bc : Bool) : List (MutKey × (SVal × Bool)) :=
  (k, (mv, bc)) :: muts.filter (·.1 != k)

/-- Drop every `.frame`-keyed mutable arena overlapping `[lo, lo + len)`. -/
def dropFrameMutsOverlap (muts : List (MutKey × (SVal × Bool))) (lo : Int) (len : Nat) : List (MutKey × (SVal × Bool)) :=
  muts.filter fun e => !e.1.overlapsFrame lo len

/-- Drop every `.frame`-keyed mutable arena lying below `sp`. -/
def pruneFrameMutsBelow (muts : List (MutKey × (SVal × Bool))) (sp : Int) : List (MutKey × (SVal × Bool)) :=
  muts.filter fun e => e.1.survivesSp sp

/-- Keep only external caller `.out`-keyed mutable runs (dropping all local stack frame arenas). -/
def keepOutMuts (muts : List (MutKey × (SVal × Bool))) : List (MutKey × (SVal × Bool)) :=
  muts.filter fun e => e.1.isOut

/-- Centralized choke point invalidating every frame cell, word cell, byte cell, strided frame run,
vector spill, and `.frame`-keyed mutable byte arena overlapping `[lo, lo + len)`. -/
def Sym.killFrameOverlap (s : Sym) (lo : Int) (len : Nat) : Sym :=
  { s with
    spill := [],
    frame := s.frame.filter fun (o, _) => decide (o + 8 ≤ lo) || decide (lo + (len : Int) ≤ o),
    frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ lo) || decide (lo + (len : Int) ≤ o),
    frameB := s.frameB.filter fun (o, _) => decide (o + 1 ≤ lo) || decide (lo + (len : Int) ≤ o),
    frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ lo) || decide (lo + (len : Int) ≤ fr.off),
    muts := dropFrameMutsOverlap s.muts lo len }

/-- Normalize the per-put cleanliness flags on outer `.put` layers of a byte-list `SVal`. -/
def setMutPutClean (c : Bool) : SVal → SVal
  | .put base o v _ => .put (setMutPutClean c base) o v c
  | v => v

/-- Whether every byte of a mutable byte-list `SVal` with base cleanliness `bc` is known trace-clean. -/
def mutAllClean (bc : Bool) : SVal → Bool
  | .inRun _ => bc
  | .mutCall _ _ _ => bc
  | .put base _ _ c => c && mutAllClean bc base
  | _ => false

/-- Pure trace-cleanliness check for byte `idx` of a mutable byte-list `SVal` using only `plain` facts. -/
def mutCleanAt (bc : Bool) (facts : List Row) : SVal → Row → Bool
  | .inRun _, _ => bc
  | .mutCall _ _ _, _ => bc
  | .put base p _ c, idx =>
    if plain facts (Lin.sub p idx) && plain facts (Lin.sub idx p) then c
    else if plain facts (Lin.sub p (Lin.add idx (Lin.const 1))) ||
            plain facts (Lin.sub idx (Lin.add p (Lin.const 1))) then
      mutCleanAt bc facts base idx
    else false
  | _, _ => false

/-- Pure trace-cleanliness check for `size` consecutive bytes `[o, o + size)` of a mutable byte run. -/
def mutCleanSpan (bc : Bool) (facts : List Row) (mv : SVal) (o : Row) : Nat → Bool
  | 0 => true
  | k + 1 => mutCleanAt bc facts mv o && mutCleanSpan bc facts mv (Lin.add o (Lin.const 1)) k

def Sym.put (s : Sym) (r : Nat) (v : Row) : Sym := { s with reg := fun k => if k = r then v else s.reg k }

/-- How far the stack pointer is from where it was at entry. -/
def Sym.sp (s : Sym) : Option Int := Lin.isConst (Lin.sub (s.reg RSP) (Lin.var RSP))

def top : Int := 2 ^ 64 - 1

def ranged (v : Nat) : List Row := [Lin.var v, Lin.sub (Lin.const top) (Lin.var v)]

/-- Two new unknowns for a number divided by a number above zero, the quotient `q` and the remainder `r`,
and what is so of them: x = m * q + r and 0 <= r < m. -/
def Sym.divide (s : Sym) (x : Row) (m : Int) : Sym :=
  let d := Lin.sub x (Lin.add (Lin.scale m (Lin.var s.nvars)) (Lin.var (s.nvars + 1)))
  { s with nvars := s.nvars + 2,
           facts := d :: Lin.scale (-1) d :: Lin.var (s.nvars + 1) :: Lin.sub (Lin.const (m - 1)) (Lin.var (s.nvars + 1)) :: s.facts,
           known := .div x m s.nvars :: s.known }

/-- The least of some numbers. -/
def leastNat : List Nat → Option Nat
  | [] => none
  | a :: l =>
    match leastNat l with
    | some b => some (if a ≤ b then a else b)
    | none => some a

/-- The quotient's unknown, where the state knows what `x` divided by `m` is: the least such unknown. -/
def divided (s : Sym) (x : Row) (m : Int) : Option Nat :=
  leastNat <| s.known.filterMap fun
    | .div x' m' q => if m' == m && Lin.same x' x then some q else none
    | _ => none

/-- The least of some numbers. -/
def least : List Int → Option Int
  | [] => none
  | a :: l =>
    match least l with
    | some b => some (if a ≤ b then a else b)
    | none => some a

/-- The least number the facts held say at once that `x` is no more than: a fact is that number less `x`. -/
def boundOf (facts : List Row) (x : Row) : Option Int :=
  least (facts.filterMap fun f => if Lin.negCoeff f.coeff x.coeff then some (f.constant + x.constant) else none)

/-- Where a number is seen at once to be no more than some number, its quotient `q` by a number above zero
is no more than that number's quotient. -/
def quotientBound (facts : List Row) (x : Row) (m : Int) (q : Nat) : List Row :=
  match boundOf facts x with
  | some c => [Lin.sub (Lin.const (c / m)) (Lin.var q)]
  | none => []

/-- A number of the machine (from 0 to 2^64 - 1) divided by a number above zero: its quotient and its
remainder, and the state that knows of them. They are found once for one number and one divisor; the
quotient is no less than zero, and no more than the quotient of a number the dividend is seen at once to
be no more than. -/
def symDivide (s : Sym) (x : Row) (m : Int) : Row × Row × Sym :=
  match divided s x m with
  | some q => (Lin.var q, Lin.var (q + 1), s)
  | none => (Lin.var s.nvars, Lin.var (s.nvars + 1),
      { s.divide x m with facts := quotientBound s.facts x m s.nvars ++ Lin.var s.nvars :: (s.divide x m).facts })

/-- If a coefficient list has a single `1` at index `k` and zeros elsewhere, return `some k`. -/
def varIdx : List Int → Nat → Option Nat
  | [], _ => none
  | c :: xs, k =>
    if c == 0 then varIdx xs (k + 1)
    else if c == 1 then (if Arithmetic.allZero xs then some k else none)
    else none

/-- Is unknown `v` covered by a `Known.word32 lo hi` range? -/
def inWord32 (v : Nat) : List Known → Bool
  | [] => false
  | .word32 lo hi :: rest => (decide (lo ≤ v) && decide (v < hi)) || inWord32 v rest
  | _ :: rest => inWord32 v rest

/-- Is `r` a single unknown covered by a `Known.word32` range in `s.known`? -/
def isWord32 (s : Sym) (r : Row) : Bool :=
  r.constant == 0 && match varIdx r.coeff 0 with | some v => inWord32 v s.known | none => false

/-- A row the facts held say is no less than zero: a number of the table, a `word32` unknown, or a row that is itself a fact. -/
def knownNonneg (s : Sym) (r : Row) : Bool :=
  match Lin.isConst r with
  | some k => decide (0 ≤ k)
  | none => isWord32 s r || among s.facts r

/-- A row known at once to lie in `[0, 2^32)`: via a `Known.word32` range first, else via `s.facts`. -/
def isWord32Row (s : Sym) (r : Row) : Bool :=
  isWord32 s r || (knownNonneg s r && plain s.facts (Lin.sub (Lin.const (W32i - 1)) r))

/-- The quotient and the remainder of any number by a number above zero: the unknowns the facts held
already say they are, where they say it; else two new unknowns. Of a number seen at once to be no less than
zero they are the ones `symDivide` makes, with what it says of the quotient (so that the specification's
division and the code's of one number are one division, whichever comes first); of any other number, the
two of `Sym.divide`. -/
def Sym.quotRem (s : Sym) (x : Row) (m : Int) : Row × Row × Sym :=
  if knownNonneg s x then symDivide s x m
  else
    match divided s x m with
    | some q => (Lin.var q, Lin.var (q + 1), s)
    | none => (Lin.var s.nvars, Lin.var (s.nvars + 1), s.divide x m)

def lookupByte (r : Nat) (o : Row) : List (Nat × Nat × Row) → Option Nat
  | [] => none
  | (v, r', o') :: rest => if r' = r ∧ o' = o then some v else lookupByte r o rest

def lookupByteVar (v r : Nat) : List (Nat × Nat × Row) → Option Row
  | [] => none
  | (v', r', o') :: rest => if v' = v ∧ r' = r then some o' else lookupByteVar v r rest

/-- Optional proof-file hint unifying a byte read at offset `o` with a previously read byte `(v, r, o')`
whose offset `o'` is provably equal to `o` by linear arithmetic (e.g. `4 * (j / 3) == in_idx`). -/
def popSameByte (ctx : Ctx) (s : Sym) (r : Nat) (o : Row) : V (Option Nat) := fun items =>
  match items.line items.next with
  | some (.tag name v) =>
    if name == "samebyte" then .ok (some v, { items with next := items.next + 1 })
    else if name == "newbyte" then .ok (none, { items with next := items.next + 1 })
    else .ok (none, items)
  | some _ => .ok (none, items)
  | none =>
    if ctx.advice.sameByte s r o then
      let pairs := (s.bytes.filterMap fun (v, r', o') =>
        if r' == r && !Lin.sameCoeff o.coeff o'.coeff then some [Lin.const (v : Int), Lin.sub o o'] else none).flatten
      if pairs.isEmpty then .ok (none, items)
      else need "samebyte" s.facts pairs items
    else .ok (none, items)

/-- The byte at place `o` of run `r`: shown to be within the run; one unknown for one place. -/
def readByte (ctx : Ctx) (s : Sym) (r : Nat) (o : Row) : V (Row × Sym) :=
  match ctx.contract.regions[r]? with
  | none => refuse "no such run of bytes"
  | some (_, len) => do
    entail s.facts o
    entail s.facts (Lin.sub (Lin.sub len.row o) (Lin.const 1))
    match lookupByte r o s.bytes with
    | some v => pure (Lin.var v, s)
    | none => do
      match ← popSameByte ctx s r o with
      | some v =>
        match lookupByteVar v r s.bytes with
        | some o' => do
          entail s.facts (Lin.sub o o')
          entail s.facts (Lin.sub o' o)
          pure (Lin.var v, s)
        | none => refuse "a same-byte step names an unknown that is not a byte of this run"
      | none =>
        pure (Lin.var s.nvars, { s with nvars := s.nvars + 1, bytes := (s.nvars, r, o) :: s.bytes,
                                        facts := Lin.var s.nvars :: Lin.sub (Lin.const 255) (Lin.var s.nvars) :: s.facts })

/-- Read `n` consecutive bytes from a run of bytes starting at offset `o`, little-endian:
`b0 + 256 * (b1 + 256 * ...)`. Each byte checks bounds and shares its variable in `s.bytes`. -/
def readBytes (ctx : Ctx) (s : Sym) (r : Nat) (o : Row) : Nat → V (Row × Sym)
  | 0 => pure (Lin.const 0, s)
  | n + 1 => do
    let (b, s1) ← readByte ctx s r o
    let (hi, s2) ← readBytes ctx s1 r (Lin.add o (Lin.const 1)) n
    pure (Lin.add b (Lin.scale 256 hi), s2)

/-- Look up a memoized byte unknown for `(mv, o)` in `mutBytes` (allowing `plain`-equal offsets). -/
def lookupMutByte (facts : List Row) (mv : SVal) (o : Row) : List (Nat × SVal × Row) → Option Nat
  | [] => none
  | (v, mv', o') :: rest =>
    if mv == mv' && (o == o' || (plain facts (Lin.sub o o') && plain facts (Lin.sub o' o))) then some v
    else lookupMutByte facts mv o rest

/-- Read a byte at offset `o` of a base mutable byte-list `SVal` (`.inRun w` or `.mutCall len f args`)
of length `n`, memoizing the fresh byte unknown in `s.mutBytes`. -/
def readBaseMutByte (s : Sym) (mv : SVal) (n : Nat) (o : Row) : V (Row × Sym) := do
  entail s.facts o
  entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) o)
  match lookupMutByte s.facts mv o s.mutBytes with
  | some v => pure (Lin.var v, s)
  | none =>
    pure (Lin.var s.nvars,
          { s with nvars := s.nvars + 1,
                   mutBytes := (s.nvars, mv, o) :: s.mutBytes,
                   facts := Lin.var s.nvars :: Lin.sub (Lin.const 255) (Lin.var s.nvars) :: s.facts })

/-- Entry byte at offset `o` of mutable output run `w`: checks bounds and memoizes one unknown per offset. -/
def readInRunByte (ctx : Ctx) (s : Sym) (w : Nat) (o : Row) : V (Row × Sym) :=
  match ctx.contract.outs[w]? with
  | none => refuse "no such mutable run of bytes"
  | some (_, _, n) => readBaseMutByte s (.inRun w) n o

/-- Select byte at offset `idx` from a mutable byte-list `SVal` (newest-first `.put` chain over `.inRun`/`.mutCall`).
Fast-paths plain equality/disequality; otherwise asks the proof for `compare` (`lt`/`eq`/`gt`) and records
the proved comparison row in `s.facts`. -/
def readMutByte (ctx : Ctx) (s : Sym) : SVal → Row → V (Row × Sym)
  | .inRun w, idx => readInRunByte ctx s w idx
  | .mutCall len f args, idx => readBaseMutByte s (.mutCall len f args) len idx
  | .put base p v _, idx =>
    if plain s.facts (Lin.sub p idx) && plain s.facts (Lin.sub idx p) then pure (v, s)
    else if plain s.facts (Lin.sub p (Lin.add idx (Lin.const 1))) ||
            plain s.facts (Lin.sub idx (Lin.add p (Lin.const 1))) then
      readMutByte ctx s base idx
    else do
      let ord ← compare s.facts idx p
      match ord with
      | .eq => pure (v, { s with facts := Lin.sub p idx :: Lin.sub idx p :: s.facts })
      | .lt => readMutByte ctx { s with facts := Lin.sub p (Lin.add idx (Lin.const 1)) :: s.facts } base idx
      | .gt => readMutByte ctx { s with facts := Lin.sub idx (Lin.add p (Lin.const 1)) :: s.facts } base idx
  | _, _ => refuse "a byte of what is no mutable run of bytes"

/-- Read `size` consecutive little-endian bytes from a mutable byte-list `SVal` starting at `o`. -/
def readMutBytes (ctx : Ctx) (s : Sym) (mv : SVal) (o : Row) : Nat → V (Row × Sym)
  | 0 => pure (Lin.const 0, s)
  | k + 1 => do
    let (b, s1) ← readMutByte ctx s mv o
    let (hi, s2) ← readMutBytes ctx s1 mv (Lin.add o (Lin.const 1)) k
    pure (Lin.add b (Lin.scale 256 hi), s2)

inductive Where where
  | frame (off : Int)
  | region (r : Nat) (off : Row)
  | out (w : Nat) (off : Row)
  | data (off : Int)              -- so many bytes into the file's read-only data

/-- How many general registers the verifier follows: as many as the machine of the function's contract has
(sixteen on x86-64, thirty-two on AArch64). -/
def Ctx.nreg (ctx : Ctx) : Nat := ctx.contract.regs

/-- The register a name of an EFFECT stands for, where the function's machine has that register. -/
def Ctx.regOf (ctx : Ctx) (bind : Bind) (n : String) : Option Nat := (Ode.regOf bind n).filter fun r => decide (r < ctx.nreg)

/-- The unknown that is where the file's read-only data lies. (The unknowns before it are the registers at
entry: 0 to 15 on x86-64.) -/
def dataVar (ctx : Ctx) : Nat := ctx.nreg

/-- How many bytes into the file's data an address is, where the function's file has data and the address is
the data's plus a number. -/
def dataOff (ctx : Ctx) (addr : Row) : Option Int :=
  if ctx.data.isEmpty then none else Lin.isConst (Lin.sub addr (Lin.var (dataVar ctx)))

/-- The number that `size` bytes of the file's data make, from byte `c` on, the lowest byte first. -/
def dataWord (data : List Nat) (c size : Nat) : Nat := load (fun x => ⟨data.getD x 0 % 256, Nat.mod_lt _ (by decide)⟩) c size

def findRegion (addr : Row) : List (Nat × RegionLen) → Nat → Option Where
  | [], _ => none
  | (base, _) :: more, k =>
    if Lin.coeffOf addr base == 1 then some (.region k (Lin.sub addr (Lin.var base))) else findRegion addr more (k + 1)

def findOut (addr : Row) : List (String × Nat × Nat) → Nat → Option Where
  | [], _ => none
  | (_, base, _) :: more, k =>
    if Lin.coeffOf addr base == 1 then some (.out k (Lin.sub addr (Lin.var base))) else findOut addr more (k + 1)

/-- Where an address is: in the frame, in the file's read-only data, in a run of bytes given to read, or in
one given to write. -/
def locate (ctx : Ctx) (addr : Row) : Option Where :=
  match Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c => some (.frame c)
  | none =>
    match dataOff ctx addr with
    | some c => some (.data c)
    | none =>
      match findRegion addr ctx.contract.regions 0 with
      | some w => some w
      | none => findOut addr ctx.contract.outs 0

/-- What is known written, when one byte is written at place `o` of the run `w`: what was known of another
run stays; of this run, what was at this very place goes, what was at a place that differs from it by a
number other than zero stays; and where a place is not known to be this one or another, there is no
answer. So the places known of one run are always different places. -/
def keepWrote (w : Nat) (o : Row) : List (Nat × Row × Row) → Option (List (Nat × Row × Row))
  | [] => some []
  | (w', o', x') :: more =>
    match keepWrote w o more with
    | none => none
    | some rest =>
      if w' ≠ w then some ((w', o', x') :: rest)
      else match Lin.isConst (Lin.sub o o') with
        | some k => if k = 0 then some rest else some ((w', o', x') :: rest)
        | none => none

/-- A number nearer 2^64 than 2^63 (one of 3 * 2^62 or more), as the number below zero that is the same
modulo 2^64: so `add rsp, -8` is followed as a subtraction. A number below that is taken as it stands:
2^63 itself is one, which the hash adds to a message's address where the left part has 2^53 chunks.
(Whichever way a number is taken, the sum or difference is then shown to lie from 0 to 2^64 - 1, and is
the machine's, which works modulo 2^64.) -/
def signed (r : Row) : Row :=
  match Lin.isConst r with
  | some k => if 3 * 2 ^ 62 ≤ k then Lin.const (k - 2 ^ 64) else r
  | none => r

/-- Eight bytes of the frame at `c` may be touched: at or above the stack pointer, below the return
address, within what the contract allows. -/
def inFrame (ctx : Ctx) (s : Sym) (c : Int) : Bool :=
  match s.sp with
  | some sp => decide (sp ≤ c) && decide (c + 8 ≤ 0) && decide (-(ctx.contract.stack : Int) ≤ c)
  | none => false

/-- One byte of the frame at `c` may be touched: at or above the stack pointer, below the return
address, within what the contract allows. -/
def inFrameB (ctx : Ctx) (s : Sym) (c : Int) : Bool :=
  match s.sp with
  | some sp => decide (sp ≤ c) && decide (c + 1 ≤ 0) && decide (-(ctx.contract.stack : Int) ≤ c)
  | none => false

/-! ## An instruction's effect, on symbols -/

/-- The value of an expression of an effect: a number from 0 to 2^64 - 1, or what a flag is to be. -/
inductive EV where
  | lin (r : Row)
  | equal (a b : Row)
  | below (a b : Row)

def inRange (facts : List Row) (r : Row) : V Unit := do
  entail facts r
  entail facts (Lin.sub (Lin.const top) r)

/-- The unknown the state knows as the eight bytes at place `c` of the run `j`. -/
def knownLoad (j c : Nat) : List Known → Option Nat
  | [] => none
  | .load v j' c' :: more => if j' = j ∧ c' = c then some v else knownLoad j c more
  | _ :: more => knownLoad j c more

/-- An unknown already known to hold the 32-bit word of term `id`. -/
def knownTermVal (id : Nat) : List Known → Option Nat
  | [] => none
  | .termVal v id' :: more => if id' = id then some v else knownTermVal id more
  | _ :: more => knownTermVal id more

/-- A term already known to be denoted by scalar unknown `v`. -/
def knownVarTerm (v : Nat) : List Known → Option Nat
  | [] => none
  | .termVal v' id :: more => if v' = v then some id else knownVarTerm v more
  | _ :: more => knownVarTerm v more

/-- If scalar unknown `v` is the canonical remainder `q + 1` of `Known.div x 2^32 q`, return `x`. -/
def knownDivRem (v : Nat) : List Known → Option Row
  | [] => none
  | .div x m q :: more => if m == W32i && q + 1 == v then some x else knownDivRem v more
  | _ :: more => knownDivRem v more

/-- Pull out variables `v` that have a `Known.termVal v id` in `known` (with `id < t.arr.size`)
from a row's coefficient list, returning `(pulled, terms, remaining_coeff)`. -/
def splitTermCoeffs (known : List Known) (t : Tab) : List Int → Nat → Bool × List (Nat × Nat) × List Int
  | [], _ => (false, [], [])
  | c :: cs, v =>
    let (p, ts, rem) := splitTermCoeffs known t cs (v + 1)
    let cm := (c % W32i).toNat
    if cm != 0 then
      match knownVarTerm v known with
      | some id =>
        if id < t.arr.size then
          let add := addends t [(id, cm)]
          (true, mergeAdd add ts, 0 :: rem)
        else (p, ts, c :: rem)
      | none => (p, ts, c :: rem)
    else (p, ts, 0 :: rem)

/-- Convert a linear row `r` (mod 2^32) into a 32-bit word term ID in `t`, resolving a canonical
mod-2^32 remainder (`Known.div x 2^32 q`) and any scalar `Known.termVal` variables back to their
underlying `Tab` term IDs (lossless `Tab ↔ Row` bridge). -/
def wAtomK (known : List Known) (r : Row) (t : Tab) : Nat × Tab :=
  let w0 := Lin.word r
  let r' := match (if w0.constant == 0 then varIdx w0.coeff 0 else none).bind (fun v => knownDivRem v known) with
    | some x => x
    | none => r
  let w := Lin.word r'
  let (pulled, ts, rem) := splitTermCoeffs known t w.coeff 0
  if !pulled then wAtom r t
  else
    let remRow : Row := ⟨Lin.strip rem, w.constant⟩
    if remRow == Lin.const 0 then wSum ts t
    else
      let (rid, t1) := wAtom remRow t
      wSum (mergeAdd [(rid, 1)] ts) t1

/-- A linear row for the 32-bit word term `id`: directly its `atom` row if known in `[0, 2^32)`,
reusing an existing `Known.termVal` unknown if present, or allocating one fresh unknown in `[0, 2^32)`. -/
def valOfTerm (s : Sym) (id : Nat) : Row × Sym :=
  let reuse := match s.tab.arr[id]? with
    | some (.atom r) => if isWord32Row s r then some r else none
    | _ => none
  match reuse with
  | some r => (r, s)
  | none =>
    match knownTermVal id s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      (Lin.var v, { s with nvars := v + 1,
                           known := .termVal v id :: .word32 v (v + 1) :: s.known })

/-- A term for each thing of a list, made one after another: their numbers, and the table then. -/
def termsOf {α : Type} (mk : α → Tab → Nat × Tab) : List α → Tab → List Nat × Tab
  | a :: as, t => ((mk a t).1 :: (termsOf mk as (mk a t).2).1, (termsOf mk as (mk a t).2).2)
  | [], t => ([], t)

/-- The runs whose words are terms (`Node.input`), by their numbers: the runs of a fixed count given to
read, then those given to read and write, then the runs of bytes with a length, then the read-only value
arrays (each with the register its address is in). -/
def Contract.wordRuns (c : Contract) : List (String × Nat × Nat) :=
  c.fixeds ++ c.inouts ++ (c.regions.map fun rl => ("", rl.1, 0)) ++ (c.valArrays.map fun va => (va.1, va.2.1, 0))

/-- Find a read-only value array matching `addr = var r + c` with `0 ≤ c` and `c % 4 = 0`. -/
def findValArray (addr : Row) : List (String × Nat × Nat × Nat × Nat) → Nat → Option (Nat × String × Nat × Nat × Nat × Nat × Int)
  | [], _ => none
  | (x, r, l, ch, el) :: more, k =>
    match Lin.isConst (Lin.sub addr (Lin.var r)) with
    | some c => if 0 ≤ c ∧ c % 4 = 0 then some (k, x, r, l, ch, el, c) else findValArray addr more (k + 1)
    | none => findValArray addr more (k + 1)

/-- Which run of words is at the address a register held at entry. -/
def runAt (r : Nat) : List (String × Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (_, r', _) :: more, j => if r' = r then some j else runAt r more (j + 1)

/-- Two 32-bit word rows from an 8-byte frame cell at `o` (so many bytes from where the stack pointer was at
entry): the low word and high word, where the cell is known and its low 32 bits lie in `[0, 2^32)`. -/
def frameCellWords (s : Sym) (o : Int) : Option (Row × Row) :=
  match s.frame.find? (fun cell => cell.1 == o) with
  | some (_, x) =>
    if isWord32Row s (Lin.word x) then
      some (x, Lin.high x)
    else none
  | none => none

/-- Collect `pairs` consecutive 8-byte frame cells from offset `o`, each yielding `(lo, hi)`. -/
def framePairs {α : Type} (cell : Int → Option (α × α)) (o : Int) : Nat → Option (List α)
  | 0 => some []
  | pairs + 1 =>
    match cell o, framePairs cell (o + 8) pairs with
    | some (lo, hi), some rest => some (lo :: hi :: rest)
    | _, _ => none

/-- Collect `count` consecutive indexed optional items starting at index `k`. -/
def collectFrom {α : Type} (get : Nat → Option α) : Nat → Nat → Option (List α)
  | 0, _ => some []
  | count + 1, k =>
    match get k, collectFrom get count (k + 1) with
    | some x, some rest => some (x :: rest)
    | _, _ => none

/-- `pairs` 8-byte frame cells from `o` on as `2 * pairs` 32-bit word rows. -/
def framePairRows (s : Sym) (o : Int) (pairs : Nat) : Option (List Row) :=
  framePairs (frameCellWords s) o pairs

/-- If unknown `v` came from an 8-byte fixed-buffer load (`Known.load v j c0`), return `(j, c0)`. -/
def knownLoadOf (v : Nat) : List Known → Option (Nat × Nat)
  | [] => none
  | .load v' j c0 :: more => if v' = v then some (j, c0) else knownLoadOf v more
  | _ :: more => knownLoadOf v more

/-- Two 32-bit input word nodes from an 8-byte frame cell holding a `Known.load` of a 4-byte-aligned
fixed buffer offset (enabling vector or scalar-word reloads after 8-byte fixed loads spilled to stack). -/
def frameCellNodes (s : Sym) (o : Int) : Option (Node × Node) :=
  match s.frame.find? (fun cell => cell.1 == o) with
  | some (_, x) =>
    match (if x.constant == 0 then varIdx x.coeff 0 else none).bind (fun v => knownLoadOf v s.known) with
    | some (j, c0) => if c0 % 4 = 0 then some (.input j (c0 / 4), .input j (c0 / 4 + 1)) else none
    | none => none
  | none => none

/-- `pairs` 8-byte `Known.load` frame cells from `o` on as `2 * pairs` input word nodes. -/
def framePairNodes (s : Sym) (o : Int) (pairs : Nat) : Option (List Node) :=
  framePairs (frameCellNodes s) o pairs

/-- `count` consecutive 4-byte word term IDs from `s.frameW` starting at offset `o`. -/
def frameWIds (fw : List (Int × Nat)) (o : Int) (count k : Nat) : Option (List Nat) :=
  collectFrom (fun idx => (fw.find? fun e => e.1 == o + 4 * (idx : Int)).map Prod.snd) count k

/-- `count` consecutive 4-byte word term IDs from `s.wroteW` for run `w` starting at word `base`. -/
def wroteWIds (ww : List (Nat × Nat × Nat)) (w base count k : Nat) : Option (List Nat) :=
  collectFrom (fun idx => (ww.find? fun e => e.1 == w && e.2.1 == base + idx).map fun e => e.2.2) count k

/-- Update `s.tab` in place by moving ownership out of `s` before mutating it. -/
abbrev withTab {α : Type} (s : Sym) (f : Tab → α × Tab) : V (α × Sym) :=
  let tab := s.tab
  let s := { s with tab := {} }
  let made := f tab
  pure (made.1, { s with tab := made.2 })

/-- Read words at a fixed offset divisible by four. They must lie in a read-only run, a read/write run
(entry words if intact, else written words in `s.wroteW`), known 8-byte cells / 4-byte word terms of the
stack frame, or a read-only value array. -/
def symLoadWords (ctx : Ctx) (s : Sym) (addr : Row) (width : Nat) : V (List Nat × Sym) :=
  let bytes := if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"
  let badSize := if width = 4 then "sixteen bytes that are not four words of the run"
                 else if width = 1 then "four bytes that are not a word of the run"
                 else if width = 2 then "eight bytes that are not two words of the run"
                 else "sixty-four bytes that are not sixteen words of the run"
  match findOut addr ctx.contract.fixeds 0 with
  | some (.out j off) =>
    match Lin.isConst off, ctx.contract.fixeds[j]? with
    | some c, some (_, _, count) =>
      if 0 ≤ c ∧ c % 4 = 0 ∧ c + 4 * width ≤ count then
        withTab s (termsOf intern ((List.range width).map fun i => Node.input j (c.toNat / 4 + i)))
      else refuse badSize
    | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
  | _ =>
    match findOut addr ctx.contract.outs 0 with
    | some (.out w off) =>
      match Lin.isConst off, ctx.contract.outs[w]? with
      | some c, some (_, r, n) =>
        match runAt r (ctx.contract.fixeds ++ ctx.contract.inouts) 0 with
        | some j =>
          match (ctx.contract.fixeds ++ ctx.contract.inouts)[j]? with
          | some (_, _, n') =>
            if 0 ≤ c ∧ c % 4 = 0 ∧ c + 4 * width ≤ n ∧ c + 4 * width ≤ n' then
              if s.intact.contains w then
                withTab s (termsOf intern ((List.range width).map fun i => Node.input j (c.toNat / 4 + i)))
              else
                match wroteWIds s.wroteW w (c.toNat / 4) width 0 with
                | some ids => pure (ids, s)
                | none => refuse "a read of a run given to read and write after it was written to: not here yet"
            else refuse badSize
          | none => refuse s!"{bytes} bytes of a run given only to write"
        | none => refuse s!"{bytes} bytes of a run given only to write"
      | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
    | _ =>
      match Lin.isConst (Lin.sub addr (Lin.var RSP)), s.sp with
      | some o, some sp =>
        if sp ≤ o ∧ o + 4 * (width : Int) ≤ 0 then
          match (if width % 2 = 0 then framePairRows s o (width / 2) else none) with
          | some rows => withTab s (termsOf (wAtomK s.known) rows)
          | none =>
            match (if width % 2 = 0 then framePairNodes s o (width / 2) else none) with
            | some nodes => withTab s (termsOf intern nodes)
            | none =>
              match frameWIds s.frameW o width 0 with
              | some ids => pure (ids, s)
              | none => refuse s!"{bytes} bytes of the frame that are not known words"
        else refuse s!"{bytes} bytes that are of no run of words given to read"
      | _, _ =>
        match findValArray addr ctx.contract.valArrays 0 with
        | some (k, _, _, l, ch, el, c) =>
          let i := c.toNat / el
          if 0 < ch ∧ 0 < el ∧ el % 4 = 0 ∧ c.toNat + 4 * width ≤ el * (i + 1) then do
            entail s.facts (Lin.sub (Lin.var l) (Lin.const ((i + 1) * ch)))
            let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + ctx.contract.regions.length + k
            withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
          else refuse badSize
        | none =>
          match findRegion addr ctx.contract.regions 0 with
          | some (.region k off) =>
            match Lin.isConst off, ctx.contract.regions[k]? with
            | some c, some (_, l) =>
              if 0 ≤ c ∧ c % 4 = 0 then do
                entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
                let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + k
                withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
              else refuse badSize
            | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
          | _ => refuse s!"{bytes} bytes that are of no run of words given to read"

/-- Scalar 4-byte or 8-byte load backed by `symLoadWords` and `Known.termVal`:
yields `r0` (for 4 bytes) or `r0 + 2^32 * r1` (for 8 bytes) uniformly across fixed buffers,
in-out word buffers (before and after partial writes), `frameW` stack slots, and value arrays. -/
def symLoadWordScalar (ctx : Ctx) (s : Sym) (addr : Row) (size : Nat) : V (EV × Sym) := do
  if size = 4 then
    let (ids, s1) ← symLoadWords ctx s addr 1
    match ids with
    | [id0] =>
      let (r0, s2) := valOfTerm s1 id0
      pure (.lin r0, s2)
    | _ => refuse "four bytes did not yield one word"
  else if size = 8 then
    let (ids, s1) ← symLoadWords ctx s addr 2
    match ids with
    | [id0, id1] =>
      let (r0, s2) := valOfTerm s1 id0
      let (r1, s3) := valOfTerm s2 id1
      pure (.lin (Lin.add r0 (Lin.scale W32i r1)), s3)
    | _ => refuse "eight bytes did not yield two words"
  else refuse "a read of a word-backed run must be four or eight bytes"

/-- Instantiate a `FrameRun`'s element definition call at byte index `idx`. -/
def FrameRun.callAt (fr : FrameRun) (idx : Row) : SCall :=
  ⟨fr.f, fr.args.map fun a => a.getD (.lin idx)⟩

/-- Split a linear combination `x` into `(q, r)` with `ev ρ x = m * ev ρ q + ev ρ r`, pulling out
every term whose coefficient is divisible by `m` (plus `constant / m`). -/
def Lin.splitMod (x : Row) (m : Int) : Row × Row :=
  (⟨Lin.strip (x.coeff.map fun c => if c % m == 0 then c / m else 0), x.constant / m⟩,
   ⟨Lin.strip (x.coeff.map fun c => if c % m == 0 then 0 else c), x.constant % m⟩)

/-- Pick the `FrameRun` covering entry-relative span `[off, off + size)` with compatible element width
(`elemBytes = 1` for byte runs, or `elemBytes = size` for strided element runs via `Lin.splitMod`). -/
def pickFrameRun (facts : List Row) (off : Row) (size : Nat) (runs : List FrameRun) : Option FrameRun :=
  let compat (fr : FrameRun) : Bool := fr.elemBytes == 1 || fr.elemBytes == size
  let inLo (fr : FrameRun) : Bool :=
    let rel := Lin.sub off (Lin.const fr.off)
    if fr.elemBytes == 1 then plain facts rel
    else
      let (q, rem) := Lin.splitMod rel (fr.elemBytes : Int)
      rem.constant == 0 && rem.coeff.all (· == 0) && plain facts q
  let inHi (fr : FrameRun) : Bool :=
    if fr.elemBytes == 1 then
      plain facts (Lin.sub (Lin.const (fr.off + (fr.byteLen : Int) - (size : Int))) off)
    else
      let rel := Lin.sub off (Lin.const fr.off)
      let (q, rem) := Lin.splitMod rel (fr.elemBytes : Int)
      rem.constant == 0 && rem.coeff.all (· == 0) &&
      plain facts (Lin.sub (Lin.const ((fr.len : Int) - 1)) q)
  match runs.find? fun fr => compat fr && decide (size ≤ fr.byteLen) && inLo fr && inHi fr with
  | some fr => some fr
  | none =>
    match runs.find? fun fr => compat fr && inLo fr with
    | some fr => some fr
    | none => runs.find? compat

/-- True when some retained `FrameRun` covers the constant frame span `[c, c + size)` with compatible width. -/
def coversFrameRun (s : Sym) (c : Int) (size : Nat) : Bool :=
  s.frameRuns.any fun fr =>
    (fr.elemBytes == 1 || (fr.elemBytes == size && (c - fr.off) % (fr.elemBytes : Int) == 0)) &&
    decide (fr.off ≤ c) && decide (c + (size : Int) ≤ fr.off + (fr.byteLen : Int))

/-- The value of a use of a definition, where the verifier holds one. -/
def knownValue : List SFact → SCall → Option Row
  | [], _ => none
  | .value c' v :: more, c => if c' == c then some v else knownValue more c
  | .same _ _ :: more, c => knownValue more c
  | .neq _ :: more, c => knownValue more c
  | .definedNat _ _ :: more, c => knownValue more c

/-- Linear lower/upper bounds added when holding a fresh non-negative symbol `v` with optional strict upper bound `hi`. -/
def holdBds (v : Nat) : Option Nat → List Row
  | some (n + 1) => [Lin.var v, Lin.sub (Lin.const n) (Lin.var v)]
  | _ => [Lin.var v]

/-- Reuse a known held row for `c`, or allocate a fresh non-negative (and `< n`-bounded if `hi = some n`)
row and record `SFact.value c (Lin.var v)`. Shared by frame-run loads and `t hold`. -/
def holdCallRow (s : Sym) (c : SCall) (hi : Option Nat) : Row × Sym :=
  match knownValue s.spec c with
  | some rv =>
    let bds := match hi with
      | some (n + 1) => [rv, Lin.sub (Lin.const n) rv]
      | _ => []
    (rv, { s with facts := bds ++ s.facts })
  | none =>
    let v := s.nvars
    (Lin.var v,
      { s with
        nvars := v + 1,
        facts := holdBds v hi ++ s.facts,
        spec := SFact.value c (Lin.var v) :: s.spec })

def holdFrameRunBytes (fr : FrameRun) (idx : Row) (s : Sym) : Nat → Row × Sym
  | 0 => (Lin.const 0, s)
  | 1 => holdCallRow s (fr.callAt idx) (some 256)
  | n + 1 =>
    let (rv, s1) := holdCallRow s (fr.callAt idx) (some 256)
    let (hi, s2) := holdFrameRunBytes fr (Lin.add idx (Lin.const 1)) s1 n
    (Lin.add rv (Lin.scale 256 hi), s2)

def symLoadFrameRun (s : Sym) (addr : Row) (size : Nat) : V (EV × Sym) :=
  if !(size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8) then
    refuse "a read of the frame that is not one, two, four or eight bytes"
  else
    let off := Lin.sub addr (Lin.var RSP)
    match pickFrameRun s.facts off size s.frameRuns with
    | none => refuse "a read of the frame where nothing was written"
    | some fr => do
      let rel := Lin.sub off (Lin.const fr.off)
      let hi := Lin.sub (Lin.const (fr.off + (fr.byteLen : Int) - (size : Int))) off
      entail s.facts rel
      entail s.facts hi
      if fr.elemBytes == 1 then
        let (rv, s') := holdFrameRunBytes fr rel s size
        let bfacts :=
          if size == 1 then
            match Lin.isConst rel with
            | some oc => fr.bounds.filterMap fun (bo, bd) =>
                if (bo : Int) == oc then some (Lin.sub (Lin.const ((bd : Int) - 1)) rv) else none
            | none => []
          else []
        pure (.lin rv, { s' with facts := bfacts ++ rel :: hi :: s'.facts })
      else if fr.elemBytes == size then
        let (q, rem) := Lin.splitMod rel (fr.elemBytes : Int)
        if Lin.isConst rem == some 0 then
          let (rv, s') := holdCallRow s (fr.callAt q) (some (256 ^ size))
          let bfacts := match Lin.isConst rel with
            | some oc => fr.bounds.filterMap fun (bo, bd) =>
                if (bo : Int) == oc then some (Lin.sub (Lin.const ((bd : Int) - 1)) rv) else none
            | none => []
          pure (.lin rv, { s' with facts := bfacts ++ rel :: hi :: s'.facts })
        else refuse "an unaligned read of a strided frame run"
      else refuse "a read of a strided frame run with a mismatched element width"

/-- Eight bytes of a run of a fixed count given to read, at a place that is a number: one number, the
lowest byte first. One unknown stands for one place of one run. It is a number below 2^64, and below what
the contract says of the number at that place (`mbounds`: the caller has seen to it). Four-byte loads
(and value-array loads) delegate uniformly to `symLoadWordScalar`. -/
def symLoadFixed (ctx : Ctx) (s : Sym) (addr : Row) (size : Nat) : V (EV × Sym) :=
  match findOut addr ctx.contract.fixeds 0 with
  | some (.out j off) =>
    if size = 4 then symLoadWordScalar ctx s addr 4
    else
      match Lin.isConst off, ctx.contract.fixeds[j]? with
      | some c, some (name, _, count) =>
        if size = 8 ∧ 0 ≤ c ∧ c + 8 ≤ count then
          match knownLoad j c.toNat s.known with
          | some v => pure (.lin (Lin.var v), s)
          | none =>
            pure (.lin (Lin.var s.nvars),
              { s with nvars := s.nvars + 1, known := .load s.nvars j c.toNat :: s.known,
                       facts := ranged s.nvars ++
                         (ctx.contract.mbounds.filterMap fun (x, o, b) =>
                           if x == name ∧ o = c.toNat then some (Lin.sub (Lin.const ((b : Int) - 1)) (Lin.var s.nvars)) else none) ++ s.facts })
        else refuse "a read of a run of a fixed count that is not eight bytes within it: not here yet"
      | _, _ => refuse "a read of a run of a fixed count at a place that is no number: not here yet"
  | _ =>
    if (size = 4 ∨ size = 8) ∧ (findValArray addr ctx.contract.valArrays 0).isSome then symLoadWordScalar ctx s addr size
    else if (size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8) ∧ !s.frameRuns.isEmpty then symLoadFrameRun s addr size
    else refuse "a read that is neither of the frame nor of a run given"

/-- Entry upper-bound facts declared via `rbelow` on a fixed-size read-only byte region (`bytesConst`)
when loaded at a constant offset with matching width. -/
def regBoundFacts (ctx : Ctx) (r : Nat) (o v : Row) (size : Nat) : List Row :=
  match Lin.isConst o, ctx.contract.regions[r]? with
  | some oc, some (baseReg, .const cnt) =>
    if 0 ≤ oc ∧ oc + (size : Int) ≤ (cnt : Int) then
      match ctx.contract.bytesConsts.find? (fun p => p.2.1 == baseReg && p.2.2 == cnt) with
      | some (name, _, _) =>
        ctx.contract.regBounds.filterMap fun (x, bo, sz, bd) =>
          if x == name && bo == oc.toNat && sz == size then
            some (Lin.sub (Lin.const ((bd : Int) - 1)) v)
          else none
      | none => []
    else []
  | _, _ => []

def symLoadFrameMut (ctx : Ctx) (s : Sym) (c : Int) (size : Nat) : Option (V (EV × Sym)) :=
  if size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 then
    match s.muts.find? (fun e => match e.1 with | .frame cw n => decide (cw ≤ c) && decide (c + (size : Int) ≤ cw + (n : Int)) | .out _ => false) with
    | some (.frame cw _, mv, _) => some (do
        let (v, s1) ← readMutBytes ctx s mv (Lin.const (c - cw)) size
        pure (.lin v, s1))
    | _ => none
  else none

def symLoad (ctx : Ctx) (s : Sym) (addr : Row) (size : Nat) : V (EV × Sym) :=
  match locate ctx addr with
  | some (.frame c) =>
    if size = 8 ∧ inFrame ctx s c = true then
      if coversFrameRun s c 8 then
        symLoadFrameRun s addr 8
      else
      match s.frame.lookup c with
      | some v => pure (.lin v, s)
      | none =>
        if (frameWIds s.frameW c 2 0).isSome then symLoadWordScalar ctx s addr 8
        else match symLoadFrameMut ctx s c 8 with
          | some act => act
          | none => refuse "a read of the frame where nothing was written"
    else if size = 4 then
      if (frameWIds s.frameW c 1 0).isSome then symLoadWordScalar ctx s addr 4
      else if coversFrameRun s c 4 then symLoadFrameRun s addr 4
      else match symLoadFrameMut ctx s c 4 with
        | some act => act
        | none => symLoadWordScalar ctx s addr 4
    else if size = 1 ∧ inFrameB ctx s c = true then
      match s.frameB.lookup c with
      | some v => pure (.lin v, s)
      | none =>
        if coversFrameRun s c 1 then symLoadFrameRun s addr 1
        else match symLoadFrameMut ctx s c 1 with
          | some act => act
          | none => refuse "a read of the frame where nothing was written"
    else if (size = 2 ∨ size = 4 ∨ size = 8) ∧ coversFrameRun s c size then
      symLoadFrameRun s addr size
    else match symLoadFrameMut ctx s c size with
      | some act => act
      | none => refuse "a read of the frame that is not eight bytes of the frame in use"
  | some (.region r o) =>
    if size = 1 then do
      let (v, s) ← readByte ctx s r o
      let bf := regBoundFacts ctx r o v 1
      pure (.lin v, { s with facts := bf ++ s.facts })
    else if size = 2 ∨ size = 4 ∨ size = 8 then do
      let (v, s) ← readBytes ctx s r o size
      let bf := regBoundFacts ctx r o v size
      pure (.lin v, { s with facts := bf ++ s.facts })
    else refuse "a read of a run of bytes that is not one, two, four or eight bytes: not here yet"
  | some (.out w o) =>
    if mutRun ctx w then
      match s.muts.lookup (.out w), ctx.contract.outs[w]? with
      | some (mv, _), some (_, _, n) =>
        if size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 then do
          entail s.facts o
          entail s.facts (Lin.sub (Lin.const ((n : Int) - (size : Int))) o)
          let s0 := { s with facts := o :: Lin.sub (Lin.const ((n : Int) - (size : Int))) o :: s.facts }
          let (v, s1) ← readMutBytes ctx s0 mv o size
          pure (.lin v, s1)
        else refuse "a read of a mutable byte run must be one, two, four or eight bytes"
      | _, _ => refuse "a mutable byte run is not available at this point"
    else if size = 4 ∨ size = 8 then symLoadWordScalar ctx s addr size
    else refuse "a read of a run given only to write"
  | some (.data c) =>
    -- the file's read-only data: the bytes are the file's, so what is read is a plain number
    if (size = 1 ∨ size = 4 ∨ size = 8) ∧ 0 ≤ c ∧ c + size ≤ ctx.data.length then
      pure (.lin (Lin.const (dataWord ctx.data c.toNat size)), s)
    else refuse "a read of the file's read-only data that is not one, four or eight bytes within it"
  | none => symLoadFixed ctx s addr size

/-- Fast non-negative upper bound on `dot cs (fun k => ρ (i + k))` when every non-zero coefficient is
positive and each variable is seen at once from `facts` or `Known.word32` to lie in `[0, u]`. -/
def rowUpperAux (facts : List Row) (known : List Known) : List Int → Nat → Option Int
  | [], _ => some 0
  | c :: cs, i =>
    if c == 0 then rowUpperAux facts known cs (i + 1)
    else if c < 0 then none
    else
      let ub : Option Int :=
        if plain facts (Lin.var i) then
          match boundOf facts (Lin.var i) with
          | some u => some u
          | none => if inWord32 i known then some (W32i - 1) else none
        else if inWord32 i known then some (W32i - 1)
        else none
      match ub, rowUpperAux facts known cs (i + 1) with
      | some u, some rest => some (c * u + rest)
      | _, _ => none

/-- Fast proof that `0 ≤ ev ρ r ≤ u` directly from variable bounds in `facts` or `known` (e.g. packed bytes
`b0 + 256*b1 + ...` from a multi-byte load or shift-add, or `Known.word32` words). -/
def rowUpper (facts : List Row) (known : List Known) (r : Row) : Option Int :=
  if r.constant < 0 then none
  else (rowUpperAux facts known r.coeff 0).map (r.constant + ·)

/-- Exact Euclidean split `x = m * q + r` with `0 ≤ r < m` proved immediately from `facts`/`known` without
introducing division variables (extracts individual bytes/words from multi-byte loads and shift-adds). -/
def symSplit (facts : List Row) (known : List Known) (x : Row) (m : Int) : Option (Row × Row) :=
  let (q, r) := Lin.splitMod x m
  match rowUpper facts known r with
  | some u => if u < m then some (q, r) else none
  | none => none

/-- True when `cs` equals `target` at index `i` and `0` everywhere else (zero-allocation fast scan). -/
def isSingleCoeff (target : Int) (i : Nat) : List Int → Nat → Bool
  | [], _ => false
  | c :: rest, j =>
    if j == i then c == target && rest.all (· == 0)
    else c == 0 && isSingleCoeff target i rest (j + 1)

/-- Tightest single-variable upper bound `ρ i ≤ u` read directly from unit facts `u - v_i ≥ 0` in `facts`. -/
def varUpper (facts : List Row) (i : Nat) : Option Int :=
  facts.foldl (fun best f =>
    if isSingleCoeff (-1) i f.coeff 0 then
      match best with | none => some f.constant | some b => some (min b f.constant)
    else best) none

/-- Tightest single-variable lower bound `l ≤ ρ i` read directly from unit facts `v_i - l ≥ 0` in `facts`. -/
def varLower (facts : List Row) (i : Nat) : Option Int :=
  facts.foldl (fun best f =>
    if isSingleCoeff (1 : Int) i f.coeff 0 then
      match best with | none => some (-f.constant) | some b => some (max b (-f.constant))
    else best) none

/-- True when `rowUpperBound` can improve on `plain`: `r` has a coefficient outside `{0, 1}` or at least two non-zero terms. -/
def rowNeedsInterval (cs : List Int) (seenUnit : Bool) : Bool :=
  match cs with
  | [] => false
  | c :: rest =>
    if c == 0 then rowNeedsInterval rest seenUnit
    else if c == 1 then if seenUnit then true else rowNeedsInterval rest true
    else true

/-- Interval upper bound on `dot cs (fun k => ρ (i + k))` from single-variable bounds in `facts`. -/
def rowUpperBoundAux (facts : List Row) : List Int → Nat → Option Int
  | [], _ => some 0
  | c :: cs, i =>
    if c == 0 then rowUpperBoundAux facts cs (i + 1)
    else if c > 0 then
      match varUpper facts i, rowUpperBoundAux facts cs (i + 1) with
      | some u, some rest => some (c * u + rest)
      | _, _ => none
    else
      match varLower facts i, rowUpperBoundAux facts cs (i + 1) with
      | some l, some rest => some (c * l + rest)
      | _, _ => none

/-- Sound upper bound on `ev ρ r` deduced from single-variable bounds in `facts` (handles affine
combinations such as byte rotations `2 * (y & 127) + (y >> 7) ≤ 255` and packed words). -/
def rowUpperBound (facts : List Row) (r : Row) : Option Int :=
  (rowUpperBoundAux facts r.coeff 0).map (r.constant + ·)

/-- True when `ev ρ r ≤ hi` follows immediately from a single `plain` fact or from `rowUpperBound`. -/
def rowBoundedBy (facts : List Row) (r : Row) (hi : Int) : Bool :=
  plain facts (Lin.sub (Lin.const hi) r) ||
  (rowNeedsInterval r.coeff false &&
    match rowUpperBound facts r with
    | some u => decide (u ≤ hi)
    | none => false)

/-- The remainder of a number by a divisor above zero: worked out where every multiple in the number is a
multiple of the divisor (so where the number is one of the table's); the number itself where it is seen at
once to be below the divisor; exact split where the non-multiple remainder is seen below the divisor;
and else by the one division of it the state knows of. -/
def symLow (s : Sym) (x : Row) (m : Int) : Row × Sym :=
  if x.coeff.all (fun c => c % m == 0) then (Lin.const (x.constant % m), s)
  else if m == W32i && isWord32Row s x then (x, s)
  else if rowBoundedBy s.facts x (m - 1) then (x, s)
  else match symSplit s.facts s.known x m with
    | some (_, r) => (r, s)
    | none => ((symDivide s x m).2.1, (symDivide s x m).2.2)

/-- The quotient likewise. -/
def symQuot (s : Sym) (x : Row) (m : Int) : Row × Sym :=
  if x.coeff.all (fun c => c % m == 0) then (⟨Lin.strip (x.coeff.map (· / m)), x.constant / m⟩, s)
  else match symSplit s.facts s.known x m with
    | some (q, _) => (q, s)
    | none => ((symDivide s x m).1, (symDivide s x m).2.2)

/-- The unknown the state knows as the two numbers' bits put together (in either order). -/
def knownOr (x y : Row) : List Known → Option Nat
  | [] => none
  | .or v x' y' :: more => if (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) then some v else knownOr x y more
  | _ :: more => knownOr x y more

/-- The unknown the state knows as the bitwise AND of two non-negative values (in either order). -/
def knownAnd (x y : Row) : List Known → Option Nat
  | [] => none
  | .and v x' y' :: more => if (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) then some v else knownAnd x y more
  | _ :: more => knownAnd x y more

/-- Two rows are plainly equal in `facts` (syntactically identical, or both `a - b ≥ 0` and `b - a ≥ 0` plain). -/
def plainEq (facts : List Row) (a b : Row) : Bool :=
  Lin.same a b || (plain facts (Lin.sub a b) && plain facts (Lin.sub b a))

/-- The unknown the state knows as the bitwise XOR of two non-negative values (in either order,
modulo plain equalities in `facts`). -/
def knownXorEq (facts : List Row) (x y : Row) : List Known → Option Nat
  | [] => none
  | .xor v x' y' :: more =>
    if (plainEq facts x' x && plainEq facts y' y) || (plainEq facts x' y && plainEq facts y' x) then some v
    else knownXorEq facts x y more
  | _ :: more => knownXorEq facts x y more

/-- The unknown the state knows as the bitwise XOR of two non-negative values (in either order). -/
def knownXor (x y : Row) : List Known → Option Nat
  | [] => none
  | .xor v x' y' :: more => if (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) then some v else knownXor x y more
  | _ :: more => knownXor x y more

/-- If `r` is a single unknown `v` with `Known.xor v a b` in `known`, return `(a, b)`. -/
def knownXorParts (r : Row) (known : List Known) : Option (Row × Row) :=
  if r.constant == 0 then
    match varIdx r.coeff 0 with
    | some v => known.findSome? fun
      | .xor v' a b => if v' == v then some (a, b) else none
      | _ => none
    | none => none
  else none

/-- The tightest upper bound available to `rowBoundedBy`, read once rather than once per width. -/
def bitCeiling (facts : List Row) (r : Row) : Option Int :=
  match Lin.isConst r with
  | some c => some c
  | none =>
    let direct := boundOf facts r
    if rowNeedsInterval r.coeff false then least (direct.toList ++ (rowUpperBound facts r).toList)
    else direct

/-- The least positive width covering both operands. `ranged` already gives 64 bits. -/
def commonWidth (facts : List Row) (x y : Row) : Option Nat :=
  match bitCeiling facts x, bitCeiling facts y with
  | some a, some b =>
    let k := (max a b).toNat.log2 + 1
    if k < 64 then some k else none
  | _, _ => none

/-- AND, OR and XOR set no bit above those of their operands. -/
def bitWidthBound (facts : List Row) (x y : Row) (v : Nat) : List Row :=
  match commonWidth facts x y with
  | some k => [Lin.sub (Lin.const (2 ^ k - 1)) (Lin.var v)]
  | none => []

/-- True when `0 ≤ x ≤ 1` is plainly in `facts`. -/
def isBit (facts : List Row) (x : Row) : Bool :=
  plain facts x && plain facts (Lin.sub (Lin.const 1) x)

/-- Pure non-splitting bitwise XOR of two 0/1 rows (exact `{0,1}²` convex hull), caching via `Known.xor`. -/
def symXorBitKnown (s : Sym) (x y : Row) : Row × Sym :=
  if Lin.isConst y = some 0 then (x, s)
  else if Lin.isConst x = some 0 then (y, s)
  else if Lin.isConst y = some 1 then (Lin.sub (Lin.const 1) x, s)
  else if Lin.isConst x = some 1 then (Lin.sub (Lin.const 1) y, s)
  else if Lin.same x y then (Lin.const 0, s)
  else
    match knownXor x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      (rv,
        { s with
          nvars := v + 1,
          known := .xor v x y :: s.known,
          facts := ranged v ++ [Lin.sub (Lin.const 1) rv,
                                Lin.sub rv (Lin.sub x y), Lin.sub rv (Lin.sub y x),
                                Lin.sub (Lin.add x y) rv,
                                Lin.sub (Lin.sub (Lin.const 2) (Lin.add x y)) rv] ++ s.facts })

/-- Constant folding helper for `symXorKnown`. -/
def xorConstFold (facts : List Row) (x y : Row) : Option Row :=
  match constOf facts x, constOf facts y with
  | some cx, some cy =>
    if 0 ≤ cx ∧ 0 ≤ cy then some (Lin.const (((cx.toNat ^^^ cy.toNat) % M64 : Nat) : Int)) else none
  | _, _ => none

/-- One-sided self-cancellation helper: if `x` is a known XOR `(a ^ b)`, cancel matching `y`. -/
def xorCancelOne (s : Sym) (x y : Row) : Option Row :=
  match knownXorParts x s.known with
  | some (a, b) =>
    if plainEq s.facts b y && plain s.facts (Lin.sub (Lin.const (M64 - 1)) a) then some a
    else if plainEq s.facts a y && plain s.facts (Lin.sub (Lin.const (M64 - 1)) b) then some b
    else none
  | none => none

/-- Symmetric self-cancellation helper `(a ^ b) ^ b = a` for `symXorKnown`: tries decomposing `x`
against `y`, and if that does not match, falls through to decomposing `y` against `x`. -/
def xorCancel (s : Sym) (x y : Row) : Option Row :=
  match xorCancelOne s x y with
  | some r => some r
  | none => xorCancelOne s y x

/-- Remove one element syntactically equal (`Lin.same`) to `r` from `l` if present. -/
def eraseSame (r : Row) : List Row → Option (List Row)
  | [] => none
  | a :: more =>
    if Lin.same a r then some more
    else (eraseSame r more).map (a :: ·)

/-- Insert `r` into an XOR bag modulo `Lin.same`, dropping `0` and cancelling duplicate pairs. -/
def xorInsert (r : Row) (acc : List Row) : List Row :=
  if Lin.isConst r == some 0 then acc
  else match eraseSame r acc with
    | some acc' => acc'
    | none => r :: acc

/-- Lookup `Known.xor v a b` in a pre-filtered list of `(v, a, b)` triples. -/
def xorLookup (xors : List (Nat × Row × Row)) (v : Nat) : Option (Row × Row) :=
  xors.findSome? fun (v', a, b) => if v' == v then some (a, b) else none

/-- If `r` is a plain single variable `Lin.var v`, return `some v`. -/
def rowVarIdx (r : Row) : Option Nat :=
  if r.constant == 0 then varIdx r.coeff 0 else none

/-- Pick the largest variable `v` in `bag` that is defined as `Known.xor v a b` in `xors`. -/
def xorPickMax (xors : List (Nat × Row × Row)) (bag : List Row) : Option (Nat × Row × Row) :=
  bag.foldl (fun best r =>
    match rowVarIdx r with
    | some v =>
      match xorLookup xors v with
      | some (a, b) =>
        match best with
        | some (v0, _, _) => if v > v0 then some (v, a, b) else best
        | none => some (v, a, b)
      | none => best
    | none => best) none

/-- Perform up to `fuel` highest-var-first XOR expansions, stopping as soon as `bag` has `≤ 1` element.
Confluent modulo AC + self-cancellation on any DAG in topological order (`v > vars(a), vars(b)`),
cancelling at the highest common subexpression without descending into shared subtrees. -/
def xorReduce (xors : List (Nat × Row × Row)) : Nat → List Row → List Row
  | 0, bag => bag
  | _, [] => []
  | _, [r] => [r]
  | fuel + 1, bag =>
    if bag.length > 3 * (fuel + 1) + 1 then bag
    else match xorPickMax xors bag with
      | none => bag
      | some (v, a, b) =>
        match eraseSame (Lin.var v) bag with
        | some bag' => xorReduce xors fuel (xorInsert b (xorInsert a bag'))
        | none => bag

/-- Find an existing `Known.xor v _ _` in `xors` such that `[Lin.var v, x, y]` reduces to `[]`. -/
def knownXorFlatLoop (xors : List (Nat × Row × Row)) (x y : Row) : List (Nat × Row × Row) → Option Nat
  | [] => none
  | (v, _, _) :: more =>
    if (xorReduce xors 12 (xorInsert y (xorInsert x [Lin.var v]))).isEmpty then some v
    else knownXorFlatLoop xors x y more

/-- Extract all `Known.xor v a b` entries from `known` once per `knownXorFlat` call. -/
def knownXors (known : List Known) : List (Nat × Row × Row) :=
  known.filterMap fun
    | .xor v a b => some (v, a, b)
    | _ => none

/-- Flat associative/commutative/self-cancelling XOR lookup (`((a^b)^c)^d = a^(b^(c^d))`,
`((a^b)^c)^b = a^c`, `((a^b)^c)^(c^(b^a)) = 0`) at arbitrary DAG depth via highest-var-first
confluent reduction (zero Simplex calls). Fast-skips when neither operand is a known XOR. -/
def knownXorFlat (s : Sym) (x y : Row) : Option Row :=
  let xors := knownXors s.known
  if (rowVarIdx x |>.bind (xorLookup xors)).isNone && (rowVarIdx y |>.bind (xorLookup xors)).isNone then none
  else
    match xorReduce xors 12 (xorInsert y (xorInsert x [])) with
    | [] => some (Lin.const 0)
    | [r] => some r
    | _ => (knownXorFlatLoop xors x y xors).map Lin.var

/-- Pure non-splitting bitwise XOR of two non-negative rows `< 2^64`, caching via `Known.xor`
with identity (`x ^ 0 = x`, `x ^ x = 0`, modulo plain facts), constant folding, self-cancellation
(`(a ^ b) ^ b = a`), flat associative/commutative/multi-cancelling XOR matching, exact `{0,1}²`
hull on 1-bit values, and the inequalities `|x-y| ≤ x XOR y ≤ x+y`. -/
def symXorKnown (s : Sym) (x y : Row) : Row × Sym :=
  if plainEq s.facts x y then (Lin.const 0, s)
  else if Lin.isConst y = some 0 || constOf s.facts y = some 0 then (x, s)
  else if Lin.isConst x = some 0 || constOf s.facts x = some 0 then (y, s)
  else
    match xorConstFold s.facts x y with
    | some r => (r, s)
    | none =>
      match xorCancel s x y with
      | some r => (r, s)
      | none =>
        if isBit s.facts x && isBit s.facts y then
          symXorBitKnown s x y
        else
          match knownXorEq s.facts x y s.known with
          | some v => (Lin.var v, s)
          | none =>
            match knownXorFlat s x y with
            | some r => (r, s)
            | none =>
              let v := s.nvars
              let rv := Lin.var v
              (rv,
                { s with
                  nvars := v + 1,
                  known := .xor v x y :: s.known,
                  facts := ranged v ++ [Lin.sub (Lin.add x y) rv, Lin.sub (Lin.add rv x) y,
                    Lin.sub (Lin.add rv y) x] ++ bitWidthBound s.facts x y v ++ s.facts })

def knownMul64Eq (facts : List Row) (x y : Row) : List Known → Option Nat
  | [] => none
  | .mul64 v x' y' :: more =>
    if (plainEq facts x' x && plainEq facts y' y) || (plainEq facts x' y && plainEq facts y' x) then some v
    else knownMul64Eq facts x y more
  | _ :: more => knownMul64Eq facts x y more

/-- A known multiplier scales a row. Take its low 64 bits, just as for
addition. Only a product of two variables needs a separate term. -/
def symMul64Known (s : Sym) (x y : Row) : Row × Sym :=
  match constOf s.facts x, constOf s.facts y with
  | some a, some b => (Lin.const (a * b % (M64 : Int)), s)
  | some a, none => symLow s (Lin.scale a y) M64
  | none, some b => symLow s (Lin.scale b x) M64
  | none, none =>
    match knownMul64Eq s.facts x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      (Lin.var v, { s with nvars := v + 1, known := .mul64 v x y :: s.known, facts := ranged v ++ s.facts })

/-- Symbolic 64-bit wrapping multiply (`mul64(x, y)`). -/
def symMul64 (s : Sym) (x y : Row) : V (EV × Sym) := do
  entail s.facts x
  entail s.facts y
  let (rv, s') := symMul64Known s x y
  pure (.lin rv, s')

/-- Pure non-splitting bitwise AND of two 0/1 rows, caching via `Known.and`. -/
def symAndBitKnown (s : Sym) (x y : Row) : Row × Sym :=
  if Lin.isConst y = some 1 then (x, s)
  else if Lin.isConst x = some 1 then (y, s)
  else if Lin.isConst y = some 0 || Lin.isConst x = some 0 then (Lin.const 0, s)
  else
    match knownAnd x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      (rv,
        { s with
          nvars := v + 1,
          known := .and v x y :: s.known,
          facts := ranged v ++ [Lin.sub (Lin.const 1) rv, Lin.sub x rv, Lin.sub y rv,
                                Lin.sub (Lin.add rv (Lin.const 1)) (Lin.add x y)] ++ s.facts })

/-- Pure non-splitting bitwise OR of two 0/1 rows, caching via `Known.or`. -/
def symOrBitKnown (s : Sym) (x y : Row) : Row × Sym :=
  if Lin.isConst y = some 0 then (x, s)
  else if Lin.isConst x = some 0 then (y, s)
  else if Lin.isConst y = some 1 || Lin.isConst x = some 1 then (Lin.const 1, s)
  else
    match knownOr x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      (rv,
        { s with
          nvars := v + 1,
          known := .or v x y :: s.known,
          facts := ranged v ++ [Lin.sub rv x, Lin.sub rv y,
                                Lin.sub (Lin.const 1) rv, Lin.sub (Lin.add x y) rv] ++ s.facts })

/-- A bitwise OR is at least each operand and at most their sum. -/
def symOrKnown (s : Sym) (x y : Row) : V (EV × Sym) :=
  match knownOr x y s.known with
  | some v => pure (.lin (Lin.var v), s)
  | none =>
    let v := Lin.var s.nvars
    pure (.lin v,
      { s with nvars := s.nvars + 1, known := .or s.nvars x y :: s.known,
               facts := ranged s.nvars ++ [Lin.sub v x, Lin.sub v y, Lin.sub (Lin.add x y) v] ++
                        bitWidthBound s.facts x y s.nvars ++ s.facts })

/-- The least of 8, 16 and 32 for which the facts say at once that the number lies from 0 to below 2 to that
power. -/
def smallBits (facts : List Row) (x : Row) : Option Nat :=
  [8, 16, 32].find? fun (j : Nat) => plain facts x && plain facts (Lin.sub (Lin.const (2 ^ j - 1)) x)

/-- The bits of a number below 2^j and of a number `k` of the table that is 2^j or more, put together: `k`'s
bits from bit j on are added to what the first number's bits and `k`'s lower bits make. Where `k` has no
lower bit that is the first number itself, and the whole is a row; else it is the unknown that stands for
that pair, and a number of the table more. (So a number that packs a small one into its low bits, as
`flags | 0x40020100` does, is known by its parts.) -/
def symOrSmall (s : Sym) (x : Row) (k : Int) (j : Nat) : V (EV × Sym) :=
  if k % 2 ^ j = 0 then pure (.lin (Lin.add x (Lin.const k)), s)
  else do
    let (u, s) ← symOrKnown s x (Lin.const (k % 2 ^ j))
    match u with
    | .lin ur => pure (.lin (Lin.add ur (Lin.const (k - k % 2 ^ j))), s)
    | _ => refuse "two numbers' bits put together are no number"

/-- Where the first number is seen at once to lie below 2^j (j: 8, 16 or 32) and the second is a number `k` of
the table that is 2^j or more: `k` and j. -/
def orParts (facts : List Row) (x y : Row) : Option (Int × Nat) :=
  match constOf facts y, smallBits facts x with
  | some k, some j => if (2 : Int) ^ j ≤ k then some (k, j) else none
  | _, _ => none

/-- Detect disjoint bit-fields for `x | y`: `y` has an upper bound `0 ≤ u < 2^j` (`1 ≤ j ≤ 63`)
while `x` is a multiple of `2^j`, so `x | y = x + y` holds identically without overflow.
When `u = 0` (`y` is provably `0`), require `x` to have a non-constant shifted term (`!x.coeff.isEmpty`)
so bitwise OR of a zero-bounded variable with a small flag constant (like `flags | 2`) stays in `Known.or`. -/
def disjointOr (facts : List Row) (known : List Known) (x y : Row) : Option Nat :=
  match rowUpper facts known y with
  | none => none
  | some u =>
    if u < 0 || (u == 0 && x.coeff.isEmpty) then none
    else
      (List.range 63).findSome? fun k =>
        let j := k + 1
        let m : Int := (2 : Int) ^ j
        if u < m && x.constant % m == 0 && x.coeff.all (fun c => c % m == 0) then some j else none

/-- Two numbers' bits put together: where one of the two is the number zero, the other (zero adds no bit);
where the two bit-fields are disjoint (`disjointOr`), their exact sum; where one is seen at once to lie
below 2^j (j: 8, 16 or 32) and the other is a number of the table that is 2^j or more, by `symOrSmall`;
else the unknown that stands for the pair. -/
def orValue (s : Sym) (x y : Row) : V (EV × Sym) :=
  if Lin.isConst y = some 0 then pure (.lin x, s)
  else if Lin.isConst x = some 0 then pure (.lin y, s)
  else if (disjointOr s.facts s.known x y).isSome || (disjointOr s.facts s.known y x).isSome then
    pure (.lin (Lin.add x y), s)
  else
    match orParts s.facts x y with
    | some (k, j) => symOrSmall s x k j
    | none =>
      match orParts s.facts y x with
      | some (k, j) => symOrSmall s y k j
      | none => symOrKnown s x y

/-- Position of the low bit. Adding its value to the mask carries to the
position just above the first run of ones. Only a proposed split: the
verifier independently checks each field against the original bits. -/
def firstBit (m : Nat) := (m - (m &&& (m-1))).log2
def maskEnd (m : Nat) := firstBit (m + 2 ^ firstBit m)

def maskSpan (m : Int) : Option (Nat × Nat) :=
  if 0 < m ∧ m < 2^64 then
    let k := firstBit m.toNat
    let w := maskEnd m.toNat - k
    if 0 < w ∧ k+w ≤ 64 ∧ m = (((2^w-1)*2^k : Nat) : Int) then some (k,w) else none
  else none

/-- Is `ev ρ addr` provably a multiple of `al` (`al > 0`) from entry alignment preconditions (`c.aligns`)
and ABI stack alignment (`16` on AArch64, `8` on x86-64)? Every variable `i` with coefficient not divisible
by `al` must be an aligned entry register (`a0 % al = 0`) or `RSP` (`(if c.arm64 then 16 else 8) % al = 0`),
and `addr.constant % al = 0`. -/
def isAligned (c : Contract) (addr : Row) (al : Nat) : Bool :=
  decide (0 < al) && (addr.constant % (al : Int) == 0) &&
  (List.range addr.coeff.length).all fun i =>
    let ci := addr.coeff.getD i 0
    (ci % (al : Int) == 0) ||
    c.aligns.any (fun (x, a0) => decide (0 < a0) && (a0 % al == 0) && (c.regOf x == some i)) ||
    (i == RSP && (if c.arm64 then 16 else 8) % al == 0)

/-- Select one field. A known entry alignment may settle a low or high mask. -/
def extractField (oc : Option Contract) (s : Sym) (x : Row) (m : Int) : V (Row × Sym) :=
  if m == 0 then pure (Lin.const 0, s)
  else match maskSpan m with
  | some (0, w) =>
    if oc.any (fun c => isAligned c x (2 ^ w)) then pure (Lin.const 0, s)
    else
      let d := symLow s x ((2 : Int) ^ w)
      pure (d.1, d.2)
  | some (k, w) =>
    if k + w == 64 then
      if oc.any (fun c => isAligned c x (2 ^ k)) then pure (x, s)
      else
        let d := symQuot s x ((2 : Int) ^ k)
        pure (Lin.scale ((2 : Int) ^ k) d.1, d.2)
    else
      let d1 := symQuot s x ((2 : Int) ^ k)
      let d2 := symLow d1.2 d1.1 ((2 : Int) ^ w)
      pure (Lin.scale ((2 : Int) ^ k) d2.1, d2.2)
  | none =>
    refuse "expected one field of a 64-bit mask"

/-- Find a/d with the same low bits as x. A right shift uses a quotient.
A left shift scales a remainder; its discarded multiples must vanish
modulo m before we can use the original dividend. -/
def maskDividend (s : Sym) (x : Row) (m : Int) : Row × Int :=
  (s.known.findSome? fun
    | .div a d q =>
      if 0 < d ∧ x = Lin.var q then some (a,d) else
      let c := Lin.coeffOf x (q+1)
      if 0 < d ∧ c ≠ 0 ∧ x = Lin.scale c (Lin.var (q+1)) ∧ m ∣ c*d then some (Lin.scale c a,1)
      else none
    | _ => none).getD (x,1)

/-- An upper bound for x mod m. Dropping multiples of d*m from the
numerator leaves a bound if what remains is nonnegative. -/
def lowCeiling (s : Sym) (x : Row) (m : Int) : Row :=
  let (a,d) := maskDividend s x m
  let r := (Lin.splitMod a (d*m)).2
  if (rowUpper s.facts s.known r).isSome then r else x

/-- Each field of a bitwise OR is at most the sum of the two inputs
below its upper edge. Higher bytes cannot set the bit under test. -/
def unionFacts (s : Sym) (x v : Row) (m : Int) : List Row :=
  if m == 0 then [] else
  match s.known.findSome? fun
    | .or q a b => if x = Lin.var q then some (a,b) else none
    | _ => none
  with
  | none => []
  | some (a,b) =>
    let d := (2 : Int) ^ (m.toNat.log2 + 1)
    [Lin.sub (Lin.add (lowCeiling s a d) (lowCeiling s b d)) v]

def symAndField (oc : Option Contract) (s : Sym) (x : Row) (m : Int) : V (Row × Sym) := do
  let (v, t) ← extractField oc s x m
  pure (v, { t with facts := unionFacts t x v m ++ t.facts })

/-- Peel off one field at a time, from low to high. The masked parts add
without carries. No case split, new proof record or machine instruction. -/
def symAndFields (oc : Option Contract) (s : Sym) (x : Row) (m : Nat) : V (Row × Sym) :=
  let d := 2 ^ maskEnd m
  let lo := m % d
  if 0 < lo ∧ lo < m then
    -- Where the input already splits here, use its actual parts. A test
    -- of each byte's high bit then uses the byte, not the whole load.
    match symSplit s.facts s.known x d with
    | some (q,r) => do
      let (a, s₁) ← symAndField none s r lo
      let (b, s₂) ← symAndFields none s₁ q (m / d)
      pure (Lin.add a (Lin.scale d b), s₂)
    | none => do
      let (a, s₁) ← symAndField none s x lo
      let (b, s₂) ← symAndFields none s₁ x (m - lo)
      pure (Lin.add a b, s₂)
  else symAndField oc s x m
termination_by m
decreasing_by
  all_goals
    have h : 0 < m % 2^maskEnd m ∧ m % 2^maskEnd m < m := by assumption
    first | omega | exact Nat.div_lt_self (by omega) (Nat.lt_of_le_of_lt h.1 (Nat.mod_lt _ (Nat.two_pow_pos _)))

/-- The sum counts each common bit twice, OR once and XOR not at all.
Keep the term for word proofs. With a literal operand we can also give
arithmetic proofs the exact difference from the sum. -/
def maskOverlap (w : Int) (s : Sym) (r x : Row) (m : Int) : V (EV × Sym) := do
  let (both, t) ← symAndFields none s x (m.toNat % M64)
  let diff := Lin.sub (Lin.add r (Lin.scale w both)) (Lin.add x (Lin.const m))
  pure (.lin r, { t with facts := diff :: Lin.scale (-1) diff :: t.facts })

def withOverlap (w : Int) (before : Nat) (x y : Row) (v : EV) (t : Sym) : V (EV × Sym) :=
  if t.nvars = before then pure (v, t)
  else match v, Lin.isConst y, Lin.isConst x with
    | .lin r, some m, _ => maskOverlap w t r x m
    | .lin r, _, some m => maskOverlap w t r y m
    | _, _, _ => pure (v, t)

def symOr (s : Sym) (x y : Row) : V (EV × Sym) := do
  let (v, t) ← orValue s x y
  withOverlap 1 s.nvars x y v t

def xorValue (s : Sym) (x y : Row) : V (EV × Sym) :=
  let (r, t) := symXorKnown s x y
  withOverlap 2 s.nvars x y (.lin r) t

def symXor (s : Sym) (x y : Row) : V (EV × Sym) := do
  entail s.facts x
  entail s.facts y
  xorValue s x y

def symAndConst (oc : Option Contract) (s : Sym) (x : Row) (m : Int) : V (EV × Sym) :=
  if m < 0 ∨ m ≥ 2^64 then refuse "expected a 64-bit mask"
  else do
    let (r, next) ← symAndFields oc s x m.toNat
    pure (.lin r, next)

/-- Non-splitting bitwise AND of two non-negative 64-bit values:
when both are plainly `0/1` (`isBit`), emits the exact `{0,1}²` convex hull (`v ≤ 1`, `v ≤ x`, `v ≤ y`,
`x + y - 1 ≤ v`); otherwise proves `0 ≤ x` and `0 ≤ y` and introduces/reuses `Known.and v x y` with
`0 ≤ v < 2^64`, `v ≤ x`, `v ≤ y`, and `bitWidthBound` (never emitting `v ≤ 1` for non-bit inputs). -/
def symAndVar (s : Sym) (x y : Row) : V (EV × Sym) := do
  entail s.facts x
  entail s.facts y
  if isBit s.facts x && isBit s.facts y then
    let (rv, s') := symAndBitKnown s x y
    pure (.lin rv, s')
  else if Lin.same x y then
    pure (.lin x, s)
  else
    match knownAnd x y s.known with
    | some v => pure (.lin (Lin.var v), s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      pure (.lin rv,
        { s with
          nvars := v + 1,
          known := .and v x y :: s.known,
          facts := ranged v ++ [Lin.sub x rv, Lin.sub y rv] ++ bitWidthBound s.facts x y v ++ s.facts })

def symAnd (oc : Option Contract) (s : Sym) (x y : Row) : V (EV × Sym) :=
  match constOf s.facts x, constOf s.facts y with
  | some cx, some cy =>
    if 0 ≤ cx ∧ 0 ≤ cy then pure (.lin (Lin.const (((cx.toNat &&& cy.toNat) % M64 : Nat) : Int)), s)
    else symAndConst oc s x cy
  | _, some m => symAndConst oc s x m
  | some m, none => symAndConst oc s y m
  | none, none => symAndVar s x y

/-- Optional wrapping tag in a proof: consumes `.tag "wrap" _` when present (signaling exact modular
wraparound mod 2^64 on `add64` or `sub64`) unless the exact result is already plainly in range
(so a preceding constant/in-range `add`/`sub` never steals `t wrap` from a later instruction). -/
def takeWrapIf (skip : Bool) : V Bool := fun items =>
  if skip then .ok (false, items)
  else match items.line items.next with
  | some (.tag "wrap" _) => .ok (true, { items with next := items.next + 1 })
  | _ => .ok (false, items)

/-- Fast non-negative upper bound on `dot cs (fun k => ρ (i + k))` when every non-zero coefficient is
positive and each variable is covered by `Known.word32` (never consults `s.facts`, so existing scalar
and byte proof streams stay identical). -/
def rowWord32UpperAux (known : List Known) : List Int → Nat → Option Int
  | [], _ => some 0
  | c :: cs, i =>
    if c == 0 then rowWord32UpperAux known cs (i + 1)
    else if c < 0 || !inWord32 i known then none
    else (rowWord32UpperAux known cs (i + 1)).map (c * (W32i - 1) + ·)

def rowWord32Upper (known : List Known) (r : Row) : Option Int :=
  if r.constant < 0 || r.coeff.isEmpty then none
  else (rowWord32UpperAux known r.coeff 0).map (r.constant + ·)

/-- Fast check that `0 ≤ ev ρ r < 2^64` via `s.facts` or `rowWord32Upper` (covering sums of `Known.word32`
words without adding linear facts to `s.facts` or changing existing scalar/byte proof streams). -/
def inRangeFast (s : Sym) (r : Row) : Bool :=
  (plain s.facts r && plain s.facts (Lin.sub (Lin.const (M64 - 1)) r)) ||
  match rowWord32Upper s.known r with
  | some u => decide (u < (M64 : Int))
  | none => false

def symPrim (f : String) (s : Sym) (x y : Row) : V (EV × Sym) :=
  if f == "add64" || f == "at" then do
    let raw := Lin.add x y
    if inRangeFast s raw then
      pure (.lin raw, s)
    else
      let r := Lin.add (signed x) (signed y)
      let w ← takeWrapIf (inRangeFast s r)
      if w then
        let d := symLow s (Lin.add x y) (M64 : Int)
        pure (.lin d.1, d.2)
      else do
        inRange s.facts r
        pure (.lin r, s)
  else if f == "sub64" then do
    let raw := Lin.sub x y
    if inRangeFast s raw then
      pure (.lin raw, s)
    else
      let r := Lin.sub x (signed y)
      let w ← takeWrapIf (inRangeFast s r)
      if w then
        let d := symLow s (Lin.add (Lin.sub x y) (Lin.const (M64 : Int))) (M64 : Int)
        pure (.lin d.1, d.2)
      else do
        inRange s.facts r
        pure (.lin r, s)
  else if f == "equal" then pure (.equal x y, s)
  else if f == "below" then pure (.below x y, s)
  else if f == "shl64" then
    -- a shift to the left by a known constant: so many doublings of what stays below 2^64, which is
    -- the number itself where it is shown to be small enough, else its remainder (the proof says which)
    match constOf s.facts y with
    | some k =>
      if 0 ≤ k ∧ k < 64 then do
        let kept ← if k ≤ 32 && isWord32Row s x then pure true else staysBelow s.facts x (2 ^ (64 - k.toNat))
        if kept then pure (.lin (Lin.scale (2 ^ k.toNat) x), s)
        else let d := symLow s x (2 ^ (64 - k.toNat)); pure (.lin (Lin.scale (2 ^ k.toNat) d.1), d.2)
      else refuse "a shift by 64 or more"
    | none => refuse "a shift by what is no number of the table: not here yet"
  else if f == "shr64" then
    -- a shift to the right by a known constant: the quotient by so many doublings
    match constOf s.facts y with
    | some k =>
      if 0 ≤ k ∧ k < 64 then let d := symQuot s x (2 ^ k.toNat); pure (.lin d.1, d.2)
      else refuse "a shift by 64 or more"
    | none => refuse "a shift by what is no number of the table: not here yet"
  else if f == "and64" then
    symAnd none s x y
  else if f == "sub8" then
    -- a byte less a byte, wrapping: the remainder by 256 of the one, and 256, less the other's low byte
    let y' := symLow s y 256
    let r := symLow y'.2 (Lin.sub (Lin.add x (Lin.const 256)) y'.1) 256
    pure (.lin r.1, r.2)
  else if f == "setlow8" then
    -- the number with its low byte replaced: 256 times its quotient by 256, and the other's low byte
    let q := symQuot s x 256
    let b := symLow q.2 y 256
    pure (.lin (Lin.add (Lin.scale 256 q.1) b.1), b.2)
  else refuse s!"no rule for {f}"

/-- A primitive of one number: its low half, or its low byte (the remainder by 2^32, by 256). -/
def symPrim1 (f : String) (s : Sym) (x : Row) : V (EV × Sym) :=
  if f == "low32" then let d := symLow s x (2 ^ 32); pure (.lin d.1, d.2)
  else if f == "low8" then let d := symLow s x 256; pure (.lin d.1, d.2)
  else refuse s!"no rule for {f}"

/-- `data(I)`, the address of a place in the read-only data of the function's own file: the unknown that is
that data's address, plus `I`, where `I` is a number within the data. (The instruction says which file's
data it takes the address in, `pieceOf`: it must be this function's.) -/
def symData (ctx : Ctx) (bind : Bind) (s : Sym) (x : Row) : V (EV × Sym) :=
  if pieceOf bind = ctx.piece then
    match Lin.isConst x with
    | some c =>
      if 0 ≤ c ∧ c < ctx.data.length then pure (.lin (Lin.add (Lin.var (dataVar ctx)) (Lin.const c)), s)
      else refuse "the address of a place that is not in the file's read-only data (or the file has none)"
    | none => refuse "the address of a place in the file's data that is no number"
  else refuse "the address of a place in the read-only data of another file than the function's own"

/-- `on16(sp)`: AArch64's stack pointer as the base of a load or store, where the processor faults unless
it is a multiple of 16. It is one where it is a multiple of 16 away from where it was at entry: there the
caller has seen to it that it is one (`Contract.pre`). -/
def symOn16 (ctx : Ctx) (s : Sym) (x : Row) : V (EV × Sym) :=
  match Lin.isConst (Lin.sub x (Lin.var RSP)) with
  | some c =>
    if ctx.contract.arm64 && decide (c % 16 = 0) then pure (.lin x, s)
    else refuse "the stack pointer is the base of a load or store where it is not shown to be a multiple of 16"
  | none => refuse "what is not the stack pointer is asked to be a multiple of 16"

def symValue (ctx : Ctx) (bind : Bind) : Sym → Expr → V (EV × Sym)
  | s, .number n => if n < 2 ^ 64 then pure (.lin (Lin.const n), s) else refuse "a number of the table that is no 64-bit number"
  | _, .lane _ _ => refuse "a vector register: not here yet"
  | s, .name n =>
    if isNumberLetter n then
      match (bind.lookup n).bind readInt with
      | some i => pure (.lin (Lin.const (i % (M64 : Int))), s)
      | none => refuse "a number that cannot be read"
    else match ctx.regOf bind n with
      | some r => pure (.lin (s.reg r), s)
      | none => refuse s!"no rule for {n}"
  | s, .call f [a] => do
    let (x, s) ← symValue ctx bind s a
    match x with
    | .lin x => if f == "data" then symData ctx bind s x else if f == "on16" then symOn16 ctx s x else symPrim1 f s x
    | _ => refuse "a flag's value where a number is expected"
  | s, .call f [a, b] => do
    let (x, s) ← symValue ctx bind s a
    let (y, s) ← symValue ctx bind s b
    match x, y with
    | .lin x, .lin y =>
      match memSize f with
      | some size => symLoad ctx s (Lin.add (signed x) (signed y)) size
      | none =>
        if f == "or64" then symOr s x y
        else if f == "and64" then symAnd (some ctx.contract) s x y
        else if f == "xor64" then symXor s x y
        else if f == "mul64" then symMul64 s x y
        else symPrim f s x y
    | _, _ => refuse "a flag's value where a number is expected"
  | s, .call f [a, b, c] => do
    let (x, s) ← symValue ctx bind s a
    let (y, s) ← symValue ctx bind s b
    let (z, s) ← symValue ctx bind s c
    match x, y, z with
    | .lin x, .lin y, .lin z =>
      if f == "set16" then
        match Lin.isConst x, Lin.isConst y, Lin.isConst z with
        | some cx, some cy, some cz =>
          if 0 ≤ cx ∧ 0 ≤ cy ∧ (cz = 0 ∨ cz = 16 ∨ cz = 32 ∨ cz = 48) then
            let d := cx.toNat % M64
            let sh := cz.toNat
            let v := (d - ((d / 2 ^ sh) % 65536) * 2 ^ sh + (cy.toNat % 65536) * 2 ^ sh) % M64
            pure (.lin (Lin.const (v : Int)), s)
          else refuse "set16 expects non-negative constant operands and shift 0, 16, 32 or 48"
        | _, _, _ => refuse "set16 expects constant operands"
      else refuse s!"no rule for {f}"
    | _, _, _ => refuse "a flag's value where a number is expected"
  | _, .call f _ => refuse s!"no rule for {f}"

/-! ## Vector registers -/

/-- The four low lanes of the vector register named by an effect. -/
def symVec (bind : Bind) (s : Sym) : Expr → Option (List Nat)
  | .name n => (vecOf bind n).bind fun r => (s.vec.lookup r).map (·.take 4)
  | _ => none

/-- One lane, as an EFFECT names it (`Y.2`): one of the four low ones. -/
def symLane (bind : Bind) (s : Sym) : Expr → Option Nat
  | .lane n k => if k < 4 then ((vecOf bind n).bind fun r => s.vec.lookup r).bind fun l => l[k]? else none
  | _ => none

/-- A number of the table in an EFFECT: a number written there, or what a number's letter stands for. -/
def symNumber (bind : Bind) : Expr → Option Int
  | .number n => if n < 2 ^ 64 then some n else none
  | .name n => if isNumberLetter n then ((bind.lookup n).bind readInt).map fun i => i % (M64 : Int) else none
  | _ => none

/-- What a general register (or `on16(sp)` for an AArch64 16-byte-aligned stack pointer) holds. -/
def symReg (ctx : Ctx) (bind : Bind) (s : Sym) : Expr → Option Row
  | .name n => if isNumberLetter n then none else (ctx.regOf bind n).map s.reg
  | .call "on16" [.name n] =>
    if isNumberLetter n then none
    else match ctx.regOf bind n with
    | some r =>
      let x := s.reg r
      match Lin.isConst (Lin.sub x (Lin.var RSP)) with
      | some c => if ctx.contract.arm64 && decide (c % 16 = 0) then some x else none
      | none => none
    | none => none
  | _ => none

/-- An unscaled address consists of a base register, a displacement and an optional index register. -/
def symWordAddr (ctx : Ctx) (bind : Bind) (s : Sym) : List Expr → Option Row
  | [b, n] => do
    let x ← symReg ctx bind s b
    let k ← symNumber bind n
    some (Lin.add (signed x) (signed (Lin.const k)))
  | [b, n, i] => do
    let x ← symReg ctx bind s b
    let k ← symNumber bind n
    let y ← symReg ctx bind s i
    some (Lin.add (Lin.add (signed x) (signed (Lin.const k))) (signed y))
  | _ => none

def symMemWords (ctx : Ctx) (bind : Bind) (s : Sym) (args : List Expr) (width : Nat) : V (List Nat × Sym) :=
  match symWordAddr ctx bind s args with
  | some a => symLoadWords ctx s a width
  | none => refuse "a word load needs a base register, a displacement and at most one index register"

/-- The two halves of what a general register holds, and two zeros. The low half is the register's number
as a word. The high half: where the number has no multiple of 2^32 in it, its quotient by 2^32, by a
division; else the row of the quotients by 2^32, the row of the remainders being shown to lie below 2^32
(a number put together of two halves). -/
def symHalves (s : Sym) (x : Row) : V (List Nat × Sym) :=
  if Lin.high x == Lin.const 0 && (Lin.isConst x).isNone then
    let d := symDivide s x W32i
    withTab d.2.2 (termsOf (wAtomK d.2.2.known) [d.2.1, d.1, Lin.const 0, Lin.const 0])
  else do
    if !isWord32Row s (Lin.word x) then
      entail s.facts (Lin.word x)
      entail s.facts (Lin.sub (Lin.const (W32i - 1)) (Lin.word x))
    withTab s (termsOf (wAtomK s.known) [x, Lin.high x, Lin.const 0, Lin.const 0])

/-- `each32(op, X, Y)`, `each32(op, X, N)`: each word of a register with the same word of another, or with a number. -/
def symEach32 (bind : Bind) (s : Sym) (args : List Expr) : V (List Nat × Sym) :=
  match args with
  | [e1, a, b] =>
    match e1 with
    | .name op =>
      match symVec bind s a with
      | some x =>
        match symVec bind s b with
        | some y =>
          if op == "add32" then withTab s (termsOf (fun p : Nat × Nat => wAdd p.1 p.2) (x.zip y))
          else if op == "xor32" then withTab s (termsOf (fun p : Nat × Nat => wXor p.1 p.2) (x.zip y))
          else if op == "and32" then withTab s (termsOf (fun p : Nat × Nat => wAnd p.1 p.2) (x.zip y))
          else if op == "or32" then
            if x == y then pure (x, s)
            else match orTurns s.terms (x.zip y) with
              | some turns => withTab s (termsOf (fun p : Nat × Nat => wRotr p.1 p.2) turns)
              | none => refuse "an or of two vector registers that is no turn of each word: not here yet"
          else refuse s!"no rule for {op} of two vector registers: not here yet"
        | none =>
          match symNumber bind b with
          | some n =>
            if op == "ror32" then withTab s (termsOf (fun p => wRotr p (n.toNat % 32)) x)
            else if op == "shl32" then withTab s (termsOf (fun p => wShl p n.toNat) x)
            else if op == "shr32" then withTab s (termsOf (fun p => wShr p n.toNat) x)
            else refuse s!"no rule for {op} of a vector register and a number: not here yet"
          | none => refuse "a vector register whose words are not known"
      | none => refuse "a vector register whose words are not known"
    | _ => refuse "a row over a vector register of a form that is not read"
  | _ => refuse "a row over a vector register of a form that is not read"

/-- `shuffle_bytes(data, selectors)`: turn all four words. -/
def symShuffle (bind : Bind) (s : Sym) (args : List Expr) : V (List Nat × Sym) :=
  match args with
  | [a, b] =>
    match symVec bind s a, symVec bind s b with
    | some x, some y =>
      match (constWords s.terms y).bind shuffleTurn with
      | some n => withTab s (termsOf (byteTurn n) x)
      | none => refuse "the byte shuffle proof needs a constant selector that rotates every word by the same number of bytes"
    | _, _ => refuse "a vector register whose words are not known"
  | _ => refuse "a row over a vector register of a form that is not read"

/-- Symbolic 64-bit lane rotation by `0 < r < 32`: folds dup-layout `(lo == hi)` directly to `wRotr`
and handles distinct 32-bit halves via disjoint `wXor (wShr ..) (wShl ..)`. -/
def wXar64Rot (lo hi r : Nat) (t : Tab) : (Nat × Nat) × Tab :=
  if lo == hi then
    let (rot, t) := wRotr lo r t
    ((rot, rot), t)
  else
    let (lo1, t) := wShr lo r t
    let (lo2, t) := wShl hi (32 - r) t
    let (r0, t) := wXor lo1 lo2 t
    let (hi1, t) := wShr hi r t
    let (hi2, t) := wShl lo (32 - r) t
    let (r1, t) := wXor hi1 hi2 t
    ((r0, r1), t)

/-- One 64-bit lane pair of `xar64(X, Y, k)` as two 32-bit word-table terms. -/
def wXar64Pair (a0 a1 b0 b1 k : Nat) (t : Tab) : (Nat × Nat) × Tab :=
  let (l, t) := wXor a0 b0 t
  let (h, t) := wXor a1 b1 t
  let s := k % 64
  if s == 0 then ((l, h), t)
  else if s == 32 then ((h, l), t)
  else if s < 32 then wXar64Rot l h s t
  else wXar64Rot h l (s - 32) t

def wXar64 (x y : List Nat) (k : Nat) (t : Tab) : List Nat × Tab :=
  let ((r0, r1), t) := wXar64Pair (x.getD 0 0) (x.getD 1 0) (y.getD 0 0) (y.getD 1 0) k t
  let ((r2, r3), t) := wXar64Pair (x.getD 2 0) (x.getD 3 0) (y.getD 2 0) (y.getD 3 0) k t
  ([r0, r1, r2, r3], t)

/-- `pick4`, `blend4`, `blend_halves`, `xar64`: words of two registers, moved or XOR-rotated in 64-bit lanes. -/
def symMoved (bind : Bind) (s : Sym) (f : String) (args : List Expr) : V (List Nat × Sym) :=
  match args with
  | [a, b, i] =>
    match symVec bind s a, symVec bind s b, symNumber bind i with
    | some x, some y, some i =>
      let i := i.toNat
      if f == "pick4" then pure ([x.getD (i % 4) 0, x.getD (i / 4 % 4) 0, y.getD (i / 16 % 4) 0, y.getD (i / 64 % 4) 0], s)
      else if f == "blend4" then pure ((List.range 4).map (fun k => if i / 2 ^ k % 2 = 1 then y.getD k 0 else x.getD k 0), s)
      else if f == "blend_halves" then
        -- each word wholly from the one register or the other: the two bits of a word are alike
        if (List.range 4).all (fun k => i / 4 ^ k % 4 == 0 || i / 4 ^ k % 4 == 3) then
          pure ((List.range 4).map (fun k => if i / 4 ^ k % 4 = 3 then y.getD k 0 else x.getD k 0), s)
        else refuse "a blend of halves that splits a word: not here yet"
      else if f == "xar64" then withTab s (wXar64 x y i)
      else refuse s!"no rule for {f}: not here yet"
    | _, _, _ => refuse "a vector register whose words are not known"
  | _ => refuse s!"no rule for {f}: not here yet"

/-- Symbolic SHA-256 32-bit word combinators matching `Machine.lean`'s `sha256*` and `sha256_4way_spec.ode`. -/
def wSha256Ch (e f g : Nat) (t : Tab) : Nat × Tab :=
  let (fg, t) := wXor f g t
  let (efg, t) := wAnd e fg t
  wXor g efg t

def wSha256Maj (a b c : Nat) (t : Tab) : Nat × Tab :=
  let (ab, t) := wAnd a b t
  let (axb, t) := wXor a b t
  let (axbc, t) := wAnd axb c t
  wXor ab axbc t

abbrev wSha3 (op3 : Nat → Nat → Tab → Nat × Tab) (a b c x : Nat) (t : Tab) : Nat × Tab :=
  let (r1, t) := wRotr x a t
  let (r2, t) := wRotr x b t
  let (r3, t) := op3 x c t
  let (x1, t) := wXor r1 r2 t
  wXor x1 r3 t

def wSha256S0 (a : Nat) (t : Tab) : Nat × Tab := wSha3 wRotr 2 13 22 a t
def wSha256S1 (e : Nat) (t : Tab) : Nat × Tab := wSha3 wRotr 6 11 25 e t
def wSha256s0 (x : Nat) (t : Tab) : Nat × Tab := wSha3 wShr 7 18 3 x t
def wSha256s1 (x : Nat) (t : Tab) : Nat × Tab := wSha3 wShr 17 19 10 x t

def wSha256Round (a b c d e f g h wk : Nat) (t : Tab) :
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) × Tab :=
  let (s1, t) := wSha256S1 e t
  let (ch, t) := wSha256Ch e f g t
  let (u0, t) := wAdd h s1 t
  let (u1, t) := wAdd u0 ch t
  let (t1, t) := wAdd u1 wk t
  let (s0, t) := wSha256S0 a t
  let (mj, t) := wSha256Maj a b c t
  let (t2, t) := wAdd s0 mj t
  let (a', t) := wAdd t1 t2 t
  let (e', t) := wAdd d t1 t
  ((a', a, b, c, e', e, f, g), t)

def wSha256Msg1 (x y : List Nat) (t : Tab) : List Nat × Tab :=
  let (s0, t) := wSha256s0 (x.getD 1 0) t
  let (r0, t) := wAdd (x.getD 0 0) s0 t
  let (s1, t) := wSha256s0 (x.getD 2 0) t
  let (r1, t) := wAdd (x.getD 1 0) s1 t
  let (s2, t) := wSha256s0 (x.getD 3 0) t
  let (r2, t) := wAdd (x.getD 2 0) s2 t
  let (s3, t) := wSha256s0 (y.getD 0 0) t
  let (r3, t) := wAdd (x.getD 3 0) s3 t
  ([r0, r1, r2, r3], t)

def wSha256Msg2 (x z : List Nat) (t : Tab) : List Nat × Tab :=
  let (s0, t) := wSha256s1 (z.getD 2 0) t
  let (r0, t) := wAdd (x.getD 0 0) s0 t
  let (s1, t) := wSha256s1 (z.getD 3 0) t
  let (r1, t) := wAdd (x.getD 1 0) s1 t
  let (s2, t) := wSha256s1 r0 t
  let (r2, t) := wAdd (x.getD 2 0) s2 t
  let (s3, t) := wSha256s1 r1 t
  let (r3, t) := wAdd (x.getD 3 0) s3 t
  ([r0, r1, r2, r3], t)

def wSha256Su1 (x y z : List Nat) (t : Tab) : List Nat × Tab :=
  let (t0, t) := wAdd (x.getD 0 0) (y.getD 1 0) t
  let (t1, t) := wAdd (x.getD 1 0) (y.getD 2 0) t
  let (t2, t) := wAdd (x.getD 2 0) (y.getD 3 0) t
  let (t3, t) := wAdd (x.getD 3 0) (z.getD 0 0) t
  wSha256Msg2 [t0, t1, t2, t3] z t

def wSha256Rnds2 (x z wk : List Nat) (t : Tab) : List Nat × Tab :=
  let ((a1, b1, c1, d1, e1, f1, g1, h1), t) :=
    wSha256Round (z.getD 3 0) (z.getD 2 0) (x.getD 3 0) (x.getD 2 0)
                 (z.getD 1 0) (z.getD 0 0) (x.getD 1 0) (x.getD 0 0) (wk.getD 0 0) t
  let ((a2, b2, _, _, e2, f2, _, _), t) :=
    wSha256Round a1 b1 c1 d1 e1 f1 g1 h1 (wk.getD 1 0) t
  ([f2, e2, b2, a2], t)

abbrev wSha256Quad (x y wk : List Nat) (t : Tab) :
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) × Tab :=
  let ((a1, b1, c1, d1, e1, f1, g1, h1), t) :=
    wSha256Round (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0)
                 (y.getD 0 0) (y.getD 1 0) (y.getD 2 0) (y.getD 3 0) (wk.getD 0 0) t
  let ((a2, b2, c2, d2, e2, f2, g2, h2), t) := wSha256Round a1 b1 c1 d1 e1 f1 g1 h1 (wk.getD 1 0) t
  let ((a3, b3, c3, d3, e3, f3, g3, h3), t) := wSha256Round a2 b2 c2 d2 e2 f2 g2 h2 (wk.getD 2 0) t
  wSha256Round a3 b3 c3 d3 e3 f3 g3 h3 (wk.getD 3 0) t

def wSha256H (x y wk : List Nat) (t : Tab) : List Nat × Tab :=
  let ((a4, b4, c4, d4, _, _, _, _), t) := wSha256Quad x y wk t
  ([a4, b4, c4, d4], t)

def wSha256H2 (x y wk : List Nat) (t : Tab) : List Nat × Tab :=
  let ((_, _, _, _, e4, f4, g4, h4), t) := wSha256Quad y x wk t
  ([e4, f4, g4, h4], t)

def isSha256Op (f : String) : Bool :=
  f == "sha256msg1" || f == "sha256msg2" || f == "sha256su1" ||
  f == "sha256rnds2" || f == "sha256h" || f == "sha256h2"

/-- Hardware SHA-256 vector instructions (`sha256msg1/2`, `sha256rnds2`, `sha256su0/1`, `sha256h/h2`). -/
def symSha256 (bind : Bind) (s : Sym) (f : String) (args : List Expr) : V (List Nat × Sym) :=
  match args with
  | [a, b] =>
    match symVec bind s a, symVec bind s b with
    | some x, some y =>
      if f == "sha256msg1" then withTab s (wSha256Msg1 x y)
      else if f == "sha256msg2" then withTab s (wSha256Msg2 x y)
      else refuse s!"no rule for {f}: not here yet"
    | _, _ => refuse "a vector register whose words are not known"
  | [a, b, c] =>
    match symVec bind s a, symVec bind s b, symVec bind s c with
    | some x, some y, some z =>
      if f == "sha256su1" then withTab s (wSha256Su1 x y z)
      else if f == "sha256rnds2" then withTab s (wSha256Rnds2 x y z)
      else if f == "sha256h" then withTab s (wSha256H x y z)
      else if f == "sha256h2" then withTab s (wSha256H2 x y z)
      else refuse s!"no rule for {f}: not here yet"
    | _, _, _ => refuse "a vector register whose words are not known"
  | _ => refuse s!"no rule for {f}: not here yet"

/-- The four words an EFFECT sets a vector register to (as `lanesOf` of the machine has them), as terms. -/
def symLanes (ctx : Ctx) (bind : Bind) (s : Sym) : Expr → V (List Nat × Sym)
  | .name n =>
    match symVec bind s (.name n) with
    | some l => pure (l, s)
    | none => refuse "a vector register whose words are not known"
  | .call f args =>
    if f == "mem128" then symMemWords ctx bind s args 4
    else if f == "words" then
      -- four numbers of the table
      match args with
      | [a, b, c, d] =>
        match symNumber bind a, symNumber bind b, symNumber bind c, symNumber bind d with
        | some ka, some kb, some kc, some kd => withTab s (termsOf wAtom [Lin.const ka, Lin.const kb, Lin.const kc, Lin.const kd])
        | _, _, _, _ => refuse "a word that is no number of the table"
      | _ => refuse "four words are not four"
    else if f == "lanes_of64" then
      match args with
      | [a] =>
        match symReg ctx bind s a with
        | some x => symHalves s x
        | none => refuse "the halves of what is no general register"
      | _ => refuse "the halves of what is no one register"
    else if f == "lanes" then
      match args with
      | [a, b, c, d] =>
        match symLane bind s a, symLane bind s b, symLane bind s c, symLane bind s d with
        | some ia, some ib, some ic, some id => pure ([ia, ib, ic, id], s)
        | _, _, _, _ => refuse "a lane of a vector register whose words are not known"
      | _ => refuse "four lanes are not four"
    else if f == "each32" then symEach32 bind s args
    else if f == "shuffle_bytes" then symShuffle bind s args
    else if isSha256Op f then symSha256 bind s f args
    else symMoved bind s f args
  | _ => refuse "a row over a vector register of a form that is not read"

/-- A wide read requires all sixteen lanes. -/
def symVec512 (bind : Bind) (s : Sym) : Expr → Option (List Nat)
  | .name n => ((vecOf512 bind n).bind fun r => s.vec.lookup r).filter (·.length == 16)
  | _ => none

/-- Replicate the low word of a scalar value into a wide register. -/
def symSpreadScalar16 (ctx : Ctx) (bind : Bind) (s : Sym) (a : Expr) : V (List Nat × Sym) := do
  let (v, s) ← symValue ctx bind s a
  match v with
  | .lin x => withTab s fun t => let m := wAtomK s.known x t; (List.replicate 16 m.1, m.2)
  | _ => refuse "a flag where a word is expected"

def symSpread16 (ctx : Ctx) (bind : Bind) (s : Sym) : Expr → V (List Nat × Sym)
  | .call f args =>
    if f == "mem32" then do
      let (l, s) ← symMemWords ctx bind s args 1
      pure (List.replicate 16 (l.getD 0 0), s)
    else if f == "low32" then
      -- (the low half of a number, as a word, is the number as a word: no remainder is taken first)
      match args with
      | [a] => symSpreadScalar16 ctx bind s a
      | _ => refuse "the low half of what is no one number"
    else symSpreadScalar16 ctx bind s (.call f args)
  | a => symSpreadScalar16 ctx bind s a

def symPair512 (bind : Bind) (s : Sym) (a b : Expr) (f : List Nat → List Nat → V (List Nat × Sym)) : V (List Nat × Sym) :=
  match symVec512 bind s a, symVec512 bind s b with
  | some x, some y => f x y
  | _, _ => refuse "a 512-bit register whose lanes are not all known"

/-- (The table is taken out of the state while terms are added to it, so that it is added to where it
lies: a table that the state still holds would be copied at the first new term.) -/
abbrev symLaneTerms {α : Type} (s : Sym) (mk : α → Tab → Nat × Tab) (xs : List α) : V (List Nat × Sym) :=
  withTab s (termsOf mk xs)

def symShuffle512 (bind : Bind) (s : Sym) (f : String) (args : List Expr) : V (List Nat × Sym) :=
  match args with
  | [a, b, .number p0, .number p1, .number p2, .number p3] =>
    symPair512 bind s a b fun x y =>
      if f == "in_quarters" && [p0, p1, p2, p3].all (· < 8) then pure (inQuarters x y [p0, p1, p2, p3], s)
      else refuse "invalid shuffle within quarters"
  | [a, b, i] =>
    symPair512 bind s a b fun x y =>
      if f == "quarters" then
        match symNumber bind i with
        | some n => pure (quarters x y n.toNat, s)
        | none => refuse "shuffling quarters needs an immediate"
      else refuse "no proof rule for this 512-bit shuffle"
  | _ => refuse "no proof rule for this 512-bit value"

def frameOffset (a : Row) : Row := Lin.sub a (Lin.var RSP)

def frameSpanGoals (ctx : Ctx) (s : Sym) (a : Row) (size : Nat) : List Row :=
  let o := frameOffset a
  [Lin.sub a (s.reg RSP), Lin.add o (Lin.const ctx.contract.stack), Lin.sub (Lin.const (-(size : Int))) o]

def savedWordGoals (s : Sym) (a : Row) (size : Nat) : List Row :=
  s.frame.map fun (o, _) => Lin.sub (Lin.const (o - size)) (frameOffset a)

def aligned64 (a : Row) : Bool := a.coeff.all (fun x => x % 64 == 0) && a.constant % 64 == 0

/-- Touch the first byte of the current frame without recording a value that can be read back. -/
def symTouchFrame (ctx : Ctx) (s : Sym) (a : Row) : V Sym := do
  each (entail s.facts) (frameSpanGoals ctx s a 1)
  each (entail s.facts) (savedWordGoals s a 1)
  pure { s with spill := [], frameW := [], frameB := [], frameRuns := [], muts := keepOutMuts s.muts, range := none }

/-- Two aligned 64-byte cells of the frame that are known not to overlap: their offsets differ by a
number alone, of 64 or more. -/
def cellsApart (o o' : Row) : Bool :=
  Lin.sameCoeff o.coeff o'.coeff && (decide (o.constant + 64 ≤ o'.constant) || decide (o'.constant + 64 ≤ o.constant))

def symSpillLoad (ctx : Ctx) (bind : Bind) (s : Sym) (args : List Expr) : V (List Nat × Sym) :=
  match symWordAddr ctx bind s args with
  | some a =>
    match s.spill.find? fun (o, _) => frameOffset a == o with
    | some (_, l) =>
      if aligned64 a then do
        each (entail s.facts) (frameSpanGoals ctx s a 64)
        pure (l, s)
      else refuse "the aligned load's address is not known to be 64-byte aligned"
    | none => refuse "the aligned load does not match a saved stack vector"
  | none => refuse "no saved stack vector for this aligned load"

def symSpillStore (ctx : Ctx) (bind : Bind) (s : Sym) (args : List Expr) (l : List Nat) : V Sym :=
  match symWordAddr ctx bind s args with
  | some a =>
    if aligned64 a then do
      each (entail s.facts) (frameSpanGoals ctx s a 64)
      each (entail s.facts) (savedWordGoals s a 64)
      pure { s with range := none, frameW := [], frameB := [], frameRuns := [], muts := keepOutMuts s.muts, spill := (frameOffset a, l) :: s.spill.filter fun (o, _) => cellsApart o (frameOffset a) }
    else refuse "the vector store's address is not known to be 64-byte aligned"
  | none => refuse "the aligned vector store needs a known address"

/-- The unknown in an address that the state knows as an address a table holds: the unknown, the table,
the place in it, and the register with the count of blocks. -/
def findLane (c : Contract) (addr : Row) : List Known → Option (Nat × Nat × Nat × Nat)
  | [] => none
  | .load v j p :: more =>
    match c.tableAt j with
    | some (_, _, _, l) => if Lin.coeffOf addr v == 1 then some (v, j, p, l) else findLane c addr more
    | none => findLane c addr more
  | _ :: more => findLane c addr more

/-- Sixty-four bytes read through an address a table holds: a block's sixteen words, at a place shown to
lie within the lane's blocks. Each word is a new unknown, and the state knows which words of the blocks
they are. (The blocks are only read, and lie apart from everything written: they hold what they held at
entry. No fact is added of the unknowns: they are used as words only, and a fact a word would be gone
through at every later step.) -/
def symLoadBlock (s : Sym) (v j p l : Nat) (addr : Row) : V (List Nat × Sym) :=
  if p % 8 != 0 then refuse "a read through an address that is not one of a table's"
  else do
    let off := Lin.sub addr (Lin.var v)
    entail s.facts off
    entail s.facts (Lin.sub (Lin.sub (Lin.scale 64 (Lin.var l)) off) (Lin.const 64))
    let vs := (List.range 16).map (s.nvars + ·)
    symLaneTerms { s with nvars := s.nvars + 16, known := .block j p off vs :: s.known } wAtom (vs.map Lin.var)

/-- An unaligned read of the sixty-four bytes of a cell of the frame that a vector was stored to: that
vector's words. (`symSpillLoad` is the aligned read.) -/
def symCellLoad (ctx : Ctx) (s : Sym) (a : Row) (l : List Nat) : V (List Nat × Sym) := do
  each (entail s.facts) (frameSpanGoals ctx s a 64)
  pure (l, s)

/-- Sixty-four bytes of memory as sixteen words: a block read through an address a table holds, a cell of
the frame that a vector was stored to, or sixteen words of a run. -/
def symMem512 (ctx : Ctx) (bind : Bind) (s : Sym) (f : String) (args : List Expr) : V (List Nat × Sym) :=
  if f == "mem512" then
    match (symWordAddr ctx bind s args).bind fun a => (findLane ctx.contract a s.known).map fun x => (a, x) with
    | some (a, v, j, p, l) => symLoadBlock s v j p l a
    | none =>
      match (symWordAddr ctx bind s args).bind fun a => (s.spill.find? fun (o, _) => frameOffset a == o).map fun c => (a, c) with
      | some (a, _, l) => symCellLoad ctx s a l
      | none => symMemWords ctx bind s args 16
  else if f == "mem512a" then symSpillLoad ctx bind s args
  else refuse "no proof rule for this 512-bit value"

/-- One operation on each pair of words of two lists of sixteen. -/
def symEachOp (s : Sym) (op : String) (x y : List Nat) : V (List Nat × Sym) :=
  if op == "add32" then symLaneTerms s (fun (p : Nat × Nat) => wAdd p.1 p.2) (x.zip y)
  else if op == "xor32" then symLaneTerms s (fun (p : Nat × Nat) => wXor p.1 p.2) (x.zip y)
  else if op == "and32" then symLaneTerms s (fun (p : Nat × Nat) => wAnd p.1 p.2) (x.zip y)
  else if op == "ult32" then symLaneTerms s (fun (p : Nat × Nat) => wUlt p.1 p.2) (x.zip y)
  else refuse "no proof rule for this 512-bit operation"

def symEach512 (ctx : Ctx) (bind : Bind) (s : Sym) (op : String) (a b : Expr) : V (List Nat × Sym) :=
  if op == "ror32" then
    match symVec512 bind s a, symNumber bind b with
    | some x, some n => symLaneTerms s (fun p => wRotr p (n.toNat % 32)) x
    | _, _ => refuse "a rotate needs a known 512-bit register and an immediate"
  else
    match b with
    | .call f args =>
      if f == "words16" then
        -- the second operand is sixteen numbers of the table (a constant of the file): added lane by lane
        match symVec512 bind s a, words16 bind args with
        | some x, some ks =>
          if op == "add32" then symLaneTerms s (fun (p : Nat × Nat) => wAddConst p.1 p.2) (x.zip ks)
          else refuse "no proof rule for this 512-bit operation with a constant"
        | _, _ => refuse "a 512-bit register whose lanes are not all known"
      else do
      -- the second operand is sixty-four bytes of memory (`vpaddd zmm, zmm, [mem]`): it is read first
      let (y, s) ← symMem512 ctx bind s f args
      match symVec512 bind s a with
      | some x => symEachOp s op x y
      | none => refuse "a 512-bit register whose lanes are not all known"
    | _ =>
      -- (the registers are looked up before the state is handed on: a state held here as well would have
      -- its table copied)
      match symVec512 bind s a, symVec512 bind s b with
      | some x, some y => symEachOp s op x y
      | _, _ => refuse "a 512-bit register whose lanes are not all known"

def symLanes512 (ctx : Ctx) (bind : Bind) (s : Sym) : Expr → V (List Nat × Sym)
  | .name n =>
    match symVec512 bind s (.name n) with
    | some l => pure (l, s)
    | none => refuse "a 512-bit register whose lanes are not all known"
  | .call f args =>
    if f == "zeros16" && args.isEmpty then
      withTab s fun t => let m := wAtom (Lin.const 0) t; (List.replicate 16 m.1, m.2)
    else if f == "spread16" then
      match args with
      | [.call g [a]] => if g == "lane32" then symSpread16 ctx bind s a else refuse "expected a 32-bit broadcast source"
      | _ => refuse "expected a 32-bit broadcast source"
    else if f == "each32" then
      match args with
      | [.name op, a, b] => symEach512 ctx bind s op a b
      | _ => refuse "expected a 32-bit operation and two operands"
    else if f == "mem512" || f == "mem512a" then symMem512 ctx bind s f args
    else if f == "choose16" then
      -- under a mask: in each lane the operation's result where the mask's bit is set, else what `c` holds
      match args with
      | [m, .call g [.name op, a, b], c] =>
        if g == "each32" then
          match symVec512 bind s m, symVec512 bind s a, symVec512 bind s b, symVec512 bind s c with
          | some k, some x, some y, some old => do
            let (new, s) ← symEachOp s op x y
            symLaneTerms s (fun (p : Nat × Nat × Nat) => wSel p.1 p.2.1 p.2.2) (k.zip (new.zip old))
          | _, _, _, _ => refuse "a 512-bit register or a mask register whose lanes are not all known"
        else refuse "no proof rule for this operation under a mask"
      | _ => refuse "no proof rule for this operation under a mask"
    else symShuffle512 bind s f args
  | _ => refuse "no proof rule for this 512-bit value"

/-- Where a place has said what the run `w` holds on a prefix or suffix, `k` bytes written to the run at `o`
lie outside that range. -/
def belowRangeK (s : Sym) (w : Nat) (o : Row) (k : Nat) : V Unit :=
  match s.range with
  | some rg =>
    if rg.w == w then
      let bLo := if rg.elemBytes == 1 then rg.lo else Lin.scale (rg.elemBytes : Int) rg.lo
      if rg.fromStart then entail s.facts (Lin.sub o bLo)
      else entail s.facts (Lin.sub (Lin.sub bLo o) (Lin.const (k : Int)))
    else pure ()
  | none => pure ()

def belowRange (s : Sym) (w : Nat) (o : Row) : V Unit := belowRangeK s w o 1

/-- Keep only the lanes the machine model preserves across `above128 = unknown`. -/
def forgetHigh (vec : List (Nat × List Nat)) : List (Nat × List Nat) :=
  vec.map fun (r, lanes) => (r, if r < 16 then lanes.take 4 else lanes)

/-- A run given to read and write that nothing was written to yet, taken as written with the words it held
at entry: the term of each of its words (the word as it was at entry) is put into the table and is known
as the word written there. (A part of the run can then be written, and the other words stay known.) Any
other run, and a run that is not whole words: the state as it was. -/
def Sym.touch (ctx : Ctx) (s : Sym) (w : Nat) : Sym :=
  match ctx.contract.outs[w]? with
  | some (x, b, n) =>
    if !mutRun ctx w ∧ s.intact.contains w = true ∧ ctx.contract.inouts.contains (x, b, n) = true ∧ n % 4 = 0 then
      match runAt b ctx.contract.wordRuns 0 with
      | some j =>
        let made := termsOf intern ((List.range (n / 4)).map fun k => Node.input j k) s.tab
        { s with tab := made.2, intact := s.intact.filter (· != w),
                 wroteW := ((List.range (n / 4)).map fun k => (w, k, made.1.getD k 0)) ++ s.wroteW }
      | none => s
    else s
  | none => s

/-- Replace the known words at the store's offsets. Other word stores remain in force. -/
def rememberStore (s : Sym) (w j : Nat) (l : List Nat) : Sym :=
  { s with intact := s.intact.filter (· != w), spill := [], range := none,
           wroteW := ((List.range l.length).map fun i => (w, j + i, l.getD i 0)) ++
                     s.wroteW.filter fun e => !(e.1 == w && decide (j ≤ e.2.1) && decide (e.2.1 < j + l.length)) }

def symStoreWords (ctx : Ctx) (s : Sym) (addr : Row) (l : List Nat) (width : Nat) : V Sym :=
  let bytes := if width = 1 then "four" else if width = 4 then "sixteen" else "sixty-four"
  match findOut addr ctx.contract.outs 0 with
  | some (.out w off) =>
    if mutRun ctx w then refuse "a word or vector store to a byte-mode mutable run is not permitted"
    else
    match Lin.isConst off, ctx.contract.outs[w]? with
    | some c, some (_, _, count) =>
      if !(0 ≤ c ∧ c % 4 = 0 ∧ c + 4 * width ≤ count) then
        refuse (if width = 1 then "four bytes that are not a word of the run" else if width = 4 then "sixteen bytes that are not four words of the run" else "sixty-four bytes that are not sixteen words of the run")
      else if s.wrote.any (fun e => e.1 == w) then refuse "words written to a run that bytes were written to: not here yet"
      else if l.length != width then refuse "the vector store's width does not match its known lanes"
      else pure (rememberStore s w (c.toNat / 4) l)
    | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
  | _ =>
    match Lin.isConst (Lin.sub addr (Lin.var RSP)), s.sp with
    | some o, some sp =>
      if -(ctx.contract.stack : Int) ≤ o ∧ sp ≤ o ∧ o + 4 * (width : Int) ≤ 0 ∧ l.length == width then
        pure { s with
          spill := [], range := none,
          frame := s.frame.filter fun (c, _) => decide (c + 8 ≤ o) || decide (o + 4 * (width : Int) ≤ c),
          frameW := ((List.range width).map fun (k : Nat) => (o + 4 * (k : Int), l.getD k 0)) ++
                    s.frameW.filter fun (c, _) => decide (c + 4 ≤ o) || decide (o + 4 * (width : Int) ≤ c),
          frameB := s.frameB.filter fun (c, _) => decide (c + 1 ≤ o) || decide (o + 4 * (width : Int) ≤ c),
          frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ o) || decide (o + 4 * (width : Int) ≤ fr.off),
          muts := dropFrameMutsOverlap s.muts o (4 * width) }
      else refuse s!"{bytes} bytes written to what is no run given to write"
    | _, _ => refuse s!"{bytes} bytes written to what is no run given to write"

/-- Four bytes, a number's low 32-bit word, stored into either a run given to write (preserving entry words
of an intact read/write run via `Sym.touch`) or the stack frame (`frameW`), delegating directly to
`symStoreWords` at width 1. -/
def symStore4 (ctx : Ctx) (s : Sym) (addr x : Row) : V Sym :=
  let s0 := match findOut addr ctx.contract.outs 0 with
    | some (.out w _) => s.touch ctx w
    | _ => s
  let lo := wAtomK s0.known x s0.tab
  symStoreWords ctx { s0 with tab := lo.2 } addr [lo.1] 1

/-- Eight bytes, a number, stored at a place of the run `w` given to write (`n` bytes) that is a number
divisible by four: two words of the run now hold the number's low half and its high half (the quotient by
2^32, as a shift finds it). A run given to read and write that nothing was written to is first taken as
written with the words it held at entry, so its other words stay known. No single byte of the run may have
been written. -/
def symStore8 (ctx : Ctx) (s : Sym) (w n : Nat) (o x : Row) : V Sym :=
  if mutRun ctx w then refuse "a word store to a byte-mode mutable run is not permitted"
  else
  match Lin.isConst o with
  | some c =>
    if 0 ≤ c ∧ c % 4 = 0 ∧ c + 8 ≤ n ∧ s.wrote.all (fun e => e.1 != w) = true then
      if Lin.hasHigh x && isWord32Row s (Lin.word x) then
        -- (the number is written as a low part and a multiple of 2^32, and the row of the remainders by
        -- 2^32 is seen at once to be a word: the high half is the row of the quotients, and nothing is
        -- divided. So a cell that two known words make gives those two words back. Any other number is
        -- divided, so that the specification's division of it finds the same quotient.)
        let t := s.touch ctx w
        let lo := wAtomK t.known x t.tab
        let hi := wAtomK t.known (Lin.high x) lo.2
        pure (rememberStore { t with tab := hi.2 } w (c.toNat / 4) [lo.1, hi.1])
      else
        let d := symDivide (s.touch ctx w) x W32i
        let lo := wAtomK d.2.2.known x d.2.2.tab
        let hi := wAtomK d.2.2.known d.1 lo.2
        pure (rememberStore { d.2.2 with tab := hi.2 } w (c.toNat / 4) [lo.1, hi.1])
    else refuse "eight bytes that are not two words of the run, or of a run that single bytes were written to"
  | none => refuse "eight bytes at a place of a run that is no number"

/-- Split `x` by 256 into `(quotient, remainder, s')`, avoiding fresh division unknowns whenever
all coefficients divide 256, `x` is plainly `≤ 255`, or `symSplit` splits it cleanly. -/
def symDivByte (s : Sym) (x : Row) : Row × Row × Sym :=
  if x.coeff.all (fun c => c % 256 == 0) then
    (⟨Lin.strip (x.coeff.map (· / 256)), x.constant / 256⟩, Lin.const (x.constant % 256), s)
  else if plain s.facts (Lin.sub (Lin.const 255) x) then
    (Lin.const 0, x, s)
  else match symSplit s.facts s.known x 256 with
    | some (q, r) => (q, r, s)
    | none => symDivide s x 256

/-- Record `k` little-endian bytes of `x` into `s.wrote` at `o, o + 1, ..., o + k - 1`. -/
def pushStoreBytes (s : Sym) (w : Nat) (o x : Row) : Nat → V Sym
  | 0 => pure s
  | k + 1 =>
    let d := symDivByte s x
    match keepWrote w o d.2.2.wrote with
    | some rest =>
      let s2 := { d.2.2 with wrote := (w, o, d.2.1) :: rest, intact := d.2.2.intact.filter (· != w), spill := [] }
      if k = 0 then pure s2
      else pushStoreBytes s2 w (Lin.add o (Lin.const 1)) d.1 k
    | none => refuse "a write at a place not known apart from one written before: not here yet"

/-- Store `k` little-endian bytes (`k = 4` or `8`) into output run `w` (`n` bytes) at `o` in byte mode. -/
def symStoreBytes (s : Sym) (w n : Nat) (o x : Row) (k : Nat) : V Sym := do
  entail s.facts o
  entail s.facts (Lin.sub (Lin.const ((n : Int) - (k : Int))) o)
  inRange s.facts x
  if s.wroteW.any (fun e => e.1 == w) then refuse "a byte written to a run that words were written to: not here yet"
  else do
    belowRangeK s w o k
    pushStoreBytes s w o x k

def DEEP : Nat := 8

/-- Whether an `ensures` value syntactically routes to byte-level checking (`symEnsureFilled`,
`symEnsureRange`, or `slist`/`written`) rather than a word-backed `symEnsureBytesW` check. -/
def isByteEnsureValue (ctx : Ctx) : Nat → SExpr → Bool
  | 0, _ => false
  | _, .list _ => true
  | _, .each _ _ (.num 0) (.num hi) => decide (0 ≤ hi)
  | _, .call "le_bytes" (.cons (.num eb) (.cons (.each _ _ (.num 0) (.num hi)) .nil)) =>
    (eb == 1 || eb == 2 || eb == 4 || eb == 8) && decide (0 ≤ hi)
  | fuel + 1, .bin op a b => op == "++" && isByteEnsureValue ctx fuel a && isByteEnsureValue ctx fuel b
  | fuel + 1, .ifx _ a b => isByteEnsureValue ctx fuel a && isByteEnsureValue ctx fuel b
  | fuel + 1, .letx _ _ rest => isByteEnsureValue ctx fuel rest
  | fuel + 1, .call f _ =>
    if f == "len" || own.contains f then false
    else match findDef ctx.defs f with
      | some d => isByteEnsureValue ctx fuel d.body
      | none => false
  | _, _ => false

/-- Whether output run `w` is a write-only run whose contract gives a byte-list `ensures`
(and no `ensuresw`), so scalar 4- and 8-byte stores record little-endian bytes in `s.wrote`. -/
def byteContract (ctx : Ctx) (w : Nat) : Bool :=
  match ctx.contract.outs[w]? with
  | some (nm, r, _) =>
    !(ctx.contract.inouts.any fun e => e.2.1 == r) &&
    !(ctx.contract.fixeds.any fun e => e.2.1 == r) &&
    !(ctx.contract.ensuresW.any fun e => e.run == nm) &&
    ctx.contract.ensures.any fun e => e.run == nm && isByteEnsureValue ctx DEEP e.value
  | none => false

/-- Whether a 4- or 8-byte store to output run `w` at offset `o` records individual bytes in `s.wrote`. -/
def storeByteMode (ctx : Ctx) (s : Sym) (w : Nat) (o : Row) : Bool :=
  !(s.wroteW.any (fun e => e.1 == w)) &&
  match Lin.isConst o with
  | some c => c % 4 != 0 || byteContract ctx w || s.wrote.any (fun e => e.1 == w) ||
              (match s.range with | some rg => rg.w == w | none => false)
  | none => true

/-- Record `k` little-endian bytes of `x` onto mutable byte-list run `w` at `o, o + 1, ..., o + k - 1`. -/
def pushMutBytes (s : Sym) (w : Nat) (mv : SVal) (bc : Bool) (o x : Row) (clean : Bool) : Nat → Sym
  | 0 => s
  | k + 1 =>
    let (q, r, s1) := symDivByte s x
    let mv1 := .put mv o r clean
    let s2 := { s1 with muts := setMut s1.muts (.out w) mv1 bc, intact := s1.intact.filter (· != w), spill := [] }
    if k = 0 then s2
    else pushMutBytes s2 w mv1 bc (Lin.add o (Lin.const 1)) q clean k

def symMemStore (ctx : Ctx) (s : Sym) (f : String) (addr x : Row) (clean : Bool := false) : V Sym :=
  match locate ctx addr with
  | some (.frame c) =>
    if memSize f = some 8 ∧ inFrame ctx s c = true then
      pure { s with spill := [],
                    frame := (c, x) :: s.frame.filter fun (o, _) => decide (o + 8 ≤ c) || decide (c + 8 ≤ o),
                    frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ c) || decide (c + 8 ≤ o),
                    frameB := s.frameB.filter fun (o, _) => decide (o + 1 ≤ c) || decide (c + 8 ≤ o),
                    frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ c) || decide (c + 8 ≤ fr.off),
                    muts := dropFrameMutsOverlap s.muts c 8 }
    else if memSize f = some 4 then symStore4 ctx s addr x
    else if memSize f = some 1 ∧ inFrameB ctx s c = true then do
      entail s.facts x
      entail s.facts (Lin.sub (Lin.const 255) x)
      pure { s with spill := [],
                    frame := s.frame.filter fun (o, _) => decide (o + 8 ≤ c) || decide (c + 1 ≤ o),
                    frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ c) || decide (c + 1 ≤ o),
                    frameB := (c, x) :: s.frameB.filter fun (o, _) => o != c,
                    frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ c) || decide (c + 1 ≤ fr.off),
                    muts := dropFrameMutsOverlap s.muts c 1 }
    else refuse "a write that is not eight bytes of the frame in use"
  | some (.out w o) =>
    if mutRun ctx w then
      match s.muts.lookup (.out w), ctx.contract.outs[w]? with
      | some (mv, bc), some (_, _, n) =>
        if memSize f = some 1 then do
          entail s.facts o
          entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) o)
          entail s.facts x
          entail s.facts (Lin.sub (Lin.const 255) x)
          pure { s with muts := setMut s.muts (.out w) (.put mv o x clean) bc,
                        facts := o :: Lin.sub (Lin.const ((n : Int) - 1)) o :: s.facts,
                        intact := s.intact.filter (· != w), spill := [] }
        else if memSize f = some 4 ∨ memSize f = some 8 then do
          let k : Nat := if memSize f = some 8 then 8 else 4
          entail s.facts o
          entail s.facts (Lin.sub (Lin.const ((n : Int) - (k : Int))) o)
          inRange s.facts x
          let s' := { s with facts := o :: Lin.sub (Lin.const ((n : Int) - (k : Int))) o :: s.facts }
          pure (pushMutBytes s' w mv bc o x clean k)
        else refuse "a write of two bytes to a mutable byte run: not here yet"
      | _, _ => refuse "a mutable byte run is not available at this point"
    else
    match ctx.contract.outs[w]? with
    | some (_, _, n) =>
      if memSize f = some 1 then do
        entail s.facts o
        entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) o)
        entail s.facts x
        entail s.facts (Lin.sub (Lin.const 255) x)
        if s.wroteW.any (fun e => e.1 == w) then refuse "a byte written to a run that words were written to: not here yet"
        else
        match keepWrote w o s.wrote with
        | some rest => do
          belowRange s w o
          pure { s with wrote := (w, o, x) :: rest, intact := s.intact.filter (· != w), spill := [] }
        | none => refuse "a write at a place not known apart from one written before: not here yet"
      else if memSize f = some 8 then
        if storeByteMode ctx s w o then symStoreBytes s w n o x 8 else symStore8 ctx s w n o x
      else if memSize f = some 4 then
        if storeByteMode ctx s w o then symStoreBytes s w n o x 4 else symStore4 ctx s addr x
      else refuse "a write of two bytes to a run given to write: not here yet"
    | none => refuse "no such run of bytes"
  | none =>
    if memSize f = some 1 ∧ addr = s.reg RSP then symTouchFrame ctx s addr
    else refuse "a write to a run given only to read, or to no run given"
  | _ => refuse "a write to a run given only to read, or to no run given"

def symStmtC (ctx : Ctx) (bind : Bind) (s : Sym) (st : Stmt) (storeClean : Bool) : V Sym :=
  match st with
  | .nothing => pure s
  | .touch _ => pure s
  | .vset512 place v =>
    match place with
    | .name n =>
      match vecOf512 bind n with
      | some r => do
        let (l, s) ← symLanes512 ctx bind s v
        if l.length == 16 then pure { s with vec := (r, l) :: s.vec, vecIntact := s.vecIntact.filter (· != r) } else refuse "expected sixteen lanes"
      | none => refuse "a row that sets what is no 512-bit register"
    | .call f [b, n] =>
      if f == "mem512" then
        match symVec512 bind s v, symReg ctx bind s b, symNumber bind n with
        | some l, some x, some k => symStoreWords ctx s (Lin.add (signed x) (signed (Lin.const k))) l 16
        | _, _, _ => refuse "a 512-bit store needs a known register, a base register and a displacement"
      else if f == "mem512a" then
        match symVec512 bind s v, symReg ctx bind s b, symNumber bind n with
        | some l, some x, some k =>
          let addr := Lin.add (signed x) (signed (Lin.const k))
          if aligned64 addr then symSpillStore ctx bind s [b, n] l
          else if isAligned ctx.contract addr 64 then symStoreWords ctx s addr l 16
          else refuse "the aligned 64-byte store's address is not known to be 64-byte aligned"
        | _, _, _ => refuse "a 512-bit aligned store needs a known register, a base register and a displacement"
      else refuse "no proof rule for this 512-bit destination"
    | _ => refuse "no proof rule for this 512-bit destination"
  | .vset place v =>
    match place with
    | .name n =>
      if n == "above128" then
        if isUnknown v then pure { s with vec := forgetHigh s.vec, vecIntact := s.vecIntact.filter (fun x => decide (16 ≤ x)) } else refuse "a row that sets the high lanes: not here yet"
      else
        match vecOf bind n with
        | some r => do
          let (l, s) ← symLanes ctx bind s v
          if l.length == 4 then pure { s with vec := (r, l) :: s.vec, vecIntact := s.vecIntact.filter (· != r) } else refuse "four words are not four"
        | none => refuse "a row that sets what is no vector register"
    | .call f args =>
      let addrOpt := match args with
        | [b, n] => (symReg ctx bind s b).bind fun x => (symNumber bind n).map fun k => Lin.add (signed x) (signed (Lin.const k))
        | [b, n, .number d] => (symReg ctx bind s b).bind fun x => (symNumber bind n).map fun k =>
            Lin.add (Lin.add (signed x) (signed (Lin.const k))) (Lin.const d)
        | _ => none
      if f == "mem128" then
        match symVec bind s v, addrOpt with
        | some l, some addr => symStoreWords ctx s addr l 4
        | _, _ => refuse "a store of a vector register whose words are not known, or at an address that is not a register and a number"
      else if f == "mem128a" then
        match symVec bind s v, addrOpt with
        | some l, some addr =>
          if isAligned ctx.contract addr 16 then symStoreWords ctx s addr l 4
          else refuse "the aligned 16-byte store's address is not known to be 16-byte aligned"
        | _, _ => refuse "a store of a vector register whose words are not known, or at an address that is not a register and a number"
      else refuse "a store of a vector register of a form that is not read"
    | _ => refuse "a store of a vector register of a form that is not read"
  | .set place v =>
    if isUnknown v then
      match place with
      | .name n =>
        if n == "zf" then pure { s with zf := .unknown }
        else if n == "cf" then pure { s with cf := .unknown }
        else refuse "a register of which the row says nothing: not here yet"
      | _ => refuse "memory of which the row says nothing"
    else do
      let (ev, s) ← symValue ctx bind s v
      match place with
      | .name n =>
        if n == "zf" then
          match ev with
          | .equal a b => pure { s with zf := .equal a b }
          | .below a b => pure { s with zf := .below a b }
          | .lin _ => refuse "a number where a flag's value is expected"
        else if n == "cf" then
          match ev with
          | .equal a b => pure { s with cf := .equal a b }
          | .below a b => pure { s with cf := .below a b }
          | .lin _ => refuse "a number where a flag's value is expected"
        else
          match regOf bind n, ev with
          | some r, .lin x => pure (s.put r x)
          | _, _ => refuse s!"no rule for setting {n}"
      | .call f [a, b] => do
        let (ea, s) ← symValue ctx bind s a
        let (eb, s) ← symValue ctx bind s b
        match ev, ea, eb with
        | .lin x, .lin a, .lin b => symMemStore ctx s f (Lin.add (signed a) (signed b)) x storeClean
        | _, _, _ => refuse "a flag's value where a number is expected"
      | .call f [a, b, .number d] => do
        let (ea, s) ← symValue ctx bind s a
        let (eb, s) ← symValue ctx bind s b
        match ev, ea, eb with
        | .lin x, .lin a, .lin b => symMemStore ctx s f (Lin.add (Lin.add (signed a) (signed b)) (Lin.const d)) x storeClean
        | _, _, _ => refuse "a flag's value where a number is expected"
      | _ => refuse "a row that sets what is no place"
  | .syscall => refuse "system calls are not allowed in a pure function"
  | _ => refuse "a jump, a call or a return among other statements"

def symStmt (ctx : Ctx) (bind : Bind) (s : Sym) (st : Stmt) : V Sym := symStmtC ctx bind s st false

/-- After an instruction: the stack pointer is in the frame the contract allows, and nothing is remembered
below it. -/
def stackGoals (ctx : Ctx) (s : Sym) : List Row :=
  let off := Lin.sub (s.reg RSP) (Lin.var RSP)
  Lin.add off (Lin.const ctx.contract.stack) :: Lin.scale (-1) off ::
    ((s.frame.map fun (o, _) => Lin.sub (Lin.const o) off) ++
     (s.spill.map fun (o, _) => Lin.sub o off))

/-- Two lists of cells of the frame are the same. -/
def sameCells : List (Int × Row) → List (Int × Row) → Bool
  | [], [] => true
  | (o, v) :: a, (o', v') :: b => o == o' && Lin.same v v' && sameCells a b
  | _, _ => false

/-- Two lists of spills are the same. -/
def sameSpills : List (Row × List Nat) → List (Row × List Nat) → Bool
  | [], [] => true
  | (o, l) :: a, (o', l') :: b => Lin.same o o' && l == l' && sameSpills a b
  | _, _ => false

/-- The stack pointer, the cells of the frame and the spills are as they were when `settle` last showed
the stack's facts. (Then there is nothing to show again. Nothing rests on this: `settle` only adds facts
it has shown.) -/
def stackSame (s : Sym) : Bool :=
  match s.stackAt with
  | some (sp, frame, spill) => Lin.same sp (s.reg RSP) && sameCells frame s.frame && sameSpills spill s.spill
  | none => false

def settle (ctx : Ctx) (s : Sym) : V Sym :=
  match s.sp with
  | some sp =>
    if sp ≤ 0 ∧ -(ctx.contract.stack : Int) ≤ sp then
      pure { s with spill := [], frame := s.frame.filter fun (o, _) => decide (sp ≤ o),
                                 frameW := s.frameW.filter fun (o, _) => decide (sp ≤ o),
                                 frameB := s.frameB.filter fun (o, _) => decide (sp ≤ o),
                                 frameRuns := s.frameRuns.filter fun fr => decide (sp ≤ fr.off),
                                 muts := pruneFrameMutsBelow s.muts sp }
    else refuse "the stack pointer leaves the frame the contract allows"
  | none =>
    if stackSame s then pure { s with frameW := [], frameB := [], frameRuns := [], muts := keepOutMuts s.muts } else do
    -- Every saved word must remain at or above the stack pointer. Remember these facts so
    -- instructions that leave the stack pointer in place do not need another copy of the proofs.
    let missing := (stackGoals ctx s).filter fun g => !plain s.facts g
    each (entail s.facts) missing
    pure { s with facts := missing ++ s.facts, frameW := [], frameB := [], frameRuns := [], muts := keepOutMuts s.muts, stackAt := some (s.reg RSP, s.frame, s.spill) }

/-- Positive GCD of all coefficients of a list (`0` if all zero). -/
def coeffGcd : List Int → Nat
  | [] => 0
  | c :: cs => Nat.gcd c.natAbs (coeffGcd cs)

/-- Integer-tighten a linear inequality `∑ cᵢ xᵢ + k ≥ 0`: when every coefficient is divisible
by `g = coeffGcd cs > 1`, divide every coefficient by `g` and floor-divide the constant by `g`
(`g * S + k ≥ 0 ↔ S + floor(k / g) ≥ 0` over ℤ). -/
def tightenRow (r : Row) : Row :=
  let g := coeffGcd r.coeff
  if g > 1 then
    let gi : Int := (g : Int)
    ⟨r.coeff.map (fun c => c / gi), r.constant / gi⟩
  else r

/-- Reduce `r ≠ 0` by a positive common divisor `g` of all coefficients and constant (`g * S ≠ 0 ↔ S ≠ 0`). -/
def primNeqRow (r : Row) : Row :=
  let g := Nat.gcd (coeffGcd r.coeff) r.constant.natAbs
  if g > 1 then
    let gi : Int := (g : Int)
    ⟨r.coeff.map (fun c => c / gi), r.constant / gi⟩
  else r

def constBelowZero (r : Row) : Bool :=
  match Lin.isConst r with
  | some k => decide (k < 0)
  | none => false

/-- A way a jump can go: the rows assumed on it. No input takes a way the proof shows impossible. -/
def assume (s : Sym) (rows : List Row) : V (Option Sym) :=
  let rows := rows.map tightenRow
  if rows.any constBelowZero then pure none
  else if rows.all fun r => (Lin.isConst r).isSome then pure (some s)
  else do
    match ← pop with
    | some (.tag name _) =>
      if name == "live" then pure (some { s with facts := rows ++ s.facts })
      else if name == "dead" then do
        match ← pop with
        | some (.proof starts steps) =>
          if Arithmetic.refutes (rows ++ s.facts) starts steps then pure none
          else refuse "a proof of arithmetic does not show that no input goes this way"
        | _ => refuse "a proof of arithmetic is expected"
      else refuse "live or dead is expected"
    | some _ => refuse "live or dead is expected"
    | none => need "branch" (rows ++ s.facts) []

/-! ## The specification, on symbols -/

inductive SRes where
  | val (v : SVal)
  | tail (c : SCall) (hi : Option Nat := none) -- the value is that of this use of a definition (`hi = some n` = Nat `< n`)
  | list (vs : List SVal) -- the things a definition is used with
  | bit (r : Row)         -- a specification boolean whose truth value is `(r == 1)` for a 0/1 row `r`

/-- When comparing a symbolic 0/1 row `r` (`0 ≤ r ≤ 1` plainly, `constOf = none`) against `0` or `1` with
`==` or `!=`, return the 0/1 row representing the comparison's truth value (`r` or `1 - r`). -/
def bitCmp (facts : List Row) (op : String) (x y : Row) : Option Row :=
  let check (r : Row) (k : Int) : Option Row :=
    if constOf facts r == none && isBit facts r then
      if (op == "==" && k == 1) || (op == "!=" && k == 0) then some r
      else if (op == "==" && k == 0) || (op == "!=" && k == 1) then some (Lin.sub (Lin.const 1) r)
      else none
    else none
  match Lin.isConst y with
  | some k => check x k
  | none =>
    match Lin.isConst x with
    | some k => check y k
    | none => none

/-- True when the specification facts already record `a ≠ b` (i.e. `a - b ≠ 0` or `b - a ≠ 0`). -/
def hasNeq (facts : List SFact) (a b : Row) : Bool :=
  let d := primNeqRow (Lin.sub a b)
  let d' := primNeqRow (Lin.sub b a)
  facts.any fun
    | .neq r => Lin.same r d || Lin.same r d'
    | .definedNat _ _ => false
    | _ => false

def sbin (op : String) (s : Sym) (x y : Row) : V (SRes × Sym) :=
  if op == "+" then pure (.val (.lin (Lin.add x y)), s)
  else if op == "-" then do
    entail s.facts (Lin.sub x y)                  -- a difference has a value only where it is not below zero
    pure (.val (.lin (Lin.sub x y)), s)
  else if op == "*" then
    match Lin.isConst x, Lin.isConst y with
    | some k, _ => pure (.val (.lin (Lin.scale k y)), s)
    | _, some k => pure (.val (.lin (Lin.scale k x)), s)
    | _, _ => refuse "a product of two unknowns: not here yet"
  else if op == "==" then
    if hasNeq s.spec x y then pure (.val (.bool false), s)
    else match bitCmp s.facts "==" x y with
      | some r => pure (.bit r, s)
      | none => do let c ← compare s.facts x y; pure (.val (.bool c.isEq), s)
  else if op == "!=" then
    if hasNeq s.spec x y then pure (.val (.bool true), s)
    else match bitCmp s.facts "!=" x y with
      | some r => pure (.bit r, s)
      | none => do let c ← compare s.facts x y; pure (.val (.bool (!c.isEq)), s)
  -- an order is asked two ways: below or not (where the facts say `x >= y`, they need not say which of the two)
  else if op == "<" then do let t ← isBelow s.facts x y; pure (.val (.bool t), s)
  else if op == "<=" then do let t ← isBelow s.facts y x; pure (.val (.bool (!t)), s)
  else if op == ">" then do let t ← isBelow s.facts y x; pure (.val (.bool t), s)
  else if op == ">=" then do let t ← isBelow s.facts x y; pure (.val (.bool (!t)), s)
  else refuse s!"no rule for {op}"

/-- Quotient (`quot = true`) or remainder (`quot = false`) of `x` by a positive constant `y`
(folding non-negative constant dividends directly to avoid fresh division unknowns, else `Sym.quotRem`). -/
def sdivMod (quot : Bool) (kind : String) (s : Sym) (x y : Row) : V (SRes × Sym) :=
  match Lin.isConst y with
  | some m =>
    if 0 < m then
      match Lin.isConst x with
      | some k =>
        if 0 ≤ k then pure (.val (.lin (Lin.const (if quot then k / m else k % m))), s)
        else
          let qr := s.quotRem x m
          pure (.val (.lin (if quot then qr.1 else qr.2.1)), qr.2.2)
      | none =>
        match symSplit s.facts s.known x m with
        | some (q, r) => pure (.val (.lin (if quot then q else r)), s)
        | none =>
          let qr := s.quotRem x m
          pure (.val (.lin (if quot then qr.1 else qr.2.1)), qr.2.2)
    else refuse s!"a {kind} by a number that is not above zero"
  | none => refuse s!"a {kind} by what is no number of the specification: not here yet"

def smod (s : Sym) (x y : Row) : V (SRes × Sym) := sdivMod false "remainder" s x y

def sdiv (s : Sym) (x y : Row) : V (SRes × Sym) := sdivMod true "quotient" s x y

/-- Show both `x` and `y` lie in `[0, 2^64)`. -/
abbrev checkU64Pair (facts : List Row) (x y : Row) : V Unit := do
  entail facts x
  entail facts (Lin.sub (Lin.const (M64 - 1)) x)
  entail facts y
  entail facts (Lin.sub (Lin.const (M64 - 1)) y)

/-- Scalar integer bitwise XOR in specification expressions (`x ^ y` on `[0, 2^64)`). -/
def sxor (s : Sym) (x y : Row) : V (SRes × Sym) := do
  checkU64Pair s.facts x y
  let (v, t) ← xorValue s x y
  match v with
  | .lin r => pure (.val (.lin r), t)
  | _ => refuse "bitwise XOR produced no number"

/-- Scalar wrapping 64-bit product in specification expressions (`x *% y` on `[0, 2^64)`). -/
def smul64 (s : Sym) (x y : Row) : V (SRes × Sym) := do
  checkU64Pair s.facts x y
  let (rv, s') := symMul64Known s x y
  pure (.val (.lin rv), s')

/-- Scalar integer bitwise AND in specification expressions (`x & y` on `[0, 2^64)`). -/
def sand (s : Sym) (x y : Row) : V (SRes × Sym) := do
  checkU64Pair s.facts x y
  let (v, s') ← symAnd none s x y
  match v with
  | .lin r => pure (.val (.lin r), s')
  | _ => refuse "bitwise AND produced no number"

/-- Scalar integer bitwise OR in specification expressions (`x | y` on `[0, 2^64)`). -/
def sor (s : Sym) (x y : Row) : V (SRes × Sym) := do
  checkU64Pair s.facts x y
  let (v, s') ← symOr s x y
  match v with
  | .lin r => pure (.val (.lin r), s')
  | _ => refuse "bitwise OR produced no number"

def insert (c : SCall) (l : List SCall) : List SCall := if l.contains c then l else l ++ [c]

def reachStep (seen : List SCall) : SFact → List SCall
  | .same a b => if seen.contains a then insert b seen else if seen.contains b then insert a seen else seen
  | .value .. => seen
  | .neq _ => seen
  | .definedNat _ _ => seen

/-- The uses that the facts say are the same as one of `seen` (stops as soon as a pass adds none). -/
def reach (facts : List SFact) : Nat → List SCall → List SCall
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := facts.foldl reachStep seen
    if next.length == seen.length then seen else reach facts fuel next

/-- The values held, each with the use it is of. -/
def heldValues : List SFact → List (SCall × Row)
  | [] => []
  | .value c v :: more => (c, v) :: heldValues more
  | .same _ _ :: more => heldValues more
  | .neq _ :: more => heldValues more
  | .definedNat _ _ :: more => heldValues more

/-- Check that a slice `(k2, o, l)` covers the whole region `k1` (`k1 == k2`, `o = 0`, `l = regionLength`). -/
def sameRegionSlice (ctx : Ctx) (facts : List Row) (k1 k2 : Nat) (o l : Row) : V Unit :=
  if k1 == k2 then
    match ctx.contract.regions[k1]? with
    | some (_, lenR) => do
      entailAs "same" facts o
      entailAs "same" facts (Lin.sub (Lin.const 0) o)
      entailAs "same" facts (Lin.sub l lenR.row)
      entailAs "same" facts (Lin.sub lenR.row l)
    | none => refuse "two uses of a definition with other things"
  else refuse "two uses of a definition with other things"

mutual
/-- Pure `plain`-fact check that two `SVal`s denote the same mathematical value (ignoring `.put` clean marks). -/
def mutArgPlainEq (facts : List Row) : SVal → SVal → Bool
  | .lin r1, .lin r2 => r1 == r2 || (plain facts (Lin.sub r1 r2) && plain facts (Lin.sub r2 r1))
  | .region k1, .region k2 => k1 == k2
  | .slice k1 o1 l1, .slice k2 o2 l2 =>
    k1 == k2 &&
    (o1 == o2 || (plain facts (Lin.sub o1 o2) && plain facts (Lin.sub o2 o1))) &&
    (l1 == l2 || (plain facts (Lin.sub l1 l2) && plain facts (Lin.sub l2 l1)))
  | .bool b1, .bool b2 => b1 == b2
  | .inRun w1, .inRun w2 => w1 == w2
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2 => n1 == n2 && f1 == f2 && mutArgsPlainEq facts a1 a2
  | .put b1 o1 v1 _, .put b2 o2 v2 _ =>
    mutArgPlainEq facts b1 b2 &&
    (o1 == o2 || (plain facts (Lin.sub o1 o2) && plain facts (Lin.sub o2 o1))) &&
    (v1 == v2 || (plain facts (Lin.sub v1 v2) && plain facts (Lin.sub v2 v1)))
  | a, b => a == b

def mutArgsPlainEq (facts : List Row) : List SVal → List SVal → Bool
  | [], [] => true
  | a :: ra, b :: rb => mutArgPlainEq facts a b && mutArgsPlainEq facts ra rb
  | _, _ => false
end

mutual
/-- Search a witnessed `SVal` tree for any `.mutCall n' f' vs'` matching `f` and `args` under `plain` facts. -/
def findAnyMutCallIn (facts : List Row) (f : String) (args : List SVal) : SVal → Option SVal
  | .mutCall n' f' vs' =>
    if f' == f && mutArgsPlainEq facts vs' args then some (.mutCall n' f' vs')
    else findAnyMutCallInList facts f args vs'
  | .put base _ _ _ => findAnyMutCallIn facts f args base
  | _ => none

def findAnyMutCallInList (facts : List Row) (f : String) (args : List SVal) : List SVal → Option SVal
  | [] => none
  | v :: more =>
    match findAnyMutCallIn facts f args v with
    | some m => some m
    | none => findAnyMutCallInList facts f args more
end

/-- Search `s.spec` call arguments for an already-witnessed `.mutCall` matching `f(args)`. -/
def findMutCallInSpec (facts : List Row) (f : String) (args : List SVal) : List SFact → Option SVal
  | [] => none
  | .value c _ :: more =>
    match findAnyMutCallInList facts f args c.args with
    | some m => some m
    | none => findMutCallInSpec facts f args more
  | .same a b :: more =>
    match findAnyMutCallInList facts f args a.args with
    | some m => some m
    | none =>
      match findAnyMutCallInList facts f args b.args with
      | some m => some m
      | none => findMutCallInSpec facts f args more
  | .definedNat c _ :: more =>
    match findAnyMutCallInList facts f args c.args with
    | some m => some m
    | none => findMutCallInSpec facts f args more
  | .neq _ :: more => findMutCallInSpec facts f args more

/-- Find an already-witnessed `.mutCall` matching `f(args)` in `s.muts`, `s.spec`, or `s.mutBytes`. -/
def findWitnessedMutCall (s : Sym) (f : String) (args : List SVal) : Option SVal :=
  match s.muts.findSome? (fun e => findAnyMutCallIn s.facts f args e.2.1) with
  | some m => some m
  | none =>
    match findMutCallInSpec s.facts f args s.spec with
    | some m => some m
    | none => s.mutBytes.findSome? (fun e => findAnyMutCallIn s.facts f args e.2.1)

/-- The things two uses of a definition are used with are the same: the same run of bytes, the same truth,
or numbers shown equal. -/
def sameArgs (ctx : Ctx) (facts : List Row) : List SVal → List SVal → V Unit
  | [], [] => pure ()
  | .lin a :: as, .lin b :: bs => do
    entailAs "same" facts (Lin.sub a b)
    entailAs "same" facts (Lin.sub b a)
    sameArgs ctx facts as bs
  | .slice k1 o1 l1 :: as, .slice k2 o2 l2 :: bs =>
    if k1 == k2 then do
      entailAs "same" facts (Lin.sub o1 o2)
      entailAs "same" facts (Lin.sub o2 o1)
      entailAs "same" facts (Lin.sub l1 l2)
      entailAs "same" facts (Lin.sub l2 l1)
      sameArgs ctx facts as bs
    else refuse "two uses of a definition with other things"
  | .region k1 :: as, .slice k2 o2 l2 :: bs => do
    sameRegionSlice ctx facts k1 k2 o2 l2
    sameArgs ctx facts as bs
  | .slice k1 o1 l1 :: as, .region k2 :: bs => do
    sameRegionSlice ctx facts k2 k1 o1 l1
    sameArgs ctx facts as bs
  | a :: as, b :: bs => if mutArgPlainEq facts a b then sameArgs ctx facts as bs else refuse "two uses of a definition with other things"
  | _, _ => refuse "two uses of a definition with other things"

/-- Count how many argument positions of two calls are syntactically equal. -/
def sameArgMatches : List SVal → List SVal → Nat
  | a :: as, b :: bs => (if a == b then 1 else 0) + sameArgMatches as bs
  | _, _ => 0

/-- Fast necessary check for `sameUse` pair scoring and `need held` candidate filtering:
rejects call pairs whose literal-constant, region, or boolean arguments visibly disagree. -/
def argsCouldMatch : List SVal → List SVal → Bool
  | .lin a :: as, .lin b :: bs =>
    (match Lin.isConst a, Lin.isConst b with | some ca, some cb => ca == cb | _, _ => true)
    && argsCouldMatch as bs
  | .region r1 :: as, .region r2 :: bs => r1 == r2 && argsCouldMatch as bs
  | .bool t1 :: as, .bool t2 :: bs => t1 == t2 && argsCouldMatch as bs
  | _ :: as, _ :: bs => argsCouldMatch as bs
  | [], [] => true
  | _, _ => false

/-- Whether a place carries prior output bytes (`s.wrote`) and range (`s.range`) across it. -/
abbrev Place.carriesOutput (p : Place) : Bool := p.wrote.isNone

/-- Lexicographic key for two same-name calls: compatible arguments beat non-compatible, then more
syntactically equal arguments win. -/
def pairKey (a b : SCall) : Bool × Nat :=
  (argsCouldMatch a.args b.args, sameArgMatches a.args b.args)

/-- Whether `(a, b)` strictly outranks `(ba, bb)` under `pairKey`. -/
def pairBetter (a b ba bb : SCall) : Bool :=
  let (ca, ma) := pairKey a b
  let (cb, mb) := pairKey ba bb
  (ca && !cb) || (ca == cb && ma > mb)

/-- Pick the best same-name, same-arity pair `(a, b)` with `a ∈ r1` and `b ∈ r2` by `pairKey`
(ties broken in favor of the earlier pair in `r1 × r2`, so direct `(c, c')` wins exact ties). -/
def bestSamePair (r1 r2 : List SCall) : Option (SCall × SCall) :=
  r1.foldl (fun best a =>
    r2.foldl (fun best b =>
      if a.f == b.f && a.args.length == b.args.length then
        match best with
        | none => some (a, b)
        | some (ba, bb) =>
          if pairBetter a b ba bb then some (a, b) else best
      else best) best) none

/-- Check whether two call equivalence classes `r1` and `r2` share a compatible same-name,
same-arity call pair (advice candidate filter). -/
def sameReachMatch (r1 r2 : List SCall) : Bool :=
  r1.any fun a => r2.any fun b =>
    a.f == b.f && a.args.length == b.args.length && argsCouldMatch a.args b.args

/-- Two uses have the same value: `c` reaches `c'` by `SFact.same`, or some `a` reachable from `c`
and `b` reachable from `c'` are of the same definition with arguments shown equal by `s.facts`. -/
def sameUse (ctx : Ctx) (s : Sym) (c c' : SCall) : V Unit :=
  let reachC := reach s.spec (s.spec.length + 1) [c]
  if reachC.contains c' then pure ()
  else
    let reachC' := reach s.spec (s.spec.length + 1) [c']
    match bestSamePair reachC reachC' with
    | some (a, b) => withMeta ctx s (sameArgs ctx s.facts a.args b.args)
    | none => refuse "the value held is of another use"

/-- The value of a use of a definition, where a number is needed: the one held for it; or, where the proof
says which (`held K`), the K-th value held, shown to be of a use with the same value; or, where permitted
and the proof says `hold`, a fresh non-negative (or 0..255 byte) symbol held for it without unfolding; or,
where the proof says to open it (`open`), the value its definition then gives it (`deeper` opens it),
following chained tail-calls up to `fuel` deep. -/
def heldForWith (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (holdOk : Bool) (hi : Option Nat)
    (fuel : Nat) (seenF : List String) (s : Sym) (c : SCall) (autoKnown : Bool := true) : V (Row × Sym) :=
  match (if autoKnown then knownValue s.spec c else none) with
  | some v => pure (v, s)
  | none =>
    match fuel with
    | 0 => refuse "definitions opened one inside another, too many deep"
    | fuel + 1 => do
      let kd := knownDefinedNat s.spec c
      let canHold := holdOk || hi.isSome || kd.isSome
      let effHi := match kd with | some hi' => mergeHi hi hi' | none => hi
      match ← pop with
      | some (.tag name k) =>
        if name == "held" then
          match (heldValues s.spec)[k]? with
          | some (c', v) => do
            sameUse ctx s c c'
            pure (v, s)
          | none => refuse "no such value is held"
        else if name == "hold" then
          if canHold then pure (holdCallRow s c effHi)
          else refuse "cannot hold a use of a definition here"
        else if name == "open" || name == "open_eq" then
          let target : Option SCall :=
            if name == "open" then some c
            else (reach s.spec (s.spec.length + 1) [c])[k]?
          match target with
          | some c' => do
            let (s', hi2) ← deeper s c'
            match knownValue s'.spec c' with
            | some v => pure (v, s')
            | none =>
              match s'.spec with
              | .same c1 c2 :: _ =>
                if c1 == c' then heldForWith ctx deeper holdOk (mergeHi hi hi2) fuel (c'.f :: seenF) s' c2
                else refuse "a use of a definition opened where a number is needed, and its value is still no number"
              | _ => refuse "a use of a definition opened where a number is needed, and its value is still no number"
          | none => refuse "no such equal use is known"
        else if name == "open_held" then
          match (heldValues s.spec)[k]? with
          | some (c', _) => do
            let (s', _) ← deeper s c'
            heldForWith ctx deeper holdOk hi fuel seenF s' c false
          | none => refuse "no such held value to open"
        else refuse "a number is expected (or a use of a definition whose value is held)"
      | some _ => refuse "a number is expected (or a use of a definition whose value is held)"
      | none =>
        let reachC := reach s.spec (s.spec.length + 1) [c]
        let activeReachC := reachC.filter fun m => !seenF.contains m.f
        let ms := (heldValues s.spec).zipIdx.filterMap fun ((c', _), k) =>
          if !seenF.contains c'.f &&
             (reachC.contains c' || sameReachMatch activeReachC (reach s.spec (s.spec.length + 1) [c']))
          then some (toString k) else none
        let eqs := reachC.zipIdx.filterMap fun (m, k) =>
          if k > 0 && !seenF.contains m.f then some (toString k) else none
        let holdLine := if canHold then "h 1\n" else ""
        let eqLine := if eqs.isEmpty then "" else s!"e {String.intercalate " " eqs}\n"
        fun _ => .error s!"need held\nc {(heldValues s.spec).length}\nm {String.intercalate " " ms}\n{holdLine}{eqLine}{ctx.advice.heldMeta s c}"

def HELD_FUEL : Nat := 64

def heldFor (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (holdOk : Bool) (hi : Option Nat) (s : Sym) (c : SCall) : V (Row × Sym) :=
  heldForWith ctx deeper holdOk hi HELD_FUEL [] s c

/-- A result where a number is needed: a number, or a use of a definition whose value is held or found. -/
def numberVWith (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (holdOk : Bool) (s : Sym) : SRes → V (Row × Sym)
  | .val (.lin x) => pure (x, s)
  | .tail c hi => heldFor ctx deeper holdOk hi s c
  | _ => refuse "a number is expected (or a use of a definition whose value is held)"

def numberV (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (s : Sym) : SRes → V (Row × Sym) :=
  numberVWith ctx deeper false s

/-- A result as one of the things a definition is used with: a value, an already-witnessed mutable
byte-list call, or a scalar use whose value is held or found. -/
def argumentV (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (s : Sym) : SRes → V (SVal × Sym)
  | .val v => pure (v, s)
  | .tail c hi =>
    match findWitnessedMutCall s c.f c.args with
    | some m => pure (m, s)
    | none => do
      let (v, s) ← heldFor ctx deeper false hi s c
      pure (.lin v, s)
  | .list _ => refuse "a use of a definition inside another, whose value is not held"
  | .bit _ => refuse "a bit condition where a value is expected"

/-- If `d` is a zero-argument integer constant definition (`const C = n`, `0 ≤ n`) called with no arguments, return `some n`. -/
def constDefNum (d : Def) (vs : List SVal) : Option Int :=
  match d.params, vs, d.body with
  | [], [], .num n => if 0 ≤ n then some n else none
  | _, _, _ => none

/-- An aligned read of an entire sequence element gives back the defining call.
    Match the expression itself, never the name of its definition. -/
def leReadExpr (b o : String) : Nat → SExpr
  | 0 => .index (.name b) (.name o)
  | k + 1 => .bin "+" (leReadExpr b o k) (.bin "*" (.num ((256 ^ (k+1) : Nat) : Int))
      (.index (.name b) (.bin "+" (.name o) (.num ((k+1 : Nat) : Int)))))

def isLeReadDef (d : Def) (eb : Nat) : Bool :=
  match d.params with
  | [b, o] => b != o && (eb == 2 || eb == 4 || eb == 8) && decide (d.body = leReadExpr b o (eb - 1))
  | _ => false

def scall (ctx : Ctx) (f : String) (vs : List SVal) (s : Sym) : V (SRes × Sym) :=
  if f == "len" then
    match vs with
    | [.region r] =>
      match ctx.contract.regions[r]? with
      | some (_, len) => pure (.val (.lin len.row), s)
      | none => refuse "no such run of bytes"
    | [.slice r _ slen] =>
      match ctx.contract.regions[r]? with
      | some _ => do
        entail s.facts slen
        pure (.val (.lin slen), s)
      | none => refuse "no such run of bytes"
    | [.seq len _ _ eb] => pure (.val (.lin (Lin.const (len * eb))), s)
    | [.inRun w] =>
      match ctx.contract.outs[w]? with
      | some (_, _, n) => pure (.val (.lin (Lin.const n)), s)
      | none => refuse "no such mutable run of bytes"
    | [.mutCall len _ _] => pure (.val (.lin (Lin.const len)), s)
    | [.put base _ _ _] =>
      match mutValLen ctx base with
      | some n => pure (.val (.lin (Lin.const n)), s)
      | none => refuse "the length of what is no run of bytes"
    | _ => refuse "the length of what is no run of bytes"
  else if own.contains f then refuse s!"{f}, of the language's own: not here yet"
  else match findDef ctx.defs f with
    | some d =>
      match constDefNum d vs with
      | some n => pure (.val (.lin (Lin.const n)), s)
      | none =>
        let ordinary := if d.params.length == vs.length then pure (SRes.tail ⟨f, vs⟩ none, s)
                        else refuse s!"{f} takes another number of things"
        match vs with
        | [.seq len g gargs eb, .lin off] =>
          let (q, rem) := Lin.splitMod off (eb : Int)
          if isLeReadDef d eb && Lin.isConst rem == some 0 then do
            entail s.facts q
            entail s.facts (Lin.sub (Lin.const ((len : Int) - 1)) q)
            pure (.tail ⟨g, gargs.map fun a => a.getD (.lin q)⟩ (some (2 ^ (8 * eb))), s)
          else ordinary
        | _ => ordinary
    | none => refuse s!"no definition {f}"

/-- Little-endian byte `lane` of nonnegative row `v` via memoized `/ 256` steps. -/
def symByteLane (s : Sym) (v : Row) : Nat → Row × Sym
  | 0 => let (_, r, s') := symDivide s v 256; (r, s')
  | lane + 1 => let (q, _, s1) := symDivide s v 256; symByteLane s1 q lane

/-- Look up a memoized byte unknown in `mutBytes` for a deferred call `c` at offset `o`. -/
def lookupMutCallByte (facts : List Row) (c : SCall) (o : Row) : List (Nat × SVal × Row) → Option Nat
  | [] => none
  | (v, .mutCall _ f args, o') :: rest =>
    if f == c.f && mutArgsPlainEq facts args c.args &&
       (o == o' || (plain facts (Lin.sub o o') && plain facts (Lin.sub o' o))) then some v
    else lookupMutCallByte facts c o rest
  | _ :: rest => lookupMutCallByte facts c o rest

/-- Apply `[idx, val, ...]` byte updates onto a mutable byte-list `SVal` of length `n`. -/
def applyPuts (facts : List Row) (n : Nat) : SVal → List SVal → V SVal
  | cur, [] => pure cur
  | cur, .lin io :: .lin vo :: rest => do
    entail facts io
    entail facts (Lin.sub (Lin.const ((n : Int) - 1)) io)
    entail facts vo
    entail facts (Lin.sub (Lin.const 255) vo)
    applyPuts facts n (.put cur io vo false) rest
  | _, _ => refuse "a list with places replaced expects index-value pairs"

/-- An expression of the specification, on symbols. `deeper`: how a use of a definition whose value is
needed and not held is opened. `holdOk`: true only on the unconditionally evaluated scalar spine of a
verified callee's `returns` expression, where sub-calls are known defined and non-negative. -/
def sevalWith (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (holdOk : Bool) (env : List (String × SVal)) : Sym → SExpr → V (SRes × Sym)
  | s, .num n => if n < 0 then refuse "a number below zero" else pure (.val (.lin (Lin.const n)), s)
  | s, .name x =>
    match env.lookup x with
    | some v => pure (.val v, s)
    | none => refuse s!"the name {x} stands for nothing here"
  | s, .bin op a b => do
    let (x, s) ← sevalWith ctx deeper holdOk env s a
    let (y, s) ← sevalWith ctx deeper holdOk env s b
    let (x, s) ← numberVWith ctx deeper holdOk s x
    let (y, s) ← numberVWith ctx deeper holdOk s y
    if op == "%" then smod s x y
    else if op == "/" then sdiv s x y
    else if op == "^" then sxor s x y
    else if op == "*%" then smul64 s x y
    else if op == "&" then sand s x y
    else if op == "|" then sor s x y
    else withMeta ctx s (sbin op s x y)
  | s, .ifx c a b => do
    let (c, s) ← sevalWith ctx deeper holdOk env s c
    match c with
    | .val (.bool t) => do
      let (r, s) ← if t then sevalWith ctx deeper holdOk env s a else sevalWith ctx deeper holdOk env s b
      match r with
      | .list _ => refuse "a list of things where a value is expected"
      | _ => pure (r, s)
    | .bit r => do
      let (ra, s) ← sevalWith ctx deeper false env s a
      let (rb, s) ← sevalWith ctx deeper false env s b
      match ra, rb with
      | .bit xa, .val (.bool false) =>
        let (rv, s') := symAndBitKnown s r xa; pure (.bit rv, s')
      | .val (.bool true), .bit xb =>
        let (rv, s') := symOrBitKnown s r xb; pure (.bit rv, s')
      | .val (.bool false), .bit xb =>
        let (rv, s') := symAndBitKnown s (Lin.sub (Lin.const 1) r) xb; pure (.bit rv, s')
      | .bit xa, .val (.bool true) =>
        let (rv, s') := symOrBitKnown s (Lin.sub (Lin.const 1) r) xa; pure (.bit rv, s')
      | .val (.bool true), .val (.bool false) => pure (.bit r, s)
      | .val (.bool false), .val (.bool true) => pure (.bit (Lin.sub (Lin.const 1) r), s)
      | .val (.bool true), .val (.bool true) => pure (.val (.bool true), s)
      | .val (.bool false), .val (.bool false) => pure (.val (.bool false), s)
      | .bit xa, .bit xb => do
        let lt ← isBelow s.facts r (Lin.const 1)
        pure (if lt then .bit xb else .bit xa, s)
      | _, _ => do
        let (xa, s) ← numberV ctx deeper s ra
        let (xb, s) ← numberV ctx deeper s rb
        match Lin.isConst xa, Lin.isConst xb with
        | some ka, some kb =>
          pure (.val (.lin (Lin.add (Lin.const kb) (Lin.scale (ka - kb) r))), s)
        | _, _ =>
          if Lin.isConst xa = some 0 && isBit s.facts xb then
            let (rv, s') := symAndBitKnown s (Lin.sub (Lin.const 1) r) xb
            pure (.val (.lin rv), s')
          else if Lin.isConst xb = some 0 && isBit s.facts xa then
            let (rv, s') := symAndBitKnown s r xa
            pure (.val (.lin rv), s')
          else if Lin.isConst xa = some 1 && isBit s.facts xb then
            let (rv, s') := symOrBitKnown s r xb
            pure (.val (.lin rv), s')
          else if Lin.isConst xb = some 1 && isBit s.facts xa then
            let (rv, s') := symOrBitKnown s (Lin.sub (Lin.const 1) r) xa
            pure (.val (.lin rv), s')
          else do
            let lt ← isBelow s.facts r (Lin.const 1)
            pure (.val (.lin (if lt then xb else xa)), s)
    | _ => refuse "a condition that is not true or false"
  | s, .index a i => do
    let (a, s) ← sevalWith ctx deeper false env s a
    let (i, s) ← sevalWith ctx deeper holdOk env s i
    let (o, s) ← numberVWith ctx deeper holdOk s i
    match a with
    | .val (.region r) => do
      let (v, s) ← readByte ctx s r o
      pure (.val (.lin v), s)
    | .val (.slice r off slen) => do
      entail s.facts off
      entail s.facts o
      entail s.facts (Lin.sub (Lin.sub slen (Lin.const 1)) o)
      let (v, s) ← readByte ctx s r (Lin.add off o)
      pure (.val (.lin v), s)
    | .val (.seq len f args eb) => do
      let total : Nat := len * eb
      entail s.facts o
      entail s.facts (Lin.sub (Lin.const ((total : Int) - 1)) o)
      if eb == 1 then
        pure (.tail ⟨f, args.map fun a => a.getD (.lin o)⟩ (some 256), s)
      else if eb == 2 || eb == 4 || eb == 8 then
        let (q, rem) := Lin.splitMod o (eb : Int)
        match Lin.isConst rem with
        | some lane =>
          if 0 ≤ lane && lane < (eb : Int) then
            let call : SCall := ⟨f, args.map fun a => a.getD (.lin q)⟩
            let (v, s) ← heldFor ctx deeper true (some (2 ^ (8 * eb))) s call
            let (b, s) := symByteLane s v lane.toNat
            pure (.val (.lin b), s)
          else refuse "a byte of a strided local buffer requires a constant byte lane"
        | none => refuse "a byte of a strided local buffer requires a constant byte lane"
      else refuse "a byte of what is no run of bytes"
    | .val (.inRun w) => do
      let (v, s) ← readInRunByte ctx s w o
      pure (.val (.lin v), s)
    | .val (.mutCall len f args) => do
      let (v, s) ← readBaseMutByte s (.mutCall len f args) len o
      pure (.val (.lin v), s)
    | .val (.put base p v c) =>
      match mutValLen ctx base with
      | some n => do
        entail s.facts o
        entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) o)
        let (b, s) ← readMutByte ctx s (.put base p v c) o
        pure (.val (.lin b), s)
      | none => refuse "a byte of what is no run of bytes"
    | .tail c _ =>
      match lookupMutCallByte s.facts c o s.mutBytes with
      | some v => pure (.val (.lin (Lin.var v)), s)
      | none => refuse "a byte of what is no run of bytes"
    | _ => refuse "a byte of what is no run of bytes"
  | s, .call f args => do
    let (vs, s) ← sevalWith ctx deeper false env s args
    match vs with
    | .list vs => scall ctx f vs s
    | _ => refuse "a definition used with what is no list of things"
  | _, .list _ => refuse "a list written out where a number or a use of a definition is expected"
  | s, .nil => pure (.list [], s)
  | s, .cons a rest => do
    let (v, s) ← sevalWith ctx deeper false env s a
    let (vs, s) ← sevalWith ctx deeper false env s rest
    let (v, s) ← argumentV ctx deeper s v
    match vs with
    | .list vs => pure (.list (v :: vs), s)
    | _ => refuse "what a definition is used with is no list of things"
  | s, .letx x e rest => do
    let (v, s) ← sevalWith ctx deeper false env s e
    match v with
    | .val (.bool _) => refuse "a boolean value cannot be bound by `let`"
    | _ => do
      let (v, s) ← argumentV ctx deeper s v
      let (r, s) ← sevalWith ctx deeper holdOk ((x, v) :: env) s rest
      match r with
      | .list _ => refuse "a list of things where a value is expected"
      | _ => pure (r, s)
  | _, .each _ _ _ _ => refuse "a list made thing by thing: not here yet"
  | s, .slice a lo hi => do
    let (a, s) ← sevalWith ctx deeper false env s a
    let (lo, s) ← sevalWith ctx deeper false env s lo
    let (hi, s) ← sevalWith ctx deeper false env s hi
    let (lo, s) ← numberV ctx deeper s lo
    let (hi, s) ← numberV ctx deeper s hi
    match a with
    | .val (.region r) =>
      match ctx.contract.regions[r]? with
      | some (_, lenR) => do
        entail s.facts lo
        entail s.facts (Lin.sub hi lo)
        entail s.facts (Lin.sub lenR.row hi)
        pure (.val (.slice r lo (Lin.sub hi lo)), s)
      | none => refuse "no such run of bytes"
    | .val (.slice r off slen) =>
      match ctx.contract.regions[r]? with
      | some _ => do
        entail s.facts off
        entail s.facts lo
        entail s.facts (Lin.sub hi lo)
        entail s.facts (Lin.sub slen hi)
        pure (.val (.slice r (Lin.add off lo) (Lin.sub hi lo)), s)
      | none => refuse "no such run of bytes"
    | _ => refuse "a part of a list: not here yet"
  | s, .withx a puts => do
    let (av, s) ← sevalWith ctx deeper false env s a
    let (pv, s) ← sevalWith ctx deeper false env s puts
    match av, pv with
    | .val mv, .list ps =>
      match mutValLen ctx mv with
      | some n => do
        let mv' ← applyPuts s.facts n mv ps
        pure (.val mv', s)
      | none => refuse "a list with places replaced: expected a mutable byte run"
    | _, _ => refuse "a list with places replaced: expected a mutable byte run"
  | _, .record _ _ => refuse "a record: not here yet"
  | _, .field _ _ => refuse "a field of a record: not here yet"
  | _, .theNumber _ _ _ _ _ => refuse "`the least number`: not here yet"
  | _, .thePower _ _ _ => refuse "`the greatest power of two`: not here yet"

/-- A use of a definition, opened once: a fact of what it is the same as, or of its value, plus any
optional strict upper bound (`some n` means Nat `< n`) on a tail-call result. -/
def openCallWith (ctx : Ctx) (deeper : Sym → SCall → V (Sym × Option Nat)) (s : Sym) (c : SCall) : V (Sym × Option Nat) :=
  match findDef ctx.defs c.f with
  | none => refuse s!"no definition {c.f}"
  | some d =>
    if d.params.length != c.args.length then refuse s!"{c.f} takes another number of things" else do
      let holdOk := ((knownDefinedNat s.spec c).isSome || (knownValue s.spec c).isSome) &&
        c.args.all (fun | .lin r => knownNonneg s r || plain s.facts r | _ => true)
      let (res, s) ← sevalWith ctx deeper holdOk (d.params.zip c.args) s d.body
      match res with
      | .tail c' hi =>
        let eff := match knownDefinedNat s.spec c with
          | some hi0 => some (mergeHi hi0 hi)
          | none => if hi.isSome then some hi else none
        let sp := match eff with
          | some hi' => .same c c' :: .definedNat c' hi' :: s.spec
          | none => .same c c' :: s.spec
        pure ({ s with spec := sp }, hi)
      | .val (.lin v) =>
        let eqs := ((reach s.spec (s.spec.length + 1) [c]).filterMap (knownValue s.spec)).flatMap fun v0 =>
          [Lin.sub v0 v, Lin.sub v v0]
        pure ({ s with spec := .value c v :: s.spec, facts := eqs ++ s.facts }, none)
      | _ => refuse "a definition whose value is no number: not here yet"

/-- Opening a use of a definition, the uses met inside it opened in turn where the proof says so, to so
many deep. -/
def opener (ctx : Ctx) : Nat → Sym → SCall → V (Sym × Option Nat)
  | 0 => fun _ _ => refuse "definitions opened one inside another, too many deep"
  | n + 1 => openCallWith ctx (opener ctx n)

def seval (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V (SRes × Sym) :=
  sevalWith ctx (opener ctx DEEP) false env s e

def sevalAssume (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V (SRes × Sym) :=
  sevalWith ctx (opener ctx DEEP) true env s e

def openCall (ctx : Ctx) (s : Sym) (c : SCall) : V Sym := do
  let (s', _) ← openCallWith ctx (opener ctx DEEP) s c
  pure s'

def holdsSpec (facts : List SFact) : SFact → Bool
  | .same a b => (reach facts (facts.length + 1) [a]).contains b
  | .value c v => (reach facts (facts.length + 1) [c]).any fun c' => facts.contains (.value c' v)
  | .neq _ => false
  | .definedNat _ _ => false

def callsIn : SFact → List SCall
  | .same a b => [a, b]
  | .value c _ => [c]
  | .neq _ => []
  | .definedNat _ _ => []

def callsOf (facts : List SFact) (goal : SFact) : List SCall :=
  ((facts.reverse ++ [goal]).map callsIn).flatten.foldl (fun l c => insert c l) []

/-- A fact of a value, from the K-th value held: that one is of a use with the same value, and the two
values are shown equal. -/
def carry (ctx : Ctx) (s : Sym) (goal : SFact) (k : Nat) : V Unit :=
  match goal, (heldValues s.spec)[k]? with
  | .value c v, some (c', v') => do
    sameUse ctx s c c'
    withMeta ctx s (entail s.facts (Lin.sub v v'))
    withMeta ctx s (entail s.facts (Lin.sub v' v))
  | _, _ => refuse "no such value is held, or the fact is not of a value"

mutual
/-- Quick syntactic/linear filter: can two symbolic arguments possibly be shown equal by `sameUse`?
(Prover advice only: never affects verifier soundness.) -/
def svalCouldMatch (linFacts : List Row) : SVal → SVal → Bool
  | .lin a, .lin b =>
    let d := Lin.sub a b
    match Lin.isConst d with
    | some k => k == 0
    | none =>
      !(plain linFacts (Lin.sub d (Lin.const 1)) ||
        plain linFacts (Lin.sub (Lin.sub b a) (Lin.const 1)))
  | .region k1, .region k2 => k1 == k2
  | .slice k1 _ _, .slice k2 _ _ => k1 == k2
  | .region k1, .slice k2 _ _ => k1 == k2
  | .slice k1 _ _, .region k2 => k1 == k2
  | .bool b1, .bool b2 => b1 == b2
  | .seq n1 f1 a1 e1, .seq n2 f2 a2 e2 => n1 == n2 && e1 == e2 && f1 == f2 && a1 == a2
  | .inRun w1, .inRun w2 => w1 == w2
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2 => n1 == n2 && f1 == f2 && callArgsCouldMatch linFacts a1 a2
  | .put b1 o1 v1 _, .put b2 o2 v2 _ =>
      svalCouldMatch linFacts b1 b2 && svalCouldMatch linFacts (.lin o1) (.lin o2) && svalCouldMatch linFacts (.lin v1) (.lin v2)
  | _, _ => false

def callArgsCouldMatch (linFacts : List Row) : List SVal → List SVal → Bool
  | [], [] => true
  | a :: as, b :: bs => svalCouldMatch linFacts a b && callArgsCouldMatch linFacts as bs
  | _, _ => false
end

/-- Pairs `(i, j)` of distinct calls of the same specification function whose arguments are not
already ruled unequal and which are not yet equated in `facts` (prover advice only). -/
def samePairs (linFacts : List Row) (facts : List SFact) (calls : List SCall) : String :=
  let indexed := calls.zipIdx
  let ps := indexed.foldl (fun acc (ci, i) =>
    let cands := indexed.filter fun (cj, j) =>
      i < j && ci.f == cj.f && callArgsCouldMatch linFacts ci.args cj.args
    if cands.isEmpty then acc
    else
      let comp := reach facts (facts.length + 1) [ci]
      cands.foldl (fun acc2 (cj, j) =>
        if !comp.contains cj then s!"{i} {j}" :: acc2 else acc2) acc) []
  String.intercalate " " ps.reverse

/-- A fact of the specification, from the facts held, uses of definitions the proof says to open (`open K`),
values held that the proof says to carry over (`carry K`), and congruent uses (`same (I * 256 + J)`). -/
def SPEC_FUEL : Nat := 64

def specGoal (ctx : Ctx) : Nat → Sym → SFact → V Sym
  | 0, _, _ => refuse "too many definitions opened for one fact"
  | fuel + 1, s, goal =>
    if holdsSpec s.spec goal then pure s else do
      match ← pop with
      | some (.tag name n) =>
        if name == "open" then
          match (callsOf s.spec goal)[n]? with
          | some c => do
            let s ← openCall ctx s c
            specGoal ctx fuel s goal
          | none => refuse "no such use of a definition to open"
        else if name == "carry" then do
          carry ctx s goal n
          pure s
        else if name == "same" then
          let calls := callsOf s.spec goal
          match calls[n / 256]?, calls[n % 256]? with
          | some ci, some cj => do
            sameUse ctx s ci cj
            specGoal ctx fuel { s with spec := .same ci cj :: s.spec } goal
          | _, _ => refuse "no such pair of uses of a definition"
        else refuse "open, carry, or same is expected"
      | some _ => refuse "open, carry, or same is expected"
      | none =>
        let calls := callsOf s.spec goal
        let ps := samePairs s.facts s.spec calls
        let pline := if ps.isEmpty then "" else s!"p {ps}\n"
        let ys := match goal with
          | .value c _ =>
            let reachC := reach s.spec (s.spec.length + 1) [c]
            (heldValues s.spec).zipIdx.filterMap fun ((c', _), k) =>
              if reachC.contains c' || sameReachMatch reachC (reach s.spec (s.spec.length + 1) [c'])
              then some (toString k) else none
          | _ => []
        let mline := ctx.advice.specMeta s goal calls
        fun _ => .error s!"need spec\nc {calls.length}\no {SPEC_FUEL - 1 - fuel}\nh {(heldValues s.spec).length}\ny {String.intercalate " " ys}\n{pline}{mline}"

/-- What a line `fact …` of a place says: rows, and facts of the specification. -/
def assertion (ctx : Ctx) (env : List (String × SVal)) (s : Sym) : SExpr → V (List Row × List SFact × Sym)
  | .bin op a b => do
    let (x, s) ← seval ctx env s a
    let (y, s) ← seval ctx env s b
    match x, y with
    | .val (.lin x), .val (.lin y) =>
      if op == "==" then pure ([Lin.sub x y, Lin.sub y x], [], s)
      else if op == "<=" then pure ([Lin.sub y x], [], s)
      else if op == "<" then pure ([Lin.sub (Lin.sub y x) (Lin.const 1)], [], s)
      else if op == ">=" then pure ([Lin.sub x y], [], s)
      else if op == ">" then pure ([Lin.sub (Lin.sub x y) (Lin.const 1)], [], s)
      else refuse s!"a fact with {op}: not here yet"
    | .tail c _, .tail c' _ => if op == "==" then pure ([], [.same c c'], s) else refuse "two uses of definitions can only be said to be equal"
    | .tail c _, .val (.lin v) => if op == "==" then pure ([], [.value c v], s) else refuse "a use of a definition can only be said to be equal to a number"
    | .val (.lin v), .tail c _ => if op == "==" then pure ([], [.value c v], s) else refuse "a use of a definition can only be said to be equal to a number"
    | _, _ => refuse "a fact about what is no number"
  | _ => refuse "a fact that is no comparison"

def MAX_DISJ_BRANCHES : Nat := 8

/-- Show what an atomic assertion says of `s`. -/
def establishAtom (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V Sym := do
  let (rows, facts, s) ← assertion ctx env s e
  each (entail s.facts) rows
  fold (specGoal ctx SPEC_FUEL) s facts

def ESTABLISH_SPLIT_DEPTH : Nat := 4

/-- Show what an assertion (`Atom`, `&&`, `||`) says of `s`.
For `||`, consumes `t left`, `t right`, or (while `fuel > 0`) `t split` + `k ROW`
which proves the disjunction separately under `ROW ≥ 0` and `-1 - ROW ≥ 0`. -/
def establishCore (fuel : Nat) (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V Sym :=
  match e with
  | .bin op a b =>
    if op == "&&" then do
      let s1 ← establishCore fuel ctx env s a
      establishCore fuel ctx env s1 b
    else if op == "||" then fun items =>
      match pop items with
      | .error msg => .error msg
      | .ok (some (.tag nm k), items1) =>
        if k == 0 && nm == "left" then
          establishCore fuel ctx env s a items1
        else if k == 0 && nm == "right" then
          establishCore fuel ctx env s b items1
        else if nm == "split" then
          match fuel with
          | 0 => .error "disjunctive split depth limit exceeded"
          | fuel' + 1 =>
            match items1.line items1.next with
            | some (.know r) =>
              if r.coeff.length ≤ s.nvars then
                let items2 := { items1 with next := items1.next + 1 }
                match establishCore fuel' ctx env { s with facts := r :: s.facts } (.bin op a b) items2 with
                | .ok (_, items3) =>
                  match establishCore fuel' ctx env { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } (.bin op a b) items3 with
                  | .ok (_, items4) => .ok (s, items4)
                  | .error msg => .error msg
                | .error msg => .error msg
              else .error "split row references an unknown variable"
            | _ => .error "split expects a row (`k ...`)"
        else
          .error "expected `left`, `right`, or `split` for a disjunctive assertion"
      | .ok (some _, _) => .error "expected `left`, `right`, or `split` for a disjunctive assertion"
      | .ok (none, _) => .error "need disj\n"
    else establishAtom ctx env s (.bin op a b)
  | e => establishAtom ctx env s e
termination_by (fuel, sizeOf e)

/-- Show what an assertion says of `s` (allowing up to `ESTABLISH_SPLIT_DEPTH` linear splits at `||`). -/
def establish (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V Sym :=
  establishCore ESTABLISH_SPLIT_DEPTH ctx env s e

/-- Take what an atomic assertion says as known, of the state `s`. -/
def suppose (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V Sym := do
  let (rows, facts, s) ← assertion ctx env s e
  pure { s with facts := rows ++ s.facts, spec := facts ++ s.spec }

/-- Drop a contradictory branch immediately if `-1 >= 0` is plain. -/
def pruneBranch (s : Sym) : V (List Sym) := fun items =>
  if plain s.facts (Lin.const (-1)) then .ok ([], items) else .ok ([s], items)

/-- Flat-map a state-splitting action across a list of states, preserving left-to-right order and enforcing
`MAX_DISJ_BRANCHES`. -/
def flatMapBounded (f : Sym → V (List Sym)) : List Sym → V (List Sym)
  | [] => pure []
  | g :: rest => do
    let g1 ← f g
    let g2 ← flatMapBounded f rest
    let out := g1 ++ g2
    if out.length > MAX_DISJ_BRANCHES then refuse "disjunctive assertions exceeded branch cap (8)"
    else pure out

/-- Assume an assertion (`Atom`, `&&`, `||`), splitting on `||`, pruning contradictory branches
immediately, and enforcing `MAX_DISJ_BRANCHES`. -/
def supposeList (ctx : Ctx) (env : List (String × SVal)) : Sym → SExpr → V (List Sym)
  | s, .bin op a b =>
    if op == "&&" then do
      let ga ← supposeList ctx env s a
      flatMapBounded (fun g => supposeList ctx env g b) ga
    else if op == "||" then do
      let ga ← supposeList ctx env s a
      let gb ← supposeList ctx env s b
      let out := ga ++ gb
      if out.length > MAX_DISJ_BRANCHES then refuse "disjunctive assertions exceeded branch cap (8)"
      else pure out
    else do
      let s1 ← suppose ctx env s (.bin op a b)
      pruneBranch s1
  | s, e => do
    let s1 ← suppose ctx env s e
    pruneBranch s1

/-- Assume a list of assertions sequentially across a list of states, checking `MAX_DISJ_BRANCHES`. -/
def supposeMany (ctx : Ctx) (env : List (String × SVal)) : List Sym → List SExpr → V (List Sym)
  | gs, [] => pure gs
  | gs, e :: more => do
    let gs' ← flatMapBounded (fun g => supposeList ctx env g e) gs
    supposeMany ctx env gs' more

/-- Scalar-only symbolic argument environment (number arguments only). -/
def symScalarEnvIn (reg : Nat → Row) : List (String × Kind) → List Nat → List (String × SVal)
  | (x, .number) :: args, r :: regs => (x, .lin (reg r)) :: symScalarEnvIn reg args regs
  | _ :: args, _ :: regs => symScalarEnvIn reg args regs
  | _, _ => []

/-- Symbolic environment for checking `c.postFacts` at return `s` (entry scalar params + return value). -/
def retPostEnv (c : Contract) (s : Sym) : List (String × SVal) :=
  let base := symScalarEnvIn Lin.var c.args c.argRegs
  let withRes := if c.returns.isSome || c.result.isSome then ("result", .lin (s.reg c.retReg)) :: base else base
  match c.result with
  | some rn => if rn == "result" then withRes else (rn, .lin (s.reg c.retReg)) :: withRes
  | none => withRes

/-- Symbolic environment for assuming `c.postFacts` after a call (pre-call scalar args + post-call return). -/
def callPostEnv (c : Contract) (sBefore sAfter : Sym) : List (String × SVal) :=
  let base := symScalarEnvIn sBefore.reg c.args c.argRegs
  let withRes := if c.returns.isSome || c.result.isSome then ("result", .lin (sAfter.reg c.retReg)) :: base else base
  match c.result with
  | some rn => if rn == "result" then withRes else (rn, .lin (sAfter.reg c.retReg)) :: withRes
  | none => withRes

/-- Register holding scalar argument `x` (matching `symScalarEnvIn` / `scalarEnvIn` exactly). -/
def scalarArgReg : List (String × Kind) → List Nat → String → Option Nat
  | (y, .number) :: args, r :: regs, x => if x == y then some r else scalarArgReg args regs x
  | _ :: args, _ :: regs, x => scalarArgReg args regs x
  | _, _, _ => none

/-- Whether name `x` in a disjunctive `postfact` is guaranteed trace-clean at a call site. -/
def postFactCleanAtCall (c : Contract) (qAtCall : SMarks) (cleanRet : Bool) (x : String) : Bool :=
  if (c.returns.isSome || c.result.isSome) && (x == "result" || c.result == some x) then cleanRet
  else match scalarArgReg c.args c.argRegs x with
    | some r => qAtCall.regq.contains r
    | none => false

/-- Whether name `x` in a disjunctive place/join `fact` is guaranteed trace-clean under `q`. -/
def placeCleanName (ctx : Ctx) (p : Place) (q : SMarks) (x : String) : Bool :=
  match p.names.lookup x with
  | some r => q.regq.contains r
  | none =>
    match p.frameVars.lookup x with
    | some o => q.fq.contains o
    | none => ctx.contract.envArg x && !ctx.contract.hidden.contains x

/-! ## A list of the specification, on symbols -/

/-- The things of a list written out: numbers, each shown to be no less than zero. -/
def numbers (facts : List Row) : List SVal → V (List Row)
  | [] => pure []
  | .lin v :: more => do
    entail facts v
    let rest ← numbers facts more
    pure (v :: rest)
  | _ => refuse "a list written out of what are no numbers"

/-- Evaluate `n` consecutive elements `k, k + 1, …, k + n - 1` of `(each b x 0 hi)` inside `slist`,
checking each element is a non-negative linear expression. -/
def slistEach (ctx : Ctx) (env : List (String × SVal)) (x : String) (b : SExpr)
    (k : Nat) : Nat → Sym → V (List Row × Sym)
  | 0, s => pure ([], s)
  | n + 1, s => do
    let (v, s) ← seval ctx ((x, .lin (Lin.const (k : Int))) :: env) s b
    let (r, s) ← numberV ctx (opener ctx DEEP) s v
    entail s.facts r
    let (more, s) ← slistEach ctx env x b (k + 1) n s
    pure (r :: more, s)

/-- The list an expression is, thing by thing: a list written out; two lists joined; one of two lists, by
a condition; a local `let`; a comprehension from 0; a use of a definition, which is opened.
`fuel`: how deep this goes at most. -/
def slist (ctx : Ctx) : Nat → List (String × SVal) → Sym → SExpr → V (List Row × Sym)
  | 0, _, _, _ => refuse "a list defined deeper than this verifier follows"
  | _ + 1, env, s, .list items => do
    let (vs, s) ← seval ctx env s items
    match vs with
    | .list vs => do
      let rows ← numbers s.facts vs
      pure (rows, s)
    | _ => refuse "a list written out of what is no list of things"
  | fuel + 1, env, s, .bin op a b =>
    if op == "++" then do
      let (x, s) ← slist ctx fuel env s a
      let (y, s) ← slist ctx fuel env s b
      pure (x ++ y, s)
    else refuse "a list is expected"
  | fuel + 1, env, s, .ifx c a b => do
    let (c, s) ← seval ctx env s c
    match c with
    | .val (.bool t) => if t then slist ctx fuel env s a else slist ctx fuel env s b
    | _ => refuse "a condition that is not true or false"
  | fuel + 1, env, s, .letx x e rest => do
    let (v, s) ← seval ctx env s e
    match v with
    | .val (.bool _) => refuse "a boolean value cannot be bound by `let`"
    | _ => do
      let (v, s) ← argumentV ctx (opener ctx DEEP) s v
      slist ctx fuel ((x, v) :: env) s rest
  | _ + 1, env, s, .each b x (.num 0) (.num hi) =>
    if decide (0 ≤ hi) then slistEach ctx env x b 0 hi.toNat s
    else refuse "a list is expected"
  | fuel + 1, env, s, .call f args => do
    let (vs, s) ← seval ctx env s args
    match vs with
    | .list vs =>
      if f == "len" then refuse "a list is expected"
      else if own.contains f then refuse s!"{f}, of the language's own: not here yet"
      else match findDef ctx.defs f with
        | some d =>
          if d.params.length == vs.length then slist ctx fuel (d.params.zip vs) s d.body
          else refuse s!"{f} takes another number of things"
        | none => refuse s!"no definition {f}"
    | _ => refuse "a definition used with what is no list of things"
  | _, _, _, _ => refuse "a list is expected"

def LIST : Nat := 100

/-! ## Return, places, paths -/

/-- The contract's names at the return: those at entry, and the name `returns` gives the number returned. -/
def symEnvAfter (c : Contract) (s : Sym) : List (String × SVal) :=
  match c.result with
  | some name => (name, .lin (s.reg c.retReg)) :: symEnv c
  | none => symEnv c

/-- The run given to write of that name: which it is, and how many bytes. -/
def findOutNamed (name : String) : List (String × Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (x, _, n) :: more, k => if x == name then some (k, n) else findOutNamed name more (k + 1)

/-- The byte known written at that place of the run `w` (syntactic offset match). -/
def wroteAt (w : Nat) (place : Row) : List (Nat × Row × Row) → Option Row
  | [] => none
  | (w', o, x) :: more => if w' = w ∧ Lin.isConst (Lin.sub o place) = some 0 then some x else wroteAt w place more

/-- Fallback byte lookup using `constOf facts` when no syntactic offset match exists in `wrote`. -/
def wroteAtByFacts (facts : List Row) (w : Nat) (place : Row) : List (Nat × Row × Row) → Option Row
  | [] => none
  | (w', o, x) :: more =>
    if w' = w ∧ constOf facts (Lin.sub o place) = some 0 then some x
    else wroteAtByFacts facts w place more

/-- The byte known written at that place of the run `w`: prefers a syntactic match over the whole
list, falling back to `constOf facts` offset equality only on a syntactic miss. -/
def wroteAtWith (facts : List Row) (w : Nat) (place : Row) (wrote : List (Nat × Row × Row)) : Option Row :=
  match wroteAt w place wrote with
  | some x => some x
  | none => wroteAtByFacts facts w place wrote

/-- The things of a list are what is known written at the places from `lo + k` on of the run `w`. -/
def written (facts : List Row) (wrote : List (Nat × Row × Row)) (w : Nat) (lo : Row) : Nat → List Row → V Unit
  | _, [] => pure ()
  | k, v :: more =>
    match wroteAtWith facts w (Lin.add lo (Lin.const (k : Int))) wrote with
    | some x => do
      entail facts (Lin.sub x v)
      entail facts (Lin.sub v x)
      written facts wrote w lo (k + 1) more
    | none => refuse "an `ensures`: a byte of the run is not known written"

/-- Match a definition whose body is either `[b for x in 0..hi]` (`elemBytes = 1`)
or `le_bytes(eb, [b for x in 0..hi])` (`eb ∈ {1, 2, 4, 8}`). -/
def eachOfStrided (ctx : Ctx) (f : String) (n : Nat) : Option (List String × String × SExpr × Nat × Nat) :=
  if f == "len" || own.contains f then none
  else match findDef ctx.defs f with
    | some d =>
      if d.params.length != n then none
      else match d.body with
        | .each b x (.num 0) (.num hi) =>
          if decide (0 ≤ hi) then some (d.params, x, b, hi.toNat, 1) else none
        | .call "le_bytes" (.cons (.num eb) (.cons (.each b x (.num 0) (.num hi)) .nil)) =>
          if (eb == 1 || eb == 2 || eb == 4 || eb == 8) && decide (0 ≤ hi) then
            some (d.params, x, b, hi.toNat, eb.toNat)
          else none
        | _ => none
    | none => none

/-- Reconstruct an `eb`-byte little-endian value from `eb` consecutive written bytes in `wrote`
starting at byte offset `byteOff`. For `eb = 1`, returns the single byte directly. -/
def wroteElemAt (facts : List Row) (w : Nat) (byteOff : Row) (wrote : List (Nat × Row × Row)) : Nat → Option Row
  | 0 => some (Lin.const 0)
  | 1 => wroteAtWith facts w byteOff wrote
  | n + 1 =>
    match wroteAtWith facts w byteOff wrote, wroteElemAt facts w (Lin.add byteOff (Lin.const 1)) wrote n with
    | some b0, some hi => some (Lin.add b0 (Lin.scale 256 hi))
    | _, _ => none

/-- The elements `lo + k`, `lo + k + 1`, … (`count` of them, each `eb ∈ {1, 2, 4, 8}` little-endian bytes)
of run `w` are known written, each with the list's value `b` where `x` stands for the element index. -/
def filled (ctx : Ctx) (env : List (String × SVal)) (x : String) (b : SExpr) (w : Nat) (lo : Row) (eb : Nat := 1) (useSpec : Bool := false) : Nat → Nat → Sym → V Sym
  | _, 0, s => pure s
  | k, count + 1, s => do
    let here := Lin.add lo (Lin.const (k : Int))
    let byteOff := if eb == 1 then here else Lin.scale (eb : Int) here
    match wroteElemAt s.facts w byteOff s.wrote eb with
    | none => refuse "a place: a byte of the run is not known written"
    | some val => do
      let (res, s) ← seval ctx ((x, .lin here) :: env) s b
      let s ← match res with
        | .val (.lin v) => do
          entail s.facts (Lin.sub v val)
          entail s.facts (Lin.sub val v)
          pure s
        | .tail c hi =>
          if useSpec then specGoal ctx SPEC_FUEL s (.value c val)
          else do
            let (v, s) ← numberV ctx (opener ctx DEEP) s (.tail c hi)
            entail s.facts (Lin.sub v val)
            entail s.facts (Lin.sub val v)
            pure s
        | _ => refuse "a number is expected (or a use of a definition whose value is held)"
      filled ctx env x b w lo eb useSpec (k + 1) count s

/-- Evaluate `e.lo` and `e.hi` and show `lo == 0` and `top == hi`. -/
abbrev evalEnsureBounds (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (hi : Int) : V (Row × Sym) := do
  let (lo, s) ← seval ctx env s e.lo
  let (lo, s) ← numberV ctx (opener ctx DEEP) s lo
  let (top, s) ← seval ctx env s e.hi
  let (top, s) ← numberV ctx (opener ctx DEEP) s top
  entail s.facts lo
  entail s.facts (Lin.scale (-1) lo)
  entail s.facts (Lin.sub top (Lin.const hi))
  entail s.facts (Lin.sub (Lin.const hi) top)
  pure (lo, s)

/-- Count consecutive explicit bytes in `wrote` ending at `hi - 1` (up to `fuel`), for a prefix range plus
bounded explicit tail (`writes out[.. i]` followed by `out[hi - k .. hi)`). -/
def wroteTailCount (w : Nat) (wrote : List (Nat × Row × Row)) : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ => 0
  | hi + 1, fuel + 1 =>
    match wroteAt w (Lin.const (hi : Int)) wrote with
    | some _ => 1 + wroteTailCount w wrote hi fuel
    | none => 0

/-- Count consecutive explicit bytes in `wrote` starting at `j` below `hi` (up to `fuel`), for an explicit
prefix plus suffix range (`writes out[i ..]` with `out[0 .. k)` filled explicitly). -/
def wroteHeadCount (w : Nat) (wrote : List (Nat × Row × Row)) (hi : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, fuel + 1 =>
    if j < hi then
      match wroteAt w (Lin.const (j : Int)) wrote with
      | some _ => 1 + wroteHeadCount w wrote hi (j + 1) fuel
      | none => 0
    else 0

/-- Syntactically check whether `f` reaches an `(each b x 0 hi)` (`0 ≤ hi`) definition through at
most `fuel` forwarding definition calls (excluding `len` and `own`). Pure `Bool`: consumes no proof items. -/
def isEachDef (ctx : Ctx) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, f =>
    if f == "len" || own.contains f then false
    else match findDef ctx.defs f with
      | some d =>
        match d.body with
        | .each _ _ (.num 0) (.num hi) => decide (0 ≤ hi)
        | .call "le_bytes" (.cons (.num eb) (.cons (.each _ _ (.num 0) (.num hi)) .nil)) =>
          (eb == 1 || eb == 2 || eb == 4 || eb == 8) && decide (0 ≤ hi)
        | .call g _ => isEachDef ctx fuel g
        | _ => false
      | none => false

/-- Follow up to `fuel` forwarding definition calls (`def f(p) { g(args) }`) to reach an
`(each b x 0 hi)` or `(call le_bytes eb (each b x 0 hi))` (`0 ≤ hi`) definition, evaluating arguments
call-by-value at each hop. -/
def resolveEachCall (ctx : Ctx) (errMsg : String) :
    Nat → List (String × SVal) → Sym → SExpr → V (String × List SVal × Sym)
  | 0, _, _, _ => refuse errMsg
  | fuel + 1, env, s, .call f args =>
    if f == "len" || own.contains f then refuse errMsg
    else match findDef ctx.defs f with
      | none => refuse errMsg
      | some d => do
        let (vs, s) ← seval ctx env s args
        match vs with
        | .list vs =>
          if d.params.length != vs.length then refuse errMsg
          else match d.body with
            | .each _ _ (.num 0) (.num hi) =>
              if decide (0 ≤ hi) then pure (f, vs, s)
              else refuse errMsg
            | .call "le_bytes" (.cons (.num eb) (.cons (.each _ _ (.num 0) (.num hi)) .nil)) =>
              if (eb == 1 || eb == 2 || eb == 4 || eb == 8) && decide (0 ≤ hi) then pure (f, vs, s)
              else refuse errMsg
            | .call _ _ => resolveEachCall ctx errMsg fuel (d.params.zip vs) s d.body
            | _ => refuse errMsg
        | _ => refuse "a definition used with what is no list of things"
  | _, _, _, _ => refuse errMsg

/-- `ensures RUN[lo .. hi] = f(vs)` by what a place has said is written of the run: the same list, from
place 0 on, to its end (optionally completed by up to 64 consecutive explicit tail/head bytes when `eb = 1`). -/
def symEnsureRange (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (w : Nat) (rg : RangeF) (vs : List SVal) : V Sym :=
  if vs != rg.args then refuse "an `ensures`: the list is of other things than the place said"
  else match eachOfStrided ctx rg.f vs.length with
    | none => refuse "an `ensures`: no list made thing by thing"
    | some (params, x, b, hi, eb) =>
      if eb != rg.elemBytes then refuse "an `ensures`: element width disagrees with the written range"
      else do
        let (_, s) ← evalEnsureBounds ctx env s e (hi * eb)
        let tailK :=
          if eb != 1 || w != rg.w then 0
          else if rg.fromStart then wroteTailCount w s.wrote hi 64
          else wroteHeadCount w s.wrote hi 0 64
        entail s.facts (if rg.fromStart then Lin.sub rg.lo (Lin.const ((hi - tailK : Nat) : Int))
                        else Lin.sub (Lin.const (tailK : Int)) rg.lo)
        if w != rg.w then refuse "an `ensures`: another run than the place said"
        else if tailK == 0 then pure s
        else filled ctx (params.zip vs) x b w (Lin.const 0) 1 false (if rg.fromStart then hi - tailK else 0) tailK s

/-- Does `s.spec` hold any specification call value (scalar or sequence) that `filled` can match via `specGoal`? -/
def hasSeqHeld (sp : List SFact) : Bool :=
  !(heldValues sp).isEmpty

/-- `ensures RUN[lo .. hi] = f(vs)` where `f` is a list made thing by thing from `0` to `hi`, checked
directly against the bytes known written in `s.wrote` (e.g., straight-line `unroll` output stores without
a runtime loop). -/
def symEnsureFilled (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (w n : Nat) (f : String) (vs : List SVal) : V Sym :=
  match eachOfStrided ctx f vs.length with
  | none => refuse "an `ensures`: no list made thing by thing"
  | some (params, x, b, hi, eb) => do
    let (lo, s) ← evalEnsureBounds ctx env s e (hi * eb)
    if hi * eb > n then refuse "an `ensures`: list longer than the run"
    else filled ctx (params.zip vs) x b w (if eb == 1 then lo else Lin.const 0) eb (hasSeqHeld s.spec) 0 hi s

/-- Check every linear written-range argument is known `≥ 0` (directly as a 32-bit word or via `entail`). -/
def checkRangeArgsNonneg (s : Sym) : List SVal → V Unit
  | [] => pure ()
  | a :: rest => do
    match a with
    | .lin r => if !isWord32 s r then entail s.facts r
    | _ => pure ()
    checkRangeArgsNonneg s rest

/-- Check one element `idx` (universal symbolic `Lin.var` or concrete `Lin.const k`) of
`symEnsureRangeEquiv` (`bR[xR := idx] = bE[xE := idx]`). -/
def symEnsureRangePoint (ctx : Ctx) (paramsR : List String) (xR : String) (bR : SExpr)
    (rgArgs : List SVal) (paramsE : List String) (xE : String) (bE : SExpr)
    (vs : List SVal) (eb : Nat) (idx : Row) (s : Sym) : V Unit := do
  let (resR, s2) ← sevalAssume ctx ((xR, .lin idx) :: paramsR.zip rgArgs) s bR
  let bound : Nat := 256 ^ eb
  let (vR, s3) ← match resR with
    | .val (.lin r) => pure (r, s2)
    | .tail c _ =>
      let bv := Lin.var s2.nvars
      pure (bv, { s2 with
        nvars := s2.nvars + 1,
        facts := bv :: Lin.sub (Lin.const ((bound : Int) - 1)) bv :: s2.facts,
        spec := .value c bv :: .definedNat c (some bound) :: s2.spec })
    | _ => refuse "an `ensures`: written range element is no number"
  let (resE, s4) ← seval ctx ((xE, .lin idx) :: paramsE.zip vs) s3 bE
  match resE with
  | .val (.lin vE) => do
    entail s4.facts (Lin.sub vR vE)
    entail s4.facts (Lin.sub vE vR)
  | .tail cE _ => do
    let _ ← specGoal ctx SPEC_FUEL s4 (.value cE vR)
    pure ()
  | _ => refuse "an `ensures`: list element is no number"

/-- Check `n` consecutive concrete elements `k, k + 1, ..., k + n - 1` of `symEnsureRangeEquiv`
(selected by proof tag `t each` for small fixed-size ranges of at most 32 elements). -/
def symEnsureRangePoints (ctx : Ctx) (paramsR : List String) (xR : String) (bR : SExpr)
    (rgArgs : List SVal) (paramsE : List String) (xE : String) (bE : SExpr)
    (vs : List SVal) (eb : Nat) (s : Sym) : Nat → Nat → V Unit
  | _, 0 => pure ()
  | k, n + 1 => do
    symEnsureRangePoint ctx paramsR xR bR rgArgs paramsE xE bE vs eb (Lin.const (k : Int)) s
    symEnsureRangePoints ctx paramsR xR bR rgArgs paramsE xE bE vs eb s (k + 1) n

/-- `ensures RUN[0 .. hi*eb] = f(vs)` shown by pointwise equivalence against a completed written range `rg`
(`rg.w == w`, `rg.fromStart`, `rg.elemBytes == eb`, `rg.lo ≥ hi`), either under one fresh universal index
`0 ≤ idx < hi` or (when the proof gives `t each` and `hi ≤ 32`) element by element for `k = 0 .. hi - 1`. -/
def symEnsureRangeEquiv (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure)
    (_w n : Nat) (rg : RangeF) (f : String) (vs : List SVal) : V Sym :=
  match eachOfStrided ctx f vs.length, eachOfStrided ctx rg.f rg.args.length with
  | some (paramsE, xE, bE, hiE, ebE), some (paramsR, xR, bR, hiR, ebR) =>
    if hiE != hiR || ebE != ebR || ebR != rg.elemBytes || hiE * ebE > n then
      refuse "an `ensures`: list length or width disagrees with the written range"
    else do
      checkRangeArgsNonneg s rg.args
      let (_, s) ← evalEnsureBounds ctx env s e (hiE * ebE)
      entail s.facts (Lin.sub rg.lo (Lin.const (hiE : Int)))
      if hiE == 0 then pure s
      else fun items =>
        match items.line items.next with
        | some (.tag "each" _) =>
          if hiE ≤ 32 then
            let items1 := { items with next := items.next + 1 }
            match symEnsureRangePoints ctx paramsR xR bR rg.args paramsE xE bE vs ebE s 0 hiE items1 with
            | .ok (_, items2) => .ok (s, items2)
            | .error err => .error err
          else .error "each is only for ranges of at most 32 elements"
        | _ =>
          let idx := Lin.var s.nvars
          let s1 : Sym := { s with
            nvars := s.nvars + 1,
            facts := idx :: Lin.sub (Lin.const ((hiE : Int) - 1)) idx :: s.facts }
          match symEnsureRangePoint ctx paramsR xR bR rg.args paramsE xE bE vs ebE idx s1 items with
          | .ok (_, items2) => .ok (s, items2)
          | .error err => .error err
  | _, _ => refuse "an `ensures`: no list made thing by thing"

/-- Explicit list / `++` / `ifx` / non-`each` `def` path of `symEnsure`. -/
def symEnsureList (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (w n : Nat) : V Sym := do
  let (rows, s) ← slist ctx LIST env s e.value
  let (lo, s) ← seval ctx env s e.lo
  let (lo, s) ← numberV ctx (opener ctx DEEP) s lo
  let (hi, s) ← seval ctx env s e.hi
  let (hi, s) ← numberV ctx (opener ctx DEEP) s hi
  entail s.facts lo
  entail s.facts (Lin.sub (Lin.sub hi lo) (Lin.const (rows.length : Int)))
  entail s.facts (Lin.sub (Lin.add lo (Lin.const (rows.length : Int))) hi)
  entail s.facts (Lin.sub (Lin.const (n : Int)) hi)
  written s.facts s.wrote w lo 0 rows
  pure s

/-- Peel all outer `.put` layers from a mutable byte-list `SVal`, returning `(base, putsNewestFirst)`. -/
def peelPuts : SVal → SVal × List (Row × Row)
  | .put base o v _ =>
    let (b, rest) := peelPuts base
    (b, (o, v) :: rest)
  | v => (v, [])

def mutArgPlainNeq (facts : List Row) : SVal → SVal → Bool
  | .lin r1, .lin r2 =>
    plain facts (Lin.sub r1 (Lin.add r2 (Lin.const 1))) ||
    plain facts (Lin.sub r2 (Lin.add r1 (Lin.const 1)))
  | .bool b1, .bool b2 => b1 != b2
  | .region k1, .region k2 => k1 != k2
  | .inRun w1, .inRun w2 => w1 != w2
  | _, _ => false

def mutArgsPlainNeq (facts : List Row) : List SVal → List SVal → Bool
  | a :: ra, b :: rb => mutArgPlainNeq facts a b || mutArgsPlainNeq facts ra rb
  | _, _ => false

mutual
/-- Prove two `SVal` call arguments denote the same mathematical value using `entail`. -/
def mutArgEq (facts : List Row) : SVal → SVal → V Unit
  | .lin r1, .lin r2 => do
    entail facts (Lin.sub r1 r2)
    entail facts (Lin.sub r2 r1)
  | .region k1, .region k2 =>
    if k1 == k2 then pure () else refuse "mutable byte-list call arguments differ"
  | .slice k1 o1 l1, .slice k2 o2 l2 =>
    if k1 != k2 then refuse "mutable byte-list call arguments differ"
    else do
      entail facts (Lin.sub o1 o2); entail facts (Lin.sub o2 o1)
      entail facts (Lin.sub l1 l2); entail facts (Lin.sub l2 l1)
  | .bool b1, .bool b2 =>
    if b1 == b2 then pure () else refuse "mutable byte-list call arguments differ"
  | .inRun w1, .inRun w2 =>
    if w1 == w2 then pure () else refuse "mutable byte-list call arguments differ"
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2 =>
    if n1 == n2 && f1 == f2 then mutArgsEq facts a1 a2
    else refuse "mutable byte-list call arguments differ"
  | .put b1 o1 v1 _, .put b2 o2 v2 _ => do
    mutArgEq facts b1 b2
    entail facts (Lin.sub o1 o2); entail facts (Lin.sub o2 o1)
    entail facts (Lin.sub v1 v2); entail facts (Lin.sub v2 v1)
  | a, b =>
    if a == b then pure () else refuse "mutable byte-list call arguments differ"

def mutArgsEq (facts : List Row) : List SVal → List SVal → V Unit
  | [], [] => pure ()
  | a :: ra, b :: rb => do
    mutArgEq facts a b
    mutArgsEq facts ra rb
  | _, _ => refuse "mutable byte-list call argument count differs"
end

mutual
/-- Search an already-witnessed mutable byte-list `SVal` (`actBase`) for a nested `.mutCall`
whose function name, length, and plain-equal arguments match `(n, f, args)`. -/
def findMutCallIn (facts : List Row) (f : String) (args : List SVal) : SVal → Option SVal
  | .mutCall n' f' vs' =>
    if f' == f && mutArgsPlainEq facts vs' args then some (.mutCall n' f' vs')
    else findMutCallInList facts f args vs'
  | .put base _ _ _ => findMutCallIn facts f args base
  | _ => none

def findMutCallInList (facts : List Row) (f : String) (args : List SVal) : List SVal → Option SVal
  | [] => none
  | v :: more =>
    match findMutCallIn facts f args v with
    | some m => some m
    | none => findMutCallInList facts f args more
end

/-- Resolve a single argument (or `let` RHS) inside a mutable byte-list specification expression:
accepts values directly, reuses a plain-matching witnessed `.mutCall` of any length inside `actBase`
without unfolding, or resolves a scalar call. -/
def evalMutArg (ctx : Ctx) (n : Nat) (actBase : SVal) (s : Sym) : SRes → V (SVal × Sym)
  | .val v => pure (v, s)
  | .tail c hi =>
    match findMutCallIn s.facts c.f c.args actBase with
    | some m => pure (m, s)
    | none => do
      let (v, s') ← heldFor ctx (opener ctx DEEP) false hi s c
      pure (.lin v, s')
  | .list _ => refuse "a use of a definition inside another, whose value is not held"
  | .bit _ => refuse "a bit condition where a value is expected"

/-- Evaluate an argument list for a mutable byte-list specification call. -/
def evalMutArgList (ctx : Ctx) (n : Nat) (actBase : SVal) (env : List (String × SVal)) :
    Sym → SExpr → V (List SVal × Sym)
  | s, .nil => pure ([], s)
  | s, .cons a rest => do
    let (va, s1) ← seval ctx env s a
    let (v, s2) ← evalMutArg ctx n actBase s1 va
    let (vs, s3) ← evalMutArgList ctx n actBase env s2 rest
    pure (v :: vs, s3)
  | _, _ => refuse "what a definition is used with is no list of things"

/-- Single lazy mutable byte-list specification evaluator (replaces eager `sevalMut`).
Unfolds only the specification side, deterministically matching an already-witnessed `actBase` `.mutCall`
by plain equality or an explicit proof tag (`held 0` for congruence via `entail`, `open 0` to unfold one step). -/
def evalMutSpec (ctx : Ctx) (n : Nat) (actBase : SVal) : Nat → List (String × SVal) → Sym → SExpr → V (SVal × Sym)
  | 0, _, _, _ => refuse "mutable byte-list specification exceeded expansion depth"
  | fuel + 1, env, s, e =>
    match e with
    | .name x =>
      match env.lookup x with
      | some v =>
        if mutValLen ctx v == some n then pure (v, s)
        else refuse "an `ensures` on a mutable run expects a byte list of the run's length"
      | none => refuse s!"the name {x} stands for nothing here"
    | .letx x rhs rest => do
      let (rv, s1) ← seval ctx env s rhs
      let (v, s2) ← evalMutArg ctx n actBase s1 rv
      evalMutSpec ctx n actBase fuel ((x, v) :: env) s2 rest
    | .ifx c a b => do
      let (cv, s1) ← seval ctx env s c
      match cv with
      | .val (.bool t) => evalMutSpec ctx n actBase fuel env s1 (if t then a else b)
      | .bit r => do
        let lt ← isBelow s1.facts r (Lin.const 1)
        evalMutSpec ctx n actBase fuel env s1 (if lt then b else a)
      | _ => refuse "a condition that is not true or false"
    | .withx a puts => do
      let (base, s1) ← evalMutSpec ctx n actBase fuel env s a
      let (pv, s2) ← seval ctx env s1 puts
      match pv with
      | .list ps => do
        let mv' ← applyPuts s2.facts n base ps
        pure (mv', s2)
      | _ => refuse "a list with places replaced expects index-value pairs"
    | .call f args =>
      if f == "len" || own.contains f then refuse "an `ensures` on a mutable run expects a byte list"
      else match findDef ctx.defs f with
        | some d => do
          let (vs, s1) ← evalMutArgList ctx n actBase env s args
          if d.params.length != vs.length then refuse s!"{f} takes another number of things"
          else
            match actBase with
            | .mutCall n' f' vs' =>
              if n' == n && f' == f && vs'.length == vs.length then
                if mutArgsPlainEq s1.facts vs' vs then pure (actBase, s1)
                else if mutArgsPlainNeq s1.facts vs' vs then
                  evalMutSpec ctx n actBase fuel (d.params.zip vs) s1 d.body
                else do
                  match ← pop with
                  | some (.tag tnm 0) =>
                    if tnm == "held" then do
                      mutArgsEq s1.facts vs' vs
                      pure (actBase, s1)
                    else if tnm == "open" then
                      evalMutSpec ctx n actBase fuel (d.params.zip vs) s1 d.body
                    else refuse "expected `held` or `open` for a mutable byte-list call"
                  | some _ => refuse "expected `held` or `open` for a mutable byte-list call"
                  | none => fun _ => .error "need mut_match\n"
              else
                evalMutSpec ctx n actBase fuel (d.params.zip vs) s1 d.body
            | _ =>
              evalMutSpec ctx n actBase fuel (d.params.zip vs) s1 d.body
        | none => refuse s!"no definition {f}"
    | _ => refuse "an `ensures` on a mutable run expects `old(...)`, `with`, `let`, `if`, or a definition call"

/-- Construct the deferred mutable byte-list `SVal` at a generalized loop/join head (`supposeMut`),
wrapping a top-level (or `let`/`if`-guarded) `.call f args` lazily as `.mutCall n f vs` (witnessed by
`AtPlace.muts`). Inside a `.withx` base, `allowCall := false` so a nested call without a witness cannot hide
out-of-range elements overwritten by outer puts. -/
def evalPlaceMut (ctx : Ctx) (n : Nat) : Bool → Nat → List (String × SVal) → Sym → SExpr → V (SVal × Sym)
  | _, 0, _, _, _ => refuse "mutable byte-list place expression exceeded depth"
  | allowCall, fuel + 1, env, s, e =>
    match e with
    | .name x =>
      match env.lookup x with
      | some v =>
        if mutValLen ctx v == some n then pure (v, s)
        else refuse "a `mut` place clause expects a byte list of the run's length"
      | none => refuse s!"the name {x} stands for nothing here"
    | .letx x rhs rest => do
      let (rv, s1) ← seval ctx env s rhs
      let (v, s2) ← argumentV ctx (opener ctx DEEP) s1 rv
      evalPlaceMut ctx n allowCall fuel ((x, v) :: env) s2 rest
    | .ifx c a b => do
      let (cv, s1) ← seval ctx env s c
      match cv with
      | .val (.bool t) => evalPlaceMut ctx n allowCall fuel env s1 (if t then a else b)
      | .bit r => do
        let lt ← isBelow s1.facts r (Lin.const 1)
        evalPlaceMut ctx n allowCall fuel env s1 (if lt then b else a)
      | _ => refuse "a `mut` place clause condition must be decided at the place"
    | .withx a puts => do
      let (base, s1) ← evalPlaceMut ctx n false fuel env s a
      let (pv, s2) ← seval ctx env s1 puts
      match pv with
      | .list ps => do
        let mv' ← applyPuts s2.facts n base ps
        pure (mv', s2)
      | _ => refuse "a list with places replaced expects index-value pairs"
    | .call f args =>
      if !allowCall then refuse "a `mut` place clause cannot nest a call inside `with`; name it as a definition"
      else if f == "len" || own.contains f then refuse "a `mut` place clause expects a byte list"
      else match findDef ctx.defs f with
        | some d => do
          let (av, s1) ← seval ctx env s args
          match av with
          | .list vs =>
            if d.params.length != vs.length then refuse s!"{f} takes another number of things"
            else pure (.mutCall n f vs, s1)
          | _ => refuse "a definition used with what is no list of things"
        | none => refuse s!"no definition {f}"
    | _ => refuse "a `mut` place clause expects a mutable byte run expression"

/-- Fast linear check when actual and spec `.put` histories have the same length and matching offsets newest-first. -/
def mutLinearMatch (facts : List Row) : List (Row × Row) → List (Row × Row) → Bool
  | [], [] => true
  | (o1, _) :: r1, (o2, _) :: r2 =>
    plain facts (Lin.sub o1 o2) && plain facts (Lin.sub o2 o1) && mutLinearMatch facts r1 r2
  | _, _ => false

def entailPutPairs (facts : List Row) : List (Row × Row) → List (Row × Row) → V Unit
  | [], [] => pure ()
  | (_, v1) :: r1, (_, v2) :: r2 => do
    entail facts (Lin.sub v1 v2)
    entail facts (Lin.sub v2 v1)
    entailPutPairs facts r1 r2
  | _, _ => refuse "mismatched mutable update history length"

/-- Prove two mutable byte-list `SVal`s over the same base equal at all `N` bytes by checking
either the linear newest-first fast path (`O(k)`) or every touched offset (`O((k+m)^2)`). -/
def mutEq (ctx : Ctx) (s : Sym) (mv1 mv2 : SVal) : V Sym :=
  let (b1, ps1) := peelPuts mv1
  let (b2, ps2) := peelPuts mv2
  if b1 != b2 then
    refuse "mutable byte run postcondition does not share the same base"
  else if mutLinearMatch s.facts ps1 ps2 then do
    entailPutPairs s.facts ps1 ps2
    pure s
  else
    let touched := ps1.map Prod.fst ++ ps2.map Prod.fst
    fold (fun sCur p => do
      let (v1, s1) ← readMutByte ctx sCur mv1 p
      let (v2, s2) ← readMutByte ctx s1 mv2 p
      entail s2.facts (Lin.sub v1 v2)
      entail s2.facts (Lin.sub v2 v1)
      pure s2) s touched

/-- Maximum expression-AST nesting depth (`let`/`if`/`with`/unfold) for `evalMutSpec` and `evalPlaceMut`.
Matches `verify2-rs` (`200`). -/
def MUT_FUEL : Nat := 200

/-- Check a full-run `ensures` on a byte-mode mutable `mut [N]u8` run via `evalMutSpec` + `mutEq`. -/
def symEnsureMut (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (w n : Nat) : V Sym :=
  if e.lo != .num 0 || e.hi != .num (n : Int) then
    refuse "partial-range `ensures` on a mutable byte run: not here yet"
  else
    match s.muts.lookup (.out w) with
    | none => refuse "mutable byte run state is not available at return"
    | some (mvAct, _) => do
      let (mvSpec, s1) ← evalMutSpec ctx n (peelPuts mvAct).1 MUT_FUEL env s e.value
      mutEq ctx s1 mvAct mvSpec

/-- One `ensures RUN[lo .. hi] = LIST`, at the return: canonicalizes any forwarding `(each ...)` call
once before dispatching to range match, range equivalence, or explicit-byte filling; all other list
expressions go through `symEnsureList`. -/
def symEnsure (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) : V Sym :=
  match findOutNamed e.run ctx.contract.outs 0 with
  | none => refuse "an `ensures` of what is no run given to write"
  | some (w, n) =>
    if mutRun ctx w then symEnsureMut ctx env s e w n
    else
    match e.value with
    | .call f _ =>
      if isEachDef ctx DEEP f then do
        let (f', vs, s) ← resolveEachCall ctx "an `ensures`: no list made thing by thing" DEEP env s e.value
        match s.range with
        | some rg =>
          if rg.w == w && rg.f == f' then symEnsureRange ctx env s e w rg vs
          else if rg.w == w && rg.fromStart && s.wrote.isEmpty then
            symEnsureRangeEquiv ctx env s e w n rg f' vs
          else symEnsureFilled ctx env s e w n f' vs
        | none => symEnsureFilled ctx env s e w n f' vs
      else symEnsureList ctx env s e w n
    | _ => symEnsureList ctx env s e w n

/-! ## The specification, on words

What an `ensures` of a whole run of words says is worked out on the terms of the table, and only looked up
there: the function has made every term the specification's words are, or the function is refused. So
nothing is added to the state here, and no line of the proof is read. -/

/-- A value of the specification where a word is terms. -/
inductive WVal where
  | int (n : Int)                 -- a number the specification's text gives
  | bool (b : Bool)
  | num (r : Row)                 -- a number the verifier holds as a row
  | word (xs : List (Nat × Nat)) -- a word: linear combination of terms, wrapping (`[(a, 1)]`: that term)
  | counter (r : Row)             -- the counter of a number that is no less than zero
  | list (l : List WVal)
  | run (r n : Nat)               -- the `n` bytes at the address register `r` held at entry, as they were at entry
  | part (r off n : Nat)          -- `n` of those bytes, from place `off` on
  | pbyte (r off : Nat)           -- one byte of run `r`, at byte offset `off`, as it was at entry
  | region (r l : Nat)            -- the bytes at the address register `r` held at entry, as many as register `l` held then, as they were at entry
  | span (r : Nat) (off len : Row)    -- `len` of the bytes at the address register `r` held at entry, from place `off` on, as they were at entry (place and length are rows)
  | wbytes (ids : List Nat)       -- the bytes of the words of these terms, four a word, the lowest first
  | record (fields : List (String × WVal))    -- a record: its names, each with its thing
  | lanes (j count l : Nat)       -- the table of addresses that the fixed run `j` is: its `count` lanes
  | lane (j c l : Nat)            -- the blocks that the address at place `c` of that table points to (as many as register `l` held at entry)
  | use (h : Nat)                 -- what the use of a definition that has the number `h` gives
  | other                         -- a thing that is not followed here
  deriving Inhabited

/-- The term a word is: the one term, or the sum, which must be in the table. (`look`: where a term is in
the table, if it is there. Here and below the table is only looked up in, through this.) -/
def idOf (look : Node → Option Nat) : List (Nat × Nat) → Option Nat
  | [] => look (.atom (Lin.const 0))
  | [(a, 1)] => some a
  | xs => look (.add xs)

/-- A row with the remainder by `m` of its number of the table in that number's place: the row is this and
a multiple of `m`. -/
def Lin.rest (x : Row) (m : Int) : Row := ⟨x.coeff, x.constant % m⟩

/-- A row seen at once to lie from 0 to `m - 1`. -/
def within (facts : List Row) (y : Row) (m : Int) : Bool := plain facts y && plain facts (Lin.sub (Lin.const (m - 1)) y)

/-- The remainder by a number above zero, where it is known without a new unknown (as `symLow` has it). -/
def lowOf (s : Sym) (x : Row) (m : Int) : Option Row :=
  if x.coeff.all (fun c => c % m == 0) then some (Lin.const (x.constant % m))
  else if knownNonneg s x && plain s.facts (Lin.sub (Lin.const (m - 1)) x) then some x     -- (a number seen at once to be below the divisor is its own remainder)
  else
    match divided s x m with
    | some q => some (Lin.var (q + 1))
    | none =>
      -- a multiple of the divisor and a number seen at once to lie from 0 to below the divisor: that number
      if within s.facts (Lin.rest x m) m then some (Lin.rest x m) else none

/-- The quotient by a number above zero, where it is known without a new unknown: the unknown the state
knows as that quotient; or, of a multiple of the divisor and a number seen at once to lie from 0 to below
the divisor, the multiple's quotient. -/
def quotOf (s : Sym) (x : Row) (m : Int) : Option Row :=
  match divided s x m with
  | some q => some (Lin.var q)
  | none => if within s.facts (Lin.rest x m) m then some (Lin.const (x.constant / m)) else none

/-- The bits of a number seen at once to lie below 2^j (j: 8, 16 or 32) and of a number `k` of the table that
is 2^j or more, put together, where that is known without a new unknown (as `symOrSmall` makes it): `k`'s
bits from bit j on, added to the first number (where `k` has no lower bit) or to the unknown the state
knows as the first number's bits and `k`'s lower bits put together. -/
def orSmall (s : Sym) (x : Row) (k : Int) : Option Row :=
  match smallBits s.facts x with
  | some j =>
    if (2 : Int) ^ j ≤ k then
      if k % 2 ^ j = 0 then some (Lin.add x (Lin.const k))
      else
        match knownOr x (Lin.const (k % 2 ^ j)) s.known with
        | some v => some (Lin.add (Lin.var v) (Lin.const (k - k % 2 ^ j)))
        | none => none
    else none
  | none => none

/-- The quotient by 2^32, where it is known without a new unknown (as the halves of a register are found). -/
def highOf (s : Sym) (r : Row) : Option Row :=
  if Lin.high r == Lin.const 0 && (Lin.isConst r).isNone then (divided s r W32i).map Lin.var
  else if isWord32Row s (Lin.word r) then some (Lin.high r)
  else (divided s r W32i).map Lin.var

/-- Seen at once, a fact being taken more than once: a number not below zero; or so many times a fact (no
fewer than none) and such a number. -/
def plainTimes (facts : List Row) (g : Row) : Bool :=
  plain facts g ||
    -- (the number's own last multiple is looked for once, and no fact is gone through where `|b| ≤ 1`)
    match g.coeff.getLast? with
    | none => false
    | some b => decide (1 < b.natAbs) && facts.any fun f =>
      match f.coeff.getLast? with
      | some a =>
        a != 0 && b % a == 0 && decide (0 ≤ b / a) &&
          (match Lin.lessTimes g (b / a) f with
           | some k => decide (0 ≤ k)
           | none => false)
      | none => false

/-- Two rows are one number: the same row, or each seen at once to be no less than the other. -/
def sameRow (facts : List Row) (a b : Row) : Bool := Lin.same a b || (plainTimes facts (Lin.sub a b) && plainTimes facts (Lin.sub b a))

/-- Two numbers held as rows: their sum; their difference, where it is seen at once to be no less than zero;
whether they are equal, where the facts say at once that they are, or that one is the greater; whether
the first is below the second (`<`), or no less than it (`>=`), where one of the two answers is seen at once. -/
def wnum (s : Sym) (op : String) (x y : Row) : Option WVal :=
  if op == "+" then some (.num (Lin.add x y))
  else if op == "-" then (if plain s.facts (Lin.sub x y) then some (.num (Lin.sub x y)) else none)
  else if op == "==" then
    if sameRow s.facts x y then some (.bool true)
    else if plain s.facts (Lin.sub (Lin.sub x y) (Lin.const 1)) || plain s.facts (Lin.sub (Lin.sub y x) (Lin.const 1)) then some (.bool false)
    else none
  else if op == "<" then
    if plain s.facts (Lin.sub (Lin.sub y x) (Lin.const 1)) then some (.bool true)
    else if plain s.facts (Lin.sub x y) then some (.bool false)
    else none
  else if op == ">=" then
    if plain s.facts (Lin.sub x y) then some (.bool true)
    else if plain s.facts (Lin.sub (Lin.sub y x) (Lin.const 1)) then some (.bool false)
    else none
  else if op == "<=" then
    if plain s.facts (Lin.sub y x) then some (.bool true)
    else if plain s.facts (Lin.sub (Lin.sub x y) (Lin.const 1)) then some (.bool false)
    else none
  else if op == ">" then
    if plain s.facts (Lin.sub (Lin.sub x y) (Lin.const 1)) then some (.bool true)
    else if plain s.facts (Lin.sub y x) then some (.bool false)
    else none
  else none

/-- Shared commutative lookup for `.num r` combined with `.int m` under `|`, `&`, `^`. -/
def wbinBitNumInt (s : Sym) (op : String) (r : Row) (m : Int) : Option WVal :=
  if op == "|" then
    if m = 0 ∧ knownNonneg s r = true then some (.num r)
    else match knownOr r (Lin.const m) s.known with
      | some v => some (.num (Lin.var v))
      | none =>
        if 0 ≤ m ∧ knownNonneg s r = true ∧
            ((disjointOr s.facts s.known r (Lin.const m)).isSome ||
             (disjointOr s.facts s.known (Lin.const m) r).isSome) then
          some (.num (Lin.add r (Lin.const m)))
        else (orSmall s r m).map .num
  else if op == "&" then
    if m = 0 ∧ knownNonneg s r = true then some (.num (Lin.const 0))
    else match knownAnd r (Lin.const m) s.known with
      | some v => some (.num (Lin.var v))
      | none =>
        match maskSpan m with
        | some (0, w) => if knownNonneg s r = true then (lowOf s r ((2 : Int) ^ w)).map .num else none
        | _ => none
  else if op == "^" then
    if m = 0 ∧ knownNonneg s r = true then some (.num r)
    else (knownXor r (Lin.const m) s.known).map fun v => .num (Lin.var v)
  else none

/-- A defined word may have no term in the code. Keep its position, but
    never use it to justify an operation, a call argument or an output. -/
def wordValue : Option Nat → WVal
  | some i => .word [(i, 1)]
  | none => .other

def wbin (look : Node → Option Nat) (s : Sym) (op : String) : WVal → WVal → Option WVal
  | .int a, .int b =>
    match binop op (.int a) (.int b) with
    | some (.int n) => some (.int n)
    | some (.bool c) => some (.bool c)
    | _ => none
  | .word xs, .word ys =>
    if op == "+" then some (.word (mergeAdd (addends s.tab xs) (addends s.tab ys)))
    else if op == "^" then some (wordValue (do
      let a ← idOf look xs
      let b ← idOf look ys
      look (.xor (min a b) (max a b))))
    else if op == "&" then some (wordValue (do
      let a ← idOf look xs
      let b ← idOf look ys
      look (.band (min a b) (max a b))))
    else none
  | .word xs, .int n =>
    if op == ">>>" ∧ 0 ≤ n ∧ n ≤ 32 then
      some (wordValue ((idOf look xs).bind fun a => look (.rotr a n.toNat)))
    else if op == ">>" ∧ 0 ≤ n ∧ n < 32 then
      some (wordValue ((idOf look xs).bind fun a => look (.shr a n.toNat)))
    else none
  | .num r, .int m =>
    if op == "*" ∧ 0 ≤ m then some (.num (Lin.scale m r))
    else if op == "%" then (if 0 < m then (lowOf s r m).map .num else none)
    else if op == "/" then (if 0 < m then (quotOf s r m).map .num else none)   -- (the quotient the state knows of)
    else if op == "|" || op == "&" || op == "^" then wbinBitNumInt s op r m
    else wnum s op r (Lin.const m)
  | .int m, .num r =>
    if op == "*" ∧ 0 ≤ m then some (.num (Lin.scale m r))
    else if op == "|" || op == "&" || op == "^" then wbinBitNumInt s op r m
    else wnum s op (Lin.const m) r
  | .num x, .num y =>
    if op == "|" then
      if Lin.same x y && knownNonneg s x then some (.num x)
      else (knownOr x y s.known).map fun v => .num (Lin.var v)
    else if op == "&" then
      if Lin.same x y && knownNonneg s x then some (.num x)
      else (knownAnd x y s.known).map fun v => .num (Lin.var v)
    else if op == "^" then
      if Lin.same x y && knownNonneg s x then some (.num (Lin.const 0))
      else (knownXor x y s.known).map fun v => .num (Lin.var v)
    else wnum s op x y
  | .counter r, .int n =>
    -- a number of the text added to a counter (it wraps at 2^64, as the account has it)
    if op == "+" ∧ 0 ≤ n then some (.counter (if n = 0 then r else Lin.add r (Lin.const n))) else none
  | .list a, .list b => if op == "++" then some (.list (a ++ b)) else none
  | _, _ => none

/-- Term ID of the low 32-bit word `r % 2^32`: directly as `atom (Lin.word r)`, via `Known.termVal`
if `Lin.word r` is a single word-backed scalar variable, or via the canonical remainder `q + 1` of
`Known.div r 2^32 q`. -/
def atomId (look : Node → Option Nat) (s : Sym) (r : Row) : Option Nat :=
  match look (.atom (Lin.word r)) with
  | some i => some i
  | none =>
    let w := Lin.word r
    match (if w.constant == 0 then varIdx w.coeff 0 else none).bind (fun v => knownVarTerm v s.known) with
    | some i => if i < s.terms.length then some i else none
    | none => (divided s r W32i).bind fun q => look (.atom (Lin.var (q + 1)))

/-- The high word of a counter that is a number and a number of the text more (`t + 5`), as code works it
out from the two words of the first number: the low words summed wrap exactly where the sum comes out below
the low word it was made from, and there the high word is one more. So it is the high word of the first
number, or that and one, by whether the one low word is below the other. Every term must be in the table. -/
def hiPlus (look : Node → Option Nat) (s : Sym) (r : Row) : Option Nat :=
  if 0 < r.constant ∧ r.constant < W32i ∧ knownNonneg s ⟨r.coeff, 0⟩ = true then
    match atomId look s r, atomId look s ⟨r.coeff, 0⟩,
          (highOf s ⟨r.coeff, 0⟩).bind (atomId look s), look (.atom (Lin.word (Lin.const 1))) with
    | some a, some l, some h, some one =>
      (look (.ult a l)).bind fun m =>
        (idOf look (mergeAdd (addends s.tab [(h, 1)]) (addends s.tab [(one, 1)]))).bind fun h1 => look (.sel m h1 h)
    | _, _, _, _ => none
  else none

/-- Find the 32-bit word `k` of `wordRuns[j]` in the term table: directly as `Node.input j k`
(from a 128-bit/512-bit vector load), or from a scalar 64-bit load (`Known.load`) of the same fixed-size
run at byte offset `4 * k` (low word) or `4 * (k - 1)` (high word). -/
def inputWordId (ctx : Ctx) (look : Node → Option Nat) (s : Sym) (j k : Nat) : Option Nat :=
  match look (.input j k) with
  | some i => some i
  | none =>
    match ctx.contract.wordRuns[j]? with
    | some (_, r, _) =>
      match runAt r ctx.contract.fixeds 0 with
      | some fj =>
        match (knownLoad fj (4 * k) s.known).bind (fun v => atomId look s (Lin.var v)) with
        | some i => some i
        | none =>
          if 0 < k then
            (knownLoad fj (4 * (k - 1)) s.known).bind fun v =>
              (highOf s (Lin.var v)).bind (atomId look s)
          else none
      | none => none
    | none => none

/-- Keep the positions of all words. A word that the code did not load
    can be passed over, but supplies no term to an operation or output. -/
def inputWords (ctx : Ctx) (look : Node → Option Nat) (s : Sym) (j count k : Nat) : List WVal :=
  (List.range' k count).map fun pos => wordValue (inputWordId ctx look s j pos)

/-- Whether a list of `WVal` is the consecutive bytes `off, off+1, ...` of run `r`. -/
def pbytesSpan (r off : Nat) : List WVal → Bool
  | [] => true
  | .pbyte r' off' :: more => decide (r' = r ∧ off' = off) && pbytesSpan r (off + 1) more
  | _ => false

/-- The terms of a list of words (a sum must be in the table). -/
def wordIds (look : Node → Option Nat) : List WVal → Option (List Nat)
  | [] => some []
  | .word xs :: rest =>
    match idOf look xs, wordIds look rest with
    | some i, some is => some (i :: is)
    | _, _ => none
  | _ => none

/-- The language's own names (`builtin` of the account), on words. -/
def wown (ctx : Ctx) (look : Node → Option Nat) (s : Sym) (f : String) : List WVal → Option WVal
  | [.int n] =>
    if f == "word" then
      if 0 ≤ n then
        match look (.atom (Lin.word (Lin.const n))) with
        | some i => some (.word [(i, 1)])
        | none => if n.toNat % W32 = 0 then some (.word []) else none
      else none
    else if f == "counter" then (if 0 ≤ n then some (.counter (Lin.const n)) else none)
    else none
  | [.num r] =>
    if !(plain s.facts r || (plain s.facts (Lin.word r) && plain s.facts (Lin.high r))) then none
    else if f == "word" then (atomId look s r).map fun i => .word [(i, 1)]
    else if f == "counter" then some (.counter r)
    else none
  | [.word xs] => if f == "word" then some (.word xs) else none
  | [.counter r] =>
    if f == "counter" then some (.counter r)
    else if f == "lo" then (atomId look s r).map fun i => .word [(i, 1)]
    else if f == "hi" then
      match (highOf s r).bind fun q => (atomId look s q).map fun i => WVal.word [(i, 1)] with
      | some v => some v
      | none => (hiPlus look s r).map fun i => .word [(i, 1)]
    else none
  | [.run r n] =>
    if f == "words" ∧ n % 4 = 0 then
      (runAt r ctx.contract.wordRuns 0).map fun j => .list (inputWords ctx look s j (n / 4) 0)
    else none
  | [.part r off n] =>
    -- a part of a run that begins and ends at whole words: those words; eight bytes of a run only read: the
    -- unknown the state knows as that number
    if f == "words" ∧ off % 4 = 0 ∧ n % 4 = 0 then
      (runAt r ctx.contract.wordRuns 0).map fun j => .list (inputWords ctx look s j (n / 4) (off / 4))
    else if f == "number.le" ∧ n = 8 then
      (runAt r ctx.contract.fixeds 0).bind fun j => (knownLoad j off s.known).map fun v => .num (Lin.var v)
    else none
  | [.wbytes ids] =>
    if f == "words" then some (.list (ids.map fun i => WVal.word [(i, 1)]))
    else if f == "number.le" then
      match ids with
      | [a, b] =>
        match s.tab.arr[a]?, s.tab.arr[b]? with
        | some (.atom r1), some (.atom r2) =>
          if isWord32Row s r1 && isWord32Row s r2 then
            some (.num (Lin.add r1 (Lin.scale W32i r2)))
          else none
        | _, _ => none
      | _ => none
    else none
  | [.list l] =>
    if f == "bytes_of" then (wordIds look l).map WVal.wbytes
    else match l with
      | .pbyte r off :: more =>
        let n := more.length + 1
        if f == "words" ∧ off % 4 = 0 ∧ n % 4 = 0 ∧ pbytesSpan r off l = true then
          (runAt r ctx.contract.wordRuns 0).map fun j => .list (inputWords ctx look s j (n / 4) (off / 4))
        else none
      | _ => none
  | _ => none

def wevalList (ev : SExpr → Option WVal) : SExpr → Option (List WVal)
  | .nil => some []
  | .cons a rest =>
    match ev a, wevalList ev rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none
  | _ => none

def wevalEach (ev : Int → Option WVal) : Nat → Int → Option (List WVal)
  | 0, _ => some []
  | count + 1, i =>
    match ev i, wevalEach ev count (i + 1) with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The first of the numbers of which `ev` says true, every one before it being one of which it says false
(as `firstWith` of the account). -/
def wfirstWith (ev : Int → Option WVal) : List Int → Option WVal
  | [] => none
  | n :: rest =>
    match ev n with
    | some (.bool true) => some (.int n)
    | some (.bool false) => wfirstWith ev rest
    | _ => none

def wputAll : List WVal → List WVal → Option (List WVal)
  | l, [] => some l
  | l, .int i :: x :: rest => if 0 ≤ i ∧ i.toNat < l.length then wputAll (l.set i.toNat x) rest else none
  | _, _ => none

/-- A thing a definition is used with, as a key: a number, a counter, or a list of words by their terms.
(Two things of one key are one value.) -/
def flatKey (look : Node → Option Nat) : WVal → Option Key
  | .int n => some (.num (Lin.const n))
  | .num r => some (.num r)
  | .counter r => some (.counter r)
  | .list l => (wordIds look l).map .words
  | .wbytes ids => some (.wbytes ids)
  | .lane j c l => some (.lane j c l)
  | .use h => some (.use h)
  | .span r off len => some (.span r off len)
  | .region r l => some (.span r (Lin.const 0) (Lin.var l))      -- (a whole run of bytes is the part of it from 0 on, as long as it is)
  | .run r n => some (.span r (Lin.const 0) (Lin.const n))
  | .part r off n => some (.span r (Lin.const off) (Lin.const n))
  | _ => none

def flatKeys (look : Node → Option Nat) : List WVal → Option (List Key)
  | [] => some []
  | v :: rest =>
    match flatKey look v, flatKeys look rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- A key speaks only of unknowns in use (`n` of them) and of terms of the table (`t` of them). -/
def Key.ok (n t : Nat) : Key → Bool
  | .num r => decide (r.coeff.length ≤ n)
  | .counter r => decide (r.coeff.length ≤ n)
  | .words ids => ids.all (· < t)
  | .wbytes ids => ids.all (· < t)
  | .lane _ _ _ => true
  | .span _ off len => decide (off.coeff.length ≤ n) && decide (len.coeff.length ≤ n)
  | .use h => decide (h < n)

/-- Two keys are one thing: the same key; or two numbers, or the counters of two numbers, that the facts
say at once are one number. -/
def sameKey (facts : List Row) : Key → Key → Bool
  | .num a, .num b => sameRow facts a b
  | .counter a, .counter b => sameRow facts a b
  | .span r a l, .span r' a' l' => decide (r = r') && sameRow facts a a' && sameRow facts l l'
  | a, b => a == b

def sameKeys (facts : List Row) : List Key → List Key → Bool
  | [], [] => true
  | a :: as, b :: bs => sameKey facts a b && sameKeys facts as bs
  | _, _ => false

/-- The words the state knows the definition `f` to give of these things. -/
def heldIds (facts : List Row) (f : String) (keys : List Key) : List Known → Option (List Nat)
  | [] => none
  | .held f' keys' ids :: more => if f' = f ∧ sameKeys facts keys' keys = true then some ids else heldIds facts f keys more
  | _ :: more => heldIds facts f keys more

/-- The number of the use of the definition `f` with these things, where the state has given that use one. -/
def usedAs (facts : List Row) (f : String) (keys : List Key) : List Known → Option Nat
  | [] => none
  | .use f' keys' h :: more => if f' = f ∧ sameKeys facts keys' keys = true then some h else usedAs facts f keys more
  | _ :: more => usedAs facts f keys more

/-- The words whose bytes the state knows the definition `f` to give of these things. -/
def heldBytes (facts : List Row) (f : String) (keys : List Key) : List Known → Option (List Nat)
  | [] => none
  | .heldB f' keys' ids :: more => if f' = f ∧ sameKeys facts keys' keys = true then some ids else heldBytes facts f keys more
  | _ :: more => heldBytes facts f keys more

/-- Whether the state knows anything of a use of the definition `f`: its words, its bytes, or a number
given to it. (Asked before the three looks above, which first work out what the use is given: the
kernels' states know nothing of any definition, and their specification uses definitions in every round
of every lane's compression. Where this says no, each of the three looks would find nothing.) -/
def knowsOf (f : String) : List Known → Bool
  | [] => false
  | .held f' _ _ :: more => f' == f || knowsOf f more
  | .heldB f' _ _ :: more => f' == f || knowsOf f more
  | .use f' _ _ :: more => f' == f || knowsOf f more
  | _ :: more => knowsOf f more

def isWordIds : List WVal → List Nat → Bool
  | [], [] => true
  | .word [(i, 1)] :: ws, j :: js => i == j && isWordIds ws js
  | _, _ => false

/-- Does a reconstructed record `(names.zip vs)` match a `Known.record h fields ids` entry? -/
def recMatches (facts : List Row) (arr : Array Node) : List RecField → List Nat → List (String × WVal) → Bool
  | [], [], [] => true
  | .words fn n :: fs, ids, (x, .list ws) :: rest =>
    x == fn && decide (n ≤ ids.length) && isWordIds ws (ids.take n) &&
    recMatches facts arr fs (ids.drop n) rest
  | .bytes fn n :: fs, ids, (x, .wbytes bs) :: rest =>
    x == fn && decide (n % 4 = 0) && decide (n / 4 ≤ ids.length) &&
    bs == ids.take (n / 4) &&
    recMatches facts arr fs (ids.drop (n / 4)) rest
  | .u64 fn _ :: fs, a :: b :: more, (x, .num r) :: rest =>
    x == fn &&
    (match arr[a]?, arr[b]? with
     | some (.atom r1), some (.atom r2) =>
       plain facts r1 && plain facts (Lin.sub (Lin.const (W32i - 1)) r1) &&
       plain facts r2 && plain facts (Lin.sub (Lin.const (W32i - 1)) r2) &&
       sameRow facts r (Lin.add r1 (Lin.scale W32i r2))
     | _, _ => false) &&
    recMatches facts arr fs more rest
  | _, _, _ => false

def knownRec (facts : List Row) (arr : Array Node) (fvs : List (String × WVal)) : List Known → Option Nat
  | [] => none
  | .record h fields ids :: more => if recMatches facts arr fields ids fvs then some h else knownRec facts arr fvs more
  | _ :: more => knownRec facts arr fvs more

/-- The unknowns the state knows as the words of the block at byte `off` of the lane at place `c` of the table `j`. -/
def knownBlock (facts : List Row) (j c : Nat) (off : Row) : List Known → Option (List Nat)
  | [] => none
  | .block j' c' off' vs :: more => if j' = j ∧ c' = c ∧ sameRow facts off' off = true then some vs else knownBlock facts j c off more
  | _ :: more => knownBlock facts j c off more

/-- Each unknown as the word it is: its term must be in the table. -/
def atomWords (look : Node → Option Nat) : List Nat → Option (List WVal)
  | [] => some []
  | v :: more =>
    match look (.atom (Lin.word (Lin.var v))), atomWords look more with
    | some i, some rest => some (.word [(i, 1)] :: rest)
    | _, _ => none

/-- The block at byte `off` of a lane, where the function has read it: its sixteen words. -/
def blockAt (look : Node → Option Nat) (s : Sym) (j c : Nat) (off : Row) : Option WVal :=
  (knownBlock s.facts j c off s.known).bind fun vs => (atomWords look vs).map .list

/-- The value of an expression on words (as `evalSpec` of the account has it on numbers), where it is
followed: `none` where it is not. A use of a definition whose value the state knows (a called function's
contract has said it) has that value; any other use is worked out by the definition. -/
def weval (ctx : Ctx) (look : Node → Option Nat) (s : Sym) : Nat → List (String × WVal) → SExpr → Option WVal
  | 0, _, _ => none
  | fuel + 1, env, e =>
    match e with
    | .num n => if 0 ≤ n then some (.int n) else none
    | .name x => env.lookup x
    | .bin op a b =>
      match weval ctx look s fuel env a, weval ctx look s fuel env b with
      | some x, some y => wbin look s op x y
      | _, _ => none
    | .ifx c a b =>
      match weval ctx look s fuel env c with
      | some (.bool true) => weval ctx look s fuel env a
      | some (.bool false) => weval ctx look s fuel env b
      | _ => none
    | .index a i =>
      match weval ctx look s fuel env a, weval ctx look s fuel env i with
      | some (.list l), some (.int k) => if 0 ≤ k then l[k.toNat]? else none
      | some (.run r n), some (.int k) => if 0 ≤ k ∧ k.toNat < n then some (.pbyte r k.toNat) else none
      | some (.part r off n), some (.int k) => if 0 ≤ k ∧ k.toNat < n then some (.pbyte r (off + k.toNat)) else none
      | some (.span r off slen), some (.int k) =>
        match Lin.isConst off with
        | some c => if 0 ≤ c ∧ 0 ≤ k ∧ plain s.facts (Lin.sub slen (Lin.const (k + 1))) = true then some (.pbyte r (c.toNat + k.toNat)) else none
        | none => none
      | some (.lanes j count l), some (.int k) => if 0 ≤ k ∧ k.toNat < count then some (.lane j (8 * k.toNat) l) else none
      | some (.lane j c _), some (.int k) => if 0 ≤ k then blockAt look s j c (Lin.const (64 * k)) else none
      | some (.lane j c _), some (.num r) => blockAt look s j c (Lin.scale 64 r)
      | _, _ => none
    | .call f args =>
      match wevalList (weval ctx look s fuel env) args with
      | none => none
      | some vs =>
        if f == "len" then
          -- how many bytes a run of bytes with a length is, or a part of one
          match vs with
          | [.region _ l] => some (.num (Lin.var l))
          | [.span _ _ len] => some (.num len)
          | [.run _ n] => some (.int n)
          | [.part _ _ n] => some (.int n)
          | [.list l] => some (.int l.length)
          | [.wbytes ids] => some (.int (4 * ids.length))
          | _ => none
        else if own.contains f then wown ctx look s f vs
        else if !knowsOf f s.known then
          -- the state knows nothing of this definition: its text is followed
          match findDef ctx.defs f with
          | some d => if d.params.length == vs.length then weval ctx look s fuel (d.params.zip vs) d.body else none
          | none => none
        else
          match (flatKeys look vs).bind fun keys => heldIds s.facts f keys s.known with
          | some ids => some (.list (ids.map fun i => WVal.word [(i, 1)]))
          | none =>
            match (flatKeys look vs).bind fun keys => heldBytes s.facts f keys s.known with
            | some ids => some (.wbytes ids)
            | none =>
              -- a use that has a number of its own is followed by that number
              match (flatKeys look vs).bind fun keys => usedAs s.facts f keys s.known with
              | some h => some (.use h)
              | none =>
                match findDef ctx.defs f with
                | some d => if d.params.length == vs.length then weval ctx look s fuel (d.params.zip vs) d.body else none
                | none => none
    | .list items => (wevalList (weval ctx look s fuel env) items).map .list
    | .letx x e rest =>
      match weval ctx look s fuel env e with
      | some v => weval ctx look s fuel ((x, v) :: env) rest
      | none => none
    | .each e x a b =>
      match weval ctx look s fuel env a, weval ctx look s fuel env b with
      | some (.int lo), some (.int hi) =>
        (wevalEach (fun i => weval ctx look s fuel ((x, .int i) :: env) e) (hi - lo).toNat lo).map .list
      | _, _ => none
    | .withx a puts =>
      match weval ctx look s fuel env a, wevalList (weval ctx look s fuel env) puts with
      | some (.list l), some ps => (wputAll l ps).map .list
      | _, _ => none
    | .slice a lo hi =>
      -- a part of a run of bytes (of a list of things, none here)
      match weval ctx look s fuel env a, weval ctx look s fuel env lo, weval ctx look s fuel env hi with
      | some (.run r n), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ j ≤ n then some (.part r i.toNat (j - i).toNat) else none
      | some (.part r off n), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ j ≤ n then some (.part r (off + i.toNat) (j - i).toNat) else none
      -- a part of a run of bytes with a length: it must be seen at once to end within the run
      | some (.region r l), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ plain s.facts (Lin.sub (Lin.var l) (Lin.const j)) = true then some (.part r i.toNat (j - i).toNat) else none
      -- a part of such a run up to a place that is a row: it must be seen at once to begin within the part and to end within the run
      | some (.region r l), some (.int i), some (.num j) =>
        if 0 ≤ i ∧ plain s.facts (Lin.sub j (Lin.const i)) = true ∧ plain s.facts (Lin.sub (Lin.var l) j) = true then
          some (.span r (Lin.const i) (Lin.sub j (Lin.const i)))
        else none
      | some (.region r l), some (.num i), some (.num j) =>
        if plain s.facts i = true ∧ plain s.facts (Lin.sub j i) = true ∧ plain s.facts (Lin.sub (Lin.var l) j) = true then
          some (.span r i (Lin.sub j i))
        else none
      | some (.span r off slen), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ plain s.facts (Lin.sub slen (Lin.const j)) = true then
          match Lin.isConst off with
          | some c => if 0 ≤ c then some (.part r (c.toNat + i.toNat) (j - i).toNat) else some (.span r (Lin.add off (Lin.const i)) (Lin.const (j - i)))
          | none => some (.span r (Lin.add off (Lin.const i)) (Lin.const (j - i)))
        else none
      | some (.span r off slen), some (.num i), some (.num j) =>
        if plain s.facts i = true ∧ plain s.facts (Lin.sub j i) = true ∧ plain s.facts (Lin.sub slen j) = true then
          some (.span r (Lin.add off i) (Lin.sub j i))
        else none
      | some (.wbytes ids), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ i % 4 = 0 ∧ j % 4 = 0 ∧ j.toNat / 4 ≤ ids.length then
          some (.wbytes ((ids.drop (i.toNat / 4)).take ((j - i).toNat / 4)))
        else none
      | some (.list l), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ j.toNat ≤ l.length then
          some (.list ((l.drop i.toNat).take (j - i).toNat))
        else none
      | _, _, _ => none
    | .record names items =>
      match wevalList (weval ctx look s fuel env) items with
      | some vs =>
        if names.length == vs.length then
          let fvs := names.zip vs
          match knownRec s.facts s.tab.arr fvs s.known with
          | some h => some (.use h)
          | none => some (.record fvs)
        else none
      | none => none
    | .field e x =>
      match weval ctx look s fuel env e with
      | some (.record fields) => fields.lookup x
      | _ => none
    | .theNumber greatest x a b cond =>
      -- `the least number x in a..b with cond` (or the greatest): the first of them of which the condition
      -- is followed and true, it being followed and false of every one before
      match weval ctx look s fuel env a, weval ctx look s fuel env b with
      | some (.int lo), some (.int hi) =>
        let among := (List.range (hi - lo).toNat).map fun (k : Nat) => lo + (k : Int)
        wfirstWith (fun n => weval ctx look s fuel ((x, .int n) :: env) cond) (if greatest then among.reverse else among)
      | _, _ => none
    | .thePower greatest x cond =>
      -- `the greatest power of two x with cond` (or the least): the first of the sixty-four powers, in
      -- that order, of which the condition is followed and true, it being followed and false of every
      -- one before
      let among := (List.range 64).map fun (k : Nat) => (2 : Int) ^ k
      wfirstWith (fun n => weval ctx look s fuel ((x, .int n) :: env) cond) (if greatest then among.reverse else among)
    | _ => none

/-- The names of the contract for an `ensures` of a whole run (as `envWIn` of the account has them): a
number is the row of its register at entry; a run of a fixed count is itself. -/
def wenvIn (c : Contract) : List (String × Kind) → List Nat → List (String × WVal)
  | (n, .number) :: args, r :: regs => (n, .num (Lin.var r)) :: wenvIn c args regs
  | (n, .bytes len) :: args, r :: regs =>
    match c.regOf len with
    | some l => (n, .region r l) :: wenvIn c args regs
    | none => wenvIn c args regs
  | (n, .bytesConst count) :: args, r :: regs => (n, .run r count) :: wenvIn c args regs
  | (_, .out _) :: args, _ :: regs => wenvIn c args regs
  | (n, .fixed count) :: args, r :: regs => (n, .run r count) :: wenvIn c args regs
  | (n, .inout count) :: args, r :: regs => (n, .run r count) :: wenvIn c args regs
  | (_, .valArray _ _ _) :: args, _ :: regs => wenvIn c args regs
  | _, _ => []

/-- The tables of addresses by their names (as `lanesEnv` of the account has them). -/
def lanesW (c : Contract) : List (String × WVal) :=
  (List.range c.fixeds.length).filterMap fun j => (c.tableAt j).map fun (x, _, count, l) => (x, WVal.lanes j count l)

/-- The names of the contract for an `ensures` of a whole run (as `envW` of the account has them). -/
def wenv (c : Contract) : List (String × WVal) := lanesW c ++ wenvIn c c.args c.argRegs

def WFUEL : Nat := 1000

/-- Each word of the list, from word `j` of the run `w` on, is the term known written there. -/
def wordsWritten (look : Node → Option Nat) (wroteW : List (Nat × Nat × Nat)) (w : Nat) : Nat → List WVal → Bool
  | _, [] => true
  | j, .word xs :: rest =>
    (match idOf look xs with
     | some i => wroteW.contains (w, j, i)
     | none => false) && wordsWritten look wroteW w (j + 1) rest
  | _, _ => false

/-- Intern all words of every fixed read-only run whose size is divisible by 4, so `weval` on a
`valArray` specification can refer to them even on paths that never loaded those fixed runs as vectors. -/
def fixedInputNodes : List (String × Nat × Nat) → Nat → List Node
  | [], _ => []
  | (_, _, n) :: more, j =>
    (if n % 4 = 0 then (List.range (n / 4)).map fun k => Node.input j k else []) ++ fixedInputNodes more (j + 1)

mutual
/-- Evaluate one argument of a `valArray` entry expression into a `Key`, assigning fresh `Known.use`
unknowns to nested specification definition calls without unfolding them. -/
def registerValArg (ctx : Ctx) (env : List (String × WVal)) : Nat → Sym → SExpr → Option (Key × Sym)
  | fuel + 1, s, .call g gargs =>
    if own.contains g || g == "len" then
      match weval ctx s.tab.find s WFUEL env (.call g gargs) with
      | some v =>
        match flatKey s.tab.find v with
        | some k => if k.ok s.nvars s.tab.size then some (k, s) else none
        | none => none
      | none => none
    else
      match findDef ctx.defs g, registerValArgs ctx env fuel s gargs with
      | some d, some (gkeys, s1) =>
        if d.params.length == gkeys.length && gkeys.all (Key.ok s1.nvars s1.tab.size) then
          match usedAs s1.facts g gkeys s1.known with
          | some h => some (.use h, s1)
          | none => some (.use s1.nvars, { s1 with nvars := s1.nvars + 1, known := .use g gkeys s1.nvars :: s1.known })
        else none
      | _, _ => none
  | _, s, e =>
    match weval ctx s.tab.find s WFUEL env e with
    | some v =>
      match flatKey s.tab.find v with
      | some k => if k.ok s.nvars s.tab.size then some (k, s) else none
      | none => none
    | none => none

def registerValArgs (ctx : Ctx) (env : List (String × WVal)) : Nat → Sym → SExpr → Option (List Key × Sym)
  | _, s, .nil => some ([], s)
  | fuel, s, .cons a rest =>
    match registerValArg ctx env fuel s a with
    | some (k, s1) =>
      match registerValArgs ctx env fuel s1 rest with
      | some (ks, s2) => some (k :: ks, s2)
      | none => none
    | none => none
  | _, _, _ => none
end

/-- Register `Known.held f keys ids` (and any nested `Known.use`) for entry `i` of a `valArray`. -/
def registerValEntry (ctx : Ctx) (s : Sym) (env : List (String × WVal)) (ids : List Nat) : SExpr → Option Sym
  | .call f args =>
    if own.contains f || f == "len" then none
    else
      match findDef ctx.defs f, registerValArgs ctx env 4 s args with
      | some d, some (keys, s1) =>
        if d.params.length == keys.length && keys.all (Key.ok s1.nvars s1.tab.size) && ids.all (· < s1.tab.size) then
          some { s1 with known := .held f keys ids :: s1.known }
        else none
      | _, _ => none
  | _ => none

/-- Look up the `count` consecutive `Node.input j (start + k)` term IDs already present in `tab`. -/
def findInputIds (look : Node → Option Nat) (j start count : Nat) : Option (List Nat) :=
  collectFrom (fun k => look (.input j k)) count start

/-- Attach `Known.held` entries for every `valArray` entry `i` whose words have been loaded into `s.tab`
and whose bound `(i + 1) * ch ≤ len` is seen at once in `s.facts`. -/
def attachValArrays (ctx : Ctx) (s : Sym) : Sym :=
  if ctx.contract.valArrays.isEmpty then s
  else
    let s := { s with tab := (termsOf intern (fixedInputNodes ctx.contract.fixeds 0) s.tab).2 }
    let baseJ := ctx.contract.fixeds.length + ctx.contract.inouts.length + ctx.contract.regions.length
    ctx.contract.valArrays.zipIdx.foldl (fun acc ((x, _, l, ch, el), k) =>
      match ctx.contract.valSpecOf x with
      | none => acc
      | some (idx, expr) =>
        let j := baseJ + k
        let nw := el / 4
        if nw == 0 || ch == 0 then acc
        else
          -- check every distinct entry index `i` referenced in `acc.tab` for run `j`
          let idxs := (acc.tab.list.filterMap fun nd =>
            match nd with
            | .input j' m => if j' == j then some (m / nw) else none
            | _ => none).eraseDups
          idxs.foldl (fun st (i : Nat) =>
            if plain st.facts (Lin.sub (Lin.var l) (Lin.const ((i + 1) * ch))) then
              match findInputIds st.tab.find j (i * nw) nw with
              | some ids => (registerValEntry ctx st ((idx, .int (i : Int)) :: wenv ctx.contract) ids expr).getD st
              | none => st
            else st) acc) s

/-- `ensures RUN = bytes_of(WORDS)`: the specification's words, worked out on the terms, are as many as the
run has, and each is the term known written at its place of the run. (Of a part of the run: as many as the
part has, which begins at a whole word and lies within the run; each is the term written at its place there.) -/
def symEnsureW (ctx : Ctx) (s : Sym) (e : EnsureW) : V Unit :=
  let s := attachValArrays ctx s
  match e.value with
  | .call f (.cons x .nil) =>
    if f == "bytes_of" then
      match findOutNamed e.run ctx.contract.outs 0 with
      | some (w, n) =>
        match weval ctx s.tab.find s WFUEL (wenv ctx.contract) x with
        | some (.list l) =>
          if e.first % 4 = 0 ∧ l.length * 4 = e.size n ∧ e.first + e.size n ≤ n ∧ wordsWritten s.tab.find s.wroteW w (e.first / 4) l = true then pure ()
          else refuse "a word of the run is not known to hold what the specification says"
        | _ => refuse "the specification's words are not followed on the terms the function made"
      | none => refuse "an `ensures` of what is no run given to write"
    else refuse "an `ensures` of a whole run that is not the bytes of words: not here yet"
  | _ => refuse "an `ensures` of a whole run that is not the bytes of words: not here yet"

/-- Get the terms for the promised bytes. For a copy, use the words of
that input run or slice. Check the count before expanding the input. -/
def promisedWords (ctx : Ctx) (s : Sym) (v : WVal) : Option (List Nat) :=
  match v with
  | .wbytes ids => some ids
  | _ =>
    let fits := match v with
      | .run _ n | .part _ _ n => decide (n / 4 ≤ s.wroteW.length)
      | _ => false
    if fits then
      match wown ctx s.tab.find s "words" [v] with
      | some (.list ws) => wordIds s.tab.find ws
      | _ => none
    else none

/-- All the promised bytes occupy the specified words of the output. -/
def symEnsureBytesW (ctx : Ctx) (s : Sym) (e : Ensure) : Bool :=
  if ctx.contract.result.isSome || !ctx.contract.tables.isEmpty ||
     !ctx.contract.args.all (fun (_, k) => match k with | .fixed _ | .inout _ => false | _ => true) then false
  else match findOutNamed e.run ctx.contract.outs 0, e.lo, e.hi with
    | some (w, n), .num a, .num b =>
      if 0 ≤ a ∧ a % 4 = 0 ∧ a ≤ b ∧ (b - a) % 4 = 0 ∧ b ≤ (n : Int) then
        match (weval ctx s.tab.find s WFUEL (wenv ctx.contract) e.value).bind (promisedWords ctx s) with
        | some ids =>
          ids.length * 4 == (b - a).toNat &&
          wordsWritten s.tab.find s.wroteW w (a.toNat / 4) (ids.map fun i => WVal.word [(i, 1)])
        | _ => false
      else false
    | _, _, _ => false

/-! ### Rows the proof file gives

`weval` follows a comparison of two numbers only where one fact says it, and a call's rules look among
the facts for the bounds of the parts of runs handed over. Where the facts do not say such a thing at
once but it follows from them, the proof file says so: before an `ensures` of a run of words, and before
a call, its next items may be rows (`know`). Each is shown to follow from the facts (`entail`: seen at
once, or by the proof of arithmetic that comes next in the file) and then joins them. Which rows to give
is the prover's business. The verifier only shows them.

Rows are taken at the first such point the verifier comes to. Where rows are meant for a later point, the
file says `next` first: that ends the taking of rows at a point. -/

/-- The next item of the proof file, where it is a row to know; it is then taken. `next` is taken too, and
ends the rows of this point. Any other item is left where it is. (Where the file has run out, nothing is
given. A prover's helper may say there what rows it would try next, `advice`, and that is printed like
anything else a proof lacks. The verifier's program gives no advice.) -/
def popKnow (advice : Sym → List Row) (s : Sym) : V (Option Row) := fun items =>
  match items.line items.next with
  | some (.know g) => .ok (some g, { items with next := items.next + 1 })
  | some (.tag name _) => .ok (none, if name == "next" then { items with next := items.next + 1 } else items)
  | some _ => .ok (none, items)
  | none =>
    match advice s with
    | [] => .ok (none, items)
    | rows => need "know" s.facts rows items

/-- The rows the proof file gives here, at most `fuel` of them: each is shown to follow from the facts and
the rows before it, and joins the facts. A row that speaks of an unknown not in use is refused. -/
def symKnow (advice : Sym → List Row) : Nat → Sym → V Sym
  | 0, s => pure s
  | fuel + 1, s => do
    match ← popKnow advice s with
    | none => pure s
    | some g =>
      if g.coeff.length ≤ s.nvars then do
        entail s.facts g
        symKnow advice fuel { s with facts := g :: s.facts }
      else refuse "a row the proof gives speaks of an unknown that is not in use"

/-- How many rows the proof file may give at one point, at most. -/
def KNOWN : Nat := 200

/-- An `ensures` of a run of words: first the rows the proof file gives here join the facts; then
`symEnsureW`. -/
def symEnsureKnown (ctx : Ctx) (s : Sym) (e : EnsureW) : V Unit := do
  let s ← symKnow (ctx.advice.ensures · e) KNOWN s
  symEnsureW ctx s e

def Contract.regName (c : Contract) (r : Nat) : String :=
  (if c.arm64 then regNamesArm else regNames).getD r s!"r{r}"

def keptRegRefusal (c : Contract) (s : Sym) : String :=
  match c.keeps.find? fun r => s.reg r != Lin.var r with
  | some r => s!"at the return a register a callee keeps ({c.regName r}) does not hold what it held at entry"
  | none => "at the return a register a callee keeps does not hold what it held at entry"

/-- The same rows are goals at every exit and facts about the result after a call. -/
def ResultRange.rows (b : ResultRange) (v : Row) : List Row :=
  (b.hi.toList.map fun (n : Nat) => Lin.sub (Lin.const ((n : Int) - 1)) v) ++
  (if b.lo = 0 then [] else [Lin.sub v (Lin.const b.lo)])

def symRetRange (ctx : Ctx) (s : Sym) : V Unit :=
  each (entail s.facts) (ctx.contract.retRange.rows (s.reg ctx.contract.retReg))

/-- Reconstruct a `k`-byte little-endian linear value from known written bytes `s.wrote` at `(w, off)`. -/
def wroteLeSum (facts : List Row) (wrote : List (Nat × Row × Row)) (w : Nat) (off : Int) : Nat → Option Row
  | 0 => some (Lin.const 0)
  | k + 1 =>
    match wroteAtWith facts w (Lin.const off) wrote, wroteLeSum facts wrote w (off + 1) k with
    | some b, some rest => some (Lin.add b (Lin.scale 256 rest))
    | _, _ => none

/-- Check every declared output-run field upper bound (`outbelow x off sz bd`) at return. -/
def symOutBounds (ctx : Ctx) (s : Sym) : V Unit :=
  each (fun (x, off, sz, bd) =>
    if !(ctx.contract.outs.any fun p => p.1 == x) then
      refuse "outbelow names an unknown output run"
    else
    each (fun (xrnw : (String × Nat × Nat) × Nat) =>
      let ((x', _, n), w) := xrnw
      if x' != x then pure ()
      else if !(off + sz ≤ n) then
        refuse "outbelow extends past its output run"
      else if !(sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) then
        refuse "outbelow width must be 1, 2, 4, or 8"
      else
        match wroteLeSum s.facts s.wrote w (off : Int) sz with
        | some rv => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) rv)
        | none =>
          match s.range with
          | some rg =>
            if rg.w == w && rg.fromStart && rg.elemBytes == sz &&
               (rg.bounds.any fun (o', bd') => o' == off && bd' ≤ bd) &&
               plain s.facts (Lin.sub (Lin.scale (sz : Int) rg.lo) (Lin.const ((off + sz : Nat) : Int))) then
              pure ()
            else refuse "an output field bound (`outbelow`) was not shown at return"
          | none => refuse "an output field bound (`outbelow`) was not shown at return") ctx.contract.outs.zipIdx) ctx.contract.outBounds

def mutRunFor (ctx : Ctx) (e : Ensure) : Bool :=
  match findOutNamed e.run ctx.contract.outs 0 with
  | some (w, _) => mutRun ctx w
  | none => false

def symReturnBody (ctx : Ctx) (s : Sym) : V Unit := do
  each (symEnsureKnown ctx s) ctx.contract.ensuresW
  let env := symEnvAfter ctx.contract s
  let s ← fold (fun s e => if !mutRunFor ctx e && symEnsureBytesW ctx s e then pure s else symEnsure ctx env s e) s ctx.contract.ensures
  symRetRange ctx s
  symOutBounds ctx s
  match ctx.contract.returns with
  | none => pure ()
  | some e => do
    let (res, s) ← seval ctx (symEnv ctx.contract) s e
    let rr := ctx.contract.retReg
    match res with
    | .val (.lin v) => do
      withMeta ctx s (entail s.facts (Lin.sub v (s.reg rr)))
      withMeta ctx s (entail s.facts (Lin.sub (s.reg rr) v))
    | .tail c _ => do
      let _ ← specGoal ctx SPEC_FUEL s (.value c (s.reg rr))
      pure ()
    | _ => refuse "a function returns a number"
  let _ ← fold (establish ctx (retPostEnv ctx.contract s)) s ctx.contract.postFacts
  pure ()

def RETURN_DEPTH : Nat := 8

/-- At `t split` then `k ROW`, prove the return separately with `ROW ≥ 0` and `-1 - ROW ≥ 0`. -/
def symReturnSplit : Nat → Ctx → Sym → V Unit
  | 0, ctx, s => symReturnBody ctx s
  | fuel + 1, ctx, s => fun items =>
    match items.line items.next with
    | some (.tag "split" _) =>
      let items1 := { items with next := items.next + 1 }
      match items1.line items1.next with
      | some (.know r) =>
        if r.coeff.length ≤ s.nvars then
          let items2 := { items1 with next := items1.next + 1 }
          match symReturnSplit fuel ctx { s with facts := r :: s.facts } items2 with
          | .ok (_, items3) => symReturnSplit fuel ctx { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } items3
          | .error e => .error e
        else .error "split row references an unknown variable"
      | _ => .error "split expects a row (`k ...`)"
    | _ => symReturnBody ctx s items

def symReturn (ctx : Ctx) (s : Sym) : V Unit :=
  if s.sp != some 0 then refuse "at the return the stack pointer is not where it was at entry"
  else if !(ctx.contract.keeps.all fun r => s.reg r == Lin.var r) then refuse (keptRegRefusal ctx.contract s)
  else if !(ctx.contract.keepsVec.all fun r => s.vecIntact.contains r) then refuse "at the return a callee-saved vector register was modified"
  else symReturnSplit RETURN_DEPTH ctx s

/-! ## Marks: what may depend on values kept out of the trace

The machine marks what may depend on values kept out of the trace, and stops where something marked is used in an address,
decides a jump, or is the address a return goes to. The verifier follows which registers and flags are
known not to be marked (`Sym.q`), a statement at a time, and refuses where the machine could stop. -/

mutual
  /-- The expression is made of nothing that may be marked: numbers, registers known not to be marked,
  and what is worked out of such; no memory, no vector register. -/
  def cleanExpr (bind : Bind) (q : List Nat) : Expr → Bool
    | .number _ => true
    | .lane _ _ => false
    | .name n =>
      isNumberLetter n ||
        match regOf bind n with
        | some r => q.contains r
        | none => false
    | .call f args => (memWidth f).isNone && cleanAll bind q args
  def cleanAll (bind : Bind) (q : List Nat) : List Expr → Bool
    | [] => true
    | e :: es => cleanExpr bind q e && cleanAll bind q es
end

mutual
  /-- Every address in the expression is made of nothing that may be marked. -/
  def quietExprS (bind : Bind) (q : List Nat) : Expr → Bool
    | .call f args => quietAllS bind q args && ((memWidth f).isNone || cleanAll bind q args)
    | _ => true
  def quietAllS (bind : Bind) (q : List Nat) : List Expr → Bool
    | [] => true
    | e :: es => quietExprS bind q e && quietAllS bind q es
end

/-- A register's row, or a number's: what a part of an address is. (Or `on16` of a register: AArch64's stack
pointer as a base, where it is shown to be a multiple of 16, as `symOn16` shows it.) -/
def plainRow (ctx : Ctx) (bind : Bind) (s : Sym) : Expr → Option Row
  | .number n => if n < 2 ^ 64 then some (Lin.const n) else none
  | .name n =>
    if isNumberLetter n then ((bind.lookup n).bind readInt).map fun i => Lin.const (i % (M64 : Int))
    else (ctx.regOf bind n).map s.reg
  | .call f [.name n] =>
    if f == "on16" && !isNumberLetter n then
      (ctx.regOf bind n).bind fun r =>
        match Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) with
        | some c => if ctx.contract.arm64 && decide (c % 16 = 0) then some (s.reg r) else none
        | none => none
    else none
  | _ => none

/-- Every byte in `[o, o + n)` of run `r` is recorded in `bs` (hence shown within the run). -/
def hasBytes (r : Nat) (o : Row) (bs : List (Nat × Nat × Row)) : Nat → Bool
  | 0 => true
  | n + 1 => (lookupByte r o bs).isSome && hasBytes r (Lin.add o (Lin.const 1)) bs n

/-- A load of `size` bytes at `a + b` reads memory that is given to read only and is not hidden: bytes
of a run of bytes that the contract does not say is hidden, at places the statement has shown to be
within the run (`s1` is the state after the statement: the bytes are known there); or bytes at a place that is a number, within a run of a fixed count
that the contract does not say is hidden. Such bytes are not marked at entry, and nothing can write them. -/
def publicLoad (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (a b : Expr) : Bool :=
  match plainRow ctx bind s a, plainRow ctx bind s b with
  | some x, some y =>
    let addr := Lin.add (signed x) (signed y)
    let frqHit :=
      (size == 1 || size == 2 || size == 4 || size == 8) &&
      let off := Lin.sub addr (Lin.var RSP)
      s.q.frq.any fun (o, len, eb) =>
        plain s1.facts (Lin.sub off (Lin.const o)) &&
        plain s1.facts (Lin.sub (Lin.const (o + ((len * eb : Nat) : Int) - (size : Int))) off)
    match locate ctx addr with
    | some (.frame c) =>
      (size == 8 && s.q.fq.contains c) || frqHit ||
      ((size == 1 || size == 2 || size == 4 || size == 8) &&
        s.muts.any fun e =>
          match e.1 with
          | .frame cw n =>
            decide (cw ≤ c) && decide (c + (size : Int) ≤ cw + (n : Int)) &&
            mutCleanSpan e.2.2 s1.facts e.2.1 (Lin.const (c - cw)) size
          | .out _ => false)
    | some (.region r o) =>
      (size == 1 || size == 2 || size == 4 || size == 8) && hasBytes r o s1.bytes size &&
        match ctx.contract.regions[r]? with
        | some (base, _) => !ctx.contract.hiddenAt base
        | none => false
    | some (.out w o) =>
      if mutRun ctx w && (size == 1 || size == 2 || size == 4 || size == 8) then
        match s.muts.lookup (.out w), ctx.contract.outs[w]? with
        | some (mv, bc), some (_, _, n) =>
          plain s1.facts o && plain s1.facts (Lin.sub (Lin.const ((n : Int) - (size : Int))) o) &&
          mutCleanSpan bc s1.facts mv o size
        | _, _ => false
      else false
    | some (.data c) => decide (0 ≤ c) && decide (c + size ≤ ctx.data.length)     -- (the file's data is not marked)
    | none =>
      frqHit ||
      match findOut addr ctx.contract.fixeds 0 with
      | some (.out j off) =>
        match Lin.isConst off, ctx.contract.fixeds[j]? with
        | some c, some (name, _, count) => decide (0 ≤ c) && decide (c + size ≤ count) && !ctx.contract.hidden.contains name
        | _, _ => false
      | _ => false
  | _, _ => false

mutual
  /-- May what the expression stands for be marked? No answer: an address in it is made of something
  that may be marked. -/
  def markOf (ctx : Ctx) (bind : Bind) (s s1 : Sym) : Expr → Option Bool
    | .number _ => some false
    | .lane _ _ => some true
    | .name n => some !(cleanExpr bind s.q.regq (.name n))
    | .call f args =>
      match lowOnly bind f args with
      | some r => some !(s.q.regq.contains r || s.q.lowq.contains r)      -- (the lowest byte of a general register)
      | none =>
        if (memWidth f).isSome then
          if cleanAll bind s.q.regq args then
            match memSize f, args with
            | some size, [a, b] => some !(publicLoad ctx bind s s1 size a b)
            | _, _ => some true
          else none
        else marksOf ctx bind s s1 args
  def marksOf (ctx : Ctx) (bind : Bind) (s s1 : Sym) : List Expr → Option Bool
    | [] => some false
    | e :: es =>
      match markOf ctx bind s s1 e, marksOf ctx bind s s1 es with
      | some x, some y => some (x || y)
      | _, _ => none
end

/-- Classify a store of `size` bytes at `args`: `some (some c)` for an in-stack frame store at offset `c`,
`some none` for an in-bounds store to a run given to write (disjoint from the frame), or `none` otherwise. -/
def storeTarget (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (args : List Expr) : Option (Option Int) :=
  match args with
  | [a, b] =>
    match plainRow ctx bind s a, plainRow ctx bind s b with
    | some x, some y =>
      match locate ctx (Lin.add (signed x) (signed y)) with
      | some (.frame c) =>
        if decide (-(ctx.contract.stack : Int) ≤ c) && decide (c + size ≤ 0) then some (some c) else none
      | some (.out w o) =>
        match ctx.contract.outs[w]? with
        | some (_, _, n) =>
          let constOk := match Lin.isConst o with
            | some c => decide (0 ≤ c) && decide (c + size ≤ n)
            | none => false
          let wroteOk :=
            s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 o) &&
            s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 (Lin.add o (Lin.const ((size : Int) - 1))))
          let mutOk :=
            mutRun ctx w && plain s1.facts o &&
            plain s1.facts (Lin.sub (Lin.const ((n : Int) - (size : Int))) o)
          if constOk || wroteOk || mutOk then some none else none
        | none => none
      | _ => none
    | _, _ => none
  | _ => none

/-- The cells of the frame known not to be marked, after a store to memory at `args` of `size` bytes. -/
def cellsAfterSize (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (args : List Expr) (m : Bool) : List Int :=
  match storeTarget ctx bind s s1 size args with
  | some (some c) => (if size == 8 && !m then [c] else []) ++ s.q.fq.filter fun o => decide (o + 8 ≤ c) || decide (c + size ≤ o)
  | some none => s.q.fq
  | none => []

def cellsAfter (ctx : Ctx) (bind : Bind) (s s1 : Sym) (f : String) (args : List Expr) (m : Bool) : List Int :=
  match memSize f with
  | some size => cellsAfterSize ctx bind s s1 size args m
  | none => []

/-- Clean frame byte intervals `(off, len, elemBytes)` surviving a store of `size` bytes at `args`. -/
def frqAfterSize (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (args : List Expr) : List (Int × Nat × Nat) :=
  match storeTarget ctx bind s s1 size args with
  | some (some c) => s.q.frq.filter fun (o, len, eb) => decide (o + ((len * eb : Nat) : Int) ≤ c) || decide (c + size ≤ o)
  | some none => s.q.frq
  | none => []

def frqAfter (ctx : Ctx) (bind : Bind) (s s1 : Sym) (f : String) (args : List Expr) : List (Int × Nat × Nat) :=
  match memSize f with
  | some size => frqAfterSize ctx bind s s1 size args
  | none => []

/-- Is the lowest byte of what the expression stands for known not to be marked? Only of `setlow8(x, w)`,
whose lowest byte is `w`'s, with `w` known not to be marked. -/
def lowClean (ctx : Ctx) (bind : Bind) (s s1 : Sym) : Expr → Bool
  | .call f [_, w] => f == "setlow8" && markOf ctx bind s s1 w == some false
  | _ => false

/-- A vector store marks its whole width. Keep only frame facts apart from it. -/
def vecMarks (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (place v : Expr) : Option SMarks :=
  if quietExprS bind s.q.regq v then
    match place with
    | .call _ args => if cleanAll bind s.q.regq args then some { s.q with
        fq := cellsAfterSize ctx bind s s1 size args true, frq := frqAfterSize ctx bind s s1 size args } else none
    | _ => some s.q
  else none

/-- What is known not to be marked after a statement, `s` being the state before it and `s1` the state
after. No answer: the statement could use something marked in an address. -/
def stmtMarks (ctx : Ctx) (bind : Bind) (s s1 : Sym) : Stmt → Option SMarks
  | .nothing => some s.q
  | .touch args => if cleanAll bind s.q.regq args then some s.q else none
  | .set place v =>
    match markOf ctx bind s s1 v with
    | none => none
    | some m =>
      match place with
      | .name n =>
        if n == "zf" then some { s.q with zq := !m }
        else if n == "cf" then some { s.q with cq := !m }
        else match regOf bind n with
          | some r => some { s.q with regq := if m then s.q.regq.filter (· != r) else r :: s.q.regq.filter (· != r),     -- (once in the list)
                                      lowq := if lowClean ctx bind s s1 v then r :: s.q.lowq.filter (· != r) else s.q.lowq.filter (· != r) }
          | none => none
      | .call f args => if cleanAll bind s.q.regq args then some { s.q with fq := cellsAfter ctx bind s s1 f args m, frq := frqAfter ctx bind s s1 f args } else none
      | _ => none
  | .vset place v => vecMarks ctx bind s s1 16 place v
  | .vset512 place v => vecMarks ctx bind s s1 64 place v
  | _ => none

/-- What the marks of a statement are worked out from, of the state before it: its registers and what is
known not to be marked. (So that the state before need not be kept while the statement is gone through:
its table of words is then changed where it is, not copied.) -/
def Sym.light (s : Sym) : Sym :=
  { reg := s.reg, zf := .unknown, cf := .unknown, frame := [], facts := [], bytes := [], spec := [], nvars := 0, wrote := [], q := s.q, muts := s.muts }

/-- Whether the value operand of a memory store statement is trace-clean in `s`. -/
def storeValClean (bind : Bind) (s : Sym) : Stmt → Bool
  | .set (.call _ _) v =>
    match v with
    | .call f args =>
      match lowOnly bind f args with
      | some r => s.q.regq.contains r || s.q.lowq.contains r
      | none => cleanExpr bind s.q.regq v
    | _ => cleanExpr bind s.q.regq v
  | _ => false

/-- A statement, with what is known not to be marked brought up to date. -/
def symStmtQ (ctx : Ctx) (bind : Bind) (s : Sym) (st : Stmt) : V Sym := do
  let before := s.light
  let s1 ← symStmtC ctx bind s st (storeValClean bind s st)
  match stmtMarks ctx bind before s1 st with
  | some q => pure { s1 with q := q }
  | none => refuse "an address may depend on values kept out of the trace: what can be observed of the run would depend on them"

inductive Next where
  | at (pc : Nat)
  | returned

/-- The ways a jump on a flag can go, each with what is assumed on it. -/
def ways (s : Sym) (want : Bool) (target next : Nat) : List (Bool × List Row) → V (List (Sym × Next))
  | [] => pure []
  | (set, rows) :: more => do
    let now ← assume s rows
    let rest ← ways s want target next more
    match now with
    | some s' => pure ((s', Next.at (if set == want then target else next)) :: rest)
    | none => pure rest

def jumpTarget (bind : Bind) : Expr → Option Nat
  | .name n => if isNumberLetter n then ((bind.lookup n).bind readInt).map fun i => (i % (M64 : Int)).toNat else none
  | _ => none

/-- The false branch of an equality jump: `t neq` keeps one state recording `a - b ≠ 0` in `s.spec`,
avoiding exponential `<` / `>` splitting on chained equality dispatches; otherwise falls back to the
classic `<` / `>` split. -/
def assumeNeq (s : Sym) (a b : Row) (want : Bool) (target next : Nat) : V (List (Sym × Next)) :=
  if plain s.facts (Lin.sub a b) && plain s.facts (Lin.sub b a) then pure []
  else if hasNeq s.spec a b then pure [(s, Next.at (if want == false then target else next))]
  else
  let d := primNeqRow (Lin.sub a b)
  let d' := primNeqRow (Lin.sub b a)
  match Lin.isConst d with
  | some k => if k == 0 then pure [] else pure [(s, Next.at (if want == false then target else next))]
  | none => fun items =>
    let splitWays := [(false, [Lin.sub d (Lin.const 1)]), (false, [Lin.sub d' (Lin.const 1)])]
    match items.line items.next with
    | none => need "branch_neq" s.facts [d] items
    | some (.tag nm _) =>
      if nm == "neq" then
        .ok ([({ s with spec := .neq d :: s.spec }, Next.at (if want == false then target else next))],
          { items with next := items.next + 1 })
      else ways s want target next splitWays items
    | some _ => ways s want target next splitWays items

def assumeEq (s : Sym) (a b : Row) (want : Bool) (target next : Nat) : V (List (Sym × Next)) :=
  if hasNeq s.spec a b then pure []
  else if plain s.facts (Lin.sub a b) && plain s.facts (Lin.sub b a) then
    pure [(s, Next.at (if want then target else next))]
  else do
    match ← assume s [Lin.sub a b, Lin.sub b a] with
    | some s' => pure [(s', Next.at (if want then target else next))]
    | none => pure []

/-- Whether the symbolic flag(s) read by a jump condition are known clean of trace-hidden values. -/
def symCondClean (q : SMarks) (flag : String) : Bool :=
  if flag == "zf" then q.zq else if flag == "hi" then q.cq && q.zq else q.cq

/-- Symbolic condition relation for a jump (`"hi"` = `!cf && !zf` = `below b a` when `zf = equal a b` and `cf = below a b`). -/
def symCondFlag (s : Sym) (flag : String) : Flag :=
  if flag == "zf" then s.zf
  else if flag == "hi" then
    match s.zf, s.cf with
    | .equal a b, .below a' b' => if Lin.same a a' && Lin.same b b' then .below b a else .unknown
    | _, _ => .unknown
  else s.cf

/-- All reachable successors of a conditional jump on a symbolic flag. -/
def jumpWays (s : Sym) (want : Bool) (target next : Nat) : Flag → V (List (Sym × Next))
  | .unknown => refuse "a jump on a flag of which nothing is known"
  | .below a b => ways s want target next [(true, [Lin.sub (Lin.sub b a) (Lin.const 1)]), (false, [Lin.sub a b])]
  | .equal a b => do
    let yes ← assumeEq s a b want target next
    let no ← assumeNeq s a b want target next
    pure (yes ++ no)

/-- Parse the condition predicate name used in `select(cond, a, b)`. -/
def selectCond (cond : String) : Option (String × Bool) :=
  if cond == "zf" then some ("zf", true)
  else if cond == "nzf" then some ("zf", false)
  else if cond == "cf" then some ("cf", true)
  else if cond == "ncf" then some ("cf", false)
  else if cond == "hi" then some ("hi", true)
  else if cond == "nhi" then some ("hi", false)
  else none

def setSelectReg (s : Sym) (d : Nat) (v : Row) (q : SMarks) : Sym :=
  { s with reg := fun r => if r == d then v else s.reg r, q := q }

/-- All reachable successors of a conditional select `d := if cond then va else vb` (constant-time: no trace event). -/
def selectWays (s : Sym) (want : Bool) (d : Nat) (va vb : Row) (q' : SMarks) (next : Nat) (f : Flag) : V (List (Sym × Next)) := do
  let w ← jumpWays s want 1 0 f
  pure (w.map fun (s', nxt) =>
    match nxt with
    | .at 1 => (setSelectReg s' d va q', .at next)
    | _ => (setSelectReg s' d vb q', .at next))

/-- An effect is a return (to the address at the stack pointer, or to the address a register holds), a
jump, a conditional select, or statements that set registers, flags and memory. -/
inductive Shape where
  | ret
  | jump (target : Expr) (cond : Option (String × Bool))
  | select (dst cond : String) (a b : Expr)
  | plain
  | retLink (link : String)

def shape : List Stmt → Shape
  | [.ret] => .ret
  | [.jump target cond] => .jump target cond
  | [.retLink r] => .retLink r
  | [.set (.name dst) (.call "select" [.name cond, a, b])] => .select dst cond a b
  | _ => .plain

def retMarkRefusal (arm64 : Bool) (resultFollowsTrace : Bool) (regq : List Nat) : String :=
  if !regq.contains RSP then
    "at the return the stack pointer (sp) may depend on values kept out of the trace"
  else if arm64 && !regq.contains LINK then
    "at the return the return address (x30) may depend on values kept out of the trace"
  else if resultFollowsTrace && !regq.contains 0 then
    "at the return the returned value may depend on values kept out of the trace"
  else
    "at the return a register may depend on values kept out of the trace"

def symInstr (ctx : Ctx) (s : Sym) (i : Instr) : V (List (Sym × Next)) :=
  match shape i.effect with
  | .ret =>
    if ctx.contract.arm64 then refuse "a return to the address at the stack pointer, in a function for AArch64"
    else do
      symReturn ctx s
      if !(s.q.regq.contains RSP && (!ctx.contract.resultFollowsTrace || s.q.regq.contains 0)) then
        refuse (retMarkRefusal false ctx.contract.resultFollowsTrace s.q.regq)
      else pure [(s, .returned)]
  | .retLink r =>
    -- a return to the address a register holds: the register is the one the contract's machine returns by, it
    -- holds what it held at entry, and it is known not to be marked
    if !(ctx.contract.arm64 && regIndex r == some LINK) then refuse "a return by a register, in a function whose machine does not return by that register"
    else if !(s.reg LINK == Lin.var LINK) then refuse "at the return the register that held the address to return to does not hold what it held at entry"
    else do
      symReturn ctx s
      if !(s.q.regq.contains RSP && (s.q.regq.contains LINK && (!ctx.contract.resultFollowsTrace || s.q.regq.contains 0))) then
        refuse (retMarkRefusal true ctx.contract.resultFollowsTrace s.q.regq)
      else pure [(s, .returned)]
  | .jump target cond =>
    match jumpTarget i.bind target with
    | none => refuse "a jump to a place that cannot be read"
    | some t =>
      match cond with
      | none => pure [(s, .at t)]
      | some (flag, want) =>
        if !symCondClean s.q flag then
          refuse "a jump on a flag that may depend on values kept out of the trace: which instructions run would depend on them"
        else
        jumpWays s want t i.next (symCondFlag s flag)
  | .select dst cond a b =>
    match selectCond cond, ctx.regOf i.bind dst, a, b with
    | some (flag, want), some d, .name na, .name nb =>
      if isNumberLetter na || isNumberLetter nb then refuse "conditional select requires general registers"
      else match ctx.regOf i.bind na, ctx.regOf i.bind nb with
      | some ra, some rb =>
        if d == RSP then refuse "conditional select into the stack pointer is not supported"
        else if !ctx.contract.traceExprs.isEmpty then
          refuse "conditional select cannot be combined with computed `trace depends on` values"
        else
          let m := !(symCondClean s.q flag && s.q.regq.contains ra && s.q.regq.contains rb)
          let q' : SMarks := { s.q with
            regq := if m then s.q.regq.filter (· != d) else d :: s.q.regq.filter (· != d),
            lowq := if m then s.q.lowq.filter (· != d) else d :: s.q.lowq.filter (· != d) }
          selectWays s want d (s.reg ra) (s.reg rb) q' i.next (symCondFlag s flag)
      | _, _ => refuse "conditional select requires general registers"
    | _, _, _, _ => refuse "conditional select of a form not supported"
  | .plain => do
    let s1 ← fold (symStmtQ ctx i.bind) s i.effect
    let s2 ← settle ctx s1
    pure [({ s2 with q := s1.q }, .at i.next)]

/-! ## A call, by the called function's contract -/

/-- The registers a function with this contract may leave anything in: every general register of the
machine except `RSP` and those listed in `c.keeps`. -/
def Contract.scratch (c : Contract) : List Nat :=
  (List.range c.regs).filter fun r => r != RSP && !c.keeps.contains r

/-- Among the runs of bytes this function was given: the one whose address register `b` holds and whose
length `lenRow` holds, both as they were at entry. -/
def findRun (s : Sym) (b : Nat) (lenRow : Row) : List (Nat × RegionLen) → Nat → Option Nat
  | [], _ => none
  | (b0, l0) :: more, k => if s.reg b == Lin.var b0 && lenRow == l0.row then some k else findRun s b lenRow more (k + 1)

/-- Locate `(b, lenRow)` as a sub-slice `[off, off + lenRow)` of some caller read-only region `k` (`(b0, l0)`),
when `s.facts` immediately shows `0 ≤ off`, `0 ≤ lenRow`, and `off + lenRow ≤ l0`. -/
def findRunSlice (ctx : Ctx) (s : Sym) (b : Nat) (lenRow : Row) : Option (Nat × Row × Row) :=
  match findRegion (s.reg b) ctx.contract.regions 0 with
  | some (.region k off) =>
    match ctx.contract.regions[k]? with
    | some (_, l0) =>
      if plain s.facts off && plain s.facts lenRow &&
         plain s.facts (Lin.sub l0.row (Lin.add off lenRow)) then
        some (k, off, lenRow)
      else none
    | none => none
  | _ => none

/-- So many bytes from where the stack pointer was at entry: where a register points, if into the frame. -/
def frameAt (s : Sym) (r : Nat) : Option Int := Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP))

/-- Does `c` have the single byte-mode `mut [N]u8` helper contract shape?
Requires `c.inouts = [(run, ro, n)]`, `c.outs = [(run, ro, n)]`, `c.ensures = [e]` covering `0..n`
of `run`, and empty word/fixed/valArray/lane/table/mbound/outBound/named-result clauses. -/
def mutCalleeOf (c : Contract) : Option (String × Nat × Nat × Ensure) :=
  if c.ensuresW.isEmpty && c.fixeds.isEmpty && c.valArrays.isEmpty && c.mbounds.isEmpty &&
     c.lanes.isEmpty && c.tables.isEmpty && c.outBounds.isEmpty && c.result.isNone then
    match c.inouts, c.outs, c.ensures with
    | [(run, ro, n)], [(run', ro', n')], [e] =>
      if run == run' && ro == ro' && n == n' && 0 < n &&
         e.run == run && e.lo == .num 0 && e.hi == .num (n : Int) then
        some (run, ro, n, e)
      else none
    | _, _, _ => none
  else none

/-- Does `c` have the single write-only byte-mode `out [N]u8` contract shape suitable for
initializing a local stack mutable byte arena? -/
def frameOutCalleeOf (c : Contract) : Option (String × Nat × Nat × Ensure) :=
  if c.inouts.isEmpty && c.ensuresW.isEmpty && c.fixeds.isEmpty && c.valArrays.isEmpty &&
     c.mbounds.isEmpty && c.lanes.isEmpty && c.tables.isEmpty && c.outBounds.isEmpty &&
     c.result.isNone then
    match c.outs, c.ensures with
    | [(run, ro, n)], [e] =>
      if 0 < n && e.run == run && e.lo == .num 0 && e.hi == .num (n : Int) then
        some (run, ro, n, e)
      else none
    | _, _ => none
  else none

/-- Check that every fixed-length read-only region of `c` pointing into the caller's stack frame
is disjoint from `[cw, cw + n)`. -/
def frameReadDisjoint (c : Contract) (s : Sym) (cw : Int) (n : Nat) : Bool :=
  c.regions.all fun (ri, li) =>
    match li, frameAt s ri with
    | .const ni, some cf => decide (cf + (ni : Int) ≤ cw) || decide (cw + (n : Int) ≤ cf)
    | _, _ => true

/-- Does register `r` in state `s` hold the exact base (offset `0`) of either a caller byte-mode
`mut [n]u8` run (`.out w`) or an initialized local stack mutable byte arena (`.frame cw n`),
with exact length `n` and a tracked entry `(mv, bc)` in `s.muts`? -/
def callerMutAt (ctx : Ctx) (s : Sym) (r n : Nat) : Option (MutKey × SVal × Bool) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    if mutRun ctx w && Lin.isConst off == some 0 then
      match ctx.contract.outs[w]?, s.muts.lookup (.out w) with
      | some (_, _, n0), some (mv, bc) => if n0 == n then some (.out w, mv, bc) else none
      | _, _ => none
    else none
  | _ =>
    match frameAt s r, s.sp with
    | some cw, some sp =>
      if decide (-(ctx.contract.stack : Int) ≤ cw) && decide (sp ≤ cw) && decide (cw + (n : Int) ≤ 0) && decide (0 < n) then
        match s.muts.lookup (.frame cw n) with
        | some (mv, bc) => some (.frame cw n, mv, bc)
        | none => none
      else none
    | _, _ => none

/-- Does `c` pass any caller byte-mode mutable run (`mutRun`) as a callee output? -/
def callPassesMutRun (ctx : Ctx) (s : Sym) (c : Contract) : Bool :=
  c.outs.any fun (_, r, _) =>
    match findOut (s.reg r) ctx.contract.outs 0 with
    | some (.out w _) => mutRun ctx w
    | _ => false

/-- Does any output of `c` point into the caller's stack frame overlapping a tracked local mutable byte arena? -/
def callOverlapsFrameMut (s : Sym) (c : Contract) : Bool :=
  c.outs.any fun (_, r, n) =>
    match frameAt s r with
    | some cw => s.muts.any fun e => e.1.overlapsFrame cw n
    | none => false

/-- When a single-output byte-ensuring callee writes `[0, n)` of a local stack buffer `[cw, cw + n)`
with an `ensures` expression clean in the callee's own `trace depends on`, return `some (cw, len, elemBytes)`
with `len * elemBytes = n` so the written bytes remain unmarked after the call. -/
def callCleanFrameOut (ctx : Ctx) (s : Sym) (c : Contract) : Option (Int × Nat × Nat) :=
  match c.outs, c.ensures, s.sp with
  | [(run, r, n)], [e], some sp =>
    if c.valArrays.isEmpty && c.result.isNone && decide (r ≠ RSP) && decide (r < ctx.nreg) &&
       e.run == run && e.lo == .num 0 && e.hi == .num (n : Int) &&
       decide (0 < n) && c.traceClean e.value then
      match frameAt s r with
      | some cw =>
        if decide (-(ctx.contract.stack : Int) ≤ cw) && decide (sp ≤ cw) && decide (cw + (n : Int) ≤ 0) then
          let (cnt, eb) := match e.value with
            | .call g _ =>
              match findDef ctx.defs g with
              | some d =>
                match eachOfStrided ctx g d.params.length with
                | some (_, _, _, hi, ebytes) => if hi * ebytes == n then (hi, ebytes) else (n, 1)
                | none => (n, 1)
              | none => (n, 1)
            | _ => (n, 1)
          some (cw, cnt, eb)
        else none
      | none => none
    else none
  | _, _, _ => none

/-- When `c` is a single byte-mode `mut [N]u8` helper passed caller target `k` at offset `0` with
exact length `n`, and its ensures expression `e.value` is trace-clean in `c`, return `some k` so
`postCallMarks` clears all bytes of `c.inOut` and `symCallMut` marks target `k` clean. -/
def callCleanMutOut (ctx : Ctx) (s : Sym) (c : Contract) : Option MutKey :=
  match mutCalleeOf c with
  | some (_, ro, n, e) =>
    if decide (ro ≠ RSP) && decide (ro < ctx.nreg) && c.traceClean e.value then
      match callerMutAt ctx s ro n with
      | some (k, _, _) => some k
      | none => none
    else none
  | none => none

/-- Resolve a local stack byte buffer `[cw, cw + cnt)` passed to a `.bytesConst cnt` callee parameter:
prefer strided (`elemBytes != 1`) `frameRuns` for word-typed arrays (`[u16/u32/u64; M]`), then tracked
`s.muts` `.frame cw cnt` arenas (uniform across all byte-arena lengths `N`), then 1-byte `frameRuns`. -/
def frameBytesVal (s : Sym) (cw : Int) (cnt : Nat) : Option SVal :=
  match s.frameRuns.find? (fun fr => fr.off == cw && fr.byteLen == cnt && fr.elemBytes != 1) with
  | some fr => some (.seq fr.len fr.f fr.args fr.elemBytes)
  | none =>
    match s.muts.lookup (.frame cw cnt) with
    | some (mv, _) => some mv
    | none =>
      match s.frameRuns.find? (fun fr => fr.off == cw && fr.byteLen == cnt) with
      | some fr => some (.seq fr.len fr.f fr.args fr.elemBytes)
      | none => none

/-- Is external caller mutable run `w` provably disjoint from every output of callee `c`? -/
def outMutReadSafe (ctx : Ctx) (c : Contract) (s : Sym) (w : Nat) : Bool :=
  c.outs.all fun (_, ro, _) =>
    match findOut (s.reg ro) ctx.contract.outs 0 with
    | some (.out w' _) => w' != w
    | _ => (frameAt s ro).isSome

/-- What a called function's names are, on symbols: a number is what its register holds at the call; a run
of bytes is one of the runs this function was itself given (whole, or a proved in-bounds sub-slice), a
tracked local stack buffer, or a disjoint caller byte-mode mutable run reborrowed read-only. -/
def calleeEnv (ctx : Ctx) (c : Contract) (s : Sym) : List (String × Kind) → List Nat → Option (List (String × SVal))
  | (n, .number) :: args, r :: regs => (calleeEnv ctx c s args regs).map fun env => (n, SVal.lin (s.reg r)) :: env
  | (n, .bytes len) :: args, r :: regs =>
    match c.regOf len with
    | some l =>
      match findRun s r (s.reg l) ctx.contract.regions 0, calleeEnv ctx c s args regs with
      | some j, some env => some ((n, SVal.region j) :: env)
      | none, some env =>
        match findRunSlice ctx s r (s.reg l) with
        | some (j, off, slen) => some ((n, SVal.slice j off slen) :: env)
        | none => none
      | _, _ => none
    | none => calleeEnv ctx c s args regs
  | (n, .bytesConst cnt) :: args, r :: regs =>
    let lrow := Lin.const cnt
    match findRun s r lrow ctx.contract.regions 0, calleeEnv ctx c s args regs with
    | some j, some env => some ((n, SVal.region j) :: env)
    | none, some env =>
      match findRunSlice ctx s r lrow with
      | some (j, off, slen) => some ((n, SVal.slice j off slen) :: env)
      | none =>
        let frameRes := match Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)), s.sp with
          | some cw, some sp =>
            if sp ≤ cw ∧ cw + (cnt : Int) ≤ 0 ∧ 0 < cnt then
              (frameBytesVal s cw cnt).map fun sv => (n, sv) :: env
            else none
          | _, _ => none
        match frameRes with
        | some res => some res
        | none =>
          match callerMutAt ctx s r cnt with
          | some (.out w, mv, _) =>
            if outMutReadSafe ctx c s w then some ((n, mv) :: env) else none
          | _ => none
    | _, _ => none
  | (_, .out _) :: args, _ :: regs => calleeEnv ctx c s args regs
  | (_, .fixed _) :: _, _ :: _ => none          -- (a called function given a run of a fixed count: not here yet)
  | (n, .inout cnt) :: args, r :: regs =>
    match callerMutAt ctx s r cnt, calleeEnv ctx c s args regs with
    | some (_, mv, _), some env => some ((n, mv) :: env)
    | _, _ => none
  | (_, .valArray _ _ _) :: _, _ :: _ => none
  | _, _ => some []

/-- The state after a call, before anything is known of what was returned: the stack pointer and the
registers a callee keeps are as before; every other register holds a number below 2^64 and no more is
known; nothing is known of the flags; of the frame, only what lies above the stack pointer is kept (the
called function's frame and its return address were below). -/
def Sym.afterCall (c : Contract) (s : Sym) (sp : Int) : Sym :=
  { reg := fun r => if c.scratch.contains r then Lin.var (s.nvars + r) else s.reg r,
    zf := .unknown, cf := .unknown,
    frame := s.frame.filter fun cell => decide (sp ≤ cell.1),
    frameW := s.frameW.filter fun cell => decide (sp ≤ cell.1),
    frameB := s.frameB.filter fun cell => decide (sp ≤ cell.1),
    frameRuns := s.frameRuns.filter fun fr => decide (sp ≤ fr.off),
    facts := (c.scratch.map fun r => ranged (s.nvars + r)).flatten ++ s.facts,
    bytes := s.bytes, spec := s.spec, nvars := s.nvars + c.regs, wrote := s.wrote,
    tab := s.tab, intact := s.intact, wroteW := s.wroteW, -- output facts until the callee's writes are applied
    vecIntact := s.vecIntact.filter c.keepsVec.contains,
    known := s.known, range := s.range, muts := pruneFrameMutsBelow s.muts sp, mutBytes := s.mutBytes }

/-- The linear row for an entry precondition `(k, ts)` evaluated under register rows `val`. -/
def preLineRow (c : Contract) (val : Nat → Row) (k : Int) (ts : List (String × Int)) : Row :=
  ts.foldl (fun acc (x, a) =>
    match c.regOf x with
    | some r => Lin.add acc (Lin.scale a (val r))
    | none => acc) (Lin.const k)

abbrev noStack : V Unit := refuse "a call needs more stack than this function's contract allows"

/-- The least entry argument which pays for d+1 steps. -/
def StackBits.edge (b : StackBits) (d : Nat) : Nat :=
  b.sub + b.div * (if b.linear then d + 1 else 2 ^ d)

def StackBits.below (b : StackBits) (arg : Row) (d : Nat) : Row :=
  Lin.sub (Lin.const ((b.edge d : Int) - 1)) arg

def StackBits.above (b : StackBits) (arg : Row) (d : Nat) : Row :=
  Lin.sub arg (Lin.const (b.edge d))

/-- Compare two variable terms by monotonicity, a decrease by one
unit, or a boundary between the two arguments. -/
inductive StackOrder where
  | mono | drop | split (d : Nat)

def StackBits.dropGoal (b : StackBits) (parent child : Row) : Row :=
  if b.linear then Lin.sub (Lin.sub parent (Lin.const b.div)) child
  else Lin.sub (Lin.add parent (Lin.const b.sub)) (Lin.scale 2 child)

/-- Choose which comparison to check. A row already in the facts costs
no proof items. For a bit boundary, try the child's known upper bound
before the gap between the arguments. All choices need a proof below. -/
def stackOrder (s : Sym) (room : Int) (p c : StackBits) (a b : Row) : StackOrder := Id.run do
  let same := c.div == p.div && c.sub == p.sub
  let mono := c.div == p.div && p.sub ≤ c.sub && 0 ≤ room
  if mono && plain s.facts (Lin.sub a b) then return .mono
  if same && plain s.facts (c.dropGoal a b) && plain s.facts (p.above a 0) then return .drop
  if !c.linear then
    if let some k := (Lin.isConst b).or (boundOf s.facts b) then
      let d := c.units k.toNat
      if d < 64 && plain s.facts (c.below b d) && plain s.facts (p.above a d) then return .split d
  if mono then return .mono
  if !c.linear then
    if let some k := Lin.isConst b then return .split (c.units k.toNat)
    if let some k := Lin.isConst (Lin.sub a b) then
      if k.toNat / c.div > 0 then return .split (Nat.log2 (k.toNat / c.div))
  return .drop

/-- Use the two entry arguments only when the caller's base does not
already cover the call. A strict comparison frees one caller step. -/
def stackCompare (s : Sym) (room : Int) (p c : StackBits) (a b : Row) : V Unit :=
  if c.step ≤ p.step ∧ 0 < p.div ∧ 0 < c.div ∧ p.linear = c.linear then
    match stackOrder s room p c a b with
    | .mono =>
      if 0 ≤ room ∧ c.div = p.div ∧ p.sub ≤ c.sub then entail s.facts (Lin.sub a b)
      else noStack
    | .drop =>
      if 0 ≤ room + p.step ∧ c.div = p.div ∧ c.sub = p.sub then do
        entail s.facts (c.dropGoal a b)
        entail s.facts (p.above a 0)
      else noStack
    | .split d =>
      if 0 ≤ room + p.step ∧ d < 64 then do
        entail s.facts (c.below b d)
        entail s.facts (p.above a d)
      else noStack
  else noStack

/-- When a fixed callee needs more than the base, invert the caller's
formula. An entry register cannot supply more than 64 bits. -/
def stackFixed (ctx : Ctx) (s : Sym) (room : Int) : V Unit :=
  if 0 ≤ room then pure ()
  else match ctx.contract.stackBits with
  | none => noStack
  | some p =>
    match ctx.contract.regOf p.arg with
    | none => noStack
    | some r =>
      let d := (-room - 1).toNat / p.step
      if 0 < p.step ∧ 0 < p.div ∧ (p.linear = true ∨ d < 64) then
        entail s.facts (p.above (Lin.var r) d)
      else noStack

/-- At an ordinary call, extra pays for the return slot. At a tail
call it is zero. The caller's argument is its entry value, the child's
argument is the value at the call. -/
def stackFitsMAt (ctx : Ctx) (s : Sym) (sp : Int) (extra : Nat) (c : Contract) : V Unit :=
  let room := (ctx.contract.stack : Int) + sp - extra - c.stack
  if !(sp ≤ 0) then noStack
  else match c.stackBits with
  | none => stackFixed ctx s room
  | some cb =>
    match c.regOf cb.arg with
    | none => noStack
    | some r =>
      if cb.step == 0 then stackFixed ctx s room
      else if cb.div == 0 then noStack
      else
        let b := s.reg r
        let n := room.toNat / cb.step
        let goal := cb.below b (if cb.linear then n else min 64 n)
        if 0 ≤ room ∧ (ctx.contract.stackBits.isNone ∨ plain s.facts goal) then entail s.facts goal
        else match ctx.contract.stackBits with
        | none => noStack
        | some pb =>
          match ctx.contract.regOf pb.arg with
          | none => noStack
          | some a => stackCompare s room pb cb (Lin.var a) b

def stackFitsM (ctx : Ctx) (s : Sym) (sp : Int) (c : Contract) : V Unit :=
  stackFitsMAt ctx s sp c.slot c

/-- Check every scalar upper bound (`requires x < bd`) that a called function's contract asks of its arguments. -/
abbrev callBoundsOk (s : Sym) (c : Contract) : V Unit :=
  each (fun (xb : String × Nat) =>
    match c.regOf xb.1 with
    | some rb => entail s.facts (Lin.sub (Lin.const ((xb.2 : Int) - 1)) (s.reg rb))
    | none => pure ()) c.bounds

/-- Record the result interval and equation (`returns`) of a called function `c`,
evaluating `c.returns` in the pre-call environment `calleeEnv ctx c s0` and binding `s0.nvars + c.retReg`. -/
def assumeCallRet (ctx : Ctx) (c : Contract) (s0 s1 : Sym) : V Sym :=
  let rv := s0.nvars + c.retReg
  let s1 := { s1 with facts := c.retRange.rows (Lin.var rv) ++ s1.facts }
  match c.returns with
  | none => pure s1
  | some e =>
    match calleeEnv ctx c s0 c.args c.argRegs with
    | none => refuse "a called function is given a run of bytes that is not one this function was given, whole"
    | some env => do
      let (res, s2) ← sevalAssume ctx env s1 e
      match res with
      | .val (.lin v) => pure { s2 with facts := [Lin.sub v (Lin.var rv), Lin.sub (Lin.var rv) v] ++ s2.facts }
      | .tail call _ =>
        let eqs := match knownValue s2.spec call with
          | some v => [Lin.sub v (Lin.var rv), Lin.sub (Lin.var rv) v]
          | none => []
        pure { s2 with spec := .value call (Lin.var rv) :: .definedNat call c.retRange.hi :: s2.spec, facts := eqs ++ s2.facts }
      | _ => refuse "a function returns a number"

/-- A list of individual bytes can be recorded directly, just as for
    byte stores. A call need not fill an integral number of words. -/
structure CallBytes where
  w : Nat
  first : Nat
  count : Nat
  value : SExpr

def explicitBytes (c : Contract) : Bool :=
  match c.ensures with
  | [⟨_, _, _, .list _⟩] => true
  | _ => false

def byteDestination (ctx : Ctx) (s : Sym) (c : Contract) : Except String (Option CallBytes) :=
  match c.outs, c.ensures with
  | [], [] => .ok none
  | [(run, r, n)], [⟨x, .num a, .num b, e⟩] =>
    if !(run == x && a == 0 && b == (n : Int) && c.result.isNone) then
      .error "a called function's byte list must cover its output and depend only on its inputs"
    else
      match findOut (s.reg r) ctx.contract.outs 0 with
      | some (.out w off) =>
        match Lin.isConst off, ctx.contract.outs[w]? with
        | some i, some (_, _, size) =>
          if mutRun ctx w = false ∧ 0 ≤ i ∧ i + n ≤ size then .ok (some ⟨w, i.toNat, n, e⟩)
          else .error "a called function's byte list extends outside the caller's output"
        | _, _ => .error "a called function's byte list needs a fixed output offset"
      | _ => .error "a called function's byte list needs a caller output buffer"
  | _, _ => .error "expected a single byte list for a single output buffer"

def CallBytes.keep (p : CallBytes) (entry : Nat × Row × Row) : Bool :=
  entry.1 != p.w || match Lin.isConst entry.2.1 with
    | some i => decide (i < p.first ∨ (p.first : Int) + p.count ≤ i)
    | none => false

def CallBytes.record (p : CallBytes) (s : Sym) (rows : List Row) : Sym :=
  let fresh := rows.zipIdx.map fun (x, i) => (p.w, Lin.const (p.first + i : Nat), x)
  { s with wrote := fresh ++ s.wrote.filter p.keep, wroteW := s.wroteW.filter (·.1 != p.w),
           intact := s.intact.filter (· != p.w), spill := [], range := none }

def callBytes (ctx : Ctx) (env : List (String × SVal)) (s : Sym) : Option CallBytes → V Sym
  | none => pure s
  | some p => do
    let (rows, t) ← slist ctx LIST env s p.value
    if rows.length == p.count then pure (p.record t rows)
    else refuse "a called function's byte list differs in length from its output"

def symCallPlain (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    match byteDestination ctx s c with
    | .error msg => refuse msg
    | .ok dst =>
      match calleeEnv ctx c s c.args c.argRegs with
      | none => refuse "a called function is given a run of bytes that is not one this function was given, whole"
      | some env => do
        callBoundsOk s c
        let t ← assumeCallRet ctx c s (s.afterCall c sp)
        callBytes ctx env t dst

/-! ## A call of a function that writes a run of words for its caller

The called function reads and writes one run of words, and reads parts of runs of a fixed count; its
contract says the run then holds the bytes of the words a definition gives of its arguments. The call is
taken by that: what the contract asks is shown first; after it each word of the run is a new unknown, and
the definition, used with what the function was given, is known to be those words. -/

def ranged32 (v : Nat) : List Row := [Lin.var v, Lin.sub (Lin.const (W32i - 1)) (Lin.var v)]

/-- The terms of the words of the run `w` known written, from word `k` on, `count` of them. -/
def writtenIds (wroteW : List (Nat × Nat × Nat)) (w count k : Nat) : Option (List Nat) :=
  collectFrom (fun idx => (wroteW.find? fun e => e.1 == w && e.2.1 == idx).map fun e => e.2.2) count k

/-! ### A part of the frame handed to a called function to read

The frame's 8-byte cells say what the frame holds. A word of the frame is a half of a cell: the cell's
number modulo 2^32, or its quotient by 2^32. A called function that reads a run of a fixed count may be
given a part of the frame, in whole cells, each of them known. -/

/-- The quotient by 2^32 of a cell's number: the row of the quotients, where the row of the remainders is
seen at once to be a word; else as `highOf` finds it. -/
def highHalf (s : Sym) (x : Row) : Option Row :=
  if isWord32Row s (Lin.word x) then some (Lin.high x)
  else highOf s x

/-- The four bytes of the frame at `o` (so many bytes from where the stack pointer was at entry) as a word:
the low half of the cell that begins there, or the high half of the cell that begins four bytes before.
(The row whose atom the word is.) -/
def frameWord (s : Sym) (o : Int) : Option Row :=
  match s.frame.find? (fun cell => cell.1 == o) with
  | some (_, x) => some x
  | none =>
    match s.frame.find? (fun cell => cell.1 + 4 == o) with
    | some (_, x) => highHalf s x
    | none => none

/-- `count` words of the frame from `c` on, each of them known from a cell. -/
def frameRows (s : Sym) (c : Int) (count k : Nat) : Option (List Row) :=
  collectFrom (fun idx => frameWord s (c + 4 * (idx : Int))) count k

/-- A 4-byte word of the frame at offset `o`, as a term ID: first from `s.frameW` (vector stores), else from
an 8-byte cell in `s.frame` (`frameWord`) whose `wAtom` is already in `s.tab`. -/
def frameWordId (s : Sym) (o : Int) : Option Nat :=
  match s.frameW.find? (fun cell => cell.1 == o) with
  | some (_, id) => some id
  | none => (frameWord s o).bind fun x => s.tab.find (.atom (Lin.word x))

/-- `count` consecutive 4-byte word term IDs of the frame from `c` on. -/
def frameRunIds (s : Sym) (c : Int) (count k : Nat) : Option (List Nat) :=
  collectFrom (fun idx => frameWordId s (c + 4 * (idx : Int))) count k

/-- Before a call: the words of each run the called function is given that lies in the frame are put into
the table of terms (including partially filled frames where some words are in `s.frameW`). -/
def touchFrameRange (s : Sym) (c : Int) : Nat → Nat → Tab
  | 0, _ => s.tab
  | count + 1, k =>
    let t := match s.frameW.find? (fun cell => cell.1 == c + 4 * (k : Int)) with
      | some _ => s.tab
      | none =>
        match frameWord s (c + 4 * (k : Int)) with
        | some x => (wAtom x s.tab).2
        | none => s.tab
    touchFrameRange { s with tab := t } c count (k + 1)

/-- Addresses and byte counts of fixed-size read-only arguments, whether
    the contract presents them as words or bytes. -/
def Contract.frameReads (c : Contract) : List (Nat × Nat) :=
  c.fixeds.map Prod.snd ++ c.regions.filterMap fun
    | (r, .const n) => some (r, n)
    | _ => none

def touchFrameArg (s : Sym) (arg : Nat × Nat) : Sym :=
  let (r, n) := arg
  match frameAt s r, s.sp with
  | some k, some sp =>
    if sp ≤ k ∧ k + n ≤ 0 ∧ n % 8 = 0 then { s with tab := touchFrameRange s k (n / 4) 0 } else s
  | _, _ => s

def callFrameTouch (s : Sym) (c : Contract) : Sym :=
  (c.frameReads ++ c.inouts.map Prod.snd).foldl touchFrameArg s

/-- The part of the frame a called function is given: the register `r` holds an address at or above the
stack pointer, `n` bytes from there (whole cells) lie below the address to return to, and every word of
the part is known (from `s.frameW` or `s.frame`) and is in the table. Where it lies, and the words' terms. -/
def frameRun (s : Sym) (r n : Nat) : Option (Int × List Nat) :=
  match frameAt s r, s.sp with
  | some c, some sp =>
    if sp ≤ c ∧ c + n ≤ 0 ∧ n % 8 = 0 then
      (frameRunIds s c (n / 4) 0).map fun ids => (c, ids)
    else none
  | _, _ => none

/-- Fill `count` 4-byte word term IDs of a writable frame buffer at `cw`: use `frameWordId` where known, else
allocate a fresh free variable (whose denotation is the real memory word already at `cw + 4*k`). -/
def frameFill (s : Sym) (cw : Int) : Nat → Nat → List Nat × Sym
  | 0, _ => ([], s)
  | count + 1, k =>
    match frameWordId s (cw + 4 * (k : Int)) with
    | some id =>
      let (rest, s') := frameFill s cw count (k + 1)
      (id :: rest, s')
    | none =>
      let v := s.nvars
      let (id, t') := wAtom (Lin.var v) s.tab
      let (rest, s') := frameFill { s with nvars := v + 1, tab := t' } cw count (k + 1)
      (id :: rest, s')

/-- Before a call of a function that writes a run: where the register it is given in holds an
address in a run of this function's that nothing was written to yet, that run is taken as written with
the words it held at entry (`Sym.touch`). -/
def callTouch (ctx : Ctx) (s : Sym) (c : Contract) : Sym :=
  match c.outs with
  | [(_, r, _)] =>
    match findOut (s.reg r) ctx.contract.outs 0 with
    | some (.out w _) => s.touch ctx w
    | _ => s
  | _ => s

/-- The run a called function is given to read and write: a part of a run this function may read and
write. The register `r` holds an address so far from where that run begins: a number of bytes that is a
multiple of four; `n` bytes from there lie in the run; no single byte of the run was written; and every
word of the part is known written. The run's number among the runs given to write, the part's first word,
and the words' terms. -/
def callRun (ctx : Ctx) (s : Sym) (r n : Nat) : Option (Nat × Nat × List Nat) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match Lin.isConst off, ctx.contract.outs[w]? with
    | some c, some (x, b, n0) =>
      if mutRun ctx w = false ∧ 0 ≤ c ∧ c % 4 = 0 ∧ c + n ≤ n0 ∧ n % 4 = 0 ∧ ctx.contract.inouts.contains (x, b, n0) = true ∧
          s.wrote.all (fun e => e.1 != w) = true then
        (writtenIds s.wroteW w (n / 4) (c.toNat / 4)).map fun ids => (w, c.toNat / 4, ids)
      else none
    | _, _ => none
  | _ => none

/-- A 4-byte-aligned sub-span of a caller `out` run (read-write OR pure write-only) handed to a pure
write-only callee (`c.inouts = []`): no prior writes to that span are required. -/
def callRunWrite (ctx : Ctx) (s : Sym) (r n : Nat) : Option (Nat × Nat × List Nat) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match Lin.isConst off, ctx.contract.outs[w]? with
    | some c, some (_, _, n0) =>
      if mutRun ctx w = false ∧ 0 ≤ c ∧ c % 4 = 0 ∧ c + n ≤ n0 ∧ n % 4 = 0 ∧ s.wrote.all (fun e => e.1 != w) = true then
        some (w, c.toNat / 4, [])
      else none
    | _, _ => none
  | _ => none

/-- A disjoint, already-written sub-span of a caller `inout` run handed as a read-only `.fixed n` argument
to a callee (disjoint from the callee's own output slice `outSpan`, if any). -/
def writtenOutRun (ctx : Ctx) (s : Sym) (outSpan : Option (Nat × Nat × Nat)) (r n : Nat) : Option (List Nat) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match Lin.isConst off, ctx.contract.outs[w]? with
    | some c, some (x, b, n0) =>
      let apart := match outSpan with
        | none => true
        | some (w0, first0, nw0) =>
          w != w0 || c + (n : Int) ≤ (first0 * 4 : Int) || ((first0 + nw0) * 4 : Int) ≤ c
      if mutRun ctx w = false ∧ 0 ≤ c ∧ c % 4 = 0 ∧ c + n ≤ n0 ∧ n % 4 = 0 ∧ ctx.contract.inouts.contains (x, b, n0) = true ∧
          apart = true ∧ s.wrote.all (fun e => e.1 != w) = true then
        writtenIds s.wroteW w (n / 4) (c.toNat / 4)
      else none
    | _, _ => none
  | _ => none
/-- The part of a run this function was given to read that a called function is given to read, as a run of
a fixed count: the register `r` holds an address so far from where the run begins, and `n` bytes from there
lie in the run. (The run by its number among the runs of words, the register its address was in at entry,
and the place.) -/
def fixedPart (ctx : Ctx) (s : Sym) (r n : Nat) : Option (Nat × Nat × Nat) :=
  match findOut (s.reg r) ctx.contract.fixeds 0 with
  | some (.out j off) =>
    match Lin.isConst off, ctx.contract.fixeds[j]? with
    | some c, some (_, b, n0) => if 0 ≤ c ∧ c + n ≤ n0 then some (j, b, c.toNat) else none
    | _, _ => none
  | _ =>
    -- or a part of a run of bytes with a length, at a place that is a number, seen at once to end within the run
    match findRegion (s.reg r) ctx.contract.regions 0 with
    | some (.region k off) =>
      match Lin.isConst off, ctx.contract.regions[k]? with
      | some c, some (b, l) =>
        if 0 ≤ c ∧ plain s.facts (Lin.sub l.row (Lin.const (c + n))) = true then
          some (ctx.contract.fixeds.length + ctx.contract.inouts.length + k, b, c.toNat)
        else none
      | _, _ => none
    | _ => none

/-- Parse one field part of a serialized record (`statement.py`'s `record_words`). The else branch must be
`[0][1]` (no value in `evalSpec`), so any successful evaluation forces the guard to be true. -/
def parseRecPart (x : String) : SExpr → Option RecField
  | .ifx (.bin "==" (.call "len" (.cons (.field (.name x1) fn1) .nil)) (.num k)) (.field (.name x2) fn2)
         (.index (.list (.cons (.num 0) .nil)) (.num 1)) =>
    if x1 == x && x2 == x && fn1 == fn2 && 0 ≤ k then some (.words fn1 k.toNat) else none
  | .ifx (.bin "==" (.call "len" (.cons (.field (.name x1) fn1) .nil)) (.num k))
         (.call "words" (.cons (.field (.name x2) fn2) .nil))
         (.index (.list (.cons (.num 0) .nil)) (.num 1)) =>
    if x1 == x && x2 == x && fn1 == fn2 && 0 ≤ k && k % 4 = 0 then some (.bytes fn1 k.toNat) else none
  | .ifx (.bin "<" (.field (.name x1) fn1) (.num bd))
         (.list (.cons (.call "lo" (.cons (.call "counter" (.cons (.field (.name x2) fn2) .nil)) .nil))
                (.cons (.call "hi" (.cons (.call "counter" (.cons (.field (.name x3) fn3) .nil)) .nil)) .nil)))
         (.index (.list (.cons (.num 0) .nil)) (.num 1)) =>
    if x1 == x && x2 == x && x3 == x && fn1 == fn2 && fn1 == fn3 && 0 < bd && bd ≤ M64 then some (.u64 fn1 bd.toNat) else none
  | _ => none

def parseRecBody (x : String) : SExpr → Option (List RecField)
  | .bin "++" a b =>
    match parseRecPart x a, parseRecBody x b with
    | some f, some rest => some (f :: rest)
    | _, _ => none
  | a => (parseRecPart x a).map ([·])

/-- Does a list of names contain no duplicates? -/
def allDistinct : List String → Bool
  | [] => true
  | a :: rest => !rest.contains a && allDistinct rest

/-- Does every evaluation result of `e` (if any) have the shape `Val.record (names.zip vs)`? -/
def returnsRecord (names : List String) : SExpr → Bool
  | .letx _ _ body => returnsRecord names body
  | .ifx _ a b => returnsRecord names a && returnsRecord names b
  | .record ns _ => ns == names
  | _ => false

/-- Upper-bound linear facts for every `u64` field written at word index `off` from base variable `base`. -/
def recBoundFacts (base : Nat) : Nat → List RecField → List Row
  | _, [] => []
  | off, .words _ n :: rest => recBoundFacts base (off + n) rest
  | off, .bytes _ n :: rest => recBoundFacts base (off + n / 4) rest
  | off, .u64 _ bd :: rest =>
    Lin.sub (Lin.const ((bd : Int) - 1)) (Lin.add (Lin.var (base + off)) (Lin.scale W32i (Lin.var (base + off + 1)))) ::
    recBoundFacts base (off + 2) rest

/-- The part of a run of bytes with a length that a called function is given as such a run: the register
`r` holds an address so far from where a run of this function's begins, `lenRow` holds the length, and the
facts say at once that the place is no less than zero and that the part ends within the run. (The register
the run's address was in at entry, the place and the length.) -/
def regionPart (ctx : Ctx) (s : Sym) (r : Nat) (lenRow : Row) : Option (Nat × Row × Row) :=
  match findRegion (s.reg r) ctx.contract.regions 0 with
  | some (.region k off) =>
    match ctx.contract.regions[k]? with
    | some (b, lb) =>
      if plain s.facts off = true ∧ plain s.facts (Lin.sub lb.row (Lin.add off lenRow)) = true then some (b, off, lenRow)
      else none
    | none => none
  | _ => none

/-- A fixed byte input is a slice of a caller input or the bytes of
    known frame words. A frame output must lie apart from that input. -/
def byteInput (ctx : Ctx) (s : Sym) (r cnt : Nat) (outFrame : Option (Int × Nat)) : Option WVal :=
  match regionPart ctx s r (Lin.const cnt) with
  | some (b, off, n) => some (.span b off n)
  | none => do
    guard (0 < cnt)
    let (cf, ids) ← frameRun s r cnt
    if let some (cw, n) := outFrame then guard (cf + cnt ≤ cw ∨ cw + n ≤ cf)
    return .wbytes ids

/-- A called function's names on words, where its arguments are numbers, parts of runs of a fixed count
this function was given (or frame runs, or disjoint already-written `inout` slices), parts of runs of
bytes with a length, and the run it reads and writes (`ids`, or skipped when write-only `.out`). -/
def calleeW (ctx : Ctx) (c : Contract) (s : Sym) (ids : List Nat) (outSpan : Option (Nat × Nat × Nat)) :
    List (String × Kind) → List Nat → Option (List (String × WVal))
  | (x, .number) :: args, r :: regs => (calleeW ctx c s ids outSpan args regs).map fun env => (x, WVal.num (s.reg r)) :: env
  | (x, .fixed n) :: args, r :: regs =>
    match fixedPart ctx s r n, calleeW ctx c s ids outSpan args regs with
    | some (_, b, c0), some env => some ((x, WVal.part b c0 n) :: env)
    | none, some env =>
      match frameRun s r n with
      | some (_, fids) => some ((x, WVal.wbytes fids) :: env)                               -- (or a part of the frame)
      | none => (writtenOutRun ctx s outSpan r n).map fun oids => (x, WVal.wbytes oids) :: env -- (or a disjoint written `inout` slice)
    | _, _ => none
  | (x, .bytes len) :: args, r :: regs =>
    match c.regOf len with
    | some l =>
      match regionPart ctx s r (s.reg l), calleeW ctx c s ids outSpan args regs with
      | some (b, off, rlen), some env => some ((x, WVal.span b off rlen) :: env)
      | _, _ => none
    | none => none
  | (x, .bytesConst cnt) :: args, r :: regs =>
    -- symCallF' checks separation of all frame reads before filling the output.
    match byteInput ctx s r cnt none, calleeW ctx c s ids outSpan args regs with
    | some v, some env => some ((x, v) :: env)
    | _, _ => none
  | (x, .inout _) :: args, _ :: regs => (calleeW ctx c s ids outSpan args regs).map fun env => (x, WVal.wbytes ids) :: env
  | (_, .valArray _ _ _) :: args, _ :: regs => calleeW ctx c s ids outSpan args regs
  | (_, .out _) :: args, _ :: regs => calleeW ctx c s ids outSpan args regs
  | _, _ => some []

/-- The words of the parts of runs handed to a called function to read, as terms to be in the table (so
that the specification's `words` of such a part finds them). -/
def partNodes (ctx : Ctx) (s : Sym) : List (String × Kind) → List Nat → List Node
  | (_, .fixed n) :: args, r :: regs =>
    (match fixedPart ctx s r n with
     | some (j, _, c) => if c % 4 = 0 then (List.range (n / 4)).map fun k => Node.input j (c / 4 + k) else []
     | none => []) ++ partNodes ctx s args regs
  | _ :: args, _ :: regs => partNodes ctx s args regs
  | _, _ => []

/-- What a called function's contract says of `n` of the words it writes, from number `lo` of them on: they
are what the definition `g` gives of the things `keys` stands for. -/
structure CallPromise where
  lo : Nat
  n : Nat
  g : String
  keys : List Key

/-- The items of a list that a promise speaks of. -/
def CallPromise.of {α : Type} (p : CallPromise) (l : List α) : List α := (l.drop p.lo).take p.n

/-- What a call adds to what is known, `ids` being the terms of all the words it writes: one fact for each promise
(for a serialized record, that the unknown `u` is the record and that the words are its fields). -/
def promiseFacts (ps : List CallPromise) (ids : List Nat) (u : Nat) (bytes : Bool) (recFields : List RecField) : List Known :=
  if !recFields.isEmpty then ps.map (fun p => Known.use p.g p.keys u) ++ [Known.record u recFields ids]
  else ps.map fun p => if bytes then Known.heldB p.g p.keys (p.of ids) else Known.held p.g p.keys (p.of ids)

/-- Shared base for `Sym.afterCallW` and `Sym.afterCallF`: allocates `m` fresh 32-bit word unknowns and records what
each promise says of its words. -/
abbrev Sym.afterCallWords (c : Contract) (s : Sym) (sp : Int) (m : Nat) (ps : List CallPromise) (bytes : Bool) (recFields : List RecField) : List Nat × Sym :=
  let base := s.nvars + c.regs
  let made := termsOf wAtom ((List.range m).map fun k => Lin.var (base + k)) s.tab
  let isRec := !recFields.isEmpty
  let u := base + m
  (made.1,
    { s.afterCall c sp with
      facts := (if isRec then recBoundFacts base 0 recFields else []) ++
               ((List.range m).map fun k => ranged32 (base + k)).flatten ++
               ((c.scratch.map fun r => ranged (s.nvars + r)).flatten ++ s.facts),
      nvars := base + m + (if isRec then 1 else 0),
      tab := made.2,
      known := promiseFacts ps made.1 u bytes recFields ++ s.known,
      range := none })

/-- The state after a call of a function that has written `m` words of the run `w`, from word `o` on. -/
def Sym.afterCallW (c : Contract) (s : Sym) (sp : Int) (w o m : Nat) (ps : List CallPromise) (bytes : Bool := false) (recFields : List RecField := []) (rg : Option RangeF := none) : Sym :=
  let (ids, st) := s.afterCallWords c sp m ps bytes recFields
  { st with
    intact := s.intact.filter (· != w),
    wroteW := ((List.range m).map fun k => (w, o + k, ids.getD k 0)) ++
              s.wroteW.filter fun e => e.1 != w || decide (e.2.1 < o) || decide (o + m ≤ e.2.1),
    range := rg }

/-- The state after a call of a function that has written `m` words (an even count) of the frame, from `c` bytes from entry SP. -/
def Sym.afterCallF (ct : Contract) (s : Sym) (sp c : Int) (m : Nat) (ps : List CallPromise) (recFields : List RecField := []) (bytes : Bool := false) (fr : Option FrameRun := none) : Sym :=
  let base := s.nvars + ct.regs
  let (_, st) := s.afterCallWords ct sp m ps bytes recFields
  { st with
    frame := ((List.range (m / 2)).map fun (j : Nat) =>
                (c + 8 * (j : Int), Lin.add (Lin.var (base + 2 * j)) (Lin.scale W32i (Lin.var (base + 2 * j + 1))))) ++
             s.frame.filter fun cell => decide (sp ≤ cell.1) && (decide (cell.1 + 8 ≤ c) || decide (c + 4 * (m : Int) ≤ cell.1)),
    frameW := s.frameW.filter fun cell => decide (sp ≤ cell.1) && (decide (cell.1 + 4 ≤ c) || decide (c + 4 * (m : Int) ≤ cell.1)),
    frameB := s.frameB.filter fun cell => decide (sp ≤ cell.1) && (decide (cell.1 + 1 ≤ c) || decide (c + 4 * (m : Int) ≤ cell.1)),
    frameRuns := (match fr with | some r => [r] | none => []) ++
                 s.frameRuns.filter fun r => decide (sp ≤ r.off) && (decide (r.off + (r.byteLen : Int) ≤ c) || decide (c + 4 * (m : Int) ≤ r.off)),
    muts := dropFrameMutsOverlap (pruneFrameMutsBelow s.muts sp) c (4 * m) }

/-- What a call of a function that writes a run of words is taken by: the part of a run of this function
that it writes (the run's number among the runs given to write, the part's first word, and how many words
the part has), what its contract promises of those words, the table with the words of the parts handed
over put in, and (if serialized record) its fields. -/
structure CallW where
  w : Nat
  first : Nat
  words : Nat
  promises : List CallPromise
  tab : Tab
  recFields : List RecField := []
  env : List (String × WVal) := []

/-- One promise of the called function, `n` words from number `lo` on being what `g` gives of `args`: its things
are worked out in the state at the call. -/
def callPromise (ctx : Ctx) (s : Sym) (T : Tab) (env : List (String × WVal)) (lo n : Nat) (g : String) (args : SExpr) :
    Except String CallPromise :=
  if own.contains g || g == "len" then
    .error "a called function's `ensures` that is not what a definition gives: not here yet"
  else match wevalList (weval ctx T.find { s with tab := T } WFUEL env) args, findDef ctx.defs g with
  | some vs, some d =>
    match flatKeys T.find vs with
    | some keys =>
      if !(keys.all (Key.ok s.nvars T.size)) then .error "what a called function's contract says of its arguments is not followed"
      else if d.params.length == keys.length then .ok ⟨lo, n, g, keys⟩
      else .error "a called function's contract uses a definition with another number of things"
    | none => .error "what a called function's contract says of its arguments is not followed"
  | _, _ => .error "what a called function's contract says of its arguments is not followed"

/-- What the clauses of the contract promise of the run's `n` bytes: each speaks of whole words within the run. -/
def callPromises (ctx : Ctx) (s : Sym) (T : Tab) (env : List (String × WVal)) (n : Nat) : List EnsureW → Except String (List CallPromise)
  | [] => .ok []
  | e :: es =>
    if !(e.first % 4 = 0 ∧ e.size n % 4 = 0 ∧ 0 < e.size n ∧ e.first + e.size n ≤ n) then
      .error "a called function's `ensures` speaks of what is not whole words within the run it writes"
    else match e.value with
    | .call "bytes_of" (.cons (.call g args) .nil) =>
      match callPromise ctx s T env (e.first / 4) (e.size n / 4) g args, callPromises ctx s T env n es with
      | .ok p, .ok ps => .ok (p :: ps)
      | .error what, _ | _, .error what => .error what
    | _ => .error "a called function's `ensures` that is not what a definition gives: not here yet"

/-- That, where the call can be taken so; else why not. (No proof is read here.) -/
def callWby (find : Bool → Nat → Nat → Option (Nat × Nat × List Nat)) (inFrame : Bool) (ctx : Ctx) (s : Sym) (c : Contract) : Except String CallW :=
  match c.outs with
  | [(run, r, n)] =>
    let isInout := c.inouts == [(run, r, n)]
    if !((isInout || c.inouts.isEmpty) && !c.ensuresW.isEmpty && c.ensuresW.all fun e => e.run == run) then
      .error "a called function that writes for its caller, but not one run of words: not here yet"
    else
      let T := (termsOf intern (partNodes ctx s c.args c.argRegs) s.tab).2
      match find isInout r n with
      | none => .error "a called function is given to write what is not whole words of a run this function may read and write, each of them known"
      | some (w, o, ids) =>
        let outSpan := if inFrame then none else some (w, o, n / 4)
        match calleeW ctx c s ids outSpan c.args c.argRegs with
        | none => .error "a called function is given a run that is no part of a run this function was given to read"
        | some env =>
          -- its promise: the run is the bytes of a serialized record, or its parts are those of the words definitions give
          match c.ensuresW with
          | [⟨_, .call "bytes_of" (.cons (.letx x (.call g args) body) .nil), none⟩] =>
            if !c.valArrays.isEmpty then .error "a called function's `ensures` that is not what a definition gives: not here yet"
            else match parseRecBody x body, findDef ctx.defs g, callPromise ctx s T env 0 (n / 4) g args with
            | some fields, some d, .ok p =>
              let fnames := fields.map RecField.name
              if (fields.map RecField.nwords).sum == n / 4 && allDistinct fnames &&
                 returnsRecord fnames d.body && !fields.isEmpty then .ok ⟨w, o, n / 4, [p], T, fields, env⟩
              else .error "a called function's serialized record layout does not match the definition"
            | _, _, _ => .error "what a called function's contract says of its arguments is not followed"
          | es =>
            match callPromises ctx s T env n es with
            | .ok ps => .ok ⟨w, o, n / 4, ps, T, [], env⟩
            | .error what => .error what
  | _ => .error "a called function that writes for its caller, but not one run of words: not here yet"

mutual
/-- Structural + symbolic equivalence of two `valArray` entry expressions (for slicing a caller's `valArray`
at a call without unfolding specification definitions). -/
def valExprMatch (ctx : Ctx) (s : Sym) (env1 env2 : List (String × WVal)) : SExpr → SExpr → Bool
  | .call f1 a1, .call f2 a2 =>
    if own.contains f1 || f1 == "len" then
      match weval ctx s.tab.find s WFUEL env1 (.call f1 a1), weval ctx s.tab.find s WFUEL env2 (.call f2 a2) with
      | some v1, some v2 =>
        match flatKey s.tab.find v1, flatKey s.tab.find v2 with
        | some k1, some k2 => sameKey s.facts k1 k2
        | _, _ => false
      | _, _ => false
    else
      f1 == f2 && valExprMatchList ctx s env1 env2 a1 a2
  | e1, e2 =>
    match weval ctx s.tab.find s WFUEL env1 e1, weval ctx s.tab.find s WFUEL env2 e2 with
    | some v1, some v2 =>
      match flatKey s.tab.find v1, flatKey s.tab.find v2 with
      | some k1, some k2 => sameKey s.facts k1 k2
      | _, _ => false
    | _, _ => false

def valExprMatchList (ctx : Ctx) (s : Sym) (env1 env2 : List (String × WVal)) : SExpr → SExpr → Bool
  | .nil, .nil => true
  | .cons a1 r1, .cons a2 r2 => valExprMatch ctx s env1 env2 a1 a2 && valExprMatchList ctx s env1 env2 r1 r2
  | _, _ => false
end

/-- Extract `nw` known word term IDs from the caller's stack frame starting at `off` (from 8-byte cells
in `s.frame`, or 4-byte word entries in `s.frameW`). -/
def frameWordIds (s : Sym) (off : Int) (nw : Nat) : Option (List Nat) :=
  match (if nw % 2 == 0 then framePairRows s off (nw / 2) else none) with
  | some rows => rows.mapM fun r => s.tab.find (.atom (Lin.word r))
  | none => frameWIds s.frameW off nw 0

/-- Do the `WVal` words `ws` match the term IDs `ids` one for one? -/
def wvalsMatchIds (look : Node → Option Nat) : List WVal → List Nat → Bool
  | [], [] => true
  | .word xs :: ws, i :: ids => idOf look xs == some i && wvalsMatchIds look ws ids
  | _, _ => false

/-- Count consecutive frame entries starting at `i` whose words match `weval` of `expr` with `idx := i`,
within `cf + el * (i + 1) ≤ 0`. -/
def countFrameValEntries (ctx : Ctx) (s : Sym) (env : List (String × WVal)) (cf : Int) (el : Nat)
    (idx : String) (expr : SExpr) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    let off := cf + (el : Int) * (i : Int)
    if !(off + (el : Int) ≤ 0) then i
    else
      match frameWordIds s off (el / 4), weval ctx s.tab.find s WFUEL ((idx, .int i) :: env) expr with
      | some ids, some (.list ws) =>
        if ws.length == el / 4 && wvalsMatchIds s.tab.find ws ids then
          countFrameValEntries ctx s env cf el idx expr fuel (i + 1)
        else i
      | _, _ => i

/-- Check every callee `valArray` argument: either a slice of a caller `valArray`, or a frame buffer
filled with matching entry values (e.g. from a wide kernel). `cw` is `some (cwOff, nout)` when the callee's
output buffer lies in the caller's frame (and must not overlap a frame `valArray`), or `none` when it lies
in the caller's `outs`. -/
def callValArraysOk (ctx : Ctx) (s : Sym) (sp : Int) (cw : Option (Int × Nat)) (env : List (String × WVal)) (c : Contract) : V Unit :=
  each (fun (va : String × Nat × Nat × Nat × Nat) =>
    let (x, r, l, ch, el) := va
    if !(0 < ch ∧ 0 < el ∧ el % 4 = 0) then refuse "invalid value-array parameters"
    else do
      entail s.facts (s.reg l)
      match findValArray (s.reg r) ctx.contract.valArrays 0 with
      | some (_, x0, _, l0, ch0, el0, d) =>
        if !(ch == ch0 ∧ el == el0 ∧ d % (el : Int) = 0) then
          refuse "a called function's value array does not align with this function's value array"
        else do
          let shift := d.toNat / el
          entail s.facts (Lin.sub (Lin.var l0) (Lin.add (Lin.const (shift * ch)) (s.reg l)))
          match c.valSpecOf x with
          | none => pure ()
          | some (idx, expr) =>
            match ctx.contract.valSpecOf x0 with
            | none => refuse "a called function asks for values in a value array whose specification is missing here"
            | some (idx0, expr0) =>
              let u := s.nvars
              let facts' := [Lin.var u,
                             Lin.scale ch (Lin.var u),
                             Lin.sub (s.reg l) (Lin.add (Lin.scale ch (Lin.var u)) (Lin.const ch)),
                             Lin.sub (Lin.var l0) (Lin.add (Lin.scale ch (Lin.var u)) (Lin.const ((shift + 1) * ch)))] ++ s.facts
              let s' := { s with nvars := u + 1, facts := facts' }
              if valExprMatch ctx s' ((idx, .num (Lin.var u)) :: env)
                   ((idx0, .num (Lin.add (Lin.const shift) (Lin.var u))) :: wenv ctx.contract) expr expr0 then pure ()
              else refuse "a called function's value-array entries do not match this function's value array"
      | none =>
        match frameAt s r with
        | none => refuse "a called function's value array is neither a slice of a value array nor in this function's frame"
        | some cf =>
          if !(sp ≤ cf ∧ cf ≤ 0) then
            refuse "a called function's value array lies outside this function's frame"
          else
            let maxN := (-cf).toNat / el
            let count := match c.valSpecOf x with
              | none => maxN
              | some (idx, expr) => countFrameValEntries ctx s env cf el idx expr (min maxN 64) 0
            let disjoint := match cw with
              | none => true
              | some (cwo, nout) => decide (cf + (el : Int) * (count : Int) ≤ cwo) || decide (cwo + (nout : Int) ≤ cf)
            if !(decide (sp ≤ cf) && decide (cf + (el : Int) * (count : Int) ≤ 0) && disjoint) then
              refuse "a called function's value array in the frame overlaps the buffer it writes or exceeds the frame"
            else
              entail s.facts (Lin.sub (Lin.const ((((count + 1) : Int) * (ch : Int)) - 1)) (s.reg l))) c.valArrays

/-- The run it writes is looked for among the runs this function may write (`callRun` for `inout`, `callRunWrite` for write-only). -/
def callW (ctx : Ctx) (s : Sym) (c : Contract) : Except String CallW :=
  callWby (fun isInout r n => if isInout then callRun ctx s r n else callRunWrite ctx s r n) false ctx s c

def symCallW' (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    match callW ctx s c with
      | .error what => refuse what
      | .ok plan => do
        -- what its contract asks of the numbers it is given
        callBoundsOk s c
        callValArraysOk ctx { s with tab := plan.tab } sp none plan.env c
        pure (Sym.afterCallW c { s with tab := plan.tab } sp plan.w plan.first plan.words plan.promises false plan.recFields)

/-- A call of a function that writes a run of words: the run of this function that it is given a part of
is first taken as written with the words it held at entry, where nothing was written to it yet. -/
def symCallW (ctx : Ctx) (s : Sym) (c : Contract) : V Sym := symCallW' ctx (callFrameTouch (callTouch ctx s c) c) c

/-! ## A call of a function that writes a part of this function's frame -/

/-- A call of a function that writes a run of words it also reads, where that run is a part of this
function's frame: in whole cells, at or above the stack pointer and below the address to return to;
words of the output buffer not yet written are allocated as fresh free terms (`frameFill`). A part
of the frame that the called function is given to read must lie apart from it. After the call the part's
words are new unknowns, two to a cell (`Sym.afterCallF`). -/
def symCallF' (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    match c.outs with
      | [(_, r, n)] =>
        match frameAt s r with
        | none => refuse "a called function is given to write what is not whole cells of this function's frame"
        | some cw =>
          if !(sp ≤ cw ∧ cw + n ≤ 0 ∧ n % 8 = 0) then
            refuse "a called function is given to write what is not whole cells of this function's frame"
          else if !(c.frameReads.all fun (ri, ni) =>
                match frameAt s ri with
                | some cf => decide (cf + (ni : Int) ≤ cw) || decide (cw + (n : Int) ≤ cf)
                | none => true) then
            refuse "a called function is given a part of the frame to read that the part it writes overlaps"
          else
            let (outIds, s0) := frameFill s cw (n / 4) 0
            match callWby (fun _ r' n' => if r' == r && n' == n then some (0, 0, outIds) else none) true ctx s0 c with
            | .error what => refuse what
            | .ok plan => do
              callBoundsOk s0 c
              callValArraysOk ctx { s0 with tab := plan.tab } sp (some (cw, n)) plan.env c
              pure (Sym.afterCallF c { s0 with tab := plan.tab } sp cw plan.words plan.promises plan.recFields)
      | _ => refuse "a called function that writes for its caller, but not one run of words it also reads: not here yet"

/-- Such a call: the words of the parts of the frame it is given are first put into the table. -/
def symCallF (ctx : Ctx) (s : Sym) (c : Contract) : V Sym := symCallF' ctx (callFrameTouch s c) c

/-! ## A call of a function that writes a run of bytes for its caller

The called function writes one run, which it does not read, and reads one run of bytes with a length; its
contract says the run then holds, byte by byte, the list a definition gives of its arguments (`b3l_pad`:
`ensures block = padded(src)`). The run it writes must be whole words of a run this function may read and
write, each of them known; the run it reads, a part of a run of bytes this function was given. After the
call each word of the part written is a new unknown, and the definition, used with what the function was
given, is known to be the bytes of those words. -/

/-- A called function's names on words, where its arguments are numbers, parts of runs of bytes with a
length that this function was given (or a disjoint local frame buffer for fixed-size `bytes`), and a
run it only writes (which has no name there). -/
def calleeB (ctx : Ctx) (c : Contract) (s : Sym) (outFrame : Option (Int × Nat)) :
    List (String × Kind) → List Nat → Option (List (String × WVal))
  | (x, .number) :: args, r :: regs => (calleeB ctx c s outFrame args regs).map fun env => (x, WVal.num (s.reg r)) :: env
  | (x, .bytes len) :: args, r :: regs =>
    match c.regOf len with
    | some l =>
      match regionPart ctx s r (s.reg l), calleeB ctx c s outFrame args regs with
      | some (b, off, n), some env => some ((x, WVal.span b off n) :: env)
      | _, _ => none
    | none => calleeB ctx c s outFrame args regs
  | (x, .bytesConst cnt) :: args, r :: regs =>
    match byteInput ctx s r cnt outFrame, calleeB ctx c s outFrame args regs with
    | some v, some env => some ((x, v) :: env)
    | _, _ => none
  | (_, .out _) :: args, _ :: regs => calleeB ctx c s outFrame args regs
  | (_, .fixed _) :: _, _ :: _ => none
  | (_, .inout _) :: _, _ :: _ => none
  | (_, .valArray _ _ _) :: _, _ :: _ => none
  | _, _ => some []

/-- Convert a scalar, input-region, or tracked local frame `Key` into the equivalent `SVal` for
byte-level `FrameRun` tracking. -/
def keyToSVal (ctx : Ctx) (s : Sym) : Key → Option SVal
  | .num r => some (.lin r)
  | .span b off len =>
    match ctx.contract.regions.findIdx? (fun p => p.1 == b) with
    | some k =>
      match ctx.contract.regions[k]? with
      | some (_, rlen) =>
        if Lin.same off (Lin.const 0) && Lin.same len rlen.row then some (.region k)
        else some (.slice k off len)
      | none => none
    | none => none
  | .wbytes ids =>
    match s.frameRuns.find? (fun fr => fr.byteLen == 4 * ids.length && frameRunIds s fr.off (fr.byteLen / 4) 0 == some ids) with
    | some fr => some (.seq fr.len fr.f fr.args fr.elemBytes)
    | none => none
  | _ => none

def frameArgOf (ctx : Ctx) (x : String) (env : List (String × SVal)) : SExpr → Option (Option SVal)
  | .name y =>
    if y == x then some none
    else (env.lookup y).map some
  | .num k => some (some (.lin (Lin.const k)))
  | .call "len" (.cons (.name y) .nil) =>
    if y == x then none
    else match env.lookup y with
      | some (.region j) => (ctx.contract.regions[j]?).map fun p => some (.lin p.2.row)
      | some (.seq len _ _ eb) => some (some (.lin (Lin.const (len * eb))))
      | _ => none
  | _ => none

def frameArgsOf (ctx : Ctx) (x : String) (env : List (String × SVal)) : SExpr → Option (List (Option SVal))
  | .nil => some []
  | .cons a rest =>
    match frameArgOf ctx x env a, frameArgsOf ctx x env rest with
    | some fa, some fas => some (fa :: fas)
    | _, _ => none
  | _ => none

def listMapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: more =>
    match f a, listMapOption f more with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Per-element output bounds from `outBounds` matching output run `run`, element width `eb`, and length `n`. -/
def outBoundsFor (outBounds : List (String × Nat × Nat × Nat)) (run : String) (eb n : Nat) : List (Nat × Nat) :=
  outBounds.filterMap fun (x, o, sz, bd) =>
    if x == run && sz == eb && o + eb ≤ n then some (o, bd) else none

/-- When `g(keys)` is an indexed comprehension `[h(hargs) for x in 0..hi]` or
`le_bytes(eb, [h(hargs) for x in 0..hi])` with `hi * eb == n`, build a strided `FrameRun`
so subsequent constant or dynamic `eb`-byte loads from `[cw, cw + n)` resolve directly to `SFact.value`. -/
def frameRunOf (ctx : Ctx) (s : Sym) (cw : Int) (n : Nat) (g : String) (keys : List Key)
    (outBounds : List (String × Nat × Nat × Nat) := []) (run : String := "") : Option FrameRun :=
  if !ctx.contract.valArrays.isEmpty then none
  else
    match listMapOption (keyToSVal ctx s) keys with
    | none => none
    | some svals =>
      match eachOfStrided ctx g svals.length with
      | some (params, x, .call h hargs, hi, eb) =>
        if hi * eb == n && !own.contains h && h != "len" then
          match findDef ctx.defs h, frameArgsOf ctx x (params.zip svals) hargs with
          | some dh, some fargs =>
            if dh.params.length == fargs.length then
              some ⟨cw, hi, h, fargs, eb, outBoundsFor outBounds run eb n⟩
            else none
          | _, _ => none
        else none
      | _ => none

/-- Build a `RangeF` for a full-run byte-output call writing `n` bytes of caller output run `w` from offset 0
when `g` is an `(each ... 0 hi)` or `(call le_bytes eb (each ... 0 hi))` comprehension with `hi * eb == n`. -/
def outRangeOf (ctx : Ctx) (s : Sym) (w first n : Nat) (g : String) (keys : List Key)
    (outBounds : List (String × Nat × Nat × Nat) := []) (run : String := "") : Option RangeF :=
  if first != 0 || !ctx.contract.valArrays.isEmpty then none
  else
    match listMapOption (keyToSVal ctx s) keys with
    | none => none
    | some svals =>
      match eachOfStrided ctx g svals.length with
      | some (_, _, _, hi, eb) =>
        if hi * eb == n then some ⟨w, Lin.const (hi : Int), g, svals, true, eb, outBoundsFor outBounds run eb n⟩ else none
      | none => none

/-- Plan for a byte-output call: either writing whole words of a caller output run (`out`), or writing
whole 8-byte cells of the caller's local stack frame (`frame`). -/
inductive CallBPlan where
  | out (plan : CallW) (rg : Option RangeF)
  | frame (cw : Int) (words : Nat) (p : CallPromise) (fr : Option FrameRun)

def callInputError (ctx : Ctx) (s : Sym) (c : Contract) (outFrame : Option (Int × Nat)) : String :=
  "a called function is given a run of bytes that is no part of a run of bytes this function was given" ++
  ctx.advice.inputMeta s c outFrame

/-- That, where the call can be taken so; else why not. (No proof is read here.) -/
def callB (ctx : Ctx) (s : Sym) (sp : Int) (c : Contract) : Except String CallBPlan :=
  if !(c.mbounds.isEmpty && c.fixeds.isEmpty && c.inouts.isEmpty && c.ensuresW.isEmpty && c.result.isNone) then
    .error "the byte-output call rule does not cover fixed inputs, memory bounds, word clauses or a named result"
  else
    match c.outs, c.ensures with
    | [(run, r, n)], [e] =>
      match e.lo, e.hi with
      | .num a, .num b =>
        if !(e.run == run && a == 0 && b == (n : Int)) then
          .error "a called function's `ensures` of a part of the run it writes: not here yet"
        else
          let target : Option (Sum (Nat × Nat) Int) :=
            match callRunWrite ctx s r n with
            | some (w, o, _) => some (.inl (w, o))
            | none =>
              match frameAt s r with
              | some cw =>
                if sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ cw % 8 = 0 ∧ n % 8 = 0 ∧ 0 < n ∧ n ≤ 2048 then some (.inr cw)
                else none
              | none => none
          match target with
          | none => .error s!"the {n}-byte call output must cover whole 4-byte words of a writable run or whole 8-byte cells of the caller's frame"
          | some tgt =>
            let outFrame : Option (Int × Nat) := match tgt with | .inl _ => none | .inr cw => some (cw, n)
            match calleeB ctx c s outFrame c.args c.argRegs with
            | none => .error (callInputError ctx s c outFrame)
            | some env =>
              -- its promise: the run is the list a definition gives of its arguments
              match e.value with
              | .call g args =>
                match callPromise ctx s s.tab env 0 (n / 4) g args with
                | .error what => .error what
                | .ok p =>
                  match tgt with
                  | .inl (w, o) => .ok (.out ⟨w, o, n / 4, [p], {}, [], []⟩ (outRangeOf ctx s w o n p.g p.keys c.outBounds run))
                  | .inr cw => .ok (.frame cw (n / 4) p (frameRunOf ctx s cw n p.g p.keys c.outBounds run))
              | _ => .error "a called function's `ensures` that is not what a definition gives: not here yet"
      | _, _ => .error "a called function's `ensures` of a part of the run it writes: not here yet"
    | _, _ => .error "a called function that writes for its caller, but not one run: not here yet"

/-- Initialize a local stack mutable byte arena at `[cw, cw + n)` via a single write-only
byte-ensuring `out [N]u8` callee (`frameOutCalleeOf c = some (_, ro, n, e)`), supporting any
positive length `n > 0` and any `evalPlaceMut`-supported postcondition expression. -/
def symCallFrameInit (ctx : Ctx) (s : Sym) (c : Contract) (cw : Int) (n : Nat) (e : Ensure) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    match calleeEnv ctx c s c.args c.argRegs with
    | none => refuse "a called function is given a run of bytes that is not one this function was given, whole"
    | some env => do
      callBoundsOk s c
      let t0 := (s.afterCall c sp).killFrameOverlap cw n
      let t ← assumeCallRet ctx c s t0
      let (mvPost, s1) ← evalPlaceMut ctx n true MUT_FUEL env t e.value
      let cleanPost := (callCleanFrameOut ctx s c).isSome
      let mvPost' := setMutPutClean cleanPost mvPost
      pure { s1 with muts := setMut s1.muts (.frame cw n) mvPost' cleanPost }

/-- Is `e` a call to a strided `le_bytes(eb, ...)` (`eb != 1`, e.g. `u16`/`u32`/`u64` struct/word)
definition rather than a `[N]u8` byte-arena definition? -/
def isStridedLeBytes (ctx : Ctx) : SExpr → Bool
  | .call g _ =>
    match findDef ctx.defs g with
    | some d =>
      match eachOfStrided ctx g d.params.length with
      | some (_, _, _, _, eb) => eb != 1
      | none => false
    | none => false
  | _ => false

def symCallB' (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    match callB ctx s sp c with
      | .error what =>
        match frameOutCalleeOf c with
        | some (_, ro, n, e) =>
          match frameAt s ro with
          | some cw =>
            if decide (-(ctx.contract.stack : Int) ≤ cw) && decide (sp ≤ cw) && decide (cw + (n : Int) ≤ 0) &&
               frameReadDisjoint c s cw n && !isStridedLeBytes ctx e.value then
              symCallFrameInit ctx s c cw n e
            else refuse what
          | none => refuse what
        | none => refuse what
      | .ok (.out plan rg) => do
        -- what its contract asks of the numbers it is given
        callBoundsOk s c
        assumeCallRet ctx c s (Sym.afterCallW c s sp plan.w plan.first plan.words plan.promises true [] rg)
      | .ok (.frame cw words p fr) => do
        callBoundsOk s c
        let t ← assumeCallRet ctx c s (Sym.afterCallF c s sp cw words [p] [] true fr)
        match frameOutCalleeOf c, listMapOption (keyToSVal ctx s) p.keys with
        | some (_, _, n, _), some svals =>
          if ctx.contract.valArrays.isEmpty && decide (-(ctx.contract.stack : Int) ≤ cw) && decide (n == 4 * words) then
            let cleanPost := (callCleanFrameOut ctx s c).isSome
            pure { t with muts := setMut t.muts (.frame cw n) (.mutCall n p.g svals) cleanPost }
          else pure t
        | _, _ => pure t

/-- A call of a function that writes a run of bytes: the run of this function that it is given a part of is
first taken as written with the words it held at entry, where nothing was written to it yet, and any local
frame words read by fixed-size `bytes` arguments are interned in the term table. -/
def symCallB (ctx : Ctx) (s : Sym) (c : Contract) : V Sym := symCallB' ctx (callFrameTouch (callTouch ctx s c) c) c

/-! ## A call of a function that is given a table of addresses

The called function (a wide kernel) reads a table of addresses, each the address of so many blocks, and
writes one run: for each lane of the table some bytes of it, which its contract says are the bytes of the
words of what a definition gives of the lane's blocks. Here the table and the run written are parts of
this function's frame, and a lane's blocks are a part of a run this function was given to read, or a part
of its frame.

What a lane leaves is followed as far as it can be (`nameval`): the contract's expression is worked out on
this function's terms; a use of a definition that cannot be worked out is given a number of its own
(`Known.use`). The contract says the whole has a value, so that use has one. After the call each word
written is a new unknown; where a lane's expression came to a use that has a number, that use is known to
give the lane's words (`Known.held`). -/

mutual
/-- A thing worked out speaks only of unknowns in use (`n` of them) and of terms of the table (`t` of them):
a number, a word, a counter, a use's number, bytes of a run as they were at entry, or a list of such. (Of the
other kinds this says no: `nameval` does not let them through.) -/
def WVal.ok (n t : Nat) : WVal → Bool
  | .int _ => true
  | .bool _ => true
  | .num r => decide (r.coeff.length ≤ n)
  | .counter r => decide (r.coeff.length ≤ n)
  | .word xs => xs.all (fun p => p.1 < t)
  | .list l => WVal.okAll n t l
  | .use h => decide (h < n)
  | .run _ _ => true
  | .part _ _ _ => true
  | .pbyte _ _ => true
  | .wbytes xs => xs.all (· < t)
  | .other => true
  | _ => false
def WVal.okAll (n t : Nat) : List WVal → Bool
  | [] => true
  | v :: rest => WVal.ok n t v && WVal.okAll n t rest
end

/-- A number held as a row that is a number of the table, as that number. -/
def wnorm : WVal → WVal
  | .num r =>
    match Lin.isConst r with
    | some k => .int k
    | none => .num r
  | v => v

/-- Two numbers' bits put together, each seen at once to lie from 0 to below 2^64: the unknown the state
knows as that, or a new one (`symOrKnown`). -/
def nameOr (s : Sym) (x y : Row) : Option (WVal × Sym) :=
  if knownNonneg s x && plain s.facts (Lin.sub (Lin.const top) x) && knownNonneg s y && plain s.facts (Lin.sub (Lin.const top) y) then
    match symOrKnown s x y (Items.ofList []) with
    | .ok ((.lin r, s'), _) => some (.num r, s')
    | _ => none
  else none

/-- `a op b` of two things worked out: as `wbin` has it; and the bits of a row and of a number of the text
put together, with a new unknown where the state has none for the pair. -/
def namebin (s : Sym) (op : String) (x y : WVal) : Option (WVal × Sym) :=
  match wbin s.tab.find s op x y with
  | some v => if v.ok s.nvars s.tab.size then some (v, s) else none
  | none =>
    match x, y with
    | .num a, .int b => if op == "|" ∧ 0 ≤ b then nameOr s a (Lin.const b) else none
    | _, _ => none

def namevalList (ev : Sym → SExpr → Option (WVal × Sym)) : Sym → SExpr → Option (List WVal × Sym)
  | s, .nil => some ([], s)
  | s, .cons a rest =>
    match ev s a with
    | some (v, s) =>
      match namevalList ev s rest with
      | some (vs, s) => some (v :: vs, s)
      | none => none
    | none => none
  | _, _ => none

/-- Could `nameval` produce a value by stepping into `e` (rather than `weval`, which already failed)?
Definitions whose body returns an `.each` comprehension (like `compress`) cannot be named by stepping
into their `let` bindings, so skipping the doomed recursion avoids thousands of wasted `round`/`g` calls. -/
def canName : SExpr → Bool
  | .bin _ _ _ => true
  | .ifx _ _ _ => true
  | .call _ _ => true
  | .letx _ _ rest => canName rest
  | _ => false

/-- An expression of a called function's `ensures`, worked out on this function's terms. What `weval` works
out as it is, is taken so. Else `a op b`, `if`, `let` and a use of a definition are gone into: a use of a
definition the state holds the words of, or has given a number, is that; else the definition is opened; and
where that cannot be worked out either, the use is given a number of its own. (The state comes back with
what was added: the uses' numbers, and unknowns for two numbers' bits put together. Only a thing that speaks
of unknowns in use and of terms of the table is let through: `WVal.ok`.) -/
def nameval (ctx : Ctx) : Nat → Sym → List (String × WVal) → SExpr → Option (WVal × Sym)
  | 0, _, _, _ => none
  | fuel + 1, s, env, e =>
    match weval ctx s.tab.find s WFUEL env e with
    | some v => if (wnorm v).ok s.nvars s.tab.size then some (wnorm v, s) else none
    | none =>
      match e with
      | .bin op a b =>
        match nameval ctx fuel s env a with
        | some (x, s) =>
          match nameval ctx fuel s env b with
          | some (y, s) => namebin s op x y
          | none => none
        | none => none
      | .ifx c a b =>
        match weval ctx s.tab.find s WFUEL env c with
        | some (.bool true) => nameval ctx fuel s env a
        | some (.bool false) => nameval ctx fuel s env b
        | _ => none
      | .letx x a rest =>
        match nameval ctx fuel s env a with
        | some (v, s) => nameval ctx fuel s ((x, v) :: env) rest
        | none => none
      | .call f args =>
        if f == "len" || own.contains f then none
        else
          match namevalList (fun s e => nameval ctx fuel s env e) s args, findDef ctx.defs f with
          | some (vs, s), some d =>
            if d.params.length != vs.length then none
            else
              match flatKeys s.tab.find vs with
              | none => nameval ctx fuel s (d.params.zip vs) d.body
              | some keys =>
                match heldIds s.facts f keys s.known with
                | some ids => if ids.all (· < s.tab.size) then some (.list (ids.map fun i => WVal.word [(i, 1)]), s) else none
                | none =>
                  match usedAs s.facts f keys s.known with
                  | some h => if h < s.nvars then some (.use h, s) else none
                  | none =>
                    match (if canName d.body then nameval ctx fuel s (d.params.zip vs) d.body else none) with
                    | some r => some r
                    | none =>
                      if keys.all (Key.ok s.nvars s.tab.size) then
                        some (.use s.nvars, { s with nvars := s.nvars + 1, known := .use f keys s.nvars :: s.known })
                      else none
          | _, _ => none
      | _ => none

/-- The use that has the number `h`: its definition and what it is used with. -/
def useOf (h : Nat) : List Known → Option (String × List Key)
  | [] => none
  | .use f keys h' :: more => if h' = h then some (f, keys) else useOf h more
  | _ :: more => useOf h more

/-- A list of words in blocks of sixteen, `k` blocks. -/
def blocksOf : Nat → List WVal → List WVal
  | 0, _ => []
  | k + 1, l => .list (l.take 16) :: blocksOf k (l.drop 16)

/-- The words of the `nb` blocks at the address `a`, as terms put into the table: the blocks are a part of
a run of a fixed count this function was given to read, at a whole word; or a part of this function's frame
(at or above the stack pointer, below the address to return to) that lies apart from the part the called
function writes (`nout` bytes from `cw`), every word of it known from a cell. -/
def laneWords (ctx : Ctx) (s : Sym) (a : Row) (nb : Nat) (cw : Int) (nout : Nat) : Option (List Nat × Tab) :=
  match findOut a ctx.contract.fixeds 0 with
  | some (.out j off) =>
    match Lin.isConst off, ctx.contract.fixeds[j]? with
    | some c, some (_, _, n0) =>
      if 0 ≤ c ∧ c % 4 = 0 ∧ c + 64 * (nb : Int) ≤ (n0 : Int) then
        some (termsOf intern ((List.range (16 * nb)).map fun k => Node.input j (c.toNat / 4 + k)) s.tab)
      else none
    | _, _ => none
  | _ =>
    match findRegion a ctx.contract.regions 0 with
    | some (.region k off) =>
      match Lin.isConst off, ctx.contract.regions[k]? with
      | some c, some (_, l) =>
        if 0 ≤ c ∧ c % 4 = 0 ∧ plain s.facts (Lin.sub l.row (Lin.const (c + 64 * (nb : Int)))) = true then
          let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + k
          some (termsOf intern ((List.range (16 * nb)).map fun i => Node.input j (c.toNat / 4 + i)) s.tab)
        else none
      | _, _ => none
    | _ =>
      match Lin.isConst (Lin.sub a (Lin.var RSP)), s.sp with
      | some o, some sp =>
        if sp ≤ o ∧ o + 64 * (nb : Int) ≤ 0 ∧ (o + 64 * (nb : Int) ≤ cw ∨ cw + (nout : Int) ≤ o) then
          (frameRows s o (16 * nb) 0).map fun rows => termsOf wAtom rows s.tab
        else none
      | _, _ => none

/-- The lanes of a table of addresses that lies in the frame from `ct` on, from lane `i` on, `count` of them:
each address is a cell of the frame, and each lane is the list of its `nb` blocks (`laneWords`). -/
def tableLanes (ctx : Ctx) (s : Sym) (ct : Int) (nb : Nat) (cw : Int) (nout : Nat) : Nat → Nat → Tab → Option (List WVal × Tab)
  | 0, _, T => some ([], T)
  | count + 1, i, T =>
    match s.frame.find? (fun cell => cell.1 == ct + 8 * (i : Int)) with
    | some (_, a) =>
      match laneWords ctx { s with tab := T } a nb cw nout with
      | some (ids, T) =>
        match tableLanes ctx s ct nb cw nout count (i + 1) T with
        | some (rest, T) => some (.list (blocksOf nb (ids.map fun i => WVal.word [(i, 1)])) :: rest, T)
        | none => none
      | none => none
    | none => none

/-- The called function's names on words: a number is its register; a run of a fixed count is a part of a
run this function was given to read; the table's own bytes are not followed (its name stands for its lanes,
which come first), and the run of that name is the table: in the register `tr`, `nt` bytes; a run it only
writes has no name there. -/
def calleeL (ctx : Ctx) (s : Sym) (tx : String) (tr nt : Nat) : List (String × Kind) → List Nat → Option (List (String × WVal))
  | (x, .number) :: args, r :: regs => (calleeL ctx s tx tr nt args regs).map fun env => (x, WVal.num (s.reg r)) :: env
  | (x, .fixed n) :: args, r :: regs =>
    if x == tx then
      if r = tr ∧ n = nt then (calleeL ctx s tx tr nt args regs).map fun env => (x, WVal.other) :: env else none
    else
      match fixedPart ctx s r n, calleeL ctx s tx tr nt args regs with
      | some (_, b, c), some env => some ((x, WVal.part b c n) :: env)
      | none, some env => (frameRun s r n).map fun (_, fids) => (x, WVal.wbytes fids) :: env
      | _, _ => none
  | (_, .out _) :: args, _ :: regs => calleeL ctx s tx tr nt args regs
  | (_, .inout _) :: _, _ :: _ => none
  | (_, .bytes _) :: _, _ :: _ => none
  | (_, .bytesConst _) :: _, _ :: _ => none
  | (_, .valArray _ _ _) :: _, _ :: _ => none
  | _, _ => some []

/-- The use, if any, that a lane's expression comes to: where the expression is the bytes of the words of
something `nameval` brings to a use that has a number. (The state with what `nameval` added; the use's
definition and what it is used with.) -/
def laneUse (ctx : Ctx) (s : Sym) (env : List (String × WVal)) : SExpr → Sym × Option (String × List Key)
  | .call f (.cons x .nil) =>
    if f == "bytes_of" then
      match nameval ctx WFUEL s env x with
      | some (.use h, s1) => (s1, useOf h s1.known)
      | _ => (s, none)
    else (s, none)
  | _ => (s, none)

/-- `m` words written by a called function, as new unknowns, each from 0 to 2^32 - 1, with their terms in
the table; where they are what a use gives, that is known. (The rows of the words, and the state.) -/
def Sym.newWords (s : Sym) (m : Nat) (use : Option (String × List Key)) : List Row × Sym :=
  let rows := (List.range m).map fun k => Lin.var (s.nvars + k)
  let made := termsOf wAtom rows s.tab
  let kw := Known.word32 s.nvars (s.nvars + m)
  (rows, { s with nvars := s.nvars + m, tab := made.2,
                  known := match use with
                    | some (f, keys) => Known.held f keys made.1 :: kw :: s.known
                    | none => kw :: s.known })

/-- What the lanes leave. The contract has one `ensures` for each lane, in the run's order: so many bytes of
the run, whole words, from where the lane before ended. Each lane's words are new unknowns, each from 0 to
2^32 - 1. Where the lane's expression is the bytes of the words of something `nameval` brings to a use that
has a number, that use is known to give the lane's words. (The rows of the words in the run's order, and the
state with what was added. `a`: where the next lane's bytes begin.) -/
def nameLanes (ctx : Ctx) (run : String) (env : List (String × WVal)) : Sym → Nat → List EnsureW → Option (List Row × Sym)
  | s, _, [] => some ([], s)
  | s, a, e :: rest =>
    match e.part with
    | some (a', m) =>
      if e.run == run ∧ a' = a ∧ m % 4 = 0 then
        let named := laneUse ctx s env e.value
        let made := named.1.newWords (m / 4) named.2
        (nameLanes ctx run env made.2 (a + m) rest).map fun p => (made.1 ++ p.1, p.2)
      else none
    | none => none

/-- The cells that pairs of words make, from `c` on: the first word of a pair is its cell's low half. -/
def cellsOf (c : Int) : Nat → List Row → List (Int × Row)
  | j, lo :: hi :: rest => (c + 8 * (j : Int), Lin.add lo (Lin.scale W32i hi)) :: cellsOf c (j + 1) rest
  | _, _ => []

/-- The state after a call of a function that has written `n` bytes of the frame from `cw` on, the words
written being these rows: as after any call, and the cells of that part are made of the rows, two to a
cell. The cells the part overlaps are forgotten; the others at or above the stack pointer stay. -/
def Sym.afterCallL (c : Contract) (s : Sym) (sp cw : Int) (n : Nat) (rows : List Row) : Sym :=
  { s.afterCall c sp with
    frame := cellsOf cw 0 rows ++
             s.frame.filter fun cell => decide (sp ≤ cell.1) && (decide (cell.1 + 8 ≤ cw) || decide (cw + (n : Int) ≤ cell.1)),
    frameW := s.frameW.filter fun cell => decide (sp ≤ cell.1) && (decide (cell.1 + 4 ≤ cw) || decide (cw + (n : Int) ≤ cell.1)),
    frameB := s.frameB.filter fun cell => decide (sp ≤ cell.1) && (decide (cell.1 + 1 ≤ cw) || decide (cw + (n : Int) ≤ cell.1)),
    frameRuns := s.frameRuns.filter fun r => decide (sp ≤ r.off) && (decide (r.off + (r.byteLen : Int) ≤ cw) || decide (cw + (n : Int) ≤ r.off)),
    muts := dropFrameMutsOverlap (pruneFrameMutsBelow s.muts sp) cw n,
    range := none }

/-- A call of a function that is given a table of addresses and writes one run, where both are parts of
this function's frame, apart from each other, at or above the stack pointer and below the address to return
to; the table's cells are known; the count of blocks is a number of the table; each lane's blocks are a
part of a run this function was given to read or of the frame (`tableLanes`). What the contract asks of its
numbers is shown first. After the call the run's words are new unknowns (`nameLanes`, `Sym.afterCallL`). -/
def symCallL' (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    if !(c.inouts.isEmpty && c.ensures.isEmpty && c.regions.isEmpty &&
              c.returns.isNone && c.result.isNone) then
      refuse "a called function that is given a table of addresses and does more than write one run: not here yet"
    else if !(c.atLeast.all fun (xk : String × Nat) =>
        match c.regOf xk.1 with
        | some rb => plain s.facts (Lin.sub (s.reg rb) (Lin.const xk.2))
        | none => true) then
      refuse "a number that a called function's contract asks to be no less than another is not seen at once to be so"
    else
      match c.outs, c.tables with
      | [(run, r, n)], [(tx, tr, count, l)] =>
        match Lin.isConst (s.reg l), frameAt s r, frameAt s tr with
        | some nb, some cw, some ct =>
          if !(decide (0 ≤ nb) && decide (sp ≤ cw) && decide (cw + (n : Int) ≤ 0) && decide (n % 8 = 0) && decide (sp ≤ ct) &&
               decide (ct + 8 * (count : Int) ≤ 0) && (decide (ct + 8 * (count : Int) ≤ cw) || decide (cw + (n : Int) ≤ ct)) &&
               c.fixeds.all fun x =>
                 match frameAt s x.2.1 with
                 | some cf => decide (cf + (x.2.2 : Int) ≤ cw) || decide (cw + (n : Int) ≤ cf)
                 | none => true) then
            refuse "a called function's table of addresses, or the run it writes, is no part of this function's frame, or the two overlap"
          else
            match tableLanes ctx s ct nb.toNat cw n count 0 (termsOf intern (partNodes ctx s c.args c.argRegs) s.tab).2 with
            | none => refuse "a lane of a called function's table is not blocks this function may read, every word of them known"
            | some (lanes, T) =>
              match calleeL ctx { s with tab := T } tx tr (8 * count) c.args c.argRegs with
              | none => refuse "a called function is given a run that is no part of a run this function was given to read"
              | some env =>
                match nameLanes ctx run ((tx, WVal.list lanes) :: env) { s with tab := T } 0 c.ensuresW with
                | none => refuse "a called function's contract does not say of each lane, one after another, what whole words of the run it leaves"
                | some (rows, s1) =>
                  if rows.length * 4 != n then
                    refuse "a called function's contract does not say of each lane, one after another, what whole words of the run it leaves"
                  else do
                    callBoundsOk s c
                    pure (Sym.afterCallL c s1 sp cw n rows)
        | _, _, _ => refuse "a called function's count of blocks is no number of the table, or its table or the run it writes is not in this function's frame"
      | _, _ => refuse "a called function that is given a table of addresses, but not one table and one run to write: not here yet"

def symCallL (ctx : Ctx) (s : Sym) (c : Contract) : V Sym := symCallL' ctx (callFrameTouch s c) c

/-- Check callee `mbounds` (`mbelow x o bd`): either `x` is a fixed part of a caller fixed run carrying
`mbelow x0 (c0 + o) bd0` with `bd0 ≤ bd`, or `x` lies in the caller's frame with a known 8-byte cell
at `cf + o` entailed to lie below `bd`. -/
def callMboundsOk (ctx : Ctx) (s : Sym) (sp : Int) (c : Contract) : V Unit :=
  each (fun (xob : String × Nat × Nat) =>
    let (x, o, bd) := xob
    each (fun (xrn : String × Nat × Nat) =>
      if xrn.1 != x then pure ()
      else
        let (_, r, n) := xrn
        if !(o + 8 ≤ n) then refuse "a called function bounds bytes outside its fixed run"
        else
          match fixedPart ctx s r n with
          | some (j, _, c0) =>
            match ctx.contract.fixeds[j]? with
            | some (x0, _, _) =>
              if ctx.contract.mbounds.any fun (x', o', bd') => x' == x0 && o' == c0 + o && bd' ≤ bd then pure ()
              else refuse "a called function bounds a number in a fixed run that is not bounded in this function's contract"
            | none => refuse "a called function bounds a number in memory that is not known to lie below that bound"
          | none =>
            match frameAt s r with
            | some cf =>
              if sp ≤ cf + (o : Int) ∧ cf + (o : Int) + 8 ≤ 0 then
                match s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
                | some (_, row) => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) row)
                | none => refuse "a called function bounds a number in the frame that is not a known cell"
              else refuse "a called function bounds a number outside the frame"
            | none => refuse "a called function bounds a number in memory that is not known to lie below that bound") c.fixeds) c.mbounds

/-- Find a caller `.bytesConst` region containing the `n`-byte slice at `s.reg r`, returning
`(callerName, callerBaseReg, byteOffset)`. -/
def bytesConstPart (ctx : Ctx) (s : Sym) (r n : Nat) : Option (String × Nat × Nat) :=
  ctx.contract.bytesConsts.findSome? fun (x0, r0, n0) =>
    match Lin.isConst (Lin.sub (s.reg r) (Lin.var r0)) with
    | some c => if 0 ≤ c && c + (n : Int) ≤ (n0 : Int) then some (x0, r0, c.toNat) else none
    | none => none

/-- Check callee `regBounds` (`rbelow x o sz bd`): either `x` is a sub-slice of a caller `.bytesConst`
run carrying `rbelow x0 (c0 + o) sz bd0` with `bd0 ≤ bd`, or `x` lies in the caller's stack frame and is
bounded via a tracked `FrameRun.bounds` entry or a known 8-byte (`s.frame`) / 1-byte (`s.frameB`) cell. -/
def callRegBoundsOk (ctx : Ctx) (s : Sym) (sp : Int) (c : Contract) : V Unit :=
  each (fun (xob : String × Nat × Nat × Nat) =>
    let (x, o, sz, bd) := xob
    if !(c.bytesConsts.any fun p => p.1 == x) then
      refuse "rbelow names an unknown read-only fixed buffer"
    else
    each (fun (xrn : String × Nat × Nat) =>
      if xrn.1 != x then pure ()
      else
        let (_, r, n) := xrn
        if !(o + sz ≤ n) then
          refuse "rbelow extends past its read-only fixed buffer"
        else
          match bytesConstPart ctx s r n with
          | some (x0, _, c0) =>
            if ctx.contract.regBounds.any fun (x', o', sz', bd') =>
                x' == x0 && o' == c0 + o && sz' == sz && bd' ≤ bd then pure ()
            else refuse "a called function bounds a field in a read-only buffer that is not bounded in this function's contract"
          | none =>
            match frameAt s r with
            | some cf =>
              if sp ≤ cf + (o : Int) ∧ cf + (o : Int) + (sz : Int) ≤ 0 then
                if s.frameRuns.any (fun fr =>
                    fr.elemBytes == sz &&
                    fr.bounds.any fun (bo, bd') =>
                      fr.off + (bo : Int) == cf + (o : Int) && bo + fr.elemBytes ≤ fr.byteLen && bd' ≤ bd) then
                  pure ()
                else if sz == 8 then
                  match s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
                  | some (_, row) => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) row)
                  | none => refuse "a called function bounds a field in the frame that is not a known cell or bounded frame run"
                else if sz == 1 then
                  match s.frameB.find? (fun cell => cell.1 == cf + (o : Int)) with
                  | some (_, row) => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) row)
                  | none => refuse "a called function bounds a byte in the frame that is not a known cell or bounded frame run"
                else refuse "a called function bounds a field in the frame that is not in a bounded frame run"
              else refuse "a called function bounds a field outside the frame"
            | none => refuse "a called function bounds a field in memory that is not known to lie below that bound") c.bytesConsts) c.regBounds

/-- Symbolic `(baseRow, lenRow)` extent of a named buffer parameter of `c` using register map `reg`. -/
def spanRowIn (c : Contract) (reg : Nat → Row) (name : String) : List (String × Kind) → List Nat → Option (Row × Row)
  | (n, k) :: args, r :: regs =>
    if n == name then
      match k with
      | .bytes len => (c.regOf len).map fun l => (reg r, reg l)
      | .bytesConst cnt | .out cnt | .fixed cnt | .inout cnt => some (reg r, Lin.const cnt)
      | .valArray _ _ _ => none
      | .number => none
    else spanRowIn c reg name args regs
  | _, _ => none

def spanRow (c : Contract) (reg : Nat → Row) (name : String) : Option (Row × Row) :=
  spanRowIn c reg name c.args c.argRegs

/-- Check that `[b, b + l)` lies within caller buffer `name`'s entry extent. -/
def subSpanOf (ctx : Ctx) (s : Sym) (b l : Row) (name : String) : Bool :=
  match spanRow ctx.contract Lin.var name with
  | some (bu, lu) =>
    plain s.facts (Lin.sub b bu) && plain s.facts (Lin.sub (Lin.add bu lu) (Lin.add b l))
  | none => false

/-- Check that `[b, b + l)` lies inside this function's stack frame `[sp, 0)`. -/
def inFrameSpan (s : Sym) (b l : Row) : Bool :=
  match s.sp, Lin.isConst (Lin.sub b (Lin.var RSP)) with
  | some sp, some cf => decide (sp ≤ cf) && plain s.facts (Lin.sub (Lin.const (-cf)) l)
  | _, _ => false

/-- Check that `[b, b + l)` lies within some caller buffer parameter (`bytes`, `out`, `fixed`, `inout`). -/
def anyBufSubSpan (ctx : Ctx) (s : Sym) (b l : Row) : Bool :=
  ctx.contract.args.any fun (nm, k) =>
    match k with
    | .bytes _ | .bytesConst _ | .out _ | .fixed _ | .inout _ => subSpanOf ctx s b l nm
    | _ => false

/-- Check that two symbolic extents `[bx, bx + lx)` and `[by_, by_ + ly)` are `L`-byte granule-disjoint
(`L > 0`): either one has length 0, or they are separated by an `L`-aligned boundary (`bx + lx ≤ by_`
with `by_ % L = 0`, or symmetrically), or they are sub-spans of caller buffers already `disjoint` at
a multiple `L'` of `L`, or (`L = 1`) one lies in the caller's stack frame and the other in a caller buffer. -/
def disjointPairOk (ctx : Ctx) (s : Sym) (bx lx by_ ly : Row) (L : Nat) : Bool :=
  (Lin.isConst lx == some 0) || (Lin.isConst ly == some 0) ||
  (isAligned ctx.contract by_ L && plain s.facts (Lin.sub by_ (Lin.add bx lx))) ||
  (isAligned ctx.contract bx L && plain s.facts (Lin.sub bx (Lin.add by_ ly))) ||
  (L == 1 && ((inFrameSpan s bx lx && anyBufSubSpan ctx s by_ ly) ||
              (inFrameSpan s by_ ly && anyBufSubSpan ctx s bx lx))) ||
  ctx.contract.disjoint.any fun (u, v, L') =>
    decide (0 < L') && decide (L' % L == 0) &&
    ((subSpanOf ctx s bx lx u && subSpanOf ctx s by_ ly v) ||
     (subSpanOf ctx s bx lx v && subSpanOf ctx s by_ ly u))

/-- Locate the first argument named `name` when it is a `.valArray`, returning `(r, l, ch, el)`. -/
def valArrayAtIn (c : Contract) (name : String) : List (String × Kind) → List Nat → Option (Nat × Nat × Nat × Nat)
  | (n, k) :: args, r :: regs =>
    if n == name then
      match k with
      | .valArray len ch el => (c.regOf len).map fun l => (r, l, ch, el)
      | _ => none
    else valArrayAtIn c name args regs
  | _, _ => none

/-- Check that a callee `.valArray` argument `vaName` is `L`-byte disjoint from a linear extent
`[by_, by_ + ly)`: either `vaName` lies in the caller's stack frame (and `L = 1`, disjoint from any
caller buffer or a non-overlapping frame slot), or `vaName` is a slice of a caller `.valArray` `x0`
that is `L'`-disjoint (`L' % L = 0`) from the caller buffer containing `[by_, by_ + ly)` (or `L = 1` vs frame). -/
def valArraySpanDisjointOk (ctx : Ctx) (s : Sym) (c : Contract) (vaName : String) (by_ ly : Row) (L : Nat) : Bool :=
  match valArrayAtIn c vaName c.args c.argRegs with
  | none => false
  | some (rx, rl, ch, el) =>
    if !(0 < ch && 0 < el) then false
    else if (Lin.isConst ly == some 0) then true
    else
      let fromSlice :=
        match findValArray (s.reg rx) ctx.contract.valArrays 0 with
        | some (_, x0, r0, l0, ch0, el0, d) =>
          (valArrayAtIn ctx.contract x0 ctx.contract.args ctx.contract.argRegs == some (r0, l0, ch0, el0)) &&
          (ch == ch0) && (el == el0) && decide (0 ≤ d) && (d % (el : Int) == 0) &&
          plain s.facts (Lin.sub (Lin.var l0) (Lin.add (Lin.const ((d.toNat / el) * ch)) (s.reg rl))) &&
          ((L == 1 && inFrameSpan s by_ ly) ||
           ctx.contract.disjoint.any fun (u, v, L') =>
             decide (0 < L') && decide (L' % L == 0) &&
             ((u == x0 && subSpanOf ctx s by_ ly v) || (v == x0 && subSpanOf ctx s by_ ly u)))
        | none => false
      let fromFrame :=
        if L != 1 then false
        else match s.sp, frameAt s rx with
        | some sp, some cf =>
          decide (sp ≤ cf) && decide (cf ≤ 0) &&
          let maxFit := (-cf).toNat / el
          let fitsFrame := plain s.facts (Lin.sub (Lin.const ((((maxFit + 1 : Int) * (ch : Int)) - 1))) (s.reg rl))
          (fitsFrame && anyBufSubSpan ctx s by_ ly) ||
          match Lin.isConst (Lin.sub by_ (Lin.var RSP)) with
          | some cf2 =>
            (fitsFrame && decide (sp ≤ cf2) && plain s.facts (Lin.sub (Lin.const (cf - cf2)) ly)) ||
            (decide (cf ≤ cf2) && decide (cf2 ≤ 0) &&
              let maxBelow := (cf2 - cf).toNat / el
              plain s.facts (Lin.sub (Lin.const ((((maxBelow + 1 : Int) * (ch : Int)) - 1))) (s.reg rl)))
          | none => false
        | _, _ => false
      fromSlice || fromFrame

/-- Check callee parameter alignment preconditions (`c.aligns`) at a call or tail call. -/
def callAlignsOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit :=
  each (fun (x, al) =>
    if al == 0 then pure ()
    else match c.regOf x with
    | some r =>
      if isAligned ctx.contract (s.reg r) al then pure ()
      else refuse s!"argument `{x}` is not shown to be {al}-byte aligned"
    | none => pure ()) c.aligns

/-- Check callee granule-disjointness preconditions (`c.disjoint`) at a call or tail call. -/
def callDisjointOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit :=
  each (fun (x, y, L) =>
    if L == 0 then pure ()
    else match spanRow c s.reg x, spanRow c s.reg y with
    | some (bx, lx), some (by_, ly) =>
      if disjointPairOk ctx s bx lx by_ ly L then pure ()
      else refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
    | none, some (by_, ly) =>
      if (c.regOf x).isNone || (c.regOf y).isNone then pure ()
      else if valArraySpanDisjointOk ctx s c x by_ ly L then pure ()
      else refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
    | some (bx, lx), none =>
      if (c.regOf x).isNone || (c.regOf y).isNone then pure ()
      else if valArraySpanDisjointOk ctx s c y bx lx L then pure ()
      else refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
    | none, none =>
      if (c.regOf x).isNone || (c.regOf y).isNone then pure ()
      else refuse s!"arguments `{x}` and `{y}` have extents not handled for {L}-byte disjointness") c.disjoint

/-- Shared scalar callee preconditions (`atLeast`, `preLines`, `aligns`). -/
def callScalarPreOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit := do
  each (fun (xk : String × Nat) =>
    match c.regOf xk.1 with
    | some rb => entail s.facts (Lin.sub (s.reg rb) (Lin.const xk.2))
    | none => pure ()) c.atLeast
  each (fun (kt : Int × List (String × Int)) =>
    entail s.facts (preLineRow c s.reg kt.1 kt.2)) c.preLines
  callAlignsOk ctx s c

/-- Check stack budget (`stackFitsM`), callee `mbounds`, callee numeric lower bounds (`atLeast`),
multi-variable linear preconditions (`preLines`), parameter alignments (`aligns`), granule disjointness
(`disjoint`), and strict decrease of `decreases` on a direct recursive self-call. -/
def callPreOk (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V Unit := do
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    stackFitsM ctx s sp c
    callMboundsOk ctx s sp c
    callRegBoundsOk ctx s sp c
  callScalarPreOk ctx s c
  if ctx.selfName == some name then
    match c.decreases with
    | some d =>
      match c.regOf d with
      | some r => entail s.facts (Lin.sub (Lin.sub (Lin.var r) (s.reg r)) (Lin.const 1))
      | none => refuse "recursive call: decreasing argument is not a parameter of the function"
    | none => refuse "recursive call: function has no `decreases` argument"
  else pure ()

/-- Select the rule for a table of addresses, for numbers and explicit lists,
    or for a run of bytes or words described by a definition. -/
def symCall' (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  if !c.lanes.isEmpty then
    if c.valArrays.isEmpty then symCallL ctx s c else refuse "a called function with both a table of addresses and a value array: not here yet"
  else if (c.outs.isEmpty && c.ensures.isEmpty || (explicitBytes c && !c.outs.any (fun x => (frameAt s x.2.1).isSome))) &&
          (c.fixeds.isEmpty && (c.inouts.isEmpty && c.ensuresW.isEmpty)) then
    if c.valArrays.isEmpty then symCallPlain ctx s c else refuse "a called function with a value array and scalar clauses: not here yet"
  else if c.inouts.isEmpty && c.ensuresW.isEmpty then
    if c.valArrays.isEmpty then symCallB ctx s c else refuse "a called function with a value array and byte-level ensures: not here yet"
  else if c.outs.any (fun x => (frameAt s x.2.1).isSome) then symCallF ctx s c
  else symCallW ctx s c

/-- A call of a single byte-mode `mut [N]u8` helper (`mutCalleeOf c = some (run, ro, n, e)`)
passed either an external caller `mutRun` (`.out w`) or an initialized local stack mutable byte arena
(`.frame cw n`) at exact offset `0` and exact length `n`. Evaluates `c.returns` via `assumeCallRet` in
pre-call `calleeEnv` (binding `run := mvCur`), evaluates `e.value` lazily via `evalPlaceMut` (witnessed
by `c.post`), invalidates any overlapping frame facts on `.frame cw n`, and updates `muts[tgt]` with
post-call cleanliness `cleanPost`. -/
def symCallMut (ctx : Ctx) (s : Sym) (c : Contract) (n : Nat) (e : Ensure) (tgt : MutKey) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    let disjointOk := match tgt with
      | .out _ => true
      | .frame cw fn => fn == n && frameReadDisjoint c s cw n
    if !disjointOk then
      refuse "a called function's read-only frame argument overlaps its mutable byte arena"
    else
    match calleeEnv ctx c s c.args c.argRegs with
    | none => refuse "a called function is given a run of bytes that is not one this function was given, whole"
    | some env => do
      callBoundsOk s c
      let t0 := match tgt with
        | .out w =>
          { s.afterCall c sp with
            wrote := s.wrote.filter (·.1 != w),
            wroteW := s.wroteW.filter (·.1 != w),
            intact := s.intact.filter (· != w),
            range := s.range.bind fun rg => if rg.w == w then none else some rg,
            muts := (pruneFrameMutsBelow s.muts sp).filter (·.1 != .out w) }
        | .frame cw fn => (s.afterCall c sp).killFrameOverlap cw fn
      let t ← assumeCallRet ctx c s t0
      let (mvPost, s1) ← evalPlaceMut ctx n true MUT_FUEL env t e.value
      let cleanPost := (callCleanMutOut ctx s c).isSome
      let mvPost' := setMutPutClean cleanPost mvPost
      pure { s1 with muts := setMut s1.muts tgt mvPost' cleanPost }

/-- A call (after `symKnow`): `callPreOk`, `symCallMut` or `symCall'`, and `callDisjointOk`. -/
def symCall (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V Sym := do
  match mutCalleeOf c with
  | some (_, ro, n, e) =>
    match callerMutAt ctx s ro n with
    | some (tgt, _, _) =>
      callPreOk ctx s name c
      let s' ← symCallMut ctx s c n e tgt
      callDisjointOk ctx s c
      pure s'
    | none =>
      if callPassesMutRun ctx s c then
        refuse "passing a byte-mode mutable run to a callee requires exact offset 0 and matching length"
      else if callOverlapsFrameMut s c then
        refuse "passing a local mutable byte arena to a callee requires exact offset 0 and matching length"
      else do
        callPreOk ctx s name c
        let s' ← symCall' ctx s c
        callDisjointOk ctx s c
        pure s'
  | none =>
    if callPassesMutRun ctx s c then
      refuse "a `mut` array of bytes can be passed to a function only if its contract has one `mut [N]u8` and nothing else to write"
    else if !c.inouts.isEmpty && c.ensuresW.isEmpty && callOverlapsFrameMut s c then
      refuse "a local array of bytes can be passed as `mut` only to a function whose contract has one `mut [N]u8` and nothing else to write"
    else do
      callPreOk ctx s name c
      let s' ← symCall' ctx s c
      callDisjointOk ctx s c
      pure s'

/-- Does this function's contract cover processor feature `what` on the current path, using the table's
declared feature order (either unconditionally via `needs`, or conditionally via `needsIf` where `arg == k`
is plain in `s.facts`)? -/
def needCovered (ctx : Ctx) (s : Sym) (what : String) : Bool :=
  ctx.contract.needs.any (fun h => featureCovers ctx.features h what) ||
  ctx.contract.needsIf.any fun (w0, arg0, k0) =>
    featureCovers ctx.features w0 what &&
    match ctx.contract.regOf arg0 with
    | some r0 => plain s.facts (Lin.sub (Lin.var r0) (Lin.const k0)) && plain s.facts (Lin.sub (Lin.const k0) (Lin.var r0))
    | none => false

/-- What a called function needs of the processor (`needs avx512`, `needs avx512 if plat == 5`), this function's
contract covers too (under the table's feature order). (The machine of the account has every row of the table,
so no theorem asks this. A reader of this function's contract is told what processor it wants, and that must
cover both its own instructions and the functions it calls.) -/
def needsOf (ctx : Ctx) (s : Sym) (c : Contract) : V Unit :=
  let covers := needCovered ctx s
  let ifOk (x : String × String × Nat) : Bool :=
    let (what, arg, k) := x
    covers what ||
    match c.regOf arg with
    | none => false
    | some r =>
      plain s.facts (Lin.sub (Lin.const ((k : Int) - 1)) (s.reg r)) ||
      plain s.facts (Lin.sub (s.reg r) (Lin.const ((k : Int) + 1))) ||
      ctx.contract.needsIf.any fun (w0, arg0, k0) => featureCovers ctx.features w0 what && k == k0 &&
        match ctx.contract.regOf arg0 with
        | some r0 => sameRow s.facts (s.reg r) (Lin.var r0)
        | none => false
  if c.needs.all covers && c.needsIf.all ifOk then pure ()
  else refuse "a called function needs a processor feature the caller's contract does not cover"

/-- Is `(r, l)` a clean whole region, a clean sub-slice of a clean caller read-only region,
or a fixed-size slice inside an unmarked frame byte interval above the live stack pointer? -/
def runClean (ctx : Ctx) (s : Sym) (r : Nat) (l : RegionLen) : Bool :=
  let lenClean := match l with | .reg lr => s.q.regq.contains lr | .const _ => true
  let lenRow := match l with | .reg lr => s.reg lr | .const n => Lin.const n
  s.q.regq.contains r && lenClean &&
  match findRun s r lenRow ctx.contract.regions 0 with
  | some j =>
    match ctx.contract.regions[j]? with
    | some (base, _) => !ctx.contract.hiddenAt base
    | none => false
  | none =>
    match findRunSlice ctx s r lenRow with
    | some (j, _, _) =>
      match ctx.contract.regions[j]? with
      | some (base, _) => !ctx.contract.hiddenAt base
      | none => false
    | none =>
      match l with
      | .const n =>
        let frqOk := match frameAt s r, s.sp with
          | some cw, some sp =>
            decide (sp ≤ cw) &&
            (s.q.frq.any fun (o, len, eb) => decide (o ≤ cw) && decide (cw + (n : Int) ≤ o + ((len * eb : Nat) : Int)))
          | _, _ => false
        frqOk ||
        (match callerMutAt ctx s r n with
         | some (_, mv, bc) => mutAllClean bc mv
         | none => false)
      | .reg _ => false

/-- Is `x` a callee argument whose value at the call is already unmarked in `s`? -/
def callArgClean (ctx : Ctx) (s : Sym) (c : Contract) (x : String) : Bool :=
  let rec go : List (String × Kind) → List Nat → Bool
    | (n, .number) :: args, r :: regs => if n == x then s.q.regq.contains r else go args regs
    | (n, .bytes len) :: args, r :: regs =>
      if n == x then
        match c.regOf len with
        | some l => runClean ctx s r (.reg l)
        | none => false
      else go args regs
    | (n, .bytesConst cnt) :: args, r :: regs =>
      if n == x then runClean ctx s r (.const cnt) else go args regs
    | (n, .inout cnt) :: args, r :: regs =>
      if n == x then
        s.q.regq.contains r &&
        match callerMutAt ctx s r cnt with
        | some (_, mv, bc) => mutAllClean bc mv
        | none => false
      else go args regs
    | _ :: args, _ :: regs => go args regs
    | _, _ => false
  go c.args c.argRegs

/-- Is every free variable of `e` (not in `bound`) an argument of `c` that is unmarked at the call? -/
def callAllClean (ctx : Ctx) (s : Sym) (c : Contract) (bound : List String) : SExpr → Bool
  | .num _ => true
  | .nil => true
  | .name x => bound.contains x || callArgClean ctx s c x
  | .bin _ a b => callAllClean ctx s c bound a && callAllClean ctx s c bound b
  | .ifx cond a b => callAllClean ctx s c bound cond && callAllClean ctx s c bound a && callAllClean ctx s c bound b
  | .index a i => callAllClean ctx s c bound a && callAllClean ctx s c bound i
  | .call _ args => callAllClean ctx s c bound args
  | .list items => callAllClean ctx s c bound items
  | .cons a rest => callAllClean ctx s c bound a && callAllClean ctx s c bound rest
  | .letx x rhs body => callAllClean ctx s c bound rhs && callAllClean ctx s c (x :: bound) body
  | .each body x a b => callAllClean ctx s c bound a && callAllClean ctx s c bound b && callAllClean ctx s c (x :: bound) body
  | .slice a lo hi => callAllClean ctx s c bound a && callAllClean ctx s c bound lo && callAllClean ctx s c bound hi
  | .withx a puts => callAllClean ctx s c bound a && callAllClean ctx s c bound puts
  | .record _ items => callAllClean ctx s c bound items
  | .field e _ => callAllClean ctx s c bound e
  | .theNumber _ x a b cond => callAllClean ctx s c bound a && callAllClean ctx s c bound b && callAllClean ctx s c (x :: bound) cond
  | .thePower _ x cond => callAllClean ctx s c (x :: bound) cond

/-- First `.number` argument of `c` in register `r0` (provided no earlier argument shares its name). -/
def callerNumName (c : Contract) (r0 : Nat) : Option String :=
  let rec go (seen : List String) : List (String × Kind) → List Nat → Option String
    | (x, .number) :: args, r :: regs => if r == r0 && !seen.contains x then some x else go (x :: seen) args regs
    | (x, _) :: args, _ :: regs => go (x :: seen) args regs
    | _, _ => none
  go [] c.args c.argRegs

/-- Name of the `j`-th `.bytes`/`.bytesConst` region in `c.regions` (provided no earlier argument shares its name). -/
def callerRegionName (c : Contract) (j : Nat) : Option String :=
  let rec go (seen : List String) : List (String × Kind) → List Nat → Nat → Option String
    | (x, .bytes len) :: args, _ :: regs, k =>
      match c.regOf len with
      | some _ => if k == j && !seen.contains x then some x else go (x :: seen) args regs (k + 1)
      | none => go (x :: seen) args regs k
    | (x, .bytesConst _) :: args, _ :: regs, k =>
      if k == j && !seen.contains x then some x else go (x :: seen) args regs (k + 1)
    | (x, _) :: args, _ :: regs, k => go (x :: seen) args regs k
    | _, _, _ => none
  go [] c.args c.argRegs 0

/-- Map a callee argument `x` to a caller entry expression with the same value at the call. -/
def callArgExpr (ctx : Ctx) (s : Sym) (c : Contract) (x : String) : Option SExpr :=
  let rec go : List (String × Kind) → List Nat → Option SExpr
    | (n, .number) :: args, r :: regs =>
      if n == x then
        match Lin.isConst (s.reg r) with
        | some k => if 0 ≤ k then some (.num k) else none
        | none =>
          (List.range ctx.nreg).findSome? fun r0 =>
            if s.reg r == Lin.var r0 then (callerNumName ctx.contract r0).map .name else none
      else go args regs
    | (n, .bytes len) :: args, r :: regs =>
      if n == x then
        match c.regOf len with
        | some l =>
          match findRun s r (s.reg l) ctx.contract.regions 0 with
          | some j => (callerRegionName ctx.contract j).map .name
          | none => none
        | none => none
      else go args regs
    | (n, .bytesConst cnt) :: args, r :: regs =>
      if n == x then
        match findRun s r (Lin.const cnt) ctx.contract.regions 0 with
        | some j => (callerRegionName ctx.contract j).map .name
        | none => none
      else go args regs
    | (n, .inout _) :: args, _ :: regs => if n == x then none else go args regs
    | _ :: args, _ :: regs => go args regs
    | _, _ => none
  go c.args c.argRegs

/-- Substitute free callee argument names by caller entry expressions (never capturing bound variables). -/
def substCallExpr (ctx : Ctx) (s : Sym) (c : Contract) (bound : List String) : SExpr → Option SExpr
  | .num n => some (.num n)
  | .nil => some .nil
  | .name x =>
    if bound.contains x then some (.name x)
    else match callArgExpr ctx s c x with
      | some (.name y) => if bound.contains y then none else some (.name y)
      | other => other
  | .bin op a b => do pure (.bin op (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound b))
  | .ifx cond a b => do pure (.ifx (← substCallExpr ctx s c bound cond) (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound b))
  | .index a i => do pure (.index (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound i))
  | .call f args => do pure (.call f (← substCallExpr ctx s c bound args))
  | .list items => do pure (.list (← substCallExpr ctx s c bound items))
  | .cons a rest => do pure (.cons (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound rest))
  | .letx x rhs body => do pure (.letx x (← substCallExpr ctx s c bound rhs) (← substCallExpr ctx s c (x :: bound) body))
  | .each body x a b => do pure (.each (← substCallExpr ctx s c (x :: bound) body) x (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound b))
  | .slice a lo hi => do pure (.slice (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound lo) (← substCallExpr ctx s c bound hi))
  | .withx a puts => do pure (.withx (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound puts))
  | .record ns items => do pure (.record ns (← substCallExpr ctx s c bound items))
  | .field e f => do pure (.field (← substCallExpr ctx s c bound e) f)
  | .theNumber g x a b cond => do pure (.theNumber g x (← substCallExpr ctx s c bound a) (← substCallExpr ctx s c bound b) (← substCallExpr ctx s c (x :: bound) cond))
  | .thePower g x cond => do pure (.thePower g x (← substCallExpr ctx s c (x :: bound) cond))

/-- Is a callee expression `e` guaranteed to take the same value in any two runs agreeing at this call? -/
def callExprClean (ctx : Ctx) (s : Sym) (c : Contract) (e : SExpr) : Bool :=
  callAllClean ctx s c [] e ||
  (!hasSelect ctx.code &&
    match substCallExpr ctx s c [] e with
    | some e' => ctx.contract.traceClean e'
    | none => false)

/-- The callee may base its trace on certain registers, buffers and expressions. Show that those inputs
respect the caller's trace contract and that writes spare the frame facts the caller retains. -/
def callQuiet (ctx : Ctx) (s : Sym) (c : Contract) : Bool :=
  c.cleanAtEntry.all s.q.regq.contains &&
  c.fixeds.all (fun x => c.hidden.contains x.1 ||
    match frameAt s x.2.1 with
    | some o => decide (x.2.2 % 8 = 0) && (List.range (x.2.2 / 8)).all fun (i : Nat) => s.q.fq.contains (o + 8 * (i : Int))
    | none => false) &&
  c.inouts.all (fun x => c.hidden.contains x.1 ||
    match callerMutAt ctx s x.2.1 x.2.2 with
    | some (_, mv, bc) => mutAllClean bc mv
    | none =>
      match frameAt s x.2.1 with
      | some o => decide (x.2.2 % 8 = 0) && (List.range (x.2.2 / 8)).all fun (i : Nat) => s.q.fq.contains (o + 8 * (i : Int))
      | none => false) &&
  ((s.q.fq.isEmpty && s.q.frq.isEmpty) || c.outs.all fun (_, r, n) => decide (r ≠ RSP) && decide (r < ctx.nreg) &&
    ((ctx.contract.outs.any fun (_, b, n0) =>
      match Lin.isConst (Lin.sub (s.reg r) (Lin.var b)) with
      | some k => decide (0 ≤ k) && decide (b < ctx.nreg) && decide (k + n ≤ n0)
      | none => false) ||
     (match frameAt s r with
      | some o =>
        s.q.fq.all (fun cell => decide (cell + 8 ≤ o) || decide (o + (n : Int) ≤ cell)) &&
        s.q.frq.all (fun (fo, flen, feb) => decide (fo + ((flen * feb : Nat) : Int) ≤ o) || decide (o + (n : Int) ≤ fo))
      | none => false))) &&
  c.regions.all (fun (r, l) => c.hiddenAt r || runClean ctx s r l) &&
  c.traceExprs.all (callExprClean ctx s c)

/-- Is the returned number (register 0) known to depend only on what this caller's `trace depends on` line
lists after calling `c`?
- `returns E`: yes when `E` is clean at the call (`callExprClean`).
- `returns r` with no `result depends on`: yes (`callQuiet` already ensured `c`'s trace inputs are clean).
- `returns r` with `result depends on` (`resultHidden = some rh`): yes when `c.forResult rh` is also quiet at the call. -/
def callReturnsClean (ctx : Ctx) (s : Sym) (c : Contract) : Bool :=
  match c.returns with
  | some e => callExprClean ctx s c e
  | none =>
    if c.resultFollowsTrace then true
    else if c.result.isSome then
      match c.resultHidden with
      | some rh => callQuiet ctx s (c.forResult rh)
      | none => false
    else false

/-- What is known not to be marked after a call: the stack pointer; the number returned, where
`cleanRet` holds; each register a callee keeps that was not marked before; each cell of the frame
not marked before that is not below the stack pointer; and each unmarked frame byte interval above `sp`
(plus `cleanOut` when the call itself ensured a trace-clean local buffer). -/
def afterCallQ (cleanRet : Bool) (c : Contract) (s : Sym) (cleanOut : Option (Int × Nat × Nat)) : SMarks :=
  { regq := (if cleanRet then [c.retReg, RSP] else [RSP]) ++ s.q.regq.filter c.keeps.contains,
    fq := match s.sp with
      | some sp => s.q.fq.filter fun c => decide (sp ≤ c)
      | none => [],
    frq := (match cleanOut with | some r => [r] | none => []) ++
      match s.sp with
      | some sp => s.q.frq.filter fun (o, _, _) => decide (sp ≤ o)
      | none => [] }

/-- The state whose marks a call is judged by: where the called function is given a part of the frame to
write, the cells and intervals of the frame that do not lie apart from that part are no longer known not to be marked
(the called function may write marked bytes there). Those that lie apart from every such part stay. -/
def quietAtCall (s : Sym) (c : Contract) : Sym :=
  let apart (cell : Int) : Bool := c.outs.all fun x =>
    match frameAt s x.2.1 with
    | some o => decide (cell + 8 ≤ o) || decide (o + (x.2.2 : Int) ≤ cell)
    | none => true
  let apartR (iv : Int × Nat × Nat) : Bool := c.outs.all fun x =>
    match frameAt s x.2.1 with
    | some o => decide (iv.1 + ((iv.2.1 * iv.2.2 : Nat) : Int) ≤ o) || decide (o + (x.2.2 : Int) ≤ iv.1)
    | none => true
  { s with q := { s.q with fq := s.q.fq.filter apart, frq := s.q.frq.filter apartR } }

def callTraceRefusal (s : Sym) (c : Contract) : String :=
  match c.cleanAtEntry.find? (fun r => !s.q.regq.contains r) with
  | some r => s!"the callee's contract lets its trace depend on {c.regName r}, which may depend on values kept out of the trace by the caller"
  | none => "cannot show that the callee's buffers, frame writes and trace expressions respect the caller's trace contract"

/-- The machine and return link agree. The stack pointer has moved from entry by a multiple of
16 bytes on AArch64 or 8 on x86-64. -/
def callFits (ctx : Ctx) (s : Sym) (i : Instr) (c : Contract) : Bool :=
  c.arm64 == ctx.contract.arm64 && (callLink i == c.link &&
    match s.sp with
    | some sp => decide (sp % (if c.arm64 then 16 else 8) = 0)
    | none => false)

/-- Check whether a tail call to `c` is valid at state `s`: non-self target, same architecture, stack pointer
restored to entry (`sp = 0`) and clean, AArch64 link register restored and clean, every register and
vector register this function promises to preserve restored and also preserved by `c`, no table of lane
addresses, and no callee input or output pointing into this function's dead stack frame. -/
def tailFits (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : Bool :=
  ctx.selfName != some name &&
  c.arm64 == ctx.contract.arm64 &&
  s.sp == some 0 &&
  s.q.regq.contains RSP &&
  (!ctx.contract.arm64 || (s.reg LINK == Lin.var LINK && s.q.regq.contains LINK)) &&
  (ctx.contract.keeps.all fun r => s.reg r == Lin.var r && c.keeps.contains r) &&
  (ctx.contract.keepsVec.all fun v => s.vecIntact.contains v && c.keepsVec.contains v) &&
  c.lanes.isEmpty &&
  c.valArrays.isEmpty &&
  c.postFacts.isEmpty &&
  ctx.contract.postFacts.isEmpty &&
  (c.outs.all fun x => (frameAt s x.2.1).isNone) &&
  (c.fixeds.all fun x => (frameAt s x.2.1).isNone)

/-- Entry preconditions at a tail call: callee stack fits with zero extra return-address slot (`extra = 0`),
plus callee `mbounds`, `atLeast`, `preLines`, `aligns`, and `disjoint`. -/
def tailPreOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit := do
  stackFitsMAt ctx s 0 0 c
  callMboundsOk ctx s 0 c
  callRegBoundsOk ctx s 0 c
  callScalarPreOk ctx s c

/-- A tail call: checks `tailFits`, `needsOf`, `symKnow`, `tailPreOk`, `symCall'`, `callDisjointOk`,
`callQuiet`, `resultFollowsTrace` on `retReg`, and `symReturn` on the resulting post-call state. -/
def symTail (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V Unit := do
  if !tailFits ctx s name c then
    refuse "a tail call requires the same machine, sp at entry, preserved registers and link restored and kept by the callee, and no stack-frame operand"
  else do
    needsOf ctx s c
    let s ← symKnow (ctx.advice.call · c) KNOWN s
    tailPreOk ctx s c
    let s' ← symCall' ctx s c
    callDisjointOk ctx s c
    if !callQuiet ctx (quietAtCall s c) c then
      refuse s!"at a tail call, {callTraceRefusal s c}"
    else
      let cleanRet := callReturnsClean ctx (quietAtCall s c) c
      let q' := afterCallQ cleanRet c (quietAtCall s c) none
      if ctx.contract.resultFollowsTrace && !q'.regq.contains ctx.contract.retReg then
        refuse "at a tail call, the returned value may depend on data kept out of the trace"
      else
        symReturn ctx { s' with q := q' }

/-- An instruction's symbolic transition after its processor feature requirement is checked. -/
def symNextBody (ctx : Ctx) (s : Sym) (i : Instr) : V (List (Sym × Next)) :=
  match callTarget i with
  | some name =>
    match ctx.callees.lookup name with
    | none => refuse s!"a call of {name}, which is not a function shown before this one"
    | some c =>
      if !callFits ctx s i c then
        refuse (if c.arm64 != ctx.contract.arm64 || callLink i != c.link then
          "caller and callee must agree on the machine and return link"
        else s!"at a call, the stack offset from entry must be a known multiple of {if c.arm64 then 16 else 8} bytes")
      else do
      needsOf ctx s c
      let s ← symKnow (ctx.advice.call · c) KNOWN s
      let s' ← symCall ctx s name c
      if !callQuiet ctx (quietAtCall s c) c then
        refuse s!"at a call, {callTraceRefusal s c}"
      else
        let cleanRet := callReturnsClean ctx (quietAtCall s c) c
        let cleanOut := callCleanFrameOut ctx (quietAtCall s c) c
        if c.postFacts.any (fun e => e.hasOr && !e.namesOk (postFactCleanAtCall c (quietAtCall s c).q cleanRet) []) then
          refuse "a disjunctive `postfact` may only depend on values allowed in the trace"
        else do
          let gs ← supposeMany ctx (callPostEnv c s s') [s'] c.postFacts
          let q' := afterCallQ cleanRet c (quietAtCall s c) cleanOut
          pure (gs.map fun g => ({ g with q := q' }, .at i.next))
  | none =>
    match tailTarget i with
    | some name =>
      match ctx.callees.lookup name with
      | none => refuse s!"a tail call of {name}, which is not a function shown before this one"
      | some c => do
        symTail ctx s name c
        pure []
    | none => symInstr ctx s i

/-- An instruction: check its processor feature requirement (same coverage rule as calls), then run it. -/
def symNext (ctx : Ctx) (s : Sym) (i : Instr) : V (List (Sym × Next)) :=
  match i.need with
  | some what =>
    if !needCovered ctx s what then
      refuse s!"instruction needs `{what}` of the processor, which this function's contract does not cover"
    else symNextBody ctx s i
  | none => symNextBody ctx s i

def Place.hasFrameOff (p : Place) (o : Int) : Bool :=
  p.frameVars.any fun no => no.2 == o

def Place.isGenFrame (p : Place) (o : Int) : Bool :=
  p.hasFrameOff o && !p.frameKeep.contains o

def Place.isDroppedFrame (p : Place) (o : Int) : Bool :=
  p.isGenFrame o || p.frameDrop.contains o

def Place.isDroppedRun (p : Place) (off : Int) (len : Nat) : Bool :=
  p.frameDrop.any (fun c => decide (c < off + (len : Int)) && decide (off < c + 8)) ||
  p.frameVars.any (fun no => !p.frameKeep.contains no.2 && decide (no.2 < off + (len : Int)) && decide (off < no.2 + 8))

def Place.isDroppedFrameRun (p : Place) (fr : FrameRun) : Bool :=
  p.isDroppedRun fr.off fr.byteLen

def Place.genFrameVars (p : Place) : List Int :=
  (p.frameVars.filter fun no => !p.frameKeep.contains no.2).map Prod.snd

def frameVarsPresent (fvs : List (String × Int)) (s : Sym) : Bool :=
  fvs.all fun no => (s.frame.lookup no.2).isSome

abbrev localEnv (ctx : Ctx) (names : List (String × Nat)) (frameVars : List (String × Int)) (s : Sym) : List (String × SVal) :=
  names.map (fun (n, r) => (n, SVal.lin (s.reg r))) ++
  frameVars.map (fun (n, o) => (n, SVal.lin ((s.frame.lookup o).getD (Lin.const 0)))) ++
  symEnv ctx.contract

def placeEnv (ctx : Ctx) (p : Place) (s : Sym) : List (String × SVal) :=
  localEnv ctx p.names p.frameVars s

/-- What is known at entry: each register a number below 2^64; the frame the contract allows and the return
address lie in memory; so does each run of bytes given, to read or to write; a number the contract bounds is
below its bound, and one it asks to be no less than another is so; the blocks a table's addresses point to
lie in memory, and end at least 64 bytes below 2^64 (they lie apart from the frame and from the bytes of the
address to return to: so they do where there is such a byte, as there always is on x86-64).
An arithmetic proof cites the rows themselves, not their positions in this list. -/
def entryFacts (ctx : Ctx) : List Row :=
  ((List.range ctx.nreg).map ranged).flatten ++
  [Lin.sub (Lin.var RSP) (Lin.const ctx.contract.stack), Lin.sub (Lin.const (2 ^ 64 - 1 - (ctx.contract.slot : Int))) (Lin.var RSP)] ++
  (ctx.contract.regions.map fun (base, len) => Lin.sub (Lin.sub (Lin.const (2 ^ 64)) (Lin.var base)) len.row) ++
  (ctx.contract.outs.map fun (_, base, n) => Lin.sub (Lin.const (2 ^ 64 - (n : Int))) (Lin.var base)) ++
  (ctx.contract.bounds.filterMap fun (name, b) => (ctx.contract.regOf name).map fun r => Lin.sub (Lin.const ((b : Int) - 1)) (Lin.var r)) ++
  (ctx.contract.fixeds.map fun (_, base, n) => Lin.sub (Lin.const (2 ^ 64 - (n : Int))) (Lin.var base)) ++
  (ctx.contract.atLeast.filterMap fun (name, k) => (ctx.contract.regOf name).map fun r => Lin.sub (Lin.var r) (Lin.const k)) ++
  (ctx.contract.tables.filterMap fun (_, _, count, l) =>
    if 0 < count ∧ 0 < ctx.contract.stack + ctx.contract.slot then some (Lin.sub (Lin.const (2 ^ 64 - 64)) (Lin.scale 64 (Lin.var l))) else none) ++
  (ctx.contract.preLines.map fun (k, ts) => preLineRow ctx.contract Lin.var k ts)

/-- Where the function's file has data: the data's address is a number from 0 up, and the data ends below
2^64. These rows use the symbolic column reserved for the data address. -/
def dataFacts (ctx : Ctx) : List Row :=
  if ctx.data.isEmpty then []
  else [Lin.var (dataVar ctx), Lin.sub (Lin.const (2 ^ 64 - 1 - (ctx.data.length : Int))) (Lin.var (dataVar ctx))]

/-- Add entry quotient/bound facts `r + el * (l / ch) < 2^64` for every read-only `valArray` argument. -/
def addValArrayFacts (s : Sym) : List (String × Nat × Nat × Nat × Nat) → Sym
  | [] => s
  | (_, r, l, ch, el) :: more =>
    let d := symDivide s (Lin.var l) (ch : Int)
    let s1 := { d.2.2 with facts := Lin.sub (Lin.const top) (Lin.add (Lin.var r) (Lin.scale (el : Int) d.1)) :: d.2.2.facts }
    addValArrayFacts s1 more

def initMuts (ctx : Ctx) : List (MutKey × (SVal × Bool)) :=
  (List.range ctx.contract.outs.length).filterMap fun w =>
    if mutRun ctx w then
      match ctx.contract.outs[w]? with
      | some (nm, _, _) => some (.out w, (.inRun w, !ctx.contract.hidden.contains nm))
      | none => none
    else none

def entrySym (ctx : Ctx) : Sym :=
  addValArrayFacts
    { reg := Lin.var, zf := .unknown, cf := .unknown, frame := [], facts := entryFacts ctx ++ dataFacts ctx, bytes := [], spec := [], nvars := ctx.nreg + 1,       -- (the unknown after the registers': where the file's data lies)
      wrote := [], intact := List.range ctx.contract.outs.length,
      vecIntact := ctx.contract.keepsVec,
      muts := initMuts ctx,
      q := { regq := ctx.contract.cleanAtEntry ++ ctx.contract.link.toList } }      -- (and the register that holds the address to return to, where one does)
    ctx.contract.valArrays

/-- Check whether one word-table node at index `i` is well-formed over variables `< n`. -/
def nodeOk (n i : Nat) : Node → Bool
  | .atom r => decide (r.coeff.length ≤ n)
  | .rotr a k => decide (a < i) && decide (k ≤ 32)
  | nd => nd.parts.all (· < i)

/-- Length of the longest prefix of `arr` whose nodes are well-formed over variables `< n`. -/
def tabBoundedLen (n : Nat) (arr : Array Node) : Nat :=
  let rec go (i : Nat) : Nat :=
    if h : i < arr.size then
      if nodeOk n i arr[i] then go (i + 1) else i
    else i
  termination_by arr.size - i
  go 0

/-- Build the longest prefix of `t` whose nodes are well-formed over variables `< n`. -/
def tabPrefixBounded (n : Nat) (t : Tab) : Tab :=
  let k := tabBoundedLen n t.arr
  let arr := t.arr.extract 0 k
  let idx := (arr.foldl (init := (0, (∅ : Std.HashMap Node Nat))) fun (i, m) nd => (i + 1, m.insert nd i)).2
  { arr := arr, idx := idx }

/-- Check that every node in `t` is well-formed over variables `< n` (WFT, bounded atoms, rotrs ≤ 32). -/
def tabAllOk (n : Nat) (t : Tab) : Bool :=
  (List.range t.arr.size).all fun i =>
    match t.arr[i]? with
    | some nd => nodeOk n i nd
    | none => false

/-- Check that `b` extends `a` (every existing word-table entry in `a` is unchanged in `b`). -/
def tabExtCheck (a b : Tab) : Bool :=
  a.arr.size ≤ b.arr.size && (List.range a.arr.size).all fun i => b.arr[i]? == a.arr[i]?

/-- Extract kept vector bindings from `vec` whose lanes are 4 or 16 word IDs all `< maxTab`. -/
def keptVecOf (keepVec : List Nat) (maxTab : Nat) (vec : List (Nat × List Nat)) : List (Nat × List Nat) :=
  keepVec.filterMap fun r =>
    match vec.lookup r with
    | some ids => if (ids.length == 4 || ids.length == 16) && ids.all (· < maxTab) then some (r, ids) else none
    | none => none

/-- The state that stands for every coming to the place on a path that first came there in `s`: the kept
registers, kept vector registers, and the frame as in `s`, every other register any number below 2^64. What `s` knows of the
unknowns it has (its facts, the bytes of the runs given, the values of uses of definitions) is still so:
those unknowns are what they were. -/
def Sym.general (n : Nat) (p : Place) (s : Sym) : Sym :=
  let fBase := s.nvars + n
  let gSlots := p.genFrameVars
  let fKept := s.frame.filter fun c => !p.isDroppedFrame c.1
  let fGen := (List.range gSlots.length).map fun k => (gSlots.getD k 0, Lin.var (fBase + k))
  { reg := fun r => if p.keep.contains r then s.reg r else Lin.var (s.nvars + r),
    zf := .unknown, cf := .unknown,
    frame := fGen ++ fKept,
    frameRuns := s.frameRuns,
    bytes := s.bytes, spec := s.spec,
    nvars := fBase + gSlots.length,
    wrote := if p.carriesOutput then s.wrote else [],
    range := if p.carriesOutput then s.range else none,
    muts := [],
    mutBytes := s.mutBytes,
    tab := s.tab,   -- (kept vector registers from `first.vec` survive; other vectors are said by the place's lanes)
    vec := s.vec,
    vecIntact := s.vecIntact,
    known := s.known,
    facts :=
      (((List.range n).filter fun r => !p.keep.contains r).map fun r => ranged (s.nvars + r)).flatten ++
      ((List.range gSlots.length).map fun k => ranged (fBase + k)).flatten ++
      s.facts }

/-! ### What a place says of vector registers -/

/-- The names at a place, on words: a name the place gives is the row of its register; then the contract's. -/
def placeW (ctx : Ctx) (p : Place) (s : Sym) : List (String × WVal) :=
  p.names.map (fun nr => (nr.1, WVal.num (s.reg nr.2))) ++ wenv ctx.contract

/-- The terms the state holds in lane `i` of these vector registers, where it holds one for each. -/
def laneTerms (s : Sym) (i : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | r :: more =>
    match (s.vec.lookup r).bind (·[i]?), laneTerms s i more with
    | some a, some rest => some (a :: rest)
    | _, _ => none

/-- What the place says of lane `i` is so of this state: the words the definition gives, worked out on the
terms, are the terms the registers hold in that lane. (No proof is read here.) -/
def laneShown (ctx : Ctx) (look : Node → Option Nat) (env : List (String × WVal)) (s : Sym) (L : PlaceLanes) (i : Nat) : Bool :=
  match weval ctx look s WFUEL ((L.x, .int i) :: env) (.call L.f L.args) with
  | some (.list l) =>
    match wordIds look l, laneTerms s i L.regs with
    | some ids, some held => ids == held
    | _, _ => false
  | _ => false

/-- Apply an optional function to every element of a list, failing on the first `none`. -/
def mapSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: more =>
    match f a, mapSome f more with
    | some b, some rest => some (b :: rest)
    | _, _ => none

/-- The terms of the sixteen words the place says a cell holds, where each is a term of the table. -/
def cellIds (ctx : Ctx) (look : Node → Option Nat) (env : List (String × WVal)) (s : Sym) (C : PlaceCell) : Option (List Nat) :=
  mapSome (fun (i : Nat) =>
    match weval ctx look s WFUEL ((C.x, .int i) :: env) C.e with
    | some (.word xs) => (idOf look xs).filter fun a => decide (a < s.tab.size)
    | _ => none) (List.range 16)

/-- Where the cell lies: so far above the stack pointer the state holds, counted as the frame's cells are. -/
def cellRow (s : Sym) (C : PlaceCell) : Row := Lin.add (frameOffset (s.reg RSP)) (Lin.const C.off)

/-- What the place says of a cell of the frame is so of this state: the state holds a vector stored there,
and its terms are the words the place says. (No proof is read here.) -/
def cellShown (ctx : Ctx) (p : Place) (s : Sym) (C : PlaceCell) : Bool :=
  match cellIds ctx s.tab.find (placeW ctx p s) s C, s.spill.find? fun (o, _) => o == cellRow s C with
  | some ids, some (_, held) => ids == held
  | _, _ => false

/-- What the place says of a cell of the frame, taken as known of the general state: the cell holds the
words the place says, as terms worked out in that state. -/
def supposeCell (ctx : Ctx) (p : Place) (g : Sym) (C : PlaceCell) : V Sym :=
  match cellIds ctx g.tab.find (placeW ctx p g) g C with
  | some ids => pure { g with spill := (cellRow g C, ids) :: g.spill }
  | none => refuse "what a place says of a cell of the frame is not followed in its general state"

/-- What the place says of vector registers is so of this state, lane by lane. -/
def lanesShown (ctx : Ctx) (p : Place) (s : Sym) (L : PlaceLanes) : Bool :=
  (List.range 16).all fun i => laneShown ctx s.tab.find (placeW ctx p s) s L i

/-- The things the place's definition is used with in lane `i`, as keys: in the state `g`. -/
def laneKey (ctx : Ctx) (look : Node → Option Nat) (env : List (String × WVal)) (g : Sym) (L : PlaceLanes) (i : Nat) : Option (List Key) :=
  match wevalList (weval ctx look g WFUEL ((L.x, .int i) :: env)) L.args with
  | some vs =>
    match flatKeys look vs with
    | some keys => if keys.all (Key.ok g.nvars g.tab.size) then some keys else none
    | none => none
  | none => none

/-- The state with what a place says of vector registers taken as known. Each word of each lane is a new
unknown: with `m` registers, the unknown `g.nvars + m * i + k` is the word in lane `i` of the `k`-th of
them. The registers hold those words, and the definition, used with the things of each lane (`keys`: lane
by lane), is known to be that lane's words. (No fact is added of the unknowns: they are used as words only.) -/
def Sym.withLanes (g : Sym) (L : PlaceLanes) (keys : List (List Key)) : Sym :=
  let m := L.regs.length
  let made := termsOf wAtom ((List.range (16 * m)).map fun u => Lin.var (g.nvars + u)) g.tab
  { g with
    nvars := g.nvars + 16 * m, tab := made.2,
    vec := ((List.range m).map fun k => (L.regs.getD k 0, (List.range 16).map fun i => made.1.getD (m * i + k) 0)) ++ g.vec,
    known := ((List.range 16).map fun i => Known.held L.f (keys.getD i []) ((List.range m).map fun k => made.1.getD (m * i + k) 0)) ++ g.known }

/-- What the place says of vector registers, taken as known of the general state. -/
def supposeLanes (ctx : Ctx) (p : Place) (g : Sym) (L : PlaceLanes) : V Sym :=
  if L.f == "len" || own.contains L.f then refuse "a place's lanes are said by a definition of the specification"
  else
    match mapSome (laneKey ctx g.tab.find (placeW ctx p g) g L) (List.range 16) with
    | some keys => pure (g.withLanes L keys)
    | none => refuse "what a place says of vector registers is not followed in its general state"

/-- The boundary already held for the run `w` with the list `f(vs)` by an earlier coming to the place; where
nothing is held of that, `0` for a prefix range or `hi` for a suffix range. -/
def rangeBase (s : Sym) (w : Nat) (f : String) (vs : List SVal) (hi : Nat) (fromStart : Bool) (eb : Nat := 1) : Row :=
  match s.range with
  | some rg => if rg.w == w && rg.f == f && rg.args == vs && rg.fromStart == fromStart && rg.elemBytes == eb then rg.lo
               else if fromStart then Lin.const 0 else Lin.const hi
  | none => if fromStart then Lin.const 0 else Lin.const hi

/-- The most places a place's range may grow by at one coming there. -/
def GROW : Int := 64

/-- Shared header for `rangeShown` and `supposeRange`: check stack slots, locate the output run,
evaluate `lo`, and canonicalize any forwarding `(each ...)` call to its leaf definition `(f', vs)`. -/
abbrev evalRangeHeader (ctx : Ctx) (p : Place) (s : Sym) (run : String) (lo : SExpr) (f : String) (args : SExpr) :
    V (Nat × Nat × Row × String × List SVal × Sym) :=
  if !frameVarsPresent p.frameVars s then
    refuse s!"at the place {p.pc} a stack slot is not initialized"
  else
  match findOutNamed run ctx.contract.outs 0 with
  | none => refuse "a place says what is written of what is no run given to write"
  | some (w, n) => do
    let env := placeEnv ctx p s
    let (lo, s) ← seval ctx env s lo
    let (lo, s) ← numberV ctx (opener ctx DEEP) s lo
    let (f', vs, s) ← resolveEachCall ctx "a place says what is written by what is no list made thing by thing from 0 on" DEEP env s (.call f args)
    pure (w, n, lo, f', vs, s)

/-- What the place says a loop has written is so of this state: the places in the prefix (`0..lo`) or suffix
(`lo..hi`) not already held written by an earlier coming (`Sym.range`) are known written, each with the
list's thing. -/
def rangeShown (ctx : Ctx) (p : Place) (s : Sym) : V (Option RangeF × Sym) :=
  match p.wrote with
  | none => pure (none, s)
  | some (run, lo, f, args, fromStart) => do
    let (w, n, lo, f', vs, s) ← evalRangeHeader ctx p s run lo f args
    match eachOfStrided ctx f' vs.length with
    | none => refuse "a place says what is written by what is no list made thing by thing from 0 on"
    | some (params, x, b, hi, eb) =>
      if n < hi * eb then refuse "a place says more is written than the run has places"
      else do
        entail s.facts lo
        let base := rangeBase s w f' vs hi fromStart eb
        let diff := if fromStart then Lin.sub lo base else Lin.sub base lo
        let start := if fromStart then base else lo
        match constOf s.facts diff with
        | some k =>
          if k < 0 || GROW < k then refuse "a place: what is written does not reach from where the place says"
          else do
            let s ← filled ctx (params.zip vs) x b w start eb false 0 k.toNat s
            pure (some ⟨w, lo, f', vs, fromStart, eb, []⟩, s)
        | none => refuse "a place: where the written places begin is not known by a number from where they began before"

/-- In the state that stands for every coming to the place: what the place says a loop has written is taken
as known. -/
def supposeRange (ctx : Ctx) (p : Place) (g : Sym) : V Sym :=
  match p.wrote with
  | none => pure g
  | some (run, lo, f, args, fromStart) => do
    let (w, _, lo, f', vs, g) ← evalRangeHeader ctx p g run lo f args
    if mutRun ctx w then
      refuse "a place `wrote` range on a byte-mode mutable run: not here yet"
    else
    match eachOfStrided ctx f' vs.length with
    | none => refuse "a place says what is written by what is no list made thing by thing from 0 on"
    | some (_, _, _, _, eb) => pure { g with range := some ⟨w, lo, f', vs, fromStart, eb, []⟩ }

/-- Check that a place's `mut` clauses name distinct mutable runs. -/
def noDupMutRuns : List (String × SExpr × Bool) → Bool
  | [] => true
  | (nm, _, _) :: rest => !rest.any (fun m => m.1 == nm) && noDupMutRuns rest

/-- Check one `mut NAME EXPR [quiet]` clause on arrival at a loop or join place. -/
def mutShownOne (ctx : Ctx) (kind : String) (p : Place) (env : List (String × SVal)) (s : Sym) (clause : String × SExpr × Bool) : V Sym :=
  let (runNm, expr, quiet) := clause
  match findOutNamed runNm ctx.contract.outs 0 with
  | none => refuse s!"at the {kind} {p.pc} mutable run {runNm} is not an output of this function"
  | some (w, n) =>
    if !mutRun ctx w then
      refuse s!"at the {kind} {p.pc} run {runNm} is not a byte-mode mutable run"
    else
      match s.muts.lookup (.out w) with
      | none => refuse s!"at the {kind} {p.pc} mutable run {runNm} is not available here"
      | some (mvAct, bcAct) =>
        if quiet && !mutAllClean bcAct mvAct then
          refuse s!"at the {kind} {p.pc} mutable run {runNm} may depend on values kept out of the trace"
        else do
          let (mvSpec, s1) ← evalMutSpec ctx n (peelPuts mvAct).1 MUT_FUEL env s expr
          mutEq ctx s1 mvAct mvSpec

/-- Check all `mut` clauses of a place on arrival. -/
def mutShown (ctx : Ctx) (kind : String) (p : Place) (env : List (String × SVal)) (s : Sym) : V Sym :=
  if !noDupMutRuns p.muts then
    refuse s!"at the {kind} {p.pc} a mutable run appears twice in `mut` clauses"
  else
    fold (mutShownOne ctx kind p env) s p.muts

/-- Assume one `mut NAME EXPR [quiet]` clause at a generalized loop/join head. -/
def supposeMut (ctx : Ctx) (p : Place) (g0 g : Sym) (clause : String × SExpr × Bool) : V Sym :=
  let (runNm, expr, quiet) := clause
  match findOutNamed runNm ctx.contract.outs 0 with
  | none => refuse s!"at the place {p.pc} mutable run {runNm} is not an output of this function"
  | some (w, n) =>
    if !mutRun ctx w then
      refuse s!"at the place {p.pc} run {runNm} is not a byte-mode mutable run"
    else do
      let (mv, g1) ← evalPlaceMut ctx n true MUT_FUEL (placeEnv ctx p g0) g expr
      pure { g1 with muts := setMut g1.muts (.out w) (setMutPutClean quiet mv) quiet }

/-- Apply the non-fact place clauses (lanes, cells, range, muts) to one generalized branch state `g`. -/
def finishGeneralBranch (ctx : Ctx) (p : Place) (g0 g : Sym) : V Sym := do
  let g ← fold (supposeLanes ctx p) g p.lanes
  let g ← fold (supposeCell ctx p) g p.cells
  let g ← supposeRange ctx p g
  fold (supposeMut ctx p g0) g p.muts

/-- Monadic map over a list inside `V`, preserving left-to-right order. -/
def mapV {α β : Type} (f : α → V β) : List α → V (List β)
  | [] => pure []
  | a :: rest => do
    let b ← f a
    let bs ← mapV f rest
    pure (b :: bs)

/-- Build generalized symbolic state(s) from snapshot `first` at loop/join place `p`, returning `(g0, gs)`.
Disjunctive `p.facts` split into up to `MAX_DISJ_BRANCHES` live branches (with contradictory branches pruned). -/
def buildGeneralPlace (ctx : Ctx) (kind : String) (p : Place) (first : Sym) : V (Sym × List Sym) := do
  let g0 := first.general ctx.nreg p
  if !frameVarsPresent p.frameVars g0 then
    refuse s!"at the {kind} {p.pc} a stack slot is not initialized"
  else if !noDupMutRuns p.muts then
    refuse s!"at the {kind} {p.pc} a mutable run appears twice in `mut` clauses"
  else do
    let gs ← supposeMany ctx (placeEnv ctx p g0) [g0] p.facts
    let gs ← mapV (finishGeneralBranch ctx p g0) gs
    pure (g0, gs)

/-- Whether every written output byte in `firstW` is still held in `curW` (allowing plain-equal rows). -/
def wroteMatches (facts : List Row) (firstW curW : List (Nat × Row × Row)) : Bool :=
  firstW.all fun (w1, o1, x1) =>
    curW.any fun (w2, o2, x2) =>
      w1 == w2 && (o1 == o2 || plainEq facts o1 o2) && (x1 == x2 || plainEq facts x1 x2)

/-- Whether `curR` still holds every range fact present in `firstR` (allowing a plain-equal boundary row). -/
def rangeMatches (facts : List Row) (firstR curR : Option RangeF) : Bool :=
  match firstR, curR with
  | none, _ => true
  | some _, none => false
  | some r1, some r2 =>
    r1.w == r2.w && r1.f == r2.f && r1.args == r2.args && r1.fromStart == r2.fromStart &&
    r1.elemBytes == r2.elemBytes && r1.bounds == r2.bounds &&
    (r1.lo == r2.lo || plainEq facts r1.lo r2.lo)

/-- Shared arrival checks for loop places (`kind = "place"`) and join places (`kind = "join place"`). -/
def arriveCommon (ctx : Ctx) (kind again vecMsg : String) (p : Place) (first s : Sym) : V Sym :=
  match p.keep.find? fun r => s.reg r != first.reg r with
  | some r => refuse s!"at the {kind} {p.pc} register {r} does not hold what it held on first coming there"
  | none =>
  if !(first.q.regq.all s.q.regq.contains) then refuse s!"at the {kind} {p.pc} register {(first.q.regq.find? fun r => !s.q.regq.contains r).getD 0} may depend on values kept out of the trace, which it did not on first coming there"
  else
  if !(first.q.fq.all s.q.fq.contains) then refuse s!"at the {kind} {p.pc} stack slot {(first.q.fq.find? fun c => !s.q.fq.contains c).getD 0} may depend on values kept out of the trace, which it did not on first coming there"
  else
  if !(first.q.frq.all s.q.frq.contains) then refuse s!"at the {kind} {p.pc} a local buffer may depend on values kept out of the trace, which it did not on first coming there"
  else
  if !(first.frame.all fun cell => s.frame.contains cell) then refuse s!"at the {kind} {p.pc} stack slot {(first.frame.find? fun cell => !s.frame.contains cell).map Prod.fst |>.getD 0} does not hold what it held on first coming there"
  else if !(first.frameRuns.all fun fr => s.frameRuns.contains fr) then refuse s!"at the {kind} {p.pc} a local buffer written before the {kind} was modified"
  else if p.carriesOutput && !wroteMatches s.facts first.wrote s.wrote then refuse s!"at the {kind} {p.pc} an output byte written before the {kind} was modified"
  else if p.carriesOutput && !rangeMatches s.facts first.range s.range then refuse s!"at the {kind} {p.pc} an output range written before the {kind} was modified"
  else if !(frameVarsPresent p.frameVars s) then refuse s!"at the {kind} {p.pc} a stack slot is not initialized"
  else if !(first.vecIntact.all s.vecIntact.contains) then refuse vecMsg
  else if !(first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) then
    refuse s!"at the {kind} {p.pc} vector register {(first.vec.find? fun kv => s.vec.lookup kv.1 != some kv.2).map Prod.fst |>.getD 0} does not hold what it held on first coming there"
  else if !first.vec.isEmpty && !tabExtCheck first.tab s.tab then
    refuse s!"at the {kind} {p.pc} vector word table changed across arrivals"
  else do
    let s1 ← fold (establish ctx (placeEnv ctx p s)) s p.facts
    if !(p.lanes.all (lanesShown ctx p s1)) then refuse s!"at the {kind} {p.pc} the vector registers are not shown to hold what the place says{again}"
    else if !(p.cells.all (cellShown ctx p s1)) then refuse s!"at the {kind} {p.pc} a cell of the frame is not shown to hold what the place says{again}"
    else do
      let (_, s1) ← rangeShown ctx p s1
      mutShown ctx kind p (placeEnv ctx p s) s1

/-- Evaluate and check `decreases >= 0` on every surviving generalized branch. -/
def evalGeneralDecreases (ctx : Ctx) (p : Place) (g0 : Sym) : List Sym → V (List (Sym × Row))
  | [] => pure []
  | g :: rest => do
    let (d, g1) ← seval ctx (placeEnv ctx p g0) g p.decreases
    match d with
    | .val (.lin d) => do
      entail g1.facts d
      let more ← evalGeneralDecreases ctx p g0 rest
      pure ((g1, d) :: more)
    | _ => refuse "a place's number that decreases is no number"

/-- On first coming to the place: what holds there is shown of this state; then the state(s) that stand for
every coming there, of which the place's facts are taken as known, and each branch's number that decreases,
shown to be no less than zero. Given back with them: the state as it first came, with which every later
coming is compared. -/
def generalize (ctx : Ctx) (p : Place) (s : Sym) : V (List (Sym × Row) × Sym) :=
  if !p.keep.contains RSP || p.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
     !frameVarsPresent p.frameVars s || (!p.cells.isEmpty && !ctx.contract.valArrays.isEmpty) then
    refuse "a place must keep the stack pointer, name registers, and have initialized stack slots"
  else do
    let s1 ← fold (establish ctx (placeEnv ctx p s)) s p.facts
    if !(p.lanes.all (lanesShown ctx p s1)) then refuse s!"at the place {p.pc} the vector registers are not shown to hold what the place says"
    else if !(p.cells.all (cellShown ctx p s1)) then refuse s!"at the place {p.pc} a cell of the frame is not shown to hold what the place says"
    else do
      let (_, s1) ← rangeShown ctx p s1
      let s1 ← mutShown ctx "place" p (placeEnv ctx p s) s1
      let keptVec := keptVecOf p.keepVec s1.tab.arr.size s1.vec
      if !(p.keepVec.all fun r => keptVec.any fun kv => kv.1 == r) then
        refuse s!"at the place {p.pc} vector register {(p.keepVec.find? fun r => !keptVec.any fun kv => kv.1 == r).getD 0} is not initialized"
      else do
        let first : Sym := { s1 with frame := s1.frame.filter fun c => !p.isDroppedFrame c.1,
                                     frameRuns := s1.frameRuns.filter fun fr => !p.isDroppedFrameRun fr,
                                     vec := keptVec }
        let (g0, gs) ← buildGeneralPlace ctx "place" p first
        let gds ← evalGeneralDecreases ctx p g0 gs
        pure (gds, first)

/-- On coming to the place again: this state is one the general state stands for (it keeps what the first
coming had in the kept registers and the frame, and the place's facts are shown of it), and the number is
less than `d`, the number of the general state the path began in. -/
def arrive (ctx : Ctx) (p : Place) (first : Sym) (d : Row) (s : Sym) : V Unit := do
  let s1 ← arriveCommon ctx "place" ", on coming there again" "at the place a callee-saved vector register was modified in the loop" p first s
  let (d', s2) ← seval ctx (placeEnv ctx p s) s1 p.decreases
  match d' with
  | .val (.lin d') => entail s2.facts (Lin.sub (Lin.sub d d') (Lin.const 1))
  | _ => refuse "a place's number that decreases is no number"

/-- A place a path has come to: the place, the number of its general state, and the state as the path first
came there. -/
structure Seen where
  place : Place
  d : Row
  first : Sym

/-- A join place already verified in the current scope, with the scope-bounded snapshot `first` shared by all
paths arriving there. -/
structure JoinEntry where
  place : Place
  first : Sym

/-- Of the registers known not to be marked on first coming to a place, those the place does not say may be
marked on a later coming (using `markedResult` during the second pass for `result depends on`). -/
def placeQuiet (ctx : Ctx) (p : Place) (regq : List Nat) : List Nat :=
  let m := if ctx.resultPass then p.markedResult else p.marked
  regq.filter fun r => !m.contains r

/-- Of the stack slots known not to be marked on first coming to a place, those the place does not say may be
marked on a later coming (using `markedFrameResult` during the second pass for `result depends on`). -/
def placeQuietFrame (ctx : Ctx) (p : Place) (fq : List Int) : List Int :=
  let m := if ctx.resultPass then p.markedFrameResult else p.markedFrame
  fq.filter fun o => !m.contains o

/-- Of the clean frame intervals `(off, len, elemBytes)` on first coming to a place, those not overlapping dropped frame slots. -/
def placeQuietFrq (p : Place) (frq : List (Int × Nat × Nat)) : List (Int × Nat × Nat) :=
  frq.filter fun (o, len, eb) => !p.isDroppedRun o (len * eb)

mutual
def svalScoped (nvars : Nat) : SVal → Bool
  | .lin r => decide (r.coeff.length ≤ nvars)
  | .region _ => true
  | .slice _ o l => decide (o.coeff.length ≤ nvars) && decide (l.coeff.length ≤ nvars)
  | .bool _ => true
  | .seq _ _ args _ => svalArgsScoped nvars args
  | .inRun _ => true
  | .put base o v _ => svalScoped nvars base && decide (o.coeff.length ≤ nvars) && decide (v.coeff.length ≤ nvars)
  | .mutCall _ _ args => svalListScoped nvars args

def svalArgsScoped (nvars : Nat) : List (Option SVal) → Bool
  | [] => true
  | none :: rest => svalArgsScoped nvars rest
  | some v :: rest => svalScoped nvars v && svalArgsScoped nvars rest

def svalListScoped (nvars : Nat) : List SVal → Bool
  | [] => true
  | v :: rest => svalScoped nvars v && svalListScoped nvars rest
end

def frameRunScoped (nvars : Nat) (fr : FrameRun) : Bool :=
  svalArgsScoped nvars fr.args

def wroteScoped (nvars : Nat) (e : Nat × Row × Row) : Bool :=
  decide (e.2.1.coeff.length ≤ nvars) && decide (e.2.2.coeff.length ≤ nvars)

def rangeScoped (nvars : Nat) (rg : RangeF) : Bool :=
  decide (rg.lo.coeff.length ≤ nvars) && rg.args.all (svalScoped nvars)

/-- Build the scope-bounded snapshot `first` for a join place `p` from the enclosing scope's `base` state and
the first arriving path state `s`. All kept registers, retained frame cells, and retained `frameRuns` are
checked to refer solely to unknowns already in `base` (`< base.nvars`), so `first` never leaks branch-specific
facts or variables from the first arriving path to sibling paths. Every sibling arrival is then checked by
`arriveCommon` to hold every retained `FrameRun` and `q.frq` entry. -/
def joinFirst (ctx : Ctx) (base s : Sym) (p : Place) : Option Sym :=
  let keptOk := p.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)
  let fr := s.frame.filter fun c => !p.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars)
  let keptFrameOk := p.frameKeep.all fun o => fr.any fun c => c.1 == o
  let firstTab := if p.keepVec.isEmpty then base.tab else tabPrefixBounded base.nvars s.tab
  let tabOk := p.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)
  let keptVec := if p.keepVec.isEmpty then [] else keptVecOf p.keepVec firstTab.arr.size s.vec
  let keptVecOk := p.keepVec.all fun r => keptVec.any fun kv => kv.1 == r
  if !keptOk || !keptFrameOk || !tabOk || !keptVecOk || !p.keep.contains RSP || p.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
     !frameVarsPresent p.frameVars s || (!p.cells.isEmpty && !ctx.contract.valArrays.isEmpty) then none
  else
    let regq := placeQuiet ctx p s.q.regq
    let fq := (placeQuietFrame ctx p s.q.fq).filter fun o => fr.any (fun c => c.1 == o) || p.hasFrameOff o
    let frRuns := s.frameRuns.filter fun r => !p.isDroppedFrameRun r && frameRunScoped base.nvars r
    let frq := (placeQuietFrq p s.q.frq).filter fun (o, len, eb) => frRuns.any fun fr => fr.off == o && fr.len == len && fr.elemBytes == eb
    let normRow (r : Row) : Row := match constOf s.facts r with | some k => Lin.const k | none => r
    let normRange (rg : RangeF) : RangeF := { rg with lo := normRow rg.lo }
    some { base with
      reg := fun r => if p.keep.contains r then s.reg r else base.reg r,
      frame := fr,
      frameRuns := frRuns,
      wrote := if p.carriesOutput then
        if p.dropWrote then base.wrote.filter s.wrote.contains
        else (s.wrote.map fun (w, o, x) => (w, normRow o, normRow x)).filter fun e => !mutRun ctx e.1 && wroteScoped base.nvars e
      else [],
      range := if p.carriesOutput then
        if p.dropWrote then (if base.range == s.range then base.range else none)
        else match s.range with
          | some rg =>
            let rg' := normRange rg
            if !mutRun ctx rg'.w && rangeScoped base.nvars rg' then some rg' else none
          | none => none
      else none,
      tab := firstTab,
      vec := keptVec,
      vecIntact := base.vecIntact.filter s.vecIntact.contains,
      muts := [],
      q := { regq := regq, fq := fq, frq := frq } }

/-- Check that an arriving state `s` at join place `p` satisfies the shared snapshot `first` and every
assertion of `p` (no `decreases` check: join places are acyclic). -/
def arriveJoin (ctx : Ctx) (p : Place) (first : Sym) (s : Sym) : V Unit := do
  let _ ← arriveCommon ctx "join place" "" "at the join place a callee-saved vector register was modified" p first s
  pure ()

/-- Generalize a join place `p` directly from its scope-bounded snapshot `first` (independent of any
particular arriving path), returning all live branches of `p.facts`. -/
def generalizeJoin (ctx : Ctx) (p : Place) (first : Sym) : V (List Sym) := do
  let (_, gs) ← buildGeneralPlace ctx "join place" p first
  pure gs

/-- Peek for a `clear` item for the current `pc` sitting next in the proof stream. -/
def popClear (pc : Nat) : V (Option (Nat × SExpr)) := fun items =>
  match items.line items.next with
  | some (.clear atPc r e) =>
    if atPc == pc then .ok (some (r, e), { items with next := items.next + 1 })
    else .ok (none, items)
  | _ => .ok (none, items)

/-- Prove that register `r` equals specification expression `e` (evaluated in `symEnv ctx.contract`) and
that `e` is computed only from what `ctx.contract`'s `trace depends on` line lists; then mark `r` clean. -/
def symRevealReg (ctx : Ctx) (s : Sym) (r : Nat) (e : SExpr) : V Sym :=
  if !(r < ctx.nreg) then refuse "a trace-clear step names a register out of range"
  else if ctx.contract.traceExprs.isEmpty then
    refuse "a trace-clear step requires a computed value listed in `trace depends on`"
  else if !ctx.contract.traceClean e then
    refuse "a trace-clear step names an expression that may depend on values kept out of the trace"
  else do
    let (res, s1) ← seval ctx (symEnv ctx.contract) s e
    match res with
    | .val (.lin v) => do
      entail s1.facts (Lin.sub v (s1.reg r))
      entail s1.facts (Lin.sub (s1.reg r) v)
      pure { s with q := { s.q with regq := r :: s.q.regq } }
    | .tail c _ => do
      let _ ← specGoal ctx SPEC_FUEL s1 (.value c (s1.reg r))
      pure { s with q := { s.q with regq := r :: s.q.regq } }
    | _ => refuse "a trace-clear step names an expression that is not a number"

def CLEARS : Nat := 16

/-- Consume any `clear` items for `pc` sitting next in the proof stream. -/
def symClears (ctx : Ctx) (pc : Nat) : Nat → Sym → V Sym
  | 0, s => pure s
  | fuel + 1, s => do
    match ← popClear pc with
    | none => pure s
    | some (r, e) => do
      let s' ← symRevealReg ctx s r e
      symClears ctx pc fuel s'

/-- A join can fail even when every register it keeps is in scope. -/
def Place.joinRefusal (p : Place) (nreg nvars : Nat) (s : Sym) : String :=
  let why := match p.keep.find? (fun r => !(decide (r < nreg) && decide ((s.reg r).coeff.length ≤ nvars))) with
    | some r => s!"register {r} depends on a value not in scope"
    | none => if p.keep.contains RSP then "invalid name, slot, vector or cell clause" else "keep must include the stack pointer"
  s!"at the join place {p.pc} {why}"

/-- Where a path goes on after an instruction. At the function's return it ends. At an acyclic join place,
first arrival verifies the shared tail once from the scope-bounded generalized state and records the join in
`jdone`; every subsequent sibling path only checks `arriveJoin` and stops. At a loop place, first arrival
inducts on `decreases` with a fresh inner join scope, and a back-edge checks `arrive`. -/
def onward (ctx : Ctx) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat)
    (go : Bool → Sym → List Seen → List Nat → List JoinEntry → Sym → Nat → V (List JoinEntry))
    (jdone : List JoinEntry) (next : Sym × Next) : V (List JoinEntry) :=
  match next.2 with
  | .returned => pure jdone
  | .at pc' =>
    match ctx.places.find? (fun p => p.pc == pc') with
    | none => go trunk base seen jstack jdone next.1 pc'
    | some p =>
      if p.isJoin then
        if jstack.contains pc' then
          refuse s!"at the join place {pc'} a path returns to it (add `decreases` for a loop)"
        else
          match jdone.find? (fun e => e.place.pc == pc') with
          | some e => do arriveJoin ctx e.place e.first next.1; pure jdone
          | none =>
            match joinFirst ctx base next.1 p with
            | none => refuse (p.joinRefusal ctx.nreg base.nvars next.1)
            | some first => do
              if p.facts.any (fun e => e.hasOr && !e.namesOk (placeCleanName ctx p first.q) []) then
                refuse s!"at the join place {pc'} a disjunctive invariant may only depend on values allowed in the trace"
              else do
                arriveJoin ctx p first next.1
                let gs ← generalizeJoin ctx p first
                let jdone' ← fold (fun jd g =>
                  go false base seen (pc' :: jstack) jd { g with q := { regq := first.q.regq, fq := first.q.fq, frq := first.q.frq } } pc'
                ) jdone gs
                pure (⟨p, first⟩ :: jdone')
      else
        match seen.find? (fun e => e.place.pc == pc') with
        | some e => do arrive ctx e.place e.first e.d next.1; pure jdone
        | none => do
          let q0 : SMarks := { regq := placeQuiet ctx p next.1.q.regq, fq := placeQuietFrame ctx p next.1.q.fq, frq := placeQuietFrq p next.1.q.frq }
          if p.facts.any (fun e => e.hasOr && !e.namesOk (placeCleanName ctx p q0) []) then
            refuse s!"at the place {pc'} a disjunctive invariant may only depend on values allowed in the trace"
          else do
            let (gds, first) ← generalize ctx p next.1
            each (fun gd => do
              let g0 := { gd.1 with q := q0 }
              let _ ← go true g0 (⟨p, gd.2, { first with q := q0 }⟩ :: seen) [] [] g0 pc'
              pure ()
            ) gds
            pure jdone

/-- Explore successor states sequentially; while on the straight-line trunk (`trunk = true` and no
enclosing join entry in `jdone`), advance the join scope `base` to the sole surviving successor so
pre-branch local buffers (`frameRuns`) and values survive downstream `join invariant` places. -/
def exploreNexts (ctx : Ctx)
    (go : Bool → Sym → List Seen → List Nat → List JoinEntry → Sym → Nat → V (List JoinEntry))
    (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) :
    List JoinEntry → List (Sym × Next) → V (List JoinEntry)
  | jdone, [] => pure jdone
  | jdone, [nx] =>
    if trunk && jdone.isEmpty then onward ctx true nx.1 seen jstack go [] nx
    else onward ctx trunk base seen jstack go jdone nx
  | jdone, nx :: more => do
    let jdone1 ← onward ctx false base seen jstack go jdone nx
    exploreNexts ctx go trunk base seen jstack jdone1 more

def checkEnv (ctx : Ctx) (c : Check) (s : Sym) : List (String × SVal) :=
  localEnv ctx c.names c.frameVars s

/-- Verify every `fact` of a non-generalizing `check` at `c.pc`, leaving the symbolic state intact. -/
def runCheck (ctx : Ctx) (s : Sym) (c : Check) : V Unit :=
  if !(c.names.all fun nr => nr.2 < ctx.nreg) || !frameVarsPresent c.frameVars s then
    refuse s!"at the check {c.pc} a register or stack slot is out of range"
  else do
    let _ ← fold (establish ctx (checkEnv ctx c s)) s c.facts
    pure ()

/-- Verify all non-generalizing `check` blocks attached to `pc`. -/
def runChecks (ctx : Ctx) (pc : Nat) (s : Sym) : V Unit :=
  each (runCheck ctx s) (ctx.checks.filter fun c => c.pc == pc)

/-- Every path from `pc`: each to the function's return, a previously verified join place, or an enclosing
loop place. Returns the updated list of join places verified in the current scope `base`. -/
def explore (ctx : Ctx) : Nat → Bool → Sym → List Seen → List Nat → List JoinEntry → Sym → Nat → V (List JoinEntry)
  | 0, _, _, _, _, _, _, _ => refuse "a path longer than the verifier goes"
  | fuel + 1, trunk, base, seen, jstack, jdone, s, pc =>
    match ctx.code.lookup pc with
    | none => refuse s!"no instruction at {pc}"
    | some i => do
      let s ← symClears ctx pc CLEARS s
      runChecks ctx pc s
      let base' := if trunk && jdone.isEmpty then s else base
      let nexts ← symNext ctx s i
      exploreNexts ctx (explore ctx fuel) trunk base' seen jstack jdone nexts

def PATH : Nat := 100000

/-- The verifier. -/
def verify (ctx : Ctx) : V Unit := do
  let s0 := entrySym ctx
  let _ ← explore ctx PATH true s0 [] [] [] s0 0
  if ← finished then pure () else refuse "the proof says more than is asked of it"

/-- Does the contract's `stackBits` (if any) have a positive divisor and an argument listed in `trace depends on`? -/
def Contract.stackBitsOk (c : Contract) : Bool :=
  match c.stackBits with
  | none => true
  | some sb => decide (0 < sb.div) &&
    match c.regOf sb.arg with
    | some r => c.cleanAtEntry.contains r
    | none => false

/-- Does the contract's `decreases` (if any) name a parameter listed in `trace depends on`? -/
def Contract.decreasesOk (c : Contract) : Bool :=
  match c.decreases with
  | none => true
  | some d =>
    match c.regOf d with
    | some r => c.cleanAtEntry.contains r
    | none => false

/-- Reject any `in-out` run that mixes byte `ensures` and word `ensuresW`, uses `outbelow` on a byte
`ensures` inout run, or gives only a partial-range byte `ensures` on an `in-out` run. -/
def Contract.inoutClausesOk (c : Contract) : Bool :=
  c.inouts.all fun (nm, _, n) =>
    let hasB := c.ensures.any (fun e => e.run == nm)
    let hasW := c.ensuresW.any (fun e => e.run == nm)
    if !hasB then true
    else !hasW && c.outBounds.all (fun b => b.1 != nm) &&
         c.ensures.all (fun e => e.run != nm || (e.lo == .num 0 && e.hi == .num (n : Int)))

/-- Entry conditions on the context, before any instruction is followed. -/
def passIssue (ctx : Ctx) : Option String :=
  if !ctx.contract.callingOk then
    some "refused: invalid custom calling convention (register out of range, duplicate, RSP/LINK, or return register preserved)"
  else if !ctx.contract.stackBitsOk then
    some "refused: stack bits argument must be a parameter listed in `trace depends on` with a positive divisor"
  else if !ctx.contract.decreasesOk then
    some "refused: `decreases` argument must be a parameter listed in `trace depends on`"
  else if !ctx.contract.inoutClausesOk then
    some "refused: an `in-out` run cannot mix byte `ensures` with `ensuresW`, `outbelow`, or partial-range bounds"
  else if hasSelect ctx.code && !ctx.contract.traceExprs.isEmpty then
    some "refused: conditional select cannot be combined with computed `trace depends on` values"
  else none

/-- One verification pass. `none`: yes. -/
def verdictOne (ctx : Ctx) (proof : List Item) : Option String :=
  match passIssue ctx with
  | some why => some why
  | none => match verify ctx (Items.ofList proof) with
    | .ok _ => none
    | .error why => some why

/-- Where the contract has `result depends on`, require the second pass
on precisely the contract that limits what the result may depend on. -/
def checkResult (ctx : Ctx) (run : Ctx → Option String) : Option String :=
  match ctx.contract.resultHidden with
  | none => none
  | some rh =>
    if !rh.all ctx.contract.hidden.contains then
      some "result depends on: arguments kept out of the result must be a subset of those kept out of the trace"
    else if !ctx.contract.result.isSome then
      some "result depends on requires a named return value"
    else run { ctx with contract := ctx.contract.forResult rh, resultPass := true }

def resultVerdict (ctx : Ctx) (proof : List Item) : Option String :=
  checkResult ctx fun c =>
    match verdictOne c proof with
    | none => none
    | some why => some s!"for `result depends on`: {why}"

/-- Does the function meet its contract, by this proof? `none`: yes. -/
def verdict (ctx : Ctx) (proof : List Item) : Option String :=
  match verdictOne ctx proof with
  | some why => some why
  | none => resultVerdict ctx proof

/-- A function of a statement: its name, its instructions and its contract; the object file it is of, by
number, where it takes an address in that file's read-only data; and, the maker's, its places and its proof. -/
structure Fn where
  name : String
  code : List (Nat × Instr) := []
  contract : Contract := { args := [], returns := none, stack := 0 }
  piece : Option Nat := none
  features : List (String × List String) := []
  places : List Place := []
  checks : List Check := []
  proof : List Item := []

/-- Check functions in order, using only the named contracts in `done` for calls to other functions.
A direct self-call may use its own contract when the function declares `decreases` and the call proves
a strict decrease. A complete statement starts with no premises. -/
def verdictFrom (pieces : List Piece) (defs : List Def) : List (String × Contract) → List Fn → Option String
  | _, [] => none
  | done, f :: more =>
    if done.any (fun d => d.1 == f.name) then some s!"refused: two functions are named {f.name}"
    else
      let callees := if f.contract.decreases.isSome then (f.name, f.contract) :: done else done
      let selfName := if f.contract.decreases.isSome then some f.name else none
      match verdict { code := f.code, contract := f.contract, defs := defs, places := f.places, checks := f.checks, callees := callees,
                      selfName := selfName, pieces := pieces, piece := f.piece, features := f.features } f.proof with
      | some why => some s!"{why}\nin {f.name}"
      | none => verdictFrom pieces defs ((f.name, f.contract) :: done) more

/-- Do the functions of a statement meet their contracts, by these proofs? `none`: yes, every one. (`pieces`:
the read-only data of the object files the functions are of.) -/
def verdictAll (pieces : List Piece) (defs : List Def) (fns : List Fn) : Option String := verdictFrom pieces defs [] fns

end Ode
