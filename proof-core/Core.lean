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

/-- Is the second list `c` times the first, number by number, but for zeros at their ends? -/
def timesCoeff (c : Int) : List Int → List Int → Bool
  | [], ys => Arithmetic.allZero ys
  | x :: xs, [] => c * x == 0 && timesCoeff c xs []
  | x :: xs, y :: ys => y == c * x && timesCoeff c xs ys

/-- `g` less `c` times `f`, where that is a number alone. (What `isConst (sub g (scale c f))` gives, asked without making the rows.) -/
def lessTimes (g : Row) (c : Int) (f : Row) : Option Int :=
  if timesCoeff c f.coeff g.coeff then some (g.constant - c * f.constant) else none

end Lin

/-- The facts that are held at a point: numbers that are no less than zero, the newest first. `least` finds at once, for the multiples of some of them, the fact
with the least constant beside these multiples: what the others with the same multiples say follows from it. -/
structure Facts where
  list : List Row := []
  least : Std.HashMap (List Int) Row := ∅
  ok : ∀ m r, least[m]? = some r → r ∈ list ∧ r.coeff = m := by simp

instance : Inhabited Facts := ⟨{}⟩

/-- One more. (Marked so that a proof opens it only by asking to: what is reasoned of it is `Facts.mem_add` in SoundLin.lean.) -/
@[irreducible] def Facts.add (facts : Facts) (r : Row) : Facts :=
  if (facts.least[r.coeff]?).any (·.constant ≤ r.constant) then
    { facts with list := r :: facts.list, ok := fun m f h => ⟨.tail _ (facts.ok m f h).1, (facts.ok m f h).2⟩ }
  else
    { list := r :: facts.list, least := facts.least.insert r.coeff r
      ok := fun m f h => by
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · next e => cases h; exact ⟨.head _, by simpa using e⟩
        · exact ⟨.tail _ (facts.ok m f h).1, (facts.ok m f h).2⟩ }

instance : HAppend (List Row) Facts Facts := ⟨fun rows facts => rows.foldr (fun r facts => facts.add r) facts⟩
instance : Membership Row Facts := ⟨fun facts r => r ∈ facts.list⟩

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

def need (what : String) (facts : Facts) (goals : List Row) : V α := fun _ =>
  .error ("need " ++ what ++ "\n" ++ String.join (facts.list.map fun f => "fs " ++ showRowSparse f ++ "\n")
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

/-- What `f` gives of each, in their order. -/
def mapV {α β : Type} (f : α → V β) : List α → V (List β)
  | [] => pure []
  | a :: rest => do
    let b ← f a
    let bs ← mapV f rest
    pure (b :: bs)

/-- `-g - 1 ≥ 0`: that `g ≥ 0` does not hold. -/
def negation (g : Row) : Row := Lin.sub (Lin.const (-1)) g

/-- Seen at once: a number not below zero, or a fact plus such a number. (On a path that cannot be, a fact may say of `-7` that it is not below zero.) -/
def plain (facts : Facts) (g : Row) : Bool :=
  (Lin.isConst g).any (decide <| 0 ≤ ·) || (facts.least[g.coeff]?).any (·.constant ≤ g.constant)

/-- The least number that a fact says at once the unknown `v` is no more than. -/
def varHi (facts : Facts) (v : Nat) : Option Int := (facts.least[(List.replicate v 0 ++ [-1] : List Int)]?).map (·.constant)

/-- The greatest number that a fact says at once the unknown `v` is no less than. -/
def varLo (facts : Facts) (v : Nat) : Option Int := (facts.least[(List.replicate v 0 ++ [1] : List Int)]?).map (- ·.constant)

/-- A bound of a sum of multiples of unknowns, those from `i` on, by the bounds of each: from above if `up`, else from below. -/
def sumBound (facts : Facts) (up : Bool) : List Int → Nat → Option Int
  | [], _ => some 0
  | c :: cs, i =>
    if c == 0 then sumBound facts up cs (i + 1)
    else (if decide (0 < c) == up then varHi facts i else varLo facts i).bind fun b => (sumBound facts up cs (i + 1)).map (c * b + ·)

/-- A number that `r` is no more than, by the bounds of the unknowns in it: that a turned byte `2 * (y & 127) + (y >> 7)` is no more than 255. -/
def rowUpperBound (facts : Facts) (r : Row) : Option Int := (sumBound facts true r.coeff 0).map (r.constant + ·)

/-- A number that `r` is no less than. -/
def rowLowerBound (facts : Facts) (r : Row) : Option Int := (sumBound facts false r.coeff 0).map (r.constant + ·)

/-- It is seen at once that `r` is no more than `hi`: a fact says so, or the bounds of the unknowns in it. -/
def rowBoundedBy (facts : Facts) (r : Row) (hi : Int) : Bool :=
  plain facts (Lin.sub (Lin.const hi) r) || (rowUpperBound facts r).any (· ≤ hi)

/-- Seen at once to equal a constant `k`: either `r` is already a constant row, or `facts`
contains a lower bound `f` with the same variable coefficients (`ev r ≥ k`) and `plain` sees
the matching upper bound `k - r ≥ 0`. Lets loop-hoisted mask/shift registers work seamlessly. -/
def constOf (facts : Facts) (r : Row) : Option Int :=
  match Lin.isConst r with
  | some k => some k
  | none =>
    facts.least[r.coeff]?.bind fun f =>
      let k := r.constant - f.constant
      if plain facts (Lin.sub (Lin.const k) r) then some k else none

/-- `g ≥ 0` follows from the facts. `what`: the word by which a proof that has no step for it is asked for one. -/
def entailAs (what : String) (facts : Facts) (g : Row) : V Unit :=
  if plain facts g then pure () else do
    match ← pop with
    | some (.proof starts steps) =>
      if Arithmetic.refutes (negation g :: starts.filter (plain facts)) starts steps then pure ()
      else refuse "a proof of arithmetic does not show what is to be shown"
    | some _ => refuse "a proof of arithmetic is expected"
    | none => need what facts [g]

/-- `g ≥ 0` follows from the facts. -/
def entail (facts : Facts) (g : Row) : V Unit := entailAs "entail" facts g

inductive Cmp where
  | lt | eq | gt

def Cmp.isEq : Cmp → Bool
  | .eq => true
  | _ => false

/-- Which of the two is the greater, by the facts. -/
def compare (facts : Facts) (a b : Row) : V Cmp :=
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
def isBelow (facts : Facts) (a b : Row) : V Bool :=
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
def staysBelow (facts : Facts) (x : Row) (m : Int) : V Bool :=
  if plain facts (Lin.sub (Lin.const (m - 1)) x) then pure true
  else if (Lin.isConst x).isSome then pure false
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
  | inRun (w : Nat)
  | inSlice (w : Nat) (off len : Row)
  | put (base : SVal) (o v : Row)
  | mutCall (len : Nat) (f : String) (args : List SVal)
  | made (names : List String) (vals : List SVal) (x : String) (b : SExpr) (n eb : Nat)
                                  -- the bytes of a list made thing by thing (`Each`), all of whose things have a value
  | items (l : List SVal)         -- a list written out
  deriving Inhabited

mutual
/-- Two values said in the same way. -/
def SVal.beq : SVal → SVal → Bool
  | .lin a, .lin b => a == b
  | .region a, .region b | .inRun a, .inRun b => a == b
  | .slice a b c, .slice a' b' c' | .inSlice a b c, .inSlice a' b' c' => a == a' && b == b' && c == c'
  | .bool a, .bool b => a == b
  | .put v a b, .put v' a' b' => SVal.beq v v' && a == a' && b == b'
  | .items as, .items as' => SVal.beqList as as'
  | .mutCall n f as, .mutCall n' f' as' => n == n' && f == f' && SVal.beqList as as'
  | .made ns as x b n e, .made ns' as' x' b' n' e' => ns == ns' && SVal.beqList as as' && x == x' && b == b' && n == n' && e == e'
  | _, _ => false

def SVal.beqList : List SVal → List SVal → Bool
  | [], [] => true
  | a :: as, b :: bs => SVal.beq a b && SVal.beqList as bs
  | _, _ => false
end

mutual
theorem SVal.beq_iff : ∀ {a b : SVal}, SVal.beq a b = true ↔ a = b
  | .put v _ _, b => by cases b <;> simp [SVal.beq, SVal.beq_iff (a := v), and_assoc]
  | .mutCall _ _ as, b | .made _ as _ _ _ _, b => by cases b <;> simp [SVal.beq, SVal.beqList_iff (as := as), and_assoc]
  | .items as, b => by cases b <;> simp [SVal.beq, SVal.beqList_iff (as := as)]
  | .lin _, b | .region _, b | .slice _ _ _, b | .bool _, b | .inRun _, b | .inSlice _ _ _, b => by cases b <;> simp [SVal.beq, and_assoc]

theorem SVal.beqList_iff : ∀ {as bs : List SVal}, SVal.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [SVal.beqList]
  | a :: as, bs => by cases bs <;> simp [SVal.beqList, SVal.beq_iff (a := a), SVal.beqList_iff (as := as)]
end

instance : DecidableEq SVal := fun a b => decidable_of_iff (SVal.beq a b = true) SVal.beq_iff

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
  | number (c : SCall)                      -- the use has a value, a number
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

inductive WordBinOp where
  | xor | mul | band | ult
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive WordShiftOp where
  | rotr | shl | shr
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Node where
  | atom (r : Row)              -- a number the verifier holds as a row: as a word, its remainder by 2^32
  | input (r k : Nat)           -- word `k` from the address that register `r` held at entry, as memory held it then
  | add (xs : List (Nat × Nat)) -- linear combination of terms (sorted unique ids, nonzero coeffs mod 2^32), wrapping
  | bin (op : WordBinOp) (a b : Nat)     -- binary 32-bit word operation (`^`, `*`, `&`, unsigned `<` -> 0/1)
  | shift (op : WordShiftOp) (a n : Nat) -- 32-bit word rotate/shift by constant `n` (`>>>`, `<<`, `>>`)
  | sel (m a b : Nat)           -- the term `a` where the term `m` is not zero, else the term `b`
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The terms a term is made of, by their numbers. -/
def Node.parts : Node → List Nat
  | .atom _ => []
  | .input _ _ => []
  | .add xs => xs.map Prod.fst
  | .bin _ a b => [a, b]
  | .shift _ a _ => [a]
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

/-- A table is used as the way to look a term up in it. -/
instance : CoeFun Tab (fun _ => Node → Option Nat) := ⟨Tab.find⟩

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

/-- A sum with each of its numbers of times multiplied by `c`. -/
def scaleTerms (c : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  (xs.map fun x => (x.1, x.2 * c % W32)).filter fun x => x.2 != 0

/-- Expose the addends of one term before merging two sums. A zero
    word contributes no terms. Keep a scaled term with its coefficient. -/
def addends (t : Tab) : List (Nat × Nat) → List (Nat × Nat)
  | [(a, c)] =>
    match t.arr[a]? with
    | some (.add xs) => if c = 1 then xs else scaleTerms c xs
    | some (.atom r) => if r == Lin.const 0 then [] else [(a, c)]
    | _ => [(a, c)]
  | xs => xs

/-- A sum of terms: those that are no rows, and the sum of the rows. -/
def splitAtoms (t : Tab) : List (Nat × Nat) → List (Nat × Nat) × Row
  | [] => ([], Lin.const 0)
  | (i, c) :: xs =>
    let (ts, r) := splitAtoms t xs
    match t.arr[i]? with
    | some (.atom x) => (ts, Lin.add (Lin.scale c x) r)
    | _ => ((i, c) :: ts, r)

/-- Only a sum that needs its own term gets one. `idOf` looks it up. -/
def wTerms (xs : List (Nat × Nat)) (t : Tab) : Nat × Tab :=
  match xs with
  | [] => wAtom (Lin.const 0) t
  | [(i, 1)] => (i, t)
  | _ => intern (.add xs) t

/-- The term of a sum: its rows are one row. So a sum has one term, in whatever order it was added up. -/
def wSum (xs : List (Nat × Nat)) (t : Tab) : Nat × Tab :=
  match xs with
  | [(i, 1)] => (i, t)
  | _ =>
    let (ts, r) := splitAtoms t xs
    if Lin.word r == Lin.const 0 then wTerms ts t
    else
      let (i, t) := wAtom r t
      wTerms (mergeAdd [(i, 1)] ts) t

def wAdd (a b : Nat) (t : Tab) : Nat × Tab :=
  wSum (mergeAdd (addends t [(a, 1)]) (addends t [(b, 1)])) t

def wXor (a b : Nat) (t : Tab) : Nat × Tab := intern (.bin .xor (min a b) (max a b)) t

def wMul (a b : Nat) (t : Tab) : Nat × Tab := intern (.bin .mul (min a b) (max a b)) t

def wAnd (a b : Nat) (t : Tab) : Nat × Tab := intern (.bin .band (min a b) (max a b)) t

/-- The bits of either: `a + b - (a & b)`, so that the specification's sums and this are one kind of term. -/
def wOr (a b : Nat) (t : Tab) : Nat × Tab :=
  let (c, t) := wAnd a b t
  wSum (mergeAdd (mergeAdd (addends t [(a, 1)]) (addends t [(b, 1)])) [(c, W32 - 1)]) t

def wRotr (a n : Nat) (t : Tab) : Nat × Tab := intern (.shift .rotr a n) t

def wShl (a n : Nat) (t : Tab) : Nat × Tab := intern (.shift .shl a n) t

def wShr (a n : Nat) (t : Tab) : Nat × Tab := intern (.shift .shr a n) t

/-- Is the one term below the other: 1 or 0. A term is not below itself. -/
def wUlt (a b : Nat) (t : Tab) : Nat × Tab := if a = b then wAtom (Lin.const 0) t else intern (.bin .ult a b) t

/-- The term `a` where the term `m` is not zero, else the term `b`. Where `m` is the number 0 it is `b`. -/
def wSel (m a b : Nat) (t : Tab) : Nat × Tab :=
  if t.arr[m]? = some (.atom (Lin.word (Lin.const 0))) then (b, t) else intern (.sel m a b) t

/-- The or of two terms that is a turn: one is a term shifted left by `32 - n` bits, the other the same term
shifted right by `n`. (The term turned, and by how much.) -/
def orTurn (T : List Node) (a b : Nat) : Option (Nat × Nat) :=
  match T[a]?, T[b]? with
  | some (.shift .shl x k), some (.shift .shr y n) => if x = y ∧ k + n = 32 ∧ 0 < n ∧ 0 < k then some (x, n) else none
  | some (.shift .shr y n), some (.shift .shl x k) => if x = y ∧ k + n = 32 ∧ 0 < n ∧ 0 < k then some (x, n) else none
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

/-- A word as a sum, wrapping: terms, each so many times, and a row. (`one i`: that term.) -/
structure WordSum where
  ts : List (Nat × Nat)
  row : Row
  deriving DecidableEq, Repr, Inhabited

/-- A thing a definition is used with, as the verifier holds it: a number, the counter of a number, a word, a list
of words by their terms, the bytes of such words, or a part of a run of bytes. -/
inductive Key where
  | num (r : Row)
  | counter (r : Row)
  | word (w : WordSum)
  | words (ids : List Nat)
  | wbytes (ids : List Nat)       -- the bytes of the words of these terms, four a word, the lowest first
  | span (r : Nat) (off len : Row)    -- `len` bytes from place `off` on of the run of bytes at the address register `r` held at entry, as they were at entry
  deriving DecidableEq, Repr, Inhabited

/-- Commutative binary operation recorded in `Known.bin` on non-negative values. -/
inductive KnownBinOp where
  | or | and | xor | mul64
  deriving DecidableEq, Repr, Inhabited

/-- What is known beyond the facts. -/
inductive Known where
  | bin (op : KnownBinOp) (v : Nat) (x y : Row) -- the unknown `v` is `op(x, y)` on non-negative values (`|`, `&`, `^`, or `(x * y) % 2^64`)
  | held (f : String) (keys : List Key) (ids : List Nat)    -- the definition `f`, used with these things, gives the bytes of these words, the terms of the table
  | div (x : Row) (m : Int) (q : Nat)   -- the unknown `q` is `x` divided by `m` (a number above zero) rounded down, and the unknown after it is the remainder
  | word32 (lo hi : Nat)          -- every unknown `v` with `lo ≤ v < hi` lies in `[0, 2^32)`
  | rotr (v : Nat) (x : Row) (n : Nat)   -- the unknown `v` is the low half of `x`, a word, turned right by `n` bits
  | termVal (v id : Nat)          -- the unknown `v` is the 32-bit word `den (inpOf ctx s0) ρ T id` (in `[0, 2^32)`)
  deriving DecidableEq, Repr, Inhabited

/-- What is known NOT to be marked (not to depend on values kept out of the trace): general registers, the two flags (of memory a piece says it, `Piece.quiet`).
Of anything not named here nothing is known: it may be marked. `lowq`: the general registers whose lowest
byte is known not to be marked, whatever the rest of the register is. -/
structure SMarks where
  regq : List Nat := []
  zq : Bool := false
  cq : Bool := false
  lowq : List Nat := []
  deriving Inhabited

/-- Where a stretch of memory lies: in this function's frame, or in the run given to write of that number. -/
inductive Area where
  | frame
  | out (w : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A list made thing by thing: `n` numbers of `eb` bytes each. Number `x` is what `b` gives, the names of `env` standing for these values. -/
structure Each where
  env : List (String × SVal)
  x : String
  b : SExpr
  n : Nat
  eb : Nat
  deriving DecidableEq, Inhabited

/-- Such a list as a value: its bytes. All of its things have to have a value. -/
def Each.value (l : Each) : SVal := .made (l.env.map (·.1)) (l.env.map (·.2)) l.x l.b l.n l.eb

/-- One thing that is known of a stretch of memory. -/
inductive Says where
  | num (r : Row)                 -- its bytes are the lowest bytes of the number `r`, the lowest first
  | words (ids : List Nat)        -- it is these words of the table, four bytes each
  | value (v : SVal) (start : Row)
                                  -- byte `i` of the list of bytes `v` stands at `start + i`, so far as the list and the stretch go
  | made (l : Each) (by_ : Option (String × List SVal)) (start : Row)
                                  -- the same of the bytes of a list made thing by thing, and that its elements in this stretch have a
                                  -- value; of elements elsewhere nothing is said, not even that they have one (`by_`: the use of a
                                  -- definition that gives these bytes, where there is one)
  deriving DecidableEq, Inhabited

/-- A stretch of memory, and all that is known of it. Its place is in bytes from where the run begins, or, in the
frame, from where the stack pointer was at entry. -/
structure Piece where
  area : Area
  lo : Row
  len : Row
  says : List Says := []
  quiet : Bool := false                     -- it is known not to depend on values kept out of the trace
  deriving DecidableEq, Inhabited

/-- What is known to be one of two. A name in it stands for what it stood for where this became known: neither a later store nor a loop changes that. -/
structure Choice where
  promised : Bool
  env : List (String × SVal)
  left : SExpr
  right : SExpr

structure Sym where
  reg : Nat → Row                 -- the sixteen registers
  zf : Flag
  cf : Flag
  facts : Facts                   -- each `≥ 0`
  spans : List (Nat × SVal × Row × Nat) := []  -- (unknown, source, offset, width): little-endian `width`-byte read of `.region`/`.inRun`/`.mutCall`
  spec : List SFact
  nvars : Nat                     -- unknowns in use: 0 to 15 are the registers at entry
  mem : List Piece := []          -- what is known of the frame and of the runs given to write, the newest first
  tab : Tab := {}                 -- the table of words
  vec : List (Nat × List Nat) := []   -- (vector register, known low lanes as term numbers); the first entry for each register counts
  vecIntact : List Nat := []      -- the callee-saved vector registers still holding their entry values
  known : List Known := []        -- what is known of numbers that are no rows
  choices : List Choice := []     -- in the order in which they became known
  q : SMarks := {}                -- what is known not to be marked
  deriving Inhabited

/-- Number of terms in the table in O(1) (equal to `t.list.length` by `Array.length_toList`). -/
abbrev Tab.size (t : Tab) : Nat := t.arr.size

/-- The terms of the table of words, in order. -/
abbrev Sym.terms (s : Sym) : List Node := s.tab.list

/-- What a place says an array holds: its bytes from number `lo` to before number `hi` are the bytes of `what` with the same numbers. The array is a run given
to write, by its name, or it begins so many bytes from where the stack pointer was at entry. `all`: that is all of `what`, which has `hi` bytes. `quiet`: what
it holds there depends on nothing that is kept out of the trace. -/
structure PlaceArray where
  array : String ⊕ Int
  lo : SExpr
  hi : SExpr
  what : SExpr
  all : Bool := false
  quiet : Bool := false

structure Place where
  pc : Nat
  names : List (String × Nat)     -- a name for what a register holds there
  keep : List Nat                 -- registers that hold there what they held when the path first came there
  facts : List SExpr
  decreases : SExpr
  marked : List Nat := []         -- registers that may depend on values kept out of the trace on a later coming there (they need not on the first)
  markedResult : List Nat := []   -- the same, for the `result depends on` pass (empty by default)
  arrays : List PlaceArray := []
  places : List (String × (String ⊕ Int) × Nat × Nat × Bool) := []  -- (name, run or frame off, off, sz, quiet)
  isJoin : Bool := false          -- true for an acyclic mid-function join place (no `decreases`, shared across sibling paths)
  frameVars : List (String × Int) := []        -- named 8-byte stack slots (entry-relative offsets)
  frameKeep : List Int := []                   -- named stack slots kept equal to first arrival (others generalize to [0, 2^64))
  frameDrop : List Int := []                   -- dead/branch-local stack slots dropped from `first.frame`
  dropArrays : List String := []               -- runs given to write of which the place does not carry on what is known
  keepVec : List Nat := []                     -- vector registers kept equal to first arrival across join/loop places
  markedFrame : List Int := []                 -- stack slots that may depend on values kept out of the trace on a later coming
  markedFrameResult : List Int := []           -- the same, for the `result depends on` pass
  deriving Inhabited

/-- A non-generalizing assertion checked at `pc` before executing the instruction there: registers, flags,
stack slots, trace marks, and written ranges stay intact while each `fact` is shown from the current state. -/
structure Check where
  pc : Nat
  names : List (String × Nat)
  facts : List SExpr
  frameVars : List (String × Int) := []
  deriving Inhabited

/-- What a called function writes for its caller: the area, the place of the first byte, and how many bytes. -/
structure Target where
  a : Area
  o : Int
  n : Nat

/-- What a prover's helper may say where a proof that is still being written has run out: the rows it
would try to show next, before an `ensures` of a run of words and before a call. The verifier's program
gives none. Nothing is concluded from these rows: they are only printed (`popKnow`). -/
structure Advice where
  ensures : Sym → Ensure → List Row := fun _ _ => []
  call : Sym → Contract → List Row := fun _ _ => []
  sameByte : Sym → SVal → Row → Nat → Bool := fun _ _ _ _ => false
  spanSplit : Sym → SVal → Row → Nat → Option (List Row) := fun _ _ _ _ => none
  specMeta : Sym → SFact → List SCall → String := fun _ _ _ => ""
  needMeta : Sym → String → String := fun _ _ => ""
  heldMeta : Sym → SCall → String := fun _ _ => ""
  -- by its words or by its value (`popWords`): an array that a call leaves or a place says to be this; what a place says, and whether its words show it; a promise
  named : SExpr → String := fun _ => "value"
  placed : SExpr → (Unit → Bool) → String := fun _ _ => "value"
  returned : Sym → Ensure → String := fun _ _ => "value"
  deriving Inhabited

/-- So many uses of definitions may be opened one inside another. -/
def DEEP : Nat := 64

/-- The instructions by their places, so that the one at a place is found at once. -/
def indexed (code : List (Nat × Instr)) : Std.HashMap Nat Instr := code.foldr (fun p m => m.insert p.1 p.2) ∅

theorem indexed_eq (pc : Nat) : ∀ code : List (Nat × Instr), (indexed code)[pc]? = code.lookup pc
  | [] => by simp [indexed]
  | (k, i) :: more => by
    show ((indexed more).insert k i)[pc]? = _
    rw [Std.HashMap.getElem?_insert, List.lookup_cons, indexed_eq pc more, Bool.beq_comm]
    cases pc == k <;> rfl

structure Ctx where
  code : List (Nat × Instr)
  found : Std.HashMap Nat Instr := indexed code
  same : ∀ pc, found[pc]? = code.lookup pc := by exact fun pc => indexed_eq pc _
  contract : Contract
  defs : List Def
  places : List Place := []                     -- the maker's: where the paths of loops are cut
  checks : List Check := []                     -- non-generalizing assertions checked before the instruction at `pc`
  callees : List (String × Contract) := []      -- the functions this one calls, each with its contract
  selfName : Option String := none              -- this function's name when direct self-recursion is allowed
  advice : Advice := {}                         -- a prover's helper's; the verifier's program leaves it empty
  features : List (String × List String) := []  -- declared processor feature order from the instruction table
  resultPass : Bool := false                    -- true during the second pass for `result depends on`

instance : Inhabited Ctx := ⟨{ code := [], contract := default, defs := [] }⟩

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

/-- The same as a row, by what the registers hold. -/
def RegionLen.at (reg : Nat → Row) : RegionLen → Row
  | .reg r w => Lin.scale w (reg r)
  | .const n => Lin.const n

/-- By what they held at entry. -/
abbrev RegionLen.row (l : RegionLen) : Row := l.at Lin.var

/-- How many bytes the run number `w` of those given to write has, where that is a number that is written out. -/
def Ctx.outSize (ctx : Ctx) (w : Nat) : Option Nat := (ctx.contract.outs[w]?).bind fun (_, _, l) => l.const?

/-- The same, with the register that held its address at entry. -/
def Ctx.outWhole (ctx : Ctx) (w : Nat) : Option (Nat × Nat) := (ctx.contract.outs[w]?).bind fun (_, b, l) => l.const?.map (b, ·)

def symEnvIn (c : Contract) : List (String × Kind) → List Nat → Nat → Nat → List (String × SVal)
  | (n, .number) :: args, r :: regs, k, w => (n, .lin (Lin.var r)) :: symEnvIn c args regs k w
  | (n, .array m e) :: args, _ :: regs, k, w => match c.lenOf e, m with
    | none, _ => symEnvIn c args regs k w
    | some _, .read => (n, .region k) :: symEnvIn c args regs (k + 1) w
    | some _, .out => symEnvIn c args regs k (w + 1)
    | some _, .inout => (n, .inRun w) :: symEnvIn c args regs k (w + 1)
  | _, _, _, _ => []

/-- The contract's names on symbols: a number is its register at entry; a run of bytes is a run by its number. -/
def symEnv (c : Contract) : List (String × SVal) := symEnvIn c c.args c.argRegs 0 0

/-- How many bytes an array has, where that is a number. -/
def mutValLen (ctx : Ctx) : SVal → Option Nat
  | .region r => match ctx.contract.regions[r]? with
    | some (_, .const n) => some n
    | _ => none
  | .slice r _ len => match ctx.contract.regions[r]?, Lin.isConst len with
    | some _, some n => some n.toNat
    | _, _ => none
  | .made _ _ _ _ n eb => some (n * eb)
  | .inRun w => ctx.outSize w
  | .inSlice w _ len => match ctx.contract.outs[w]?, Lin.isConst len with
    | some _, some n => some n.toNat
    | _, _ => none
  | .mutCall len _ _ => some len
  | .put base _ _ => mutValLen ctx base
  | _ => none

/-! ## What stands in memory

One list, the newest piece first: what a byte holds is what the first piece that has it says, and of a byte
that no piece has nothing is known. So a store puts a piece in front and has nothing else to look after. -/

def Piece.hi (p : Piece) : Row := Lin.add p.lo p.len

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

/-- It is seen at once that `g` is no less than zero: one fact says so, or the bounds of the single numbers in it. -/
def atOnce (facts : Facts) (g : Row) : Bool :=
  plain facts g || plain facts (tightenRow g) || (rowLowerBound facts g).any (0 ≤ ·)

/-- It is seen at once that the piece has none of the bytes from `lo` to before `hi`. -/
def Piece.apart (facts : Facts) (p : Piece) (lo hi : Row) : Bool :=
  atOnce facts (Lin.sub lo p.hi) || atOnce facts (Lin.sub p.lo hi)

/-- From where to where the piece has bytes of those from `lo` to before `hi`, where that is seen at once; and that it does
have them (else what is cut off before it could reach beyond `hi`, into what a newer piece has). -/
def Piece.clip (facts : Facts) (p : Piece) (lo hi : Row) : Option (Row × Row) :=
  match if atOnce facts (Lin.sub lo p.lo) then some lo else if atOnce facts (Lin.sub p.lo lo) then some p.lo else none,
        if atOnce facts (Lin.sub p.hi hi) then some hi else if atOnce facts (Lin.sub hi p.hi) then some p.hi else none with
  | some l, some h => if atOnce facts (Lin.sub h l) then some (l, h) else none
  | _, _ => none

/-- Bytes that lie side by side, and the newest piece that has them all. None: nothing is known of them. -/
structure Stretch where
  lo : Row
  hi : Row
  piece : Option Piece

/-- The bytes from `lo` to before `hi`, stretch by stretch. This is the one place where it is said which piece a byte belongs
to. Where it is not seen at once which bytes a piece has, nothing is known of any of them. -/
def stretches (facts : Facts) (a : Area) : List Piece → Row → Row → List Stretch
  | [], lo, hi => if atOnce facts (Lin.sub lo hi) then [] else [⟨lo, hi, none⟩]
  | p :: older, lo, hi =>
    if atOnce facts (Lin.sub lo hi) then []
    else if p.area != a || p.apart facts lo hi then stretches facts a older lo hi
    else match p.clip facts lo hi with
      | some (l, h) => stretches facts a older lo l ++ ⟨l, h, some p⟩ :: stretches facts a older h hi
      | none => [⟨lo, hi, none⟩]

/-- The one piece that has all of these bytes. -/
def wholeAt (facts : Facts) (a : Area) (lo hi : Row) (mem : List Piece) : Option Piece :=
  match stretches facts a mem lo hi with
  | [t] => t.piece
  | _ => none

/-- Every one of these bytes is known not to depend on values kept out of the trace. -/
def quietAt (facts : Facts) (a : Area) (lo hi : Row) (mem : List Piece) : Bool :=
  (stretches facts a mem lo hi).all fun t => t.piece.any (·.quiet)

/-- Number `x` of the list is what the array `v` has as its element `x`, of as many bytes as each in the list has. -/
def Each.isOf (l : Each) (v : SVal) : Bool :=
  let it (a : String) := a != l.x && l.env.lookup a == some v
  match l.b with
  | .index (.name a) (.name x) => l.eb == 1 && x == l.x && it a
  | .call f (.cons (.name a) (.cons (.bin o (.num k) (.name x)) .nil)) => viewWidth f == l.eb && decide (0 < l.eb) && o == "*" && k == l.eb && x == l.x && it a
  | _ => false

/-- It says that the run to write number `w`, which has `len`, holds what it held at entry. -/
def Says.entry (w : Nat) (len : RegionLen) : Says → Bool
  | .value v st => v == .inRun w && st == Lin.const 0
  | .made l _ st => l.isOf (.inRun w) && st == Lin.const 0 && match len with
    | .reg _ each => each % l.eb == 0 && decide (M64 ≤ l.n * l.eb)
    | .const n => n % l.eb == 0 && decide (n ≤ l.n * l.eb)
  | _ => false

/-- The bytes from `lo` to before `hi` of the run to write number `w` are as they were at entry, as many of them as it has (nobody changes one that lies before or after
it): the newest piece that may have some of them has them all, and says so. `quiet`: they are also known not to depend on values kept out of the trace. -/
def asAtEntry (facts : Facts) (w : Nat) (len : RegionLen) (lo hi : Row) (quiet : Bool) : List Piece → Bool
  | [] => false
  | p :: older =>
    if p.area != .out w || p.apart facts lo hi then asAtEntry facts w len lo hi quiet older
    else p.says.any (·.entry w len) && (p.quiet || !quiet) && (p.lo == Lin.const 0 || atOnce facts (Lin.sub lo p.lo)) && (p.hi == len.row || atOnce facts (Lin.sub p.hi hi))

/-- The bytes from `lo` to before `hi` of the run number `r` of those to read are as they were at entry. They are, but where a run to write may have some of them: then
it is asked of that run, of its bytes at the same addresses. (Of one that is the same array these have the same numbers; of one that overlaps in any way, numbers by how far
the one begins from the other.) -/
def still (ctx : Ctx) (facts : Facts) (mem : List Piece) (r : Nat) (lo hi : Row) (quiet : Bool := false) : Bool :=
  ctx.contract.shared.isEmpty || (ctx.contract.regions[r]?).any fun (b, _) =>
    ctx.contract.outs.zipIdx.all fun ((x, bw, len), w) =>
      let there (o : Row) := Lin.add o (Lin.sub (Lin.var b) (Lin.var bw))
      (!ctx.contract.mayShare x b false || asAtEntry facts w len lo hi quiet mem) && (!ctx.contract.mayShare x b true || asAtEntry facts w len (there lo) (there hi) quiet mem)

/-- Why an array is not read where it may have been written. -/
def mayHaveChanged : String := "a read of an array that may have bytes in common with one that was changed there"

/-- Whether the places are numbers and `q` lies wholly under `p`: then nobody comes to `q` any more. -/
def Piece.under (p q : Piece) : Bool :=
  p.area == q.area && match Lin.isConst p.lo, Lin.isConst p.len, Lin.isConst q.lo, Lin.isConst q.len with
    | some a, some n, some b, some m => decide (a ≤ b ∧ b + m ≤ a + n)
    | _, _, _, _ => p.lo == q.lo && p.len == q.len

/-- Something is written: a piece in front. -/
def Sym.write (s : Sym) (p : Piece) : Sym := { s with mem := p :: s.mem.filter fun q => !p.under q }

/-- A value is written, `n` bytes from `lo` on: as a whole, and the places replaced in it (`with`) as pieces of their own. -/
def Sym.lay (s : Sym) (a : Area) (lo : Row) (n : Nat) (quiet : Bool) : SVal → Sym
  | .put base o v => (s.lay a lo n quiet base).write ⟨a, Lin.add lo o, Lin.const 1, [.num v], quiet⟩
  | v => s.write ⟨a, lo, Lin.const (n : Int), [.value v lo], quiet⟩

/-- Lower than any place of a frame. -/
def LOWEST : Int := -(2 ^ 64)

/-- Nothing is known of the frame below the stack pointer. (A piece must not be taken out: what an older one says of the
same bytes would come to light. To forget is to write a piece that says nothing.) -/
def Sym.forgetBelow (s : Sym) (sp : Int) : Sym :=
  if s.mem.all fun p => p.area != .frame || (Lin.isConst p.lo).any fun o => decide (sp ≤ o) then s
  else s.write ⟨.frame, Lin.const LOWEST, Lin.const (sp - LOWEST), [], false⟩

/-- Do the words of the piece stand in the table? -/
def Piece.hasWords (p : Piece) : Bool := p.says.any fun x => match x with | .words _ => true | _ => false

def Piece.num? (p : Piece) : Option Row := p.says.findSome? fun x => match x with | .num r => some r | _ => none

/-- It is seen at once that the piece has all `len` bytes from `st` on. -/
def Piece.hasAll (facts : Facts) (p : Piece) (st : Row) (len : Nat) : Bool :=
  (st == p.lo && Lin.isConst p.len == some (len : Int)) ||
    (atOnce facts (Lin.sub st p.lo) && atOnce facts (Lin.sub p.hi (Lin.add st (Lin.const (len : Nat)))))

/-- The values that the piece says: as such, and a list made thing by thing, where the piece has all of it: by the use of a definition that gives its bytes,
where there is one (`all`: also without one). -/
def Piece.values (facts : Facts) (p : Piece) (all : Bool := true) : List (SVal × Row) :=
  p.says.filterMap fun x => match x with
    | .value v st => some (v, st)
    | .made l by_ st =>
      let len := l.n * l.eb
      match by_ with
      | some (f, args) => if p.hasAll facts st len then some (.mutCall len f args, st) else none
      | none => if all && p.hasAll facts st len then some (l.value, st) else none
    | _ => none

/-- The one value of length `n` that `p` says from `lo` on. -/
def Piece.wholeVal (ctx : Ctx) (facts : Facts) (p : Piece) (lo : Row) (n : Nat) (one : Bool) : Option SVal :=
  let vs := (p.values facts one).filterMap fun (v, st) => if st == lo && mutValLen ctx v == some n then some v else none
  let made (v : SVal) : Bool := match v with | .made .. => true | _ => false
  vs.find? (fun v => !made v) <|> (if one then vs.find? made else none)

/-- Whether `p` is a single number of 1, 2, 4 or 8 bytes that lies inside `[lo, hi)`. -/
def Piece.numIn (facts : Facts) (p : Piece) (lo hi : Row) : Option (Row × Nat) :=
  match p.num?, Lin.isConst p.len with
  | some r, some k =>
    if (k == 1 || k == 2 || k == 4 || k == 8) && atOnce facts (Lin.sub p.lo lo) && atOnce facts (Lin.sub hi p.hi) then
      some (r, k.toNat)
    else none
  | _, _ => none

/-- The value that these `n` bytes are, as one: what was there as a whole, with the single bytes written since put into
it. And whether all of it is known not to depend on values kept out of the trace.
`one`: also a list made thing by thing that no definition gives. -/
def valueAt (ctx : Ctx) (s : Sym) (a : Area) (lo : Row) (n : Nat) (one : Bool) : List Piece → Option (SVal × Bool)
  | [] => none
  | p :: older =>
    let hi := Lin.add lo (Lin.const (n : Int))
    if p.area != a || p.apart s.facts lo hi then valueAt ctx s a lo n one older
    else if p.lo == lo && Lin.isConst p.len == some (n : Int) then
      (p.wholeVal ctx s.facts lo n one).map (·, p.quiet)
    else if Lin.isConst p.len == some 1 && atOnce s.facts (Lin.sub p.lo lo) && atOnce s.facts (Lin.sub hi p.hi) then
      match p.num?, valueAt ctx s a lo n one older with
      | some r, some (base, q) => if plain s.facts (Lin.sub (Lin.const 255) r) then some (.put base (Lin.sub p.lo lo) r, p.quiet && q) else none
      | _, _ => none
    else none

/-- The whole-array value under the numbers that were written into these `n` bytes. -/
def baseAt (ctx : Ctx) (s : Sym) (a : Area) (lo : Row) (n : Nat) (one : Bool) : List Piece → Option SVal
  | [] => none
  | p :: older =>
    let hi := Lin.add lo (Lin.const (n : Int))
    if p.area != a || p.apart s.facts lo hi then baseAt ctx s a lo n one older
    else if p.lo == lo && Lin.isConst p.len == some (n : Int) then
      p.wholeVal ctx s.facts lo n one
    else if (p.numIn s.facts lo hi).isSome then baseAt ctx s a lo n one older
    else none

/-- The number in the eight bytes of the frame at `o`, where one stands there as such. -/
def cellAt (s : Sym) (o : Int) : Option Row :=
  match wholeAt s.facts .frame (Lin.const o) (Lin.const (o + 8)) s.mem with
  | some p =>
    if Lin.isConst p.lo == some o && Lin.isConst p.len == some 8 then p.num? else none
  | none => none

/-- (The new function is given the one before, and not the state: a table of words that a state before still held would be copied at each change of it.) -/
def Sym.put (s : Sym) (r : Nat) (v : Row) : Sym := let before := s.reg; { s with reg := fun k => if k = r then v else before k }

/-- How far the stack pointer is from where it was at entry. -/
def Sym.sp (s : Sym) : Option Int := Lin.isConst (Lin.sub (s.reg RSP) (Lin.var RSP))

def top : Int := 2 ^ 64 - 1

def ranged (v : Nat) : List Row := [Lin.var v, Lin.sub (Lin.const top) (Lin.var v)]

/-- Two new unknowns for a number divided by a number above zero, the quotient `q` and the remainder `r`,
and what is so of them: x = m * q + r and 0 <= r < m. -/
def Sym.divide (s : Sym) (x : Row) (m : Int) : Sym :=
  let d := Lin.sub x (Lin.add (Lin.scale m (Lin.var s.nvars)) (Lin.var (s.nvars + 1)))
  { s with nvars := s.nvars + 2,
           facts := [d, Lin.scale (-1) d, Lin.var (s.nvars + 1), Lin.sub (Lin.const (m - 1)) (Lin.var (s.nvars + 1))] ++ s.facts,
           known := .div x m s.nvars :: s.known }

/-- The least of some numbers. -/
def leastNat : List Nat → Option Nat
  | [] => none
  | a :: l =>
    match leastNat l with
    | some b => some (if a ≤ b then a else b)
    | none => some a

/-- The least of some numbers. -/
def least : List Int → Option Int
  | [] => none
  | a :: l =>
    match least l with
    | some b => some (if a ≤ b then a else b)
    | none => some a

/-- The least number the facts held say at once that `x` is no more than: a fact is that number less `x`. -/
def boundOf (facts : Facts) (x : Row) : Option Int :=
  (facts.least[x.coeff.map (- ·)]?).map (·.constant + x.constant)

/-- Where a number is seen at once to be no more than some number, its quotient `q` by a number above zero
is no more than that number's quotient. -/
def quotientBound (facts : Facts) (x : Row) (m : Int) (q : Nat) : List Row :=
  match boundOf facts x with
  | some c => [Lin.sub (Lin.const (c / m)) (Lin.var q)]
  | none => []

/-- If a coefficient list has a single `1` at index `k` and zeros elsewhere, return `some k`. -/
def varIdx : List Int → Nat → Option Nat
  | [], _ => none
  | c :: xs, k =>
    if c == 0 then varIdx xs (k + 1)
    else if c == 1 then (if Arithmetic.allZero xs then some k else none)
    else none

/-- Upper bound `256^w` for a valid read width `w ∈ {1, 2, 4, 8}`. -/
def spanPow256 : Nat → Int
  | 1 => 256
  | 2 => 65536
  | 4 => 4294967296
  | 8 => 18446744073709551616
  | _ => 1

/-- Whether `w` is a supported machine/snapshot span width (`1`, `2`, `4`, or `8` bytes). -/
def validWidth (w : Nat) : Bool := w == 1 || w == 2 || w == 4 || w == 8

/-- Target sub-width named by a `t split1` / `t split2` / `t split4` proof step. -/
def splitTagWidth (name : String) : Option Nat :=
  if name == "split1" then some 1
  else if name == "split2" then some 2
  else if name == "split4" then some 4
  else none

/-- Look up a memoized span `(v, src, o', w)` matching `(src, w)` with exact or `plain`-equal offset. -/
def lookupSpan (facts : Facts) (src : SVal) (o : Row) (w : Nat) (spans : List (Nat × SVal × Row × Nat)) : Option Nat :=
  let find (at_ : Row → Bool) := (spans.find? fun (_, src', o', w') => w' == w && at_ o' && src' == src).map Prod.fst
  -- (the very same place first: no fact is asked for that; and two places that are numbers are no one place else)
  let known := (Lin.isConst o).isSome
  find (· == o) <|> find fun o' => !(known && (Lin.isConst o').isSome) && plain facts (Lin.sub o o') && plain facts (Lin.sub o' o)

/-- Look up the offset recorded for span unknown `v` on `(src, w)`. -/
def lookupSpanVar (v : Nat) (src : SVal) (w : Nat) : List (Nat × SVal × Row × Nat) → Option Row
  | [] => none
  | (v', src', o', w') :: rest =>
    if v' == v && src' == src && w' == w then some o'
    else lookupSpanVar v src w rest

/-- Find the source, offset, and width recorded for span unknown `v`. -/
def findSpanVar (v : Nat) : List (Nat × SVal × Row × Nat) → Option (SVal × Row × Nat)
  | [] => none
  | (v', src', o', w') :: rest =>
    if v' == v then some (src', o', w') else findSpanVar v rest

/-- Split a linear combination `x` into `(q, r)` with `ev ρ x = m * ev ρ q + ev ρ r`, pulling out
every term whose coefficient is divisible by `m` (plus `constant / m`). -/
def Lin.splitMod (x : Row) (m : Int) : Row × Row :=
  (⟨Lin.strip (x.coeff.map fun c => if c % m == 0 then c / m else 0), x.constant / m⟩,
   ⟨Lin.strip (x.coeff.map fun c => if c % m == 0 then 0 else c), x.constant % m⟩)

/-- The unknown for the `w` bytes of `src` at `o`: the one of a read before at the same place, as is plain, or a new one. -/
def Sym.span (s : Sym) (src : SVal) (o : Row) (w : Nat) : Nat × Sym :=
  match lookupSpan s.facts src o w s.spans with
  | some v => (v, s)
  | none =>
    let v := s.nvars
    (v, { s with
      nvars := v + 1
      spans := (v, src, o, w) :: s.spans
      facts := [Lin.var v, Lin.sub (Lin.const (spanPow256 w - 1)) (Lin.var v)] ++ s.facts })

/-- The `n` spans of width `w` that follow one another from `o` on, as one number, the lowest first. -/
def Sym.spanSum (src : SVal) (w : Nat) : Nat → Sym → Row → Row × Sym
  | 0, s, _ => (Lin.const 0, s)
  | n + 1, s, o =>
    let (v, s) := s.span src o w
    let (hi, s) := Sym.spanSum src w n s (Lin.add o (Lin.const (w : Int)))
    (Lin.add (Lin.var v) (Lin.scale (spanPow256 w) hi), s)

/-- What the state has for the `2^n` bytes of `src` at `o`: the unknown they were read as, or else the sum of what it has for the two halves.
(So a word keeps the form of its first read, whole or by parts.) -/
def Sym.readBefore (s : Sym) (src : SVal) : Nat → Row → Option Row
  | n, o => (lookupSpan s.facts src o (2 ^ n) s.spans).map Lin.var <|>
    match n with
    | 0 => none
    | n + 1 =>
      match s.readBefore src n o, s.readBefore src n (Lin.add o (Lin.const ((2 ^ n : Nat) : Int))) with
      | some lo, some hi => some (Lin.add lo (Lin.scale (spanPow256 (2 ^ n)) hi))
      | _, _ => none

/-- Where a number is one unknown that was read: the source, the place and the number of bytes. -/
def Sym.loaded (s : Sym) (x : Row) : Option (SVal × Row × Nat) :=
  if x.constant == 0 then (varIdx x.coeff 0).bind fun v => findSpanVar v s.spans else none

/-- Two rows are plainly equal in `facts` (syntactically identical, or both `a - b ≥ 0` and `b - a ≥ 0` plain). -/
def plainEq (facts : Facts) (a b : Row) : Bool :=
  a == b || (plain facts (Lin.sub a b) && plain facts (Lin.sub b a))

/-- A sum of `n` numbers that the facts plainly say is a word that was read, by `n` parts as wide as one another, is that word: `b[o] + 256 * b[o + 1]`
is `b.u16(o)`. -/
def Sym.whole (s : Sym) (r : Row) : Row :=
  let n := (r.coeff.filter (· != 0)).length
  if n < 2 || r.constant != 0 then r
  else
    let top := r.coeff.foldl max 0
    ((s.spans.find? fun (v, _, _, w) => w % n == 0 && top == ((256 ^ (w - w / n) : Nat) : Int) && plainEq s.facts (Lin.var v) r).map (Lin.var ·.1)).getD r

/-- The quotient's unknown, where the state knows what `x` divided by `m` is: the least such unknown. A word that was read and the sum of
its parts are one number, where the facts say so. -/
def divided (s : Sym) (x : Row) (m : Int) : Option Nat :=
  let known (same : Row → Bool) := leastNat <| s.known.filterMap fun
    | .div x' m' q => if m' == m && same x' then some q else none
    | _ => none
  known (· == x) <|> known fun x' => ((s.loaded x).isSome || (s.loaded x').isSome) && plainEq s.facts x' x

/-- A field of a loaded word is a narrower read of the same bytes. Of a word `x` that was read whole and is cut inside at `m = 256^k`,
the quotient and the remainder by `m` are the reads of its bytes from `k` on and before `k`: as wide as the cut allows, or byte by byte
where its first byte was read alone. -/
def Sym.cut (s : Sym) (x : Row) (m : Int) : Option (Row × Row × Sym) :=
  match s.loaded x with
  | none => none
  | some (src, o, w) =>
    ((List.range w).find? fun k => 0 < k && ((256 ^ k : Nat) : Int) == m).map fun k =>
      let w' := if k % 2 == 1 || (lookupSpan s.facts src o 1 s.spans).isSome then 1 else if k % 4 == 2 then 2 else 4
      let (lo, s) := Sym.spanSum src w' (k / w') s o
      let (hi, s) := Sym.spanSum src w' ((w - k) / w') s (Lin.add o (Lin.const (k : Int)))
      let same := Lin.sub x (Lin.add lo (Lin.scale m hi))
      (hi, lo, if plain s.facts same && plain s.facts (Lin.scale (-1) same) then s else { s with facts := [same, Lin.scale (-1) same] ++ s.facts })

/-- A loaded word byte by byte; any other number as it is. -/
def Sym.bytes (s : Sym) (x : Row) : Row × Sym :=
  match s.cut x 256 with
  | some (q, r, s) => (Lin.add r (Lin.scale 256 q), s)
  | none => (x, s)

/-- A number of the machine (from 0 to 2^64 - 1) divided by a number above zero: its quotient and its
remainder, and the state that knows of them. They are found once for one number and one divisor; the
quotient is no less than zero, and no more than the quotient of a number the dividend is seen at once to
be no more than. Where what is not a multiple of the divisor is a loaded word that is cut there, it is cut (`Sym.cut`). -/
def symDivide (s : Sym) (x : Row) (m : Int) : Row × Row × Sym :=
  let (q0, r0) := Lin.splitMod x m
  match s.cut r0 m, divided s x m with
  | some (q, r, s), _ => (Lin.add q0 q, r, s)
  | none, some q => (Lin.var q, Lin.var (q + 1), s)
  | none, none => (Lin.var s.nvars, Lin.var (s.nvars + 1),
      { s.divide x m with facts := quotientBound s.facts x m s.nvars ++ ([Lin.var s.nvars] ++ (s.divide x m).facts) })

/-- Is unknown `v` covered by a `Known.word32 lo hi` range? -/
def inWord32 (v : Nat) : List Known → Bool
  | [] => false
  | .word32 lo hi :: rest => (decide (lo ≤ v) && decide (v < hi)) || inWord32 v rest
  | _ :: rest => inWord32 v rest

/-- Is `r` a single unknown covered by a `Known.word32` range in `s.known`? -/
def isWord32 (s : Sym) (r : Row) : Bool :=
  r.constant == 0 && match varIdx r.coeff 0 with | some v => inWord32 v s.known | none => false

/-- A number known at once to be no less than zero: a word, or one of which a fact says it. -/
def knownNonneg (s : Sym) (r : Row) : Bool := isWord32 s r || plain s.facts r

/-- A row known at once to lie in `[0, 2^32)`: via a `Known.word32` range first, else via `s.facts`. -/
def isWord32Row (s : Sym) (r : Row) : Bool :=
  isWord32 s r || (plain s.facts r && plain s.facts (Lin.sub (Lin.const (W32i - 1)) r))

/-- It is seen at once that `r` is no less than zero and below `lim`. -/
def knownBelow (s : Sym) (r : Row) (lim : Int) : Bool := atOnce s.facts r && rowBoundedBy s.facts r (lim - 1)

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

/-- Optional proof-file hint unifying a span read at `(src, o, w)` with a previously read span `(v, src, o', w)`
whose offset `o'` is provably equal to `o` by linear arithmetic. -/
def popSameSpan (ctx : Ctx) (s : Sym) (src : SVal) (o : Row) (w : Nat) : V (Option Nat) := fun items =>
  match items.line items.next with
  | some (.tag name v) =>
    if name == "samebyte" then .ok (some v, { items with next := items.next + 1 })
    else if name == "newbyte" then .ok (none, { items with next := items.next + 1 })
    else .ok (none, items)
  | some _ => .ok (none, items)
  | none =>
    if ctx.advice.sameByte s src o w then
      let pairs := (s.spans.filterMap fun (v, src', o', w') =>
        if w' == w && src' == src && !Lin.sameCoeff o.coeff o'.coeff then some [Lin.const (v : Int), Lin.sub o o'] else none).flatten
      if pairs.isEmpty then .ok (none, items)
      else need "samebyte" s.facts pairs items
    else .ok (none, items)

/-- That unknown, where the proof may also say which read before was at the same place. -/
def takeSpan (ctx : Ctx) (s : Sym) (src : SVal) (o : Row) (w : Nat) : V (Nat × Sym) :=
  match lookupSpan s.facts src o w s.spans with
  | some v => pure (v, s)
  | none => do
    match ← popSameSpan ctx s src o w with
    | some v =>
      match lookupSpanVar v src w s.spans with
      | some o' => do
        entail s.facts (Lin.sub o o')
        entail s.facts (Lin.sub o' o)
        pure (v, s)
      | none => refuse "a same-byte step names an unknown that is not a byte of this run"
    | none => pure (s.span src o w)

/-- The `k` spans of width `w'` that follow one another from `o` on, as one number, the lowest first:
the sum of `256^(j*w')` times span `j`. -/
def spanParts (ctx : Ctx) (s : Sym) (src : SVal) (o : Row) (w' : Nat) : Nat → V (Row × Sym)
  | 0 => pure (Lin.const 0, s)
  | k + 1 => do
    let (v, s1) ← takeSpan ctx s src o w'
    let (hi, s2) ← spanParts ctx s1 src (Lin.add o (Lin.const (w' : Int))) w' k
    pure (Lin.add (Lin.var v) (Lin.scale (spanPow256 w') hi), s2)

/-- May another read of `src` share some of the `w` bytes at `o`, and not be a read of all of the same? -/
def hasSplitCandidate (facts : Facts) (src : SVal) (o : Row) (w : Nat) (spans : List (Nat × SVal × Row × Nat)) : Bool :=
  spans.any fun (_, src2, o2, w2) =>
    src2 == src && (w2 != w || (Lin.isConst (Lin.sub o o2)).any (· != 0)) &&
    !plain facts (Lin.sub o2 (Lin.add o (Lin.const (w : Int)))) &&
    !plain facts (Lin.sub o (Lin.add o2 (Lin.const (w2 : Int))))

/-- The word `v` is the sum of its `w / w'` parts of width `w'`, each read before or new: known from then on. -/
def applySpanSplit (ctx : Ctx) (s : Sym) (src : SVal) (v w' : Nat) : V Sym :=
  match findSpanVar v s.spans with
  | none => refuse "a span-split step names an unknown that cannot be partitioned here"
  | some (src', o, w) =>
    if src' == src && w' < w && w % w' == 0 then do
      let (sum, s) ← spanParts ctx s src o w' (w / w')
      pure { s with facts := [Lin.sub (Lin.var v) sum, Lin.sub sum (Lin.var v)] ++ s.facts }
    else refuse "a span-split step names an unknown that cannot be partitioned here"

/-- So many of those as the proof says here, one after another (`t split1 v`, `t split2 v`, `t split4 v`), up to `t nosplit 0`, or to one that names
the read itself (`0`): how wide the parts are of which that is the sum (0: of none that the proof names). -/
def popSpanSplitsLoop (ctx : Ctx) (src : SVal) (o : Row) (w : Nat) : Nat → Sym → V (Nat × Sym)
  | 0, s => pure (0, s)
  | fuel + 1, s => fun items =>
    match items.line items.next with
    | some (.tag name v) =>
      let rest := { items with next := items.next + 1 }
      match splitTagWidth name with
      | some w' => if v == 0 then .ok ((w', s), rest) else (applySpanSplit ctx s src v w' >>= popSpanSplitsLoop ctx src o w fuel) rest
      | none => .ok ((0, s), if name == "nosplit" then rest else items)
    | some _ => .ok ((0, s), items)
    | none =>
      match ctx.advice.spanSplit s src o w with
      | none => .ok ((0, s), items)
      | some goals => need "spansplit" s.facts goals items

/-- The proof is asked for them only where another read of the source may share a byte with this one: at most one for each word read before, and one
for this read. -/
def popSpanSplits (ctx : Ctx) (src : SVal) (o : Row) (w : Nat) (s : Sym) : V (Nat × Sym) :=
  if hasSplitCandidate s.facts src o w s.spans then popSpanSplitsLoop ctx src o w (s.spans.length + 1) s else pure (0, s)

/-- The facts say of each word in this sum that it is one: from 0 to 2^32 - 1. -/
def Sym.wordBounds (s : Sym) (r : Row) : Sym :=
  { s with facts := (r.coeff.zipIdx.filterMap fun (c, v) =>
      if c != 0 && inWord32 v s.known && !(plain s.facts (Lin.var v) && plain s.facts (Lin.sub (Lin.const (W32i - 1)) (Lin.var v)))
      then some [Lin.var v, Lin.sub (Lin.const (W32i - 1)) (Lin.var v)] else none).flatten ++ s.facts }

/-- Add `r ≥ 0` to `facts` when it is not already plain there. -/
def addPlain (facts : Facts) (r : Row) : Facts := if plain facts r then facts else [r] ++ facts

/-- The `w` bytes (1, 2, 4 or 8) from `o` on, as a number, the lowest first, of a source that does not change, `lenRow` bytes long. What was read before
is known, and so is that it lies in the source; else that is shown (or taken as known where `assumed` holds), and they are a new unknown, and the sum of
its parts, where the proof says so. -/
def readBaseSpan (ctx : Ctx) (s : Sym) (src : SVal) (lenRow : Row) (o : Row) (w : Nat) (assumed : Bool := false) : V (Row × Sym) :=
  if !validWidth w then refuse "a read of a run of bytes that is not one, two, four or eight bytes: not here yet"
  else match s.readBefore src w.log2 o with
    | some r => pure (r, s.wordBounds r)
    | none => do
      let g := Lin.sub lenRow (Lin.add o (Lin.const (w : Int)))
      let pre : V Sym := if assumed then pure { s with facts := addPlain (addPlain s.facts o) g }
        else do entail s.facts o; entail s.facts g; pure s
      let s ← pre
      let (w', s) ← popSpanSplits ctx src o w s
      match s.readBefore src w.log2 o with
      | some r => pure (r, s)
      | none =>
        let (v, s) ← takeSpan ctx s src o w
        let parts : V Sym := if validWidth w' then applySpanSplit ctx s src v w' else pure s
        let s ← parts
        pure (Lin.var v, s)

/-- Read `w` bytes (`w ∈ {1, 2, 4, 8}`) from read-only run `r` starting at offset `o`, little-endian. -/
def readSpan (ctx : Ctx) (s : Sym) (r : Nat) (o : Row) (w : Nat) (assumed : Bool := false) : V (Row × Sym) :=
  match ctx.contract.regions[r]? with
  | none => refuse "no such run of bytes"
  | some (_, len) => readBaseSpan ctx s (.region r) len.row o w assumed

/-- Read `w` bytes (`w ∈ {1, 2, 4, 8}`) from entry memory of mutable run `k` at offset `o`, little-endian. -/
def readInRunSpan (ctx : Ctx) (s : Sym) (k : Nat) (o : Row) (w : Nat) (assumed : Bool := false) : V (Row × Sym) :=
  match ctx.contract.outs[k]? with
  | none => refuse "no such mutable run of bytes"
  | some (_, _, len) => readBaseSpan ctx s (.inRun k) len.row o w assumed

/-- `size` bytes (1, 2, 4 or 8) from `o` on of an array that stands as it is, as a number, the lowest first. -/
def readStanding (ctx : Ctx) (s : Sym) (v : SVal) (o : Row) (size : Nat) (assumed : Bool := false) : V (Row × Sym) :=
  match v with
  | .region r => readSpan ctx s r o size assumed
  | .slice r off len => do
    entail s.facts off
    entail s.facts o
    entail s.facts (Lin.sub len (Lin.add o (Lin.const (size : Int))))
    readSpan ctx s r (Lin.add off o) size false
  | .inRun k => readInRunSpan ctx s k o size assumed
  | .inSlice k off len => do
    entail s.facts off
    entail s.facts o
    entail s.facts (Lin.sub len (Lin.add o (Lin.const (size : Int))))
    readInRunSpan ctx s k (Lin.add off o) size false
  | .mutCall len _ _ => readBaseSpan ctx s v (Lin.const (len : Int)) o size assumed
  | _ => refuse "a byte of what is no run of bytes"

inductive Where where
  | frame (off : Int)
  | region (r : Nat) (off : Row)
  | out (w : Nat) (off : Row)

/-- How many general registers the verifier follows: as many as the machine of the function's contract has
(sixteen on x86-64, thirty-two on AArch64). -/
def Ctx.nreg (ctx : Ctx) : Nat := ctx.contract.regs

/-- The register a name of an EFFECT stands for, where the function's machine has that register. -/
def Ctx.regOf (ctx : Ctx) (bind : Bind) (n : String) : Option Nat := (Ode.regOf bind n).filter fun r => decide (r < ctx.nreg)

def findRegion (addr : Row) : List (Nat × RegionLen) → Nat → Option Where
  | [], _ => none
  | (base, _) :: more, k =>
    if Lin.coeffOf addr base == 1 then some (.region k (Lin.sub addr (Lin.var base))) else findRegion addr more (k + 1)

def findOut (addr : Row) : List (String × Nat × RegionLen) → Nat → Option Where
  | [], _ => none
  | (_, base, _) :: more, k =>
    if Lin.coeffOf addr base == 1 then some (.out k (Lin.sub addr (Lin.var base))) else findOut addr more (k + 1)

/-- Where an address is: in the frame, in a run given to read, or in one given to write. (At a place that is a number, what a run of
words holds is a word of the table: `readArray` reads it, and there is no answer here.) -/
def locate (ctx : Ctx) (addr : Row) : Option Where :=
  match Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c => some (.frame c)
  | none =>
    match findRegion addr ctx.contract.regions 0 with
    | some w => some w
    | none => findOut addr ctx.contract.outs 0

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

/-! ## An instruction's effect, on symbols -/

/-- The value of an expression of an effect: a number from 0 to 2^64 - 1, or what a flag is to be. -/
inductive EV where
  | lin (r : Row)
  | equal (a b : Row)
  | below (a b : Row)

def inRange (facts : Facts) (r : Row) : V Unit := do
  entail facts r
  entail facts (Lin.sub (Lin.const top) r)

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

/-- The row with each remainder by a multiple of 2^32 in it (`q + 1` of `Known.div x m q`) that has no term written as the number it is the
remainder of. Modulo 2^32 that is the same. The newest come first, so that what a remainder was made from is
followed in its turn. -/
def dropRems (known : List Known) : List Known → Row → Row
  | [], r => r
  | .div x m q :: more, r =>
    let c := r.coeff.getD (q + 1) 0
    dropRems known more (if c % W32i != 0 && decide (0 < m) && m % W32i == 0 && (knownVarTerm (q + 1) known).isNone then Lin.add r (Lin.scale c (Lin.sub x (Lin.var (q + 1)))) else r)
  | _ :: more, r => dropRems known more r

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

def WordSum.one (i : Nat) : WordSum := ⟨[(i, 1)], Lin.const 0⟩

/-- The same word with the rows among its terms added to its row: said in one way, however it came about. -/
def WordSum.flat (t : Tab) (w : WordSum) : WordSum :=
  let (ts, r) := splitAtoms t w.ts
  ⟨ts, Lin.word (Lin.add r w.row)⟩

def WordSum.add (t : Tab) (x y : WordSum) : WordSum := ⟨mergeAdd (addends t x.ts) (addends t y.ts), Lin.add x.row y.row⟩

def WordSum.scale (t : Tab) (n : Nat) (x : WordSum) : WordSum := ⟨scaleTerms n (addends t x.ts), Lin.scale n x.row⟩

/-- A row as a word is a sum of terms and a row: its remainders followed (`dropRems`), and each unknown that is a
word with a term (`Known.termVal`) taken as that term. -/
def rowTerms (known : List Known) (t : Tab) (r : Row) : WordSum :=
  let w := Lin.word (dropRems known known r)
  let (_, ts, rem) := splitTermCoeffs known t w.coeff 0
  ⟨ts, ⟨Lin.strip rem, w.constant⟩⟩

/-- The word that a row is, as a term: made where it is not in the table. -/
def wAtomK (known : List Known) (r : Row) (t : Tab) : Nat × Tab :=
  let ⟨ts, rest⟩ := rowTerms known t r
  if rest == Lin.const 0 then wSum ts t
  else
    let (rid, t1) := wAtom rest t
    wSum (mergeAdd [(rid, 1)] ts) t1

/-- A linear row for the 32-bit word term `id`: directly its `atom` row if known in `[0, 2^32)`,
reusing an existing `Known.termVal` unknown if present, or allocating one fresh unknown in `[0, 2^32)`. -/
def rowOfTerm (s : Sym) (id : Nat) : Row × Sym :=
  let atom := match s.tab.arr[id]? with
    | some (.atom r) => if isWord32Row s r then some r else none
    | _ => none
  match atom with
  | some r => (r, s)
  | none =>
    match knownTermVal id s.known with
    | some v => (Lin.var v, s)
    | none => (Lin.var s.nvars, { s with nvars := s.nvars + 1, known := .termVal s.nvars id :: .word32 s.nvars (s.nvars + 1) :: s.known })

/-- That number, and that it lies in `[0, 2^32)`: where a word becomes a number, sums and bounds are asked of it. -/
def valOfTerm (s : Sym) (id : Nat) : Row × Sym :=
  let (r, s) := rowOfTerm s id
  let most := Lin.sub (Lin.const (W32i - 1)) r
  (r, if plain s.facts r && plain s.facts most then s else { s with facts := [r, most] ++ s.facts })

/-- A term for each thing of a list, made one after another: their numbers, and the table then. -/
def termsOf {α : Type} (mk : α → Tab → Nat × Tab) : List α → Tab → List Nat × Tab
  | a :: as, t => ((mk a t).1 :: (termsOf mk as (mk a t).2).1, (termsOf mk as (mk a t).2).2)
  | [], t => ([], t)

/-- Collect `count` consecutive indexed optional items starting at index `k`. -/
def collectFrom {α : Type} (get : Nat → Option α) : Nat → Nat → Option (List α)
  | 0, _ => some []
  | count + 1, k =>
    match get k, collectFrom get count (k + 1) with
    | some x, some rest => some (x :: rest)
    | _, _ => none

/-- Update `s.tab` in place by moving ownership out of `s` before mutating it. -/
abbrev withTab {α : Type} (s : Sym) (f : Tab → α × Tab) : V (α × Sym) :=
  let tab := s.tab
  let s := { s with tab := {} }
  let made := f tab
  pure (made.1, { s with tab := made.2 })

/-- Word `k` of an array as it was at entry, of which register `b` held the address: by what was read of it before, or a word of the table. -/
def Sym.entryWord (s : Sym) (src : SVal) (b k : Nat) (t : Tab) : Nat × Tab :=
  match s.readBefore src 2 (Lin.const (4 * (k : Int))) with
  | some r => wAtomK s.known r t
  | none => intern (.input b k) t

/-- Reduce `r ≠ 0` by a positive common divisor `g` of all coefficients and constant (`g * S ≠ 0 ↔ S ≠ 0`). -/
def primNeqRow (r : Row) : Row :=
  let g := Nat.gcd (coeffGcd r.coeff) r.constant.natAbs
  if g > 1 then
    let gi : Int := (g : Int)
    ⟨r.coeff.map (fun c => c / gi), r.constant / gi⟩
  else r

/-- The words of an array that is known as one value, from word `k` on: each is the read of its four bytes. -/
def Sym.valueWords (v : SVal) : Nat → Nat → Sym → List Nat × Sym
  | 0, _, s => ([], s)
  | m + 1, k, s =>
    let (r, s) := match s.readBefore v 2 (Lin.const (4 * (k : Int))) with
      | some r => (r, s)
      | none => let (x, s) := s.span v (Lin.const (4 * (k : Int))) 4; (Lin.var x, s)
    let (id, t) := wAtomK s.known r s.tab
    let (ids, s) := Sym.valueWords v m (k + 1) { s with tab := t }
    (id :: ids, s)

/-- What a definition was used with, as a key: a number, or a part of an array as it was at entry. -/
def SVal.key? (ctx : Ctx) : SVal → Option Key
  | .lin r => some (.num r)
  | .region k => (ctx.contract.regions[k]?).map fun (b, l) => .span b (Lin.const 0) l.row
  | .slice k off len => (ctx.contract.regions[k]?).map fun (b, _) => .span b off len
  | .inRun w => (ctx.contract.outs[w]?).map fun (_, b, l) => .span b (Lin.const 0) l.row
  | .inSlice w off len => (ctx.contract.outs[w]?).map fun (_, b, _) => .span b off len
  | _ => none

/-- The numbers of a list written out. -/
def rowsOf : List SVal → Option (List Row)
  | [] => some []
  | .lin r :: more => (rowsOf more).map (r :: ·)
  | _ => none

/-- Each of these as a key, one after the other. -/
def holdAll (one : SVal → Sym → Option (Key × Sym)) : List SVal → Sym → Option (List Key × Sym)
  | [], s => some ([], s)
  | v :: vs, s => (one v s).bind fun (k, s) => (holdAll one vs s).map fun (ks, s) => (k :: ks, s)

/-- A value as a key. An array that a definition gives is one by its words, of which it is known from then on what they are. (No answer: that is not followed.) -/
def Sym.holdWords (ctx : Ctx) : Nat → SVal → Sym → Option (Key × Sym)
  | 0, v, s => (v.key? ctx).map (·, s)
  | fuel + 1, v, s =>
    match v with
    | .made ["a"] [.items vs] "x" (.index (.name "a") (.name "x")) n 4 =>
      if vs.length != n then none else (rowsOf vs).map fun rows =>
        let (ids, t) := termsOf (wAtomK s.known) rows s.tab
        (.wbytes ids, { s with tab := t })
    | .mutCall n f vs =>
      if n % 4 != 0 || 4096 < n then none else              -- (that is work for each word: a longer one is not followed)
      let (ids, s) := s.valueWords (.mutCall n f vs) (n / 4) 0
      if s.known.any fun k => match k with | .held g _ ids' => g == f && ids' == ids | _ => false then some (.wbytes ids, s) else
      match holdAll (Sym.holdWords ctx fuel) vs s with
      | some (ks, s) => some (.wbytes ids, { s with known := .held f ks ids :: s.known })
      | none => some (.wbytes ids, s)
    | v => (v.key? ctx).map (·, s)

/-- The piece with its words, where all of it is known as what a definition gives. -/
def Piece.wordsByValue (ctx : Ctx) (p : Piece) (s : Sym) : Piece × Sym :=
  match (p.says.findSome? fun x => match x with
    | .value (.mutCall n f vs) st => if st == p.lo && Lin.isConst p.len == some (n : Int) then some (SVal.mutCall n f vs) else none
    | _ => none).bind (Sym.holdWords ctx DEEP · s) with
  | some (.wbytes ids, s) => ({ p with says := p.says ++ [.words ids] }, s)
  | _ => (p, s)

/-- The piece with its words, where it is whole words: as they were at entry (`run`: the register that held the array's
address then, and how many bytes it has), or the word or the two words of a number. -/
def Piece.withWords (ctx : Ctx) (run : Option (Nat × Nat)) (p : Piece) (s : Sym) : Piece × Sym :=
  if p.hasWords then (p, s) else
  match Lin.isConst p.lo, Lin.isConst p.len with
  | some a, some n =>
    if !(a % 4 = 0 ∧ n % 4 = 0) then (p, s) else
    match p.num?, run with
    | some r, _ =>
      if n = 4 then
        let made := wAtomK s.known r s.tab
        ({ p with says := p.says ++ [.words [made.1]] }, { s with tab := made.2 })
      else if n = 8 then
          -- (where the row shows its high half, that is the high half; any other number is divided)
          let (high, s) := if Lin.hasHigh r && isWord32Row s (Lin.word r) then (Lin.high r, s)
                           else let d := symDivide s r W32i; (d.1, d.2.2)
          let lo := wAtomK s.known r s.tab
          let hi := wAtomK s.known high lo.2
          ({ p with says := p.says ++ [.words [lo.1, hi.1]] }, { s with tab := hi.2 })
      else (p, s)
    | none, some (b, size) =>
      if p.says.any (fun x => match x with | .value (.inRun w) st => p.area == .out w && st == Lin.const 0 | _ => false) && decide (0 ≤ a ∧ a + n ≤ size) then
        let src := match p.area with | .out w => SVal.inRun w | .frame => .items []
        let made := termsOf (s.entryWord src b) ((List.range (n.toNat / 4)).map (a.toNat / 4 + ·)) s.tab
        ({ p with says := p.says ++ [.words made.1] }, { s with tab := made.2 })
      else p.wordsByValue ctx s
    | none, none => p.wordsByValue ctx s
  | _, _ => (p, s)

def withWordsAll (ctx : Ctx) (which : Piece → Bool) (run : Option (Nat × Nat)) : List Piece → Sym → List Piece × Sym
  | [], s => ([], s)
  | p :: older, s =>
    let (p, s) := if which p then p.withWords ctx run s else (p, s)
    let (older, s) := withWordsAll ctx which run older s
    (p :: older, s)

def Sym.touchThese (ctx : Ctx) (s : Sym) (which : Piece → Bool) (run : Option (Nat × Nat)) : Sym :=
  let (mem, s) := withWordsAll ctx which run s.mem { s with mem := [] }
  { s with mem := mem }

/-- The words of the run given to write are put into the table, wherever a piece of it is whole words. -/
def Sym.touch (ctx : Ctx) (s : Sym) (w : Nat) : Sym :=
  s.touchThese ctx (·.area == .out w) (ctx.outWhole w)

/-- The same for the bytes of the frame from `lo` to before `hi`. -/
def Sym.touchFrame (ctx : Ctx) (s : Sym) (lo hi : Int) : Sym :=
  s.touchThese ctx (fun p => p.area == .frame && !p.apart s.facts (Lin.const lo) (Lin.const hi)) none

/-- The same for the `n` bytes from the place `o` of an area on. -/
def Sym.touchAt (ctx : Ctx) (s : Sym) (o : Int) (n : Nat) : Area → Sym
  | .out w => s.touch ctx w
  | .frame => s.touchFrame ctx o (o + n)

/-- The word of the table that is known to stand at `o`. -/
def wordAt (s : Sym) (a : Area) (o : Int) : Option Nat :=
  match wholeAt s.facts a (Lin.const o) (Lin.const (o + 4)) s.mem with
  | some p =>
    match Lin.isConst p.lo with
    | some b =>
      if b ≤ o ∧ (o - b) % 4 = 0 then
        p.says.findSome? fun x => match x with | .words ids => ids[((o - b) / 4).toNat]? | _ => none
      else none
    | none => none
  | none => none

/-- The words from `o` on, `count` of them. -/
def wordsAt (s : Sym) (a : Area) (o : Int) (count : Nat) : Option (List Nat) :=
  collectFrom (fun k => wordAt s a (o + 4 * (k : Int))) count 0

/-- May the function read there? A run given only to write is not read, not even where something was written to it. -/
def Area.readable (ctx : Ctx) : Area → Bool
  | .frame => true
  | .out w => (ctx.contract.outs[w]?).any ctx.contract.inouts.contains

/-- Read words at a fixed offset divisible by four: of a run given to read, or, where it is known what words they are, of one that
may be read and written or of the frame. -/
def symLoadWords (ctx : Ctx) (s : Sym) (addr : Row) (width : Nat) : V (List Nat × Sym) :=
  let bytes := if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"
  let badSize := if width = 4 then "sixteen bytes that are not four words of the run"
                 else if width = 1 then "four bytes that are not a word of the run"
                 else if width = 2 then "eight bytes that are not two words of the run"
                 else "sixty-four bytes that are not sixteen words of the run"
  match findOut addr ctx.contract.outs 0 with
  | some (.out w off) =>
    match Lin.isConst off, ctx.outSize w with
    | some c, some n =>
      if !(Area.out w).readable ctx then refuse s!"{bytes} bytes of a run given only to write"
      else if !(0 ≤ c ∧ c % 4 = 0 ∧ c + 4 * width ≤ n) then refuse badSize
      else
        let s := s.touchThese ctx (fun p => p.area == .out w && !p.apart s.facts (Lin.const c) (Lin.const (c + 4 * (width : Int)))) (ctx.outWhole w)
        match wordsAt s (.out w) c width with
        | some ids => pure (ids, s)
        | none => refuse s!"{bytes} bytes of a run of which it is not known what words they are"
    | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
  | _ =>
    match Lin.isConst (Lin.sub addr (Lin.var RSP)), s.sp with
    | some o, some sp =>
      if sp ≤ o ∧ o + 4 * (width : Int) ≤ 0 then
        let s := s.touchFrame ctx o (o + 4 * (width : Int))
        match wordsAt s .frame o width with
        | some ids => pure (ids, s)
        | none => refuse s!"{bytes} bytes of the frame that are not known words"
      else refuse s!"{bytes} bytes that are of no run of words given to read"
    | _, _ =>
      match findRegion addr ctx.contract.regions 0 with
      | some (.region k off) =>
        match Lin.isConst off, ctx.contract.regions[k]? with
        | some c, some (b, l) =>
          if !still ctx s.facts s.mem k off (Lin.add off (Lin.const (4 * (width : Int)))) then refuse mayHaveChanged
          else if 0 ≤ c ∧ c % 4 = 0 then do
            entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
            withTab s (termsOf (s.entryWord (.region k) b) ((List.range width).map (c.toNat / 4 + ·)))
          else refuse badSize
        | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
      | _ => refuse s!"{bytes} bytes that are of no run of words given to read"

/-- The value of a use of a definition, where the verifier holds one. -/
def knownValue : List SFact → SCall → Option Row
  | [], _ => none
  | .value c' v :: more, c => if c' == c then some v else knownValue more c
  | .same _ _ :: more, c => knownValue more c
  | .neq _ :: more, c => knownValue more c
  | .definedNat _ _ :: more, c => knownValue more c
  | .number _ :: more, c => knownValue more c

/-- Linear lower/upper bounds added when holding a fresh non-negative symbol `v` with optional strict upper bound `hi`. -/
def holdBds (v : Nat) : Option Nat → List Row
  | some (n + 1) => [Lin.var v, Lin.sub (Lin.const n) (Lin.var v)]
  | _ => [Lin.var v]

/-- Reuse a known held row for `c`, or allocate a fresh non-negative (and `< n`-bounded if `hi = some n`)
row and record `SFact.value c (Lin.var v)`. Shared by loads and `t hold`. -/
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

/-- Fast non-negative upper bound on `dot cs (fun k => ρ (i + k))` when every non-zero coefficient is
positive and each variable is seen at once from `facts` or `Known.word32` to lie in `[0, u]`. -/
def rowUpperAux (facts : Facts) (known : List Known) : List Int → Nat → Option Int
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
def rowUpper (facts : Facts) (known : List Known) (r : Row) : Option Int :=
  if r.constant < 0 then none
  else (rowUpperAux facts known r.coeff 0).map (r.constant + ·)

/-- Exact Euclidean split `x = m * q + r` with `0 ≤ r < m` proved immediately from `facts`/`known` without
introducing division variables (extracts individual bytes/words from multi-byte loads and shift-adds). -/
def symSplit (facts : Facts) (known : List Known) (x : Row) (m : Int) : Option (Row × Row) :=
  let (q, r) := Lin.splitMod x m
  match rowUpper facts known r with
  | some u => if u < m then some (q, r) else none
  | none => none

/-- A remainder by 2^64 is a wrap, and what all of `x` has in common with 2^64 is taken out of it, `(g * b) % (g * n) = g * (b % n)`: so what a
contract says as `u64(b << 13)` or `b *% 8192` and what the machine shifts are one number. (`g`, `b`, `n`; by any other `m` nothing is taken out.) -/
def wrapBy (x : Row) (m : Int) : Int × Row × Int :=
  if m == M64 && x.constant % 2 == 0 && x.coeff.all (· % 2 == 0) then       -- (else they have none in common: asked first, as most have not)
    let g : Int := (Nat.gcd (Nat.gcd (coeffGcd x.coeff) x.constant.natAbs) M64 : Nat)
    (g, ⟨x.coeff.map (· / g), x.constant / g⟩, m / g)
  else (1, x, m)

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
    | none =>
      let w := wrapBy x m
      (Lin.scale w.1 (symDivide s w.2.1 w.2.2).2.1, (symDivide s w.2.1 w.2.2).2.2)

/-- The quotient likewise. -/
def symQuot (s : Sym) (x : Row) (m : Int) : Row × Sym :=
  if x.coeff.all (fun c => c % m == 0) then (⟨Lin.strip (x.coeff.map (· / m)), x.constant / m⟩, s)
  else match symSplit s.facts s.known x m with
    | some (q, _) => (q, s)
    | none => ((symDivide s x m).1, (symDivide s x m).2.2)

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

/-- The number that bytes `k` to `k + size - 1` are, of a number `x` of which the lowest `n` bytes stand there. -/
def partOf (s : Sym) (x : Row) (k n size : Nat) : Row × Sym :=
  let (q, s) := symQuot s x (256 ^ k : Nat)
  if k + size = 8 ∧ n = 8 then (q, s) else symLow s q (256 ^ size : Nat)

/-- The number that bytes `k` to `k + size - 1` of these words are. -/
def partOfWords (s : Sym) (ids : List Nat) (k size : Nat) : Option (Row × Sym) :=
  match ids[k / 4]? with
  | none => none
  | some id =>
    let (r0, s) := valOfTerm s id
    if k % 4 = 0 ∧ size = 8 then
      (ids[k / 4 + 1]?).map fun id1 => let (r1, s) := valOfTerm s id1; (Lin.add r0 (Lin.scale W32i r1), s)
    else if k % 4 + size ≤ 4 then some (partOf s r0 (k % 4) 4 size)
    else none

/-- Each number of times is no less than zero, and so is each unknown there is any of. -/
def partsNonnegAux (facts : Facts) (known : List Known) : List Int → Nat → Bool
  | [], _ => true
  | c :: cs, i => (c == 0 || (decide (0 ≤ c) && (inWord32 i known || plain facts (Lin.var i)))) && partsNonnegAux facts known cs (i + 1)

/-- A sum of parts none of which is below zero, as a number made of bytes is. -/
def partsNonneg (facts : Facts) (known : List Known) (r : Row) : Bool :=
  decide (0 ≤ r.constant) && partsNonnegAux facts known r.coeff 0

/-- A row seen to be a word: at once, or by its parts, as a number made of four bytes is. -/
def isWordRow (s : Sym) (r : Row) : Bool :=
  isWord32Row s r || (partsNonneg s.facts s.known r && rowBoundedBy s.facts r (W32i - 1))

/-- Which power of two a number is, from 2 to 2^32. -/
def powerBelow33 (m : Int) : Option Nat := (List.range 33).find? fun k => decide (0 < k) && m == (2 : Int) ^ k

/-- The product of two words as a word, where this fact says that the unknown `v` is their product. -/
def productOf (s : Sym) (v : Nat) : Known → Option (Nat × Tab)
  | .bin .mul64 w x y =>
    if w = v && isWordRow s x && isWordRow s y then
      let (a, t) := wAtomK s.known x s.tab
      let (b, t) := wAtomK s.known y t
      some (wMul a b t)
    else none
  | _ => none

/-- The word term of the unknown `v`, where this fact says what `v` is made of and that is a word or two: the bits
of both of two words, of either, of one or the other, or a word shifted right or cut to its low bits. (`x | y` is
`x + y - (x & y)`.) -/
def madeOf (s : Sym) (v : Nat) (k : Known) : Option (Nat × Tab) :=
  let two (x y : Row) (f : Nat → Nat → Tab → Nat × Tab) : Option (Nat × Tab) :=
    if isWordRow s x && isWordRow s y then
      let (a, t) := wAtomK s.known x s.tab
      let (b, t) := wAtomK s.known y t
      some (f a b t)
    else none
  match k with
  | .bin .xor w x y => if w = v then two x y wXor else none
  | .bin .and w x y => if w = v then two x y wAnd else none
  | .bin .or w x y => if w = v then two x y wOr else none
  | .rotr w x n =>
    if w = v && decide (n ≤ 32) then
      let (a, t) := wAtomK s.known x s.tab
      some (wRotr a n t)
    else none
  | .div x m q =>
    if q + 1 = v && m == W32i then
      match (if x.constant == 0 then varIdx x.coeff 0 else none).bind fun w => s.known.findSome? (productOf s w) with
      | some p => some p                                  -- (the low half of a product of two words is their product as words)
      | none => some (wAtomK s.known x s.tab)
    else if (q = v || q + 1 = v) && isWordRow s x then
      match powerBelow33 m with
      | some n =>
        let (a, t) := wAtomK s.known x s.tab
        if q = v then (if n < 32 then some (wShr a n t) else none)
        else
          let (b, t) := wAtom (Lin.const (m - 1)) t
          some (wAnd a b t)
      | none => none
    else none
  | _ => none

/-- The state with the word term of the number `r` noted, where `r` is one unknown made of words by an operation on
bits and has no term yet. So a word can be followed through the general registers. -/
def noteWord (s : Sym) (r : Row) : Sym :=
  if r.constant != 0 then s
  else match varIdx r.coeff 0 with
  | none => s
  | some v =>
    if (knownVarTerm v s.known).isSome then s
    else match s.known.findSome? (madeOf s v) with
    | some (id, t) => { s with tab := t, known := .termVal v id :: .word32 v (v + 1) :: s.known }
    | none => s

/-- `noteWord` for the general register that a statement sets. -/
def noteSet (bind : Bind) (s : Sym) : Stmt → Sym
  | .set (.name n) _ => match regOf bind n with
    | some r => noteWord s (s.reg r)
    | none => s
  | _ => s

/-- `noteSet` for each statement of an instruction. -/
def noteWords (i : Instr) (s : Sym) : Sym := i.effect.foldl (noteSet i.bind) s

/-- The unknown the state knows as `op(x, y)` (in either order, syntactically). -/
def knownBin (op : KnownBinOp) (x y : Row) : List Known → Option Nat
  | [] => none
  | .bin op' v x' y' :: more => if op' = op ∧ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) then some v else knownBin op x y more
  | _ :: more => knownBin op x y more

/-- The unknown the state knows as `op(x, y)` (in either order, modulo plain equalities in `facts`). -/
def knownBinEq (op : KnownBinOp) (facts : Facts) (x y : Row) : List Known → Option Nat
  | [] => none
  | .bin op' v x' y' :: more =>
    if op' == op && ((plainEq facts x' x && plainEq facts y' y) || (plainEq facts x' y && plainEq facts y' x)) then some v
    else knownBinEq op facts x y more
  | _ :: more => knownBinEq op facts x y more

/-- The least number that `r` is seen at once to be no more than. -/
def bitCeiling (facts : Facts) (r : Row) : Option Int :=
  match Lin.isConst r with
  | some c => some c
  | none => least ((boundOf facts r).toList ++ (rowUpperBound facts r).toList)

/-- The least positive width covering both operands. `ranged` already gives 64 bits. -/
def commonWidth (facts : Facts) (x y : Row) : Option Nat :=
  match bitCeiling facts x, bitCeiling facts y with
  | some a, some b =>
    let k := (max a b).toNat.log2 + 1
    if k < 64 then some k else none
  | _, _ => none

/-- AND, OR and XOR set no bit above those of their operands. -/
def bitWidthBound (facts : Facts) (x y : Row) (v : Nat) : List Row :=
  match commonWidth facts x y with
  | some k => [Lin.sub (Lin.const (2 ^ k - 1)) (Lin.var v)]
  | none => []

/-- True when `0 ≤ x ≤ 1` is plainly in `facts`. -/
def isBit (facts : Facts) (x : Row) : Bool :=
  plain facts x && plain facts (Lin.sub (Lin.const 1) x)

/-- Constant folding helper for `symXorKnown`. -/
def xorConstFold (facts : Facts) (x y : Row) : Option Row :=
  match constOf facts x, constOf facts y with
  | some cx, some cy =>
    if 0 ≤ cx ∧ 0 ≤ cy then some (Lin.const (((cx.toNat ^^^ cy.toNat) % M64 : Nat) : Int)) else none
  | _, _ => none

/-- Pure non-splitting bitwise XOR of two non-negative rows `< 2^64`, caching via `Known.xor` with identity
(`x ^ 0 = x`, `x ^ x = 0`, modulo plain facts), constant folding, and `|x-y| ≤ x XOR y ≤ x+y`. -/
def symXorKnown (s : Sym) (x y : Row) : Row × Sym :=
  if plainEq s.facts x y then (Lin.const 0, s)
  else if Lin.isConst y = some 0 || constOf s.facts y = some 0 then (x, s)
  else if Lin.isConst x = some 0 || constOf s.facts x = some 0 then (y, s)
  else
    match xorConstFold s.facts x y with
    | some r => (r, s)
    | none =>
      match knownBinEq .xor s.facts x y s.known with
      | some v => (Lin.var v, s)
      | none =>
        let v := s.nvars
        let rv := Lin.var v
        (rv,
          { s with
            nvars := v + 1,
            known := .bin .xor v x y :: s.known,
            facts := ranged v ++ [Lin.sub (Lin.add x y) rv, Lin.sub (Lin.add rv x) y,
              Lin.sub (Lin.add rv y) x] ++ bitWidthBound s.facts x y v ++ s.facts })

/-- The product of two numbers is no greater than this, where it is known of each that it is below some number less than 2^64. -/
def productCeiling (facts : Facts) (x y : Row) : Option Int :=
  let small (r : Row) : Option Int := (bitCeiling facts r).filter (decide <| · < top)
  (small x).bind fun a => (small y).map (a * ·)

/-- A known multiplier scales a row; take its low 64 bits, just as for addition. Only a product of two variables needs a separate term. -/
def symMul64Known (s : Sym) (x y : Row) : Row × Sym :=
  match constOf s.facts x, constOf s.facts y with
  | some a, some b => (Lin.const (a * b % (M64 : Int)), s)
  | some a, none => symLow s (Lin.scale a y) M64
  | none, some b => symLow s (Lin.scale b x) M64
  | none, none =>
    match knownBinEq .mul64 s.facts x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      let most := min top ((productCeiling s.facts x y).getD top)
      (Lin.var v, { s with
        nvars := v + 1, known := .bin .mul64 v x y :: s.known, facts := [Lin.var v, Lin.sub (Lin.const most) (Lin.var v)] ++ s.facts })

/-- Symbolic 64-bit wrapping multiply (`mul64(x, y)`). -/
def symMul64 (s : Sym) (x y : Row) : V (EV × Sym) := do
  let (rv, s') := symMul64Known s x y
  pure (.lin rv, s')

/-- Pure non-splitting bitwise AND of two 0/1 rows, caching via `Known.and`. -/
def symAndBitKnown (s : Sym) (x y : Row) : Row × Sym :=
  if Lin.isConst y = some 1 then (x, s)
  else if Lin.isConst x = some 1 then (y, s)
  else if Lin.isConst y = some 0 || Lin.isConst x = some 0 then (Lin.const 0, s)
  else
    match knownBin .and x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      (rv,
        { s with
          nvars := v + 1,
          known := .bin .and v x y :: s.known,
          facts := ranged v ++ [Lin.sub (Lin.const 1) rv, Lin.sub x rv, Lin.sub y rv,
                                Lin.sub (Lin.add rv (Lin.const 1)) (Lin.add x y)] ++ s.facts })

/-- Pure non-splitting bitwise OR of two 0/1 rows, caching via `Known.bin .or`. -/
def symOrBitKnown (s : Sym) (x y : Row) : Row × Sym :=
  if Lin.isConst y = some 0 then (x, s)
  else if Lin.isConst x = some 0 then (y, s)
  else if Lin.isConst y = some 1 || Lin.isConst x = some 1 then (Lin.const 1, s)
  else
    match knownBin .or x y s.known with
    | some v => (Lin.var v, s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      (rv,
        { s with
          nvars := v + 1,
          known := .bin .or v x y :: s.known,
          facts := ranged v ++ [Lin.sub rv x, Lin.sub rv y,
                                Lin.sub (Lin.const 1) rv, Lin.sub (Lin.add x y) rv] ++ s.facts })

/-- A bitwise OR is at least each operand and at most their sum. -/
def symOrKnown (s : Sym) (x y : Row) : V (EV × Sym) :=
  match knownBin .or x y s.known with
  | some v => pure (.lin (Lin.var v), s)
  | none =>
    let v := Lin.var s.nvars
    pure (.lin v,
      { s with nvars := s.nvars + 1, known := .bin .or s.nvars x y :: s.known,
               facts := ranged s.nvars ++ [Lin.sub v x, Lin.sub v y, Lin.sub (Lin.add x y) v] ++
                        bitWidthBound s.facts x y s.nvars ++ s.facts })

/-- Detect disjoint bit-fields for `x | y`: `y` has an upper bound `0 ≤ u < 2^j` (`1 ≤ j ≤ 63`)
while `x` is a multiple of `2^j`, so `x | y = x + y` holds identically without overflow.
When `u = 0` (`y` is provably `0`), require `x` to have a non-constant shifted term (`!x.coeff.isEmpty`)
so bitwise OR of a zero-bounded variable with a small flag constant (like `flags | 2`) stays in `Known.or`. -/
def disjointOr (facts : Facts) (known : List Known) (x y : Row) : Option Nat :=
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
where the two bit-fields are disjoint (`disjointOr`), their exact sum; else the unknown that stands for
the pair. -/
def orValue (s : Sym) (x y : Row) : V (EV × Sym) :=
  if Lin.isConst y = some 0 then pure (.lin x, s)
  else if Lin.isConst x = some 0 then pure (.lin y, s)
  else if (disjointOr s.facts s.known x y).isSome || (disjointOr s.facts s.known y x).isSome then
    pure (.lin (Lin.add x y), s)
  else symOrKnown s x y

/-- Position of the low bit. Adding its value to the mask carries to the position just above the first run of ones.
Only a proposed split: the verifier independently checks each field against the original bits. -/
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

/-- Find c*a/d with the same low bits as x. A right shift uses a quotient; a left shift scales a remainder whose
discarded multiples vanish modulo m before we can use the original dividend. -/
def maskDividend (s : Sym) (x : Row) (m : Int) : Row × Int × Int :=
  (s.known.findSome? fun
    | .div a d q =>
      if 0 < d ∧ x = Lin.var q then some (a,1,d) else
      let c := Lin.coeffOf x (q+1)
      if 0 < d ∧ c ≠ 0 ∧ x = Lin.scale c (Lin.var (q+1)) ∧ m ∣ c*d then some (a,c,1)
      else none
    | _ => none).getD (x,1,1)

/-- An upper bound for x mod m. Dropping multiples of d*m from the numerator, a loaded word byte by byte,
leaves a bound if what remains is nonnegative. -/
def lowCeiling (s : Sym) (x : Row) (m : Int) : Row × Sym :=
  let (a,c,d) := maskDividend s x m
  let (a,s) := s.bytes a
  let r := (Lin.splitMod (Lin.scale c a) (d*m)).2
  (if (rowUpper s.facts s.known r).isSome then r else x, s)

/-- Each field of a bitwise OR is at most the sum of the two inputs
below its upper edge. Higher bytes cannot set the bit under test. -/
def unionFacts (s : Sym) (x v : Row) (m : Int) : Sym :=
  if m == 0 then s else
  match s.known.findSome? fun
    | .bin .or q a b => if x = Lin.var q then some (a,b) else none
    | _ => none
  with
  | none => s
  | some (a,b) =>
    let d := (2 : Int) ^ (m.toNat.log2 + 1)
    let (ra,s) := lowCeiling s a d
    let (rb,s) := lowCeiling s b d
    { s with facts := [Lin.sub (Lin.add ra rb) v] ++ s.facts }

def symAndField (oc : Option Contract) (s : Sym) (x : Row) (m : Int) : V (Row × Sym) := do
  let (v, t) ← extractField oc s x m
  pure (v, unionFacts t x v m)

/-- Peel off one field at a time, from low to high. The masked parts add
without carries. No case split, new proof record or machine instruction. -/
def symAndFields (oc : Option Contract) (s : Sym) (x : Row) (m : Nat) : V (Row × Sym) :=
  let d := 2 ^ maskEnd m
  let lo := m % d
  if 0 < lo ∧ lo < m then
    -- Where the input already splits here, use its actual parts. A test
    -- of each byte's high bit then uses the byte, not the whole load.
    match (symSplit s.facts s.known x d).map (fun (q,r) => (q,r,s)) <|> s.cut x d with
    | some (q,r,s) => do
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
  pure (.lin r, { t with facts := [diff, Lin.scale (-1) diff] ++ t.facts })

def withOverlap (w : Int) (before : Nat) (x y : Row) (v : EV) (t : Sym) : V (EV × Sym) :=
  if t.nvars = before then pure (v, t)
  else match v, Lin.isConst y, Lin.isConst x with
    | .lin r, some m, _ => maskOverlap w t r x m
    | .lin r, _, some m => maskOverlap w t r y m
    | _, _, _ => pure (v, t)

def symOr (s : Sym) (x y : Row) : V (EV × Sym) := do
  let (v, t) ← orValue s x y
  withOverlap 1 s.nvars x y v t

def symXor (s : Sym) (x y : Row) : V (EV × Sym) :=
  let (r, t) := symXorKnown s x y
  withOverlap 2 s.nvars x y (.lin r) t

def symAndConst (oc : Option Contract) (s : Sym) (x : Row) (m : Int) : V (EV × Sym) :=
  if m < 0 ∨ m ≥ 2^64 then refuse "expected a 64-bit mask"
  else do
    let (r, next) ← symAndFields oc s x m.toNat
    pure (.lin r, next)

/-- Non-splitting bitwise AND of two non-negative 64-bit values:
when both are plainly `0/1` (`isBit`), emits the exact `{0,1}²` convex hull (`v ≤ 1`, `v ≤ x`, `v ≤ y`,
`x + y - 1 ≤ v`); otherwise introduces/reuses `Known.and v x y` with
`0 ≤ v < 2^64`, `v ≤ x`, `v ≤ y`, and `bitWidthBound` (never emitting `v ≤ 1` for non-bit inputs). -/
def symAndVar (s : Sym) (x y : Row) : V (EV × Sym) :=
  if isBit s.facts x && isBit s.facts y then
    let (rv, s') := symAndBitKnown s x y
    pure (.lin rv, s')
  else if x == y then
    pure (.lin x, s)
  else
    match knownBin .and x y s.known with
    | some v => pure (.lin (Lin.var v), s)
    | none =>
      let v := s.nvars
      let rv := Lin.var v
      pure (.lin rv,
        { s with
          nvars := v + 1,
          known := .bin .and v x y :: s.known,
          facts := ranged v ++ [Lin.sub x rv, Lin.sub y rv] ++ bitWidthBound s.facts x y v ++ s.facts })

/-- Is `x & m` a word cut by a mask with gaps (as `x & 0xff00ff00`)? -/
def staysWord (s : Sym) (x : Row) (m : Int) : Bool :=
  decide (0 < m) && decide (m < W32i) && (maskSpan m).isNone && isWordRow s x

/-- Such a word is one unknown, so that it is a term; and the facts say that it is the sum of the mask's pieces. (`y`: the mask.) -/
def symAndWord (oc : Option Contract) (s : Sym) (x y : Row) (m : Int) : V (EV × Sym) :=
  match knownBin .and x y s.known with
  | some v => pure (.lin (Lin.var v), s)
  | none => do
    let (pieces, s) ← symAndConst oc s x m
    let (word, s) ← symAndVar s x y
    match pieces, word with
    | .lin a, .lin v => pure (.lin v, { s with facts := [Lin.sub v a, Lin.sub a v] ++ s.facts })
    | _, _ => refuse "a flag's value where a number is expected"

def symAnd (oc : Option Contract) (s : Sym) (x y : Row) : V (EV × Sym) :=
  match constOf s.facts x, constOf s.facts y with
  | some cx, some cy =>
    if 0 ≤ cx ∧ 0 ≤ cy then pure (.lin (Lin.const (((cx.toNat &&& cy.toNat) % M64 : Nat) : Int)), s)
    else symAndConst oc s x cy
  | _, some m => if staysWord s x m then symAndWord oc s x y m else symAndConst oc s x m
  | some m, none => if staysWord s y m then symAndWord oc s y x m else symAndConst oc s y m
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

/-- The low half of a number turned right by `n` bits: a new unknown, which is a word. -/
def symRotr (s : Sym) (x : Row) (n : Nat) : Sym :=
  let v := s.nvars
  { s with nvars := v + 1, known := .rotr v x n :: s.known,
           facts := [Lin.var v, Lin.sub (Lin.const (W32i - 1)) (Lin.var v)] ++ s.facts }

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
        else let d := symLow s (Lin.scale (2 ^ k.toNat) x) M64; pure (.lin d.1, d.2)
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

/-- A 64-bit number (`0 ≤ x < 2^64`) turned right by `k` bits (`k ≤ 64`):
`x / 2^k + (x % 2^k) * 2^(64 - k)`. Pushes `[0, 2^64 - 1]` bounds on the result
only when not already plain in `facts`, so memoized hits add zero duplicate facts. -/
def symRor64 (s : Sym) (x : Row) (k : Nat) : Row × Sym :=
  if k == 0 || k == 64 then (x, s)
  else
    let d := symDivide s x (2 ^ k)
    let out := Lin.add d.1 (Lin.scale (2 ^ (64 - k)) d.2.1)
    let hi := Lin.sub (Lin.const top) out
    let fs := if plain d.2.2.facts out then d.2.2.facts else [out] ++ d.2.2.facts
    let fs := if plain fs hi then fs else [hi] ++ fs
    (out, { d.2.2 with facts := fs })

/-- Shared constant-count check for 64-bit right rotation (`0 ≤ k ≤ lim`). -/
def symRor64By (s : Sym) (x y : Row) (lim : Int) : V (Row × Sym) :=
  match constOf s.facts y with
  | some k =>
    if 0 ≤ k ∧ k ≤ lim then pure (symRor64 s x k.toNat)
    else refuse s!"a 64-bit turn above {lim}"
  | none => refuse "a 64-bit turn by what is no known number"

/-- A primitive of two numbers: a turn of a word or 64-bit number, or one of `symPrim`'s. -/
def symPrim2 (f : String) (s : Sym) (x y : Row) : V (EV × Sym) :=
  if f == "ror32" then
    match constOf s.facts y with
    | some k =>
      if 0 ≤ k ∧ k < 32 then pure (.lin (Lin.var s.nvars), symRotr s x k.toNat)
      else refuse "a turn of a word by 32 or more"
    | none => refuse "a turn of a word by what is no number of the table"
  else if f == "ror64" then do
    let (r, s') ← symRor64By s x y 63
    pure (.lin r, s')
  else symPrim f s x y

/-- A primitive of one number: its low half, or its low byte (the remainder by 2^32, by 256). -/
def symPrim1 (f : String) (s : Sym) (x : Row) : V (EV × Sym) :=
  if f == "low32" then let d := symLow s x (2 ^ 32); pure (.lin d.1, d.2)
  else if f == "low8" then let d := symLow s x 256; pure (.lin d.1, d.2)
  else refuse s!"no rule for {f}"

/-- `on16(sp)`: AArch64's stack pointer as the base of a load or store, where the processor faults unless
it is a multiple of 16. It is one where it is a multiple of 16 away from where it was at entry: there the
caller has seen to it that it is one (`Contract.pre`). -/
def symOn16 (ctx : Ctx) (s : Sym) (x : Row) : V (EV × Sym) :=
  match Lin.isConst (Lin.sub x (Lin.var RSP)) with
  | some c =>
    if ctx.contract.arm64 && decide (c % 16 = 0) then pure (.lin x, s)
    else refuse "the stack pointer is the base of a load or store where it is not shown to be a multiple of 16"
  | none => refuse "what is not the stack pointer is asked to be a multiple of 16"

/-! ## The specification, on symbols -/

inductive SRes where
  | val (v : SVal)
  | tail (c : SCall) (hi : Option Nat := none) -- the value is that of this use of a definition (`hi = some n` = Nat `< n`)
  | list (vs : List SVal) -- the things a definition is used with
  | bit (r : Row)         -- a specification boolean whose truth value is `(r == 1)` for a 0/1 row `r`

/-- When comparing a symbolic 0/1 row `r` (`0 ≤ r ≤ 1` plainly, `constOf = none`) against `0` or `1` with
`==` or `!=`, return the 0/1 row representing the comparison's truth value (`r` or `1 - r`). -/
def bitCmp (facts : Facts) (op : String) (x y : Row) : Option Row :=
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
    | .neq r => r == d || r == d'
    | .definedNat _ _ => false
    | _ => false

def sbin (op : String) (s : Sym) (x y : Row) (assumed : Bool := false) : V (SRes × Sym) :=
  if op == "+" then pure (.val (.lin (Lin.add x y)), s)
  else if op == "-" then
    let d := Lin.sub x y                            -- a difference has a value only where it is not below zero
    if assumed then pure (.val (.lin d), { s with facts := addPlain s.facts d })
    else do entail s.facts d; pure (.val (.lin d), s)
  else if op == "*" then
    match Lin.isConst x, Lin.isConst y with
    | some k, _ => pure (.val (.lin (Lin.scale k y)), s)
    | _, some k => pure (.val (.lin (Lin.scale k x)), s)
    | _, _ => refuse "a product of two unknowns that is not known to be below 2^64"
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
          let w := if quot then (1, x, m) else wrapBy x m
          let qr := s.quotRem w.2.1 w.2.2
          pure (.val (.lin (if quot then qr.1 else Lin.scale w.1 qr.2.1)), qr.2.2)
    else refuse s!"a {kind} by a number that is not above zero"
  | none => refuse s!"a {kind} by what is no number of the specification: not here yet"

def smod (s : Sym) (x y : Row) : V (SRes × Sym) := sdivMod false "remainder" s x y

def sdiv (s : Sym) (x y : Row) : V (SRes × Sym) := sdivMod true "quotient" s x y

/-- The number is no less than zero: of a word that is known, else it is shown. -/
def nonneg (s : Sym) (r : Row) : V Unit :=
  if isWord32 s r || atOnce s.facts r then pure () else entail s.facts r

/-- The number lies in `[0, 2^64)`: of a word or bounded sum that is known, else it is shown. -/
def isU64 (s : Sym) (r : Row) : V Unit :=
  if isWord32 s r || knownBelow s r M64 then pure ()
  else do
    entail s.facts r
    entail s.facts (Lin.sub (Lin.const (M64 - 1)) r)

/-- Scalar integer bitwise XOR in specification expressions (`x ^ y` on `[0, 2^64)`). -/
def sxor (s : Sym) (x y : Row) : V (SRes × Sym) := do
  isU64 s x
  isU64 s y
  let (v, t) ← symXor s x y
  match v with
  | .lin r => pure (.val (.lin r), t)
  | _ => refuse "bitwise XOR produced no number"

/-- Scalar wrapping 64-bit product in specification expressions (`x *% y` on `[0, 2^64)`). -/
def smul64 (s : Sym) (x y : Row) : V (SRes × Sym) := do
  isU64 s x
  isU64 s y
  let (rv, s') := symMul64Known s x y
  pure (.val (.lin rv), s')

/-- Two unknowns whose product as numbers is below 2^64, and so is their product as words. -/
def exactAsWord (s : Sym) (x y : Row) : Bool :=
  (Lin.isConst x).isNone && (Lin.isConst y).isNone && (productCeiling s.facts x y).any (decide <| · ≤ top)

/-- Scalar integer bitwise AND in specification expressions (`x & y` on `[0, 2^64)`). -/
def sand (s : Sym) (x y : Row) : V (SRes × Sym) := do
  isU64 s x
  isU64 s y
  let (v, s') ← symAnd none s x y
  match v with
  | .lin r => pure (.val (.lin r), s')
  | _ => refuse "bitwise AND produced no number"

/-- Scalar integer bitwise OR in specification expressions (`x | y` on `[0, 2^64)`). -/
def sor (s : Sym) (x y : Row) : V (SRes × Sym) := do
  isU64 s x
  isU64 s y
  let (v, s') ← symOr s x y
  match v with
  | .lin r => pure (.val (.lin r), s')
  | _ => refuse "bitwise OR produced no number"

/-- Scalar 64-bit right rotation in specification expressions (`x >>> k` on `[0, 2^64)`). -/
def sror64 (s : Sym) (x y : Row) : V (SRes × Sym) := do
  isU64 s x
  let (r, s') ← symRor64By s x y 64
  pure (.val (.lin r), s')

def insert (c : SCall) (l : List SCall) : List SCall := if l.contains c then l else l ++ [c]

def reachStep (seen : List SCall) : SFact → List SCall
  | .same a b => if seen.contains a then insert b seen else if seen.contains b then insert a seen else seen
  | .value .. => seen
  | .neq _ => seen
  | .definedNat _ _ => seen
  | .number _ => seen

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
  | .number _ :: more => heldValues more

/-- Check that a slice `(k2, o, l)` covers the whole region `k1` (`k1 == k2`, `o = 0`, `l = regionLength`). -/
def sameRegionSlice (ctx : Ctx) (facts : Facts) (k1 k2 : Nat) (o l : Row) : V Unit :=
  if k1 == k2 then
    match ctx.contract.regions[k1]? with
    | some (_, lenR) => do
      entailAs "same" facts o
      entailAs "same" facts (Lin.sub (Lin.const 0) o)
      entailAs "same" facts (Lin.sub l lenR.row)
      entailAs "same" facts (Lin.sub lenR.row l)
    | none => refuse "two uses of a definition with other things"
  else refuse "two uses of a definition with other things"

/-- Check that a mutable slice `(k2, o, l)` covers the whole mutable run `k1` (`k1 == k2`, `o = 0`, `l = outLength`). -/
def sameInRunSlice (ctx : Ctx) (facts : Facts) (k1 k2 : Nat) (o l : Row) : V Unit :=
  if k1 == k2 then
    match ctx.contract.outs[k1]? with
    | some (_, _, lenO) => do
      entailAs "same" facts o
      entailAs "same" facts (Lin.sub (Lin.const 0) o)
      entailAs "same" facts (Lin.sub l lenO.row)
      entailAs "same" facts (Lin.sub lenO.row l)
    | none => refuse "two uses of a definition with other things"
  else refuse "two uses of a definition with other things"

mutual
/-- Pure `plain`-fact check that two `SVal`s denote the same mathematical value. -/
def mutArgPlainEq (facts : Facts) : SVal → SVal → Bool
  | .lin r1, .lin r2 => plainEq facts r1 r2
  | .slice k1 o1 l1, .slice k2 o2 l2 | .inSlice k1 o1 l1, .inSlice k2 o2 l2 =>
    k1 == k2 && plainEq facts o1 o2 && plainEq facts l1 l2
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2 => n1 == n2 && f1 == f2 && mutArgsPlainEq facts a1 a2
  | .made m1 a1 x1 b1 n1 e1, .made m2 a2 x2 b2 n2 e2 => m1 == m2 && x1 == x2 && b1 == b2 && n1 == n2 && e1 == e2 && mutArgsPlainEq facts a1 a2
  | .put b1 o1 v1, .put b2 o2 v2 =>
    mutArgPlainEq facts b1 b2 && plainEq facts o1 o2 && plainEq facts v1 v2
  | .items l1, .items l2 => mutArgsPlainEq facts l1 l2
  | a, b => a == b

def mutArgsPlainEq (facts : Facts) : List SVal → List SVal → Bool
  | [], [] => true
  | a :: ra, b :: rb => mutArgPlainEq facts a b && mutArgsPlainEq facts ra rb
  | _, _ => false
end

mutual
/-- Search a witnessed `SVal` tree for any `.mutCall n' f' vs'` matching `f` and `args` under `plain` facts. -/
def findAnyMutCallIn (facts : Facts) (f : String) (args : List SVal) : SVal → Option SVal
  | .mutCall n' f' vs' =>
    if f' == f && mutArgsPlainEq facts vs' args then some (.mutCall n' f' vs')
    else findAnyMutCallInList facts f args vs'
  | .made _ vals _ _ _ _ => findAnyMutCallInList facts f args vals
  | .put base _ _ => findAnyMutCallIn facts f args base
  | _ => none

def findAnyMutCallInList (facts : Facts) (f : String) (args : List SVal) : List SVal → Option SVal
  | [] => none
  | v :: more =>
    match findAnyMutCallIn facts f args v with
    | some m => some m
    | none => findAnyMutCallInList facts f args more
end

/-- Search `s.spec` call arguments for an already-witnessed `.mutCall` matching `f(args)`. -/
def findMutCallInSpec (facts : Facts) (f : String) (args : List SVal) : List SFact → Option SVal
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
  | .number _ :: more => findMutCallInSpec facts f args more

/-- Find an already-witnessed `.mutCall` matching `f(args)` in what is known of memory, `s.spec`, or `s.spans`. -/
def findWitnessedMutCall (s : Sym) (f : String) (args : List SVal) : Option SVal :=
  let inPiece (p : Piece) := p.says.findSome? fun x => match x with
    | .value v _ => findAnyMutCallIn s.facts f args v
    | .made l (some (g, vs)) st =>
      (findAnyMutCallIn s.facts f args (.mutCall (l.n * l.eb) g vs)).filter fun _ => p.hasAll s.facts st (l.n * l.eb)
    | _ => none
  match s.mem.findSome? inPiece with
  | some m => some m
  | none =>
    match findMutCallInSpec s.facts f args s.spec with
    | some m => some m
    | none => s.spans.findSome? (fun e => findAnyMutCallIn s.facts f args e.2.1)

/-- The things two uses of a definition are used with are the same: the same run of bytes, the same truth, or numbers shown equal. -/
def sameArgs (ctx : Ctx) (facts : Facts) : List SVal → List SVal → V Unit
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
  | .inSlice k1 o1 l1 :: as, .inSlice k2 o2 l2 :: bs =>
    if k1 == k2 then do
      entailAs "same" facts (Lin.sub o1 o2)
      entailAs "same" facts (Lin.sub o2 o1)
      entailAs "same" facts (Lin.sub l1 l2)
      entailAs "same" facts (Lin.sub l2 l1)
      sameArgs ctx facts as bs
    else refuse "two uses of a definition with other things"
  | .inRun k1 :: as, .inSlice k2 o2 l2 :: bs => do
    sameInRunSlice ctx facts k1 k2 o2 l2
    sameArgs ctx facts as bs
  | .inSlice k1 o1 l1 :: as, .inRun k2 :: bs => do
    sameInRunSlice ctx facts k2 k1 o1 l1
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

/-- What is known of a run given to write stays known at a place, unless the place says that itself or drops it. -/
def Place.carries (ctx : Ctx) (p : Place) (w : Nat) : Bool :=
  (ctx.contract.outs[w]?).any fun (x, _, _) => !(p.arrays.any (fun c => match c.array with | .inl y => y == x | .inr _ => false) || p.dropArrays.contains x)

/-- The state with what it knows of the runs given to write that `keep` names, and of no others. -/
def Sym.outputs (keep : Nat → Bool) (s : Sym) : Sym := { s with mem := s.mem.filter fun p => match p.area with | .out w => keep w | .frame => true }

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

/-- One level down in the text of definitions: how a use of one is opened (`use`), and how an expression of its text is worked out, the names in it standing for
these values (`text`). -/
structure Deeper where
  use : Sym → SCall → V (Sym × Option Nat)
  text : List (String × SVal) → Sym → SExpr → V (SRes × Sym)

/-- The value of a use of a definition, where a number is needed: the one held for it; or, where the proof
says which (`held K`), the K-th value held, shown to be of a use with the same value; or, where permitted
and the proof says `hold`, a fresh non-negative (or 0..255 byte) symbol held for it without unfolding (or the row `heldAs`,
where one is given); or,
where the proof says to open it (`open`), the value its definition then gives it (`deeper` opens it),
following chained tail-calls up to `fuel` deep. -/
def heldForWith (ctx : Ctx) (deeper : Deeper) (holdOk : Bool) (hi : Option Nat)
    (fuel : Nat) (seenF : List String) (s : Sym) (c : SCall) (autoKnown : Bool := true) (heldAs : Option Row := none) : V (Row × Sym) :=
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
          if canHold then pure (match heldAs with | some r => (r, s) | none => holdCallRow s c effHi)
          else refuse "cannot hold a use of a definition here"
        else if name == "open" || name == "open_eq" then
          let target : Option SCall :=
            if name == "open" then some c
            else (reach s.spec (s.spec.length + 1) [c])[k]?
          match target with
          | some c' => do
            let (s', hi2) ← deeper.use s c'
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
            let (s', _) ← deeper.use s c'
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

def heldFor (ctx : Ctx) (deeper : Deeper) (holdOk : Bool) (hi : Option Nat) (s : Sym) (c : SCall) : V (Row × Sym) :=
  heldForWith ctx deeper holdOk hi HELD_FUEL [] s c

/-- A result where a number is needed: a number, or a use of a definition whose value is held or found. -/
def numberVWith (ctx : Ctx) (deeper : Deeper) (holdOk : Bool) (s : Sym) : SRes → V (Row × Sym)
  | .val (.lin x) => pure (x, s)
  | .tail c hi => heldFor ctx deeper holdOk hi s c
  | _ => refuse "a number is expected (or a use of a definition whose value is held)"

def numberV (ctx : Ctx) (deeper : Deeper) (s : Sym) : SRes → V (Row × Sym) :=
  numberVWith ctx deeper false s

/-- The parts of `[b for x in 0..n]`, a list made thing by thing, of numbers of `of` bytes each: `x`, the number that thing `x` is, how many there are, and how
many bytes each. -/
def thingsOf (of : Nat) : SExpr → Option (String × SExpr × Nat × Nat)
  | .each b x (.num 0) (.num n) => if 0 ≤ n then some (x, b, n.toNat, of) else none
  | _ => none

/-- What `le_bytes`, which gives bytes, is given: a list of the same bytes, and how many bytes each of its numbers is. -/
def givenOf (of : Nat) (f : String) (args : SExpr) : Option (Nat × SExpr) :=
  match of, args with
  | 1, .cons (.num size) (.cons e .nil) =>
    if f == "le_bytes" && (size == 1 || size == 2 || size == 4 || size == 8) then some (size.toNat, e) else none
  | _, _ => none

/-- Whether name `x` occurs free anywhere in `e`. -/
def SExpr.hasName (x : String) : SExpr → Bool
  | .name y => y == x
  | .num _ | .nil => false
  | .bin _ a b | .index a b | .cons a b => a.hasName x || b.hasName x
  | .ifx c a b | .slice c a b => c.hasName x || a.hasName x || b.hasName x
  | .call _ a | .list a => a.hasName x
  | .letx y e r => e.hasName x || (y != x && r.hasName x)
  | .each b y lo hi => lo.hasName x || hi.hasName x || (y != x && b.hasName x)
  | .withx a ps => a.hasName x || ps.hasName x

/-- Length of a `cons`/`nil` expression list. -/
def SExpr.consLen : SExpr → Option Nat
  | .nil => some 0
  | .cons _ rest => rest.consLen.map (· + 1)
  | _ => none

/-- Pick a fresh index variable name not occurring free in `e`. -/
def freshIdx (e : SExpr) : Nat → Option String
  | 0 => none
  | n + 1 =>
    let nm := s!"__k{n}"
    if e.hasName nm then freshIdx e n else some nm

/-- Cascaded `ifx` selecting element `k` of a non-empty `cons`/`nil` list by index name `x`. -/
def listIf (x : String) : Nat → SExpr → Option SExpr
  | _, .cons e .nil => some e
  | k, .cons e rest => (listIf x (k + 1) rest).map fun r => .ifx (.bin "==" (.name x) (.num k)) e r
  | _, _ => none

/-- A list made thing by thing (`each`) or a non-empty written list (`list`) of such numbers. -/
def thingsListOf (of : Nat) : SExpr → Option (String × SExpr × Nat × Nat)
  | .list xs =>
    (xs.consLen.filter (0 < ·)).bind fun n =>
      (freshIdx xs 16).bind fun x =>
        (listIf x 0 xs).map fun b => (x, b, n, of)
  | e => thingsOf of e

/-- The parts of a text of bytes that is a list made thing by thing, or the bytes of one. -/
def thingByThing : SExpr → Option (String × SExpr × Nat × Nat)
  | .call f args => (givenOf 1 f args).bind fun (of, e) => thingsOf of e
  | e => thingsOf 1 e

/-- Like `thingByThing`, also accepting a non-empty written list (`list`) for call postconditions. -/
def thingByThingList : SExpr → Option (String × SExpr × Nat × Nat)
  | .call f args => (givenOf 1 f args).bind fun (of, e) => thingsListOf of e
  | e => thingsListOf 1 e

/-- The list that a definition makes thing by thing of these, where it does. -/
def madeBy (ctx : Ctx) (f : String) (args : List SVal) : Option Each :=
  if native f then none
  else match findDef ctx.defs f with
    | some d =>
      if d.params.length != args.length then none
      else (thingByThing d.body).map fun (x, b, n, eb) => ⟨d.params.zip args, x, b, n, eb⟩
    | none => none

/-- The list (by `each` or a non-empty `list`) that a definition produces for a callee's postcondition. -/
def madeByCall (ctx : Ctx) (f : String) (args : List SVal) : Option Each :=
  if native f then none
  else match findDef ctx.defs f with
    | some d =>
      if d.params.length != args.length then none
      else (thingByThingList d.body).map fun (x, b, n, eb) => ⟨d.params.zip args, x, b, n, eb⟩
    | none => none

/-- The list made thing by thing that these bytes are, by the text of the definition that gives them, or as such. -/
def SVal.list? (ctx : Ctx) : SVal → Option Each
  | .made names vals x b n eb => some ⟨names.zip vals, x, b, n, eb⟩
  | .mutCall len f args => (madeBy ctx f args).filter fun l => l.n * l.eb == len
  | _ => none

/-- Thing `q` of a list made thing by thing, worked out from its text. It is a number of so many bytes, since the list has it. -/
def thing (deeper : Deeper) (s : Sym) (l : Each) (q : Row) : V (SRes × Sym) := do
  let last := Lin.sub (Lin.const ((l.n : Int) - 1)) q
  entail s.facts q
  entail s.facts last
  let s := if (Lin.isConst q).isSome then s else { s with facts := [q, last] ++ s.facts }
  match ← deeper.text ((l.x, .lin q) :: l.env) s l.b with
  | (.tail c _, s) => pure (.tail c (some (256 ^ l.eb)), s)
  | (.val v, s) => pure (.val v, s)
  | _ => refuse "a number is expected (or a use of a definition whose value is held)"

/-- Mark a `need held` question as coming from a place where a value becomes held (`n 1`), for the prover: what it first tries there is to hold it. -/
def asFresh {α : Type} (m : V α) : V α := fun items =>
  match m items with
  | .error e => .error (if e.startsWith "need held\n" then "need held\nn 1\n" ++ e.drop 10 else e)
  | r => r

/-- The number of `size` bytes from byte `r` on of thing `q` of such a list: a part of what the list says that it is. -/
def readThing (ctx : Ctx) (deeper : Deeper) (s : Sym) (l : Each) (q : Row) (r size : Nat) : V (Row × Sym) := do
  let (v, s) ← thing deeper s l q
  let (v, s) ← asFresh (numberVWith ctx deeper true s v)
  let top := Lin.sub (Lin.const ((256 ^ l.eb : Nat) - 1)) v
  let fs := (if plain s.facts v then [] else [v]) ++ (if plain s.facts top then [] else [top])
  pure (partOf (if fs.isEmpty then s else { s with facts := fs ++ s.facts }) v r l.eb size)

/-- The number of `size` bytes from byte `k` on of such a list: they are of one thing, or of several one after the other. -/
def readMade (ctx : Ctx) (deeper : Deeper) (l : Each) : Nat → Sym → Row → Nat → V (Row × Sym)
  | 0, _, _, _ => refuse "a read of a list comes to no end"
  | fuel + 1, s, k, size =>
    let (q, r) := Lin.splitMod k (l.eb : Int)
    match Lin.isConst r with
    | none => refuse "a read of a list at a place that is not seen to be that of an element"
    | some r =>
      let here := l.eb - r.toNat                              -- (so many bytes has the first of them from there on)
      if size ≤ here then readThing ctx deeper s l q r.toNat size
      else do
        let (x, s) ← readThing ctx deeper s l q r.toNat here
        let (y, s) ← readMade ctx deeper l fuel s (Lin.add k (Lin.const (here : Int))) (size - here)
        pure (Lin.add x (Lin.scale (256 ^ here : Nat) y), s)

/-- The number is one of `n` bytes: of a word that is known, else it is shown. -/
def fits (s : Sym) (r : Row) (n : Nat) : V Unit :=
  if 4 ≤ n && isWord32Row s r then pure () else do
    entail s.facts r
    entail s.facts (Lin.sub (Lin.const ((256 ^ n : Nat) - 1)) r)

/-- Every thing of a list made thing by thing is a number of its many bytes: so is thing `x`, where `x` is a new unknown that stands for each. (That is
worked out in a state of its own.) -/
def everyThing (ctx : Ctx) (deeper : Deeper) (s : Sym) (l : Each) : V Unit := do
  let x := Lin.var s.nvars
  let last := Lin.sub (Lin.const ((l.n : Int) - 1)) x
  let (v, s) ← deeper.text ((l.x, .lin x) :: l.env) { s with nvars := s.nvars + 1, facts := [x, last] ++ s.facts } l.b
  let (v, s) ← numberVWith ctx deeper false s v
  fits s v l.eb

/-- Is it a list written out, by its text? -/
def SExpr.isWritten : SExpr → Bool
  | .list _ => true
  | .call "le_bytes" (.cons (.num eb) (.cons e .nil)) => (eb == 1 || eb == 2 || eb == 4 || eb == 8) && e.isWritten
  | .letx _ _ rest => rest.isWritten
  | .ifx _ a b => a.isWritten && b.isWritten
  | _ => false

/-- What a use of a definition gives, where that is a list: one that stands in memory, or that a definition was used with; one made thing by thing, every
thing of which has a value; or one written out. -/
def listV (ctx : Ctx) (deeper : Deeper) (s : Sym) (c : SCall) : V (Option SVal × Sym) :=
  match findWitnessedMutCall s c.f c.args with
  | some m => pure (some m, s)
  | none =>
    if native c.f then pure (none, s)
    else match findDef ctx.defs c.f with
    | none => pure (none, s)
    | some d =>
      if d.params.length != c.args.length then pure (none, s)
      else match thingByThing d.body with
      | some (x, b, n, eb) => do
        everyThing ctx deeper s ⟨d.params.zip c.args, x, b, n, eb⟩
        pure (some (.mutCall (n * eb) c.f c.args), s)
      | none =>
        if d.body.isWritten then do
          match ← deeper.text (d.params.zip c.args) s d.body with
          | (.val v, s) => pure (some v, s)
          | _ => refuse "a list of things where a value is expected"
        else pure (none, s)

/-- The bytes from `lo` to before `hi` of an array that is known as one value: a list made thing by thing, whose thing `x` is thing `lo + x` of it. -/
def cutOut (ctx : Ctx) (v : SVal) (lo hi : Row) : V SVal :=
  match mutValLen ctx v, Lin.isConst lo, Lin.isConst hi with
  | some n, some a, some b =>
    if 0 ≤ a ∧ a ≤ b ∧ b ≤ n then pure (.made ["a"] [v] "x" (.index (.name "a") (.bin "+" (.num a) (.name "x"))) (b - a).toNat 1)
    else refuse "a part that is not within its list"
  | _, _, _ => refuse "a part of a list that is no array of bytes, or between places that are no known numbers: not here yet"

/-- A result as one of the things a definition is used with: a value, a list that a definition gives, or a number, which is
held or found. -/
def argumentV (ctx : Ctx) (deeper : Deeper) (s : Sym) : SRes → V (SVal × Sym)
  | .val v => pure (v, s)
  | .tail c hi => do
    match ← listV ctx deeper s c with
    | (some v, s) => pure (v, s)
    | (none, s) => do
      let (v, s) ← heldFor ctx deeper false hi s c
      pure (.lin v, s)
  | .list _ => refuse "a use of a definition inside another, whose value is not held"
  | .bit _ => refuse "a bit condition where a value is expected"

/-- The array that a definition gives back as it was given (`words(b)` is `b`). -/
def sameArray (d : Def) (vs : List SVal) : Option SVal :=
  match d.body with
  | .name x => ((d.params.zip vs).lookup x).filter fun v => match v with
    | .region _ | .slice _ _ _ | .inRun _ | .inSlice _ _ _ | .put _ _ _ | .mutCall _ _ _ | .made _ _ _ _ _ _ => d.params.length == vs.length
    | _ => false
  | _ => none

/-- If `d` is a zero-argument integer constant definition (`const C = n`, `0 ≤ n`) called with no arguments, return `some n`. -/
def constDefNum (d : Def) (vs : List SVal) : Option Int :=
  match d.params, vs, d.body with
  | [], [], .num n => if 0 ≤ n then some n else none
  | _, _, _ => none

/-! ### Words

A 32-bit word is an integer in `0..2^32`. On symbols it is an `SVal.lin` row below `2^32`. -/

/-- The definitions that an expression uses, with the language's own. -/
def SExpr.calls : SExpr → List String
  | .num _ | .name _ | .nil => []
  | .bin _ a b | .index a b | .cons a b | .letx _ a b | .withx a b => a.calls ++ b.calls
  | .ifx a b c | .each a _ b c | .slice a b c => a.calls ++ b.calls ++ c.calls
  | .call f args => f :: args.calls
  | .list xs => xs.calls

/-- Does the definition use itself? -/
def Def.usesItself (d : Def) : Bool := d.body.calls.contains d.name

/-- Of the definitions `left`, those that are named, and those that `next` names in the text of one of them: each is looked at once. -/
def reached (next : SExpr → List String) (left : List Def) : List String → List Def
  | [] => []
  | f :: more =>
    match h : left.find? (·.name == f) with
    | some d => d :: reached next (left.filter (·.name != f)) (next d.body ++ more)
    | none => reached next left more
  termination_by names => (left.length, names.length)
  decreasing_by
    · exact Prod.Lex.left _ _ (by simpa using ⟨d, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩)
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Where the function was given this array and holds it as words, and these `size` bytes from the place `o` on are of one of them: the register that held the
array's address, the number of the word, and from which of its bytes on. -/
def givenWord (ctx : Ctx) (s : Sym) (v : SVal) (o : Row) (size : Nat) : Option (Nat × Nat × Nat) :=
  let held := match v with
    | .region r => (ctx.contract.regions[r]?).map (·.1)
    | .inRun w => (ctx.contract.outs[w]?).map (·.2.1)
    | _ => none
  match held, mutValLen ctx v, (Lin.isConst o).bind Int.toNat? with
  | some base, some n, some c => if c % 4 + size ≤ 4 ∧ 4 * (c / 4) + 4 ≤ n ∧ (s.tab (.input base (c / 4))).isSome then some (base, c / 4, c % 4) else none
  | _, _, _ => none

/-- `size` bytes from `o` on of an array that is not a changed one, as a number, the lowest first, where they can be read at once. Those of a word that the function
was given are a part of the unknown that stands for a word of the table: so the code reads it too (`symLoad`, `symLoadWords`). Those of a list made thing by
thing are worked out from its text. -/
def readAtOnce (ctx : Ctx) (deeper : Deeper) (s : Sym) (v : SVal) (o : Row) (size : Nat) (assumed : Bool := false) : Option (V (Row × Sym)) :=
  match v.list? ctx, givenWord ctx s v o size with
  | some l, _ => some (readMade ctx deeper l size s o size)
  | none, some (base, k, r) => some do
    let (id, s) ← withTab s (intern (.input base k))
    pure (partOf (valOfTerm s id).2 (valOfTerm s id).1 r 4 size)
  | none, none => if validWidth size then some (readStanding ctx s v o size assumed) else none

/-- The byte at the place `o` of an array: of one that a `with` has changed, the newest change first. Where it is not plain whether that change was made
at this place, the proof says how the two compare, and that is known from then on. -/
def readByte (ctx : Ctx) (deeper : Deeper) (s : Sym) (v : SVal) (o : Row) (assumed : Bool := false) : V (Row × Sym) :=
  match v with
  | .put base p val =>
    if plain s.facts (Lin.sub p o) && plain s.facts (Lin.sub o p) then pure (val, s)
    else if plain s.facts (Lin.sub p (Lin.add o (Lin.const 1))) || plain s.facts (Lin.sub o (Lin.add p (Lin.const 1))) then readByte ctx deeper s base o assumed
    else do
      match ← compare s.facts o p with
      | .eq => pure (val, { s with facts := [Lin.sub p o, Lin.sub o p] ++ s.facts })
      | .lt => readByte ctx deeper { s with facts := [Lin.sub p (Lin.add o (Lin.const 1))] ++ s.facts } base o assumed
      | .gt => readByte ctx deeper { s with facts := [Lin.sub o (Lin.add p (Lin.const 1))] ++ s.facts } base o assumed
  | _ => (readAtOnce ctx deeper s v o 1 assumed).getD (refuse "a byte of what is no run of bytes")

/-- `size` bytes of an array from `o` on, one by one, as a number, the lowest first. -/
def readBytes (ctx : Ctx) (deeper : Deeper) (s : Sym) (v : SVal) (o : Row) : Nat → (assumed : Bool := false) → V (Row × Sym)
  | 0, _ => pure (Lin.const 0, s)
  | k + 1, assumed => do
    let (b, s) ← readByte ctx deeper s v o assumed
    let (hi, s) ← readBytes ctx deeper s v (Lin.add o (Lin.const 1)) k assumed
    pure (Lin.add b (Lin.scale 256 hi), s)

/-- `size` bytes from `o` on of an array, as a number, the lowest first: at once where no changed place is among them, else one by one. -/
def readArray (ctx : Ctx) (deeper : Deeper) (s : Sym) (v : SVal) (o : Row) (size : Nat) (assumed : Bool := false) : V (Row × Sym) :=
  match v with
  | .put base p val =>
    if plain s.facts (Lin.sub p (Lin.add o (Lin.const (size : Int)))) || plain s.facts (Lin.sub o (Lin.add p (Lin.const 1))) then readArray ctx deeper s base o size assumed
    else readBytes ctx deeper s (.put base p val) o size assumed
  | _ => (readAtOnce ctx deeper s v o size assumed).getD (readBytes ctx deeper s v o size assumed)

/-- The array of which this is a part, and where the part begins. -/
def SVal.partOf : SVal → SVal × Row
  | .slice r off _ => (.region r, off)
  | .inSlice w off _ => (.inRun w, off)
  | v => (v, Lin.const 0)

/-- The difference of two numbers as the machine makes it: its remainder by 2^64. -/
def wrapSub (s : Sym) (a b : Row) : Row × Sym :=
  if inRangeFast s (Lin.sub a b) then (Lin.sub a b, s) else
  let (a', s) := symLow s a M64
  let (b', s) := symLow s b M64
  symLow s (Lin.sub (Lin.add a' (Lin.const M64)) b') M64

/-- An explicit modular 32-bit or 64-bit operation on nonnegative numbers. A difference or a product of words is the low half of the one that the machine
makes of 64 bits, so what a contract says and what an instruction does are one number. -/
def modOp (s : Sym) (op : String) (a b : Row) : V (Row × Sym) :=
  V.bind (nonneg s a) fun _ => V.bind (nonneg s b) fun _ =>
  if op == "+32" then pure (symLow s (Lin.add a b) W32i)
  else if op == "-32" then pure (symLow (wrapSub s a b).2 (wrapSub s a b).1 W32i)
  else if op == "*32" then
    match Lin.isConst a, Lin.isConst b with
    | some k, _ => pure (symLow s (Lin.scale k b) W32i)
    | none, some k => pure (symLow s (Lin.scale k a) W32i)
    | none, none => V.bind (isU64 s a) fun _ => V.bind (isU64 s b) fun _ =>
      pure (symLow (symMul64Known s a b).2 (symMul64Known s a b).1 W32i)
  else if op == "+64" then pure (symLow s (Lin.add a b) M64)
  else if op == "-64" then pure (wrapSub s a b)
  else refuse s!"no modular operation: {op}"

/-- The unknown that the state has for the word `x` turned right by `n` bits, where it has one. -/
def turned (s : Sym) (x : Row) (n : Nat) : Option Nat :=
  s.known.findSome? fun
    | .rotr v x' n' => if n' == n && plainEq s.facts x' x then some v else none
    | _ => none

/-- Check that `a < 2^32`. -/
def checkWord32 (s : Sym) (a : Row) : V Unit :=
  if isWord32Row s a || knownBelow s a W32i then pure () else entail s.facts (Lin.sub (Lin.const (W32i - 1)) a)

/-- A 32-bit word moved (`>>32`) or turned (`>>>32`) to the right, by a number of bits that the text gives. -/
def wordTurn (s : Sym) (op : String) (a n : Row) : V (Row × Sym) :=
  V.bind (nonneg s a) fun _ =>
  match Lin.isConst n with
  | none => refuse "a word moved or turned by what is no number"
  | some n =>
    if n < 0 ∨ 32 < n then refuse "a word moved or turned by more bits than it has"
    else if op == ">>32" then
      if n = 32 then refuse "a word moved or turned by more bits than it has" else pure (symQuot s a ((2 : Int) ^ n.toNat))
    else V.bind (checkWord32 s a) fun _ =>
      if n = 0 ∨ n = 32 then pure (a, s)
      else match turned s a n.toNat with
        | some v => pure (Lin.var v, s)
        | none => pure (Lin.var s.nvars, symRotr s a n.toNat)

/-- Every element of a list written out for `le_bytes` is a number of `eb` bytes. -/
def checkBytes (s : Sym) (eb : Nat) : List SVal → V Unit
  | [] => pure ()
  | .lin r :: more => do fits s r eb; checkBytes s eb more
  | _ :: _ => refuse "le_bytes, of the language's own: not here yet"

/-- The language's own names, on symbols. -/
def ownCall (_ctx : Ctx) (f : String) (vs : List SVal) (s : Sym) : V (SRes × Sym) :=
  match f, vs with
  | "le_bytes", [.lin sz, .items vs] =>
    match Lin.isConst sz with
    | some k =>
      if k == 1 || k == 2 || k == 4 || k == 8 then do
        let eb := k.toNat
        checkBytes s eb vs
        pure (.val (.made ["a"] [.items vs] "x" (.index (.name "a") (.name "x")) vs.length eb), s)
      else refuse "le_bytes, of the language's own: not here yet"
    | none => refuse "le_bytes, of the language's own: not here yet"
  | _, _ => refuse s!"{f}, of the language's own: not here yet"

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
    | [.made _ _ _ _ n eb] => pure (.val (.lin (Lin.const (n * eb : Nat))), s)
    | [.inRun w] =>
      match ctx.contract.outs[w]? with
      | some (_, _, len) => pure (.val (.lin len.row), s)
      | none => refuse "no such mutable run of bytes"
    | [.inSlice w _ slen] =>
      match ctx.contract.outs[w]? with
      | some _ => do
        entail s.facts slen
        pure (.val (.lin slen), s)
      | none => refuse "no such mutable run of bytes"
    | [.mutCall len _ _] => pure (.val (.lin (Lin.const len)), s)
    | [.items l] => pure (.val (.lin (Lin.const l.length)), s)
    | [.put base _ _] =>
      match mutValLen ctx base with
      | some n => pure (.val (.lin (Lin.const n)), s)
      | none => refuse "the length of what is no run of bytes"
    | _ => refuse "the length of what is no run of bytes"
  else match findDef ctx.defs f with
    | some d =>
      match constDefNum d vs, sameArray d vs with
      | some n, _ => pure (.val (.lin (Lin.const n)), s)
      | none, some v => pure (.val v, s)
      | none, none =>
        if d.params.length == vs.length then pure (SRes.tail ⟨f, vs⟩ none, s)
        else refuse s!"{f} takes another number of things"
    | none => refuse s!"no definition {f}"

/-- Little-endian byte `lane` of nonnegative row `v` via memoized `/ 256` steps. -/
def symByteLane (s : Sym) (v : Row) : Nat → Row × Sym
  | 0 => let (_, r, s') := symDivide s v 256; (r, s')
  | lane + 1 => let (q, _, s1) := symDivide s v 256; symByteLane s1 q lane

/-- Top byte (`v / 256^lane`) of a `lane + 1`-byte row `v < 256^(lane + 1)` via memoized `/ 256` steps,
avoiding an extra division so the little-endian sum telescopes to `v` identically. -/
def symTopByte (s : Sym) (v : Row) : Nat → Row × Sym
  | 0 => (v, s)
  | lane + 1 => let (q, _, s1) := symDivide s v 256; symTopByte s1 q lane

/-- `.u32(o)`, the place of four bytes from `o` on. -/
def placeOf (f : String) : List SVal → Option SVal
  | [.lin o] => if viewWidth f != 0 then some (.items [.lin o, .lin (Lin.const (viewWidth f : Nat))]) else none
  | _ => none

/-- Is a place of more than one byte replaced? -/
def SExpr.wide : SExpr → Bool
  | .cons (.call f (.cons _ .nil)) _ => viewWidth f != 0
  | _ => false

/-- The lowest byte of the number `v`, of which `more` bytes follow. The last one is all that is left: the number has no more bytes. -/
def lowByte (s : Sym) (v : Row) (more : Nat) : V (SRes × Sym) :=
  if more = 0 then do
    entail s.facts v
    entail s.facts (Lin.sub (Lin.const 255) v)
    pure (.val (.lin v), s)
  else smod s v (Lin.const 256)

/-- An array with the `w` bytes from the place `o` on replaced, each by what is left when what the bytes before it leave is divided by 256. -/
def putBytes (n : Nat) (cur : SVal) (o : Row) : Nat → Row → Sym → V (SVal × Sym)
  | 0, _, s => pure (cur, s)
  | w + 1, v, s => do
    let (b, s) ← lowByte s v w
    match b with
    | .val (.lin b) => do
      entail s.facts o
      entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) o)
      let cur := SVal.put cur o b
      if w = 0 then pure (cur, s) else do
        let (v, s) ← sdiv s v (Lin.const 256)
        match v with
        | .val (.lin v) => putBytes n cur (Lin.add o (Lin.const 1)) w v s
        | _ => refuse "a number that is no number"
    | _ => refuse "a number that is no number"

/-- Apply `[idx, val, ...]` byte updates onto a mutable byte-list `SVal` of length `n`. -/
def applyPuts (n : Nat) : SVal → List SVal → Sym → V (SVal × Sym)
  | cur, [], s => pure (cur, s)
  | cur, .items [.lin o, .lin w] :: .lin v :: rest, s =>
    match (Lin.isConst w).bind Int.toNat? with
    | some w => if validWidth w then do
        let (cur, s) ← putBytes n cur o w v s
        applyPuts n cur rest s
      else refuse "a place of so many bytes that are not one, two, four or eight"
    | none => refuse "a place of a number of bytes that is not known"
  | cur, .lin io :: .lin vo :: rest, s => do
    entail s.facts io
    entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) io)
    entail s.facts vo
    entail s.facts (Lin.sub (Lin.const 255) vo)
    applyPuts n (.put cur io vo) rest s
  | _, _, _ => refuse "a list with places replaced expects index-value pairs"

/-- Thing `o` of a value: of a list written out, of words, or a byte of an array. -/
def indexV (ctx : Ctx) (deeper : Deeper) (s : Sym) (v : SVal) (o : Row) (assumed : Bool := false) : V (SRes × Sym) :=
  match v with
  | .items l =>
    match (constOf s.facts o).bind fun k => if 0 ≤ k then l[k.toNat]? else none with
    | some v => pure (.val v, s)
    | none => refuse "a thing of a list written out, by a number that is not known or is past its end"
  | v => match (v.list? ctx).filter (·.eb == 1) with
    | some l => thing deeper s l o
    | none => do
      let (b, s) ← readArray ctx deeper s v o 1 assumed
      pure (.val (.lin b), s)

/-- Is this an array of bytes? -/
def SVal.isByteArray : SVal → Bool
  | .region _ | .slice _ _ _ | .inRun _ | .inSlice _ _ _ | .put _ _ _ | .mutCall _ _ _ | .made _ _ _ _ _ _ => true
  | _ => false

/-- The read that a use of `f` is, `.u16`, `.u32` or `.u64`, where its definition is that read and nothing else, `def f b o = (call .u32 (name b) (name o))`. Else `f`. -/
def readOf (defs : List Def) (f : String) : String :=
  match findDef defs f with
  | some ⟨_, [b, o], .call g (.cons (.name x) (.cons (.name y) .nil))⟩ => if !native f && b != o && x == b && y == o then g else f
  | _ => f

/-- `.u16(v, o)`, `.u32(v, o)`, `.u64(v, o)`: one read of so many bytes of an array. Of a list made thing by thing, a whole thing is that thing. -/
def viewV (ctx : Ctx) (deeper : Deeper) (w : Nat) (vs : List SVal) (s : Sym) (assumed : Bool := false) : V (SRes × Sym) :=
  match vs with
  | [v, .lin o] =>
    if !v.isByteArray then refuse "a number read from what is no array of bytes: not here yet"
    else match (v.list? ctx).filter fun l => l.eb == w && Lin.isConst (Lin.splitMod o (w : Int)).2 == some 0 with
      | some l => thing deeper s l (Lin.splitMod o (w : Int)).1
      | none => do
        let (r, s) ← readArray ctx deeper s v o w assumed
        pure (.val (.lin r), s)
  | _ => refuse "a number read from what is no array of bytes: not here yet"

/-- An expression of the specification, on symbols. `deeper`: how a use of a definition whose value is
needed and not held is opened. `holdOk`: true only on the unconditionally evaluated scalar spine of a
verified callee's `returns` expression, where sub-calls are known defined and non-negative. -/
def sevalWith (ctx : Ctx) (deeper : Deeper) (holdOk : Bool) (env : List (String × SVal)) : Sym → SExpr → V (SRes × Sym)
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
    if op == "+32" || op == "-32" || op == "*32" || op == "+64" || op == "-64" then do
      let (r, s) ← modOp s op x y
      pure (.val (.lin r), s)
    else if op == ">>>32" || op == ">>32" then do
      let (r, s) ← wordTurn s op x y
      pure (.val (.lin r), s)
    else if op == "%" then smod s x y
    else if op == "/" then sdiv s x y
    else if op == "^" then sxor s x y
    else if op == "*%" || (op == "*" && exactAsWord s x y) then smul64 s x y
    else if op == "&" then sand s x y
    else if op == "|" then sor s x y
    else if op == ">>>" then sror64 s x y
    else if op == "+" then pure (.val (.lin (s.whole (Lin.add x y))), s)
    else withMeta ctx s (sbin op s x y holdOk)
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
    let (v, s) ← argumentV ctx deeper s a
    indexV ctx deeper s v o holdOk
  | s, .call f args => do
    let (vs, s) ← sevalWith ctx deeper false env s args
    match vs with
    | .list vs =>
      match placeOf f vs with
      | some v => pure (.val v, s)
      | none =>
      if viewWidth (readOf ctx.defs f) != 0 then viewV ctx deeper (viewWidth (readOf ctx.defs f)) vs s holdOk
      else if own.contains f then ownCall ctx f vs s
      else scall ctx f vs s
    | _ => refuse "a definition used with what is no list of things"
  | s, .list items => do
    let (vs, s) ← sevalWith ctx deeper false env s items
    match vs with
    | .list vs => pure (.val (.items vs), s)
    | _ => refuse "a list written out of what is no list of things"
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
    let (v, s) ← argumentV ctx deeper s a
    match v with
    | .region r =>
      match ctx.contract.regions[r]? with
      | some (_, lenR) => do
        entail s.facts lo
        entail s.facts (Lin.sub hi lo)
        entail s.facts (Lin.sub lenR.row hi)
        pure (.val (.slice r lo (Lin.sub hi lo)), s)
      | none => refuse "no such run of bytes"
    | .slice r off slen =>
      match ctx.contract.regions[r]? with
      | some _ => do
        entail s.facts off
        entail s.facts lo
        entail s.facts (Lin.sub hi lo)
        entail s.facts (Lin.sub slen hi)
        pure (.val (.slice r (Lin.add off lo) (Lin.sub hi lo)), s)
      | none => refuse "no such run of bytes"
    | .inRun w =>
      match ctx.contract.outs[w]? with
      | some (_, _, lenO) => do
        entail s.facts lo
        entail s.facts (Lin.sub hi lo)
        entail s.facts (Lin.sub lenO.row hi)
        pure (.val (.inSlice w lo (Lin.sub hi lo)), s)
      | none => refuse "no such mutable run of bytes"
    | .inSlice w off slen =>
      match ctx.contract.outs[w]? with
      | some _ => do
        entail s.facts off
        entail s.facts lo
        entail s.facts (Lin.sub hi lo)
        entail s.facts (Lin.sub slen hi)
        pure (.val (.inSlice w (Lin.add off lo) (Lin.sub hi lo)), s)
      | none => refuse "no such mutable run of bytes"
    | v => do
      let v ← cutOut ctx v lo hi
      pure (.val v, s)
  | s, .withx a puts => do
    let (av, s) ← sevalWith ctx deeper false env s a
    let (pv, s) ← sevalWith ctx deeper false env s puts
    let (mv, s) ← argumentV ctx deeper s av
    match pv with
    | .list ps =>
      match mutValLen ctx mv with
      | some n => do
        let (mv', s) ← applyPuts n mv ps s
        pure (.val mv', s)
      | none => refuse "a list with places replaced: expected a mutable byte run"
    | _ => refuse "a list with places replaced: expected a mutable byte run"
termination_by _ e => sizeOf e

/-- A use of a definition, opened once: a fact of what it is the same as, or of its value, plus any
optional strict upper bound (`some n` means Nat `< n`) on a tail-call result. -/
def openCallWith (ctx : Ctx) (deeper : Deeper) (s : Sym) (c : SCall) : V (Sym × Option Nat) :=
  match findDef ctx.defs c.f with
  | none => refuse s!"no definition {c.f}"
  | some d =>
    if d.params.length != c.args.length then refuse s!"{c.f} takes another number of things" else do
      let holdOk := ((knownDefinedNat s.spec c).isSome || (knownValue s.spec c).isSome) &&
        c.args.all (fun | .lin r => knownNonneg s r | .items _ => false | _ => true)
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

/-- Opening a use of a definition, the uses met inside it opened in turn where the proof says so, to so many deep. -/
def opener (ctx : Ctx) : Nat → Deeper
  | 0 => ⟨fun _ _ => refuse "definitions opened one inside another, too many deep", fun _ _ _ => refuse "definitions opened one inside another, too many deep"⟩
  | n + 1 => ⟨fun s c => openCallWith ctx (opener ctx n) s c, fun env s e => sevalWith ctx (opener ctx n) false env s e⟩      -- (each made when it is needed)

/-- Where a value becomes held (the result of a call; an element of a list a definition makes, read): the proof says whether it is
held, or its definition opened. `heldAs`: a row the value has already (a call's result); held, it is that row. The question says that it
comes where a value becomes held (`n 1`), for the prover: what it first tries there is to hold it. -/
def heldNew (ctx : Ctx) (hi : Option Nat) (heldAs : Option Row) (s : Sym) (c : SCall) : V (Row × Sym) :=
  asFresh (heldForWith ctx (opener ctx DEEP) true hi HELD_FUEL [] s c true heldAs)

def seval (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V (SRes × Sym) :=
  sevalWith ctx (opener ctx DEEP) false env s e

def sevalAssume (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V (SRes × Sym) :=
  sevalWith ctx (opener ctx DEEP) true env s e

/-- How many things an array has, or a list written out. -/
def SVal.count? (ctx : Ctx) : SVal → Option Nat
  | .items l => some l.length
  | v => mutValLen ctx v

/-- Such a value as a list made thing by thing: number `x` is its thing `x`. -/
def itself (ctx : Ctx) (of : Nat) (v : SVal) : Option Each :=
  (v.count? ctx).map fun n => ⟨[("a", v)], "x", .index (.name "a") (.name "x"), n, of⟩

/-- So many bytes has a list, at most, whose count is not written out: as many as memory has. -/
def ANY : Nat := M64

/-- An array whose length is given with it, as such a list of its bytes. Nothing is said of how many of its things there are. -/
def ofGiven (ctx : Ctx) (v : SVal) : Option Each :=
  let given : Bool := match v with
    | .inRun w => (ctx.contract.outs[w]?).any fun (_, _, l) => l.const?.isNone
    | .region r => (ctx.contract.regions[r]?).any fun (_, l) => l.const?.isNone
    | _ => false
  if given then some ⟨[("a", v)], "x", .index (.name "a") (.name "x"), ANY, 1⟩ else none

/-- The array whose own bytes such a list is, one for each thing. -/
def Each.array? : Each → Option SVal
  | ⟨[("a", v)], "x", .index (.name "a") (.name "x"), _, 1⟩ => if v.isByteArray then some v else none
  | _ => none

/-- The list made thing by thing that the bytes are of by what is said, and where it begins. -/
def Says.list? (ctx : Ctx) : Says → Option (Each × Row)
  | .made l _ st => some (l, st)
  | .value (.items _) _ => none
  | .value (.mutCall len f args) st => ((SVal.mutCall len f args).list? ctx).map (·, st)
  | .value (.made names vals x b n eb) st => some (⟨names.zip vals, x, b, n, eb⟩, st)
  | .value v st => (itself ctx 1 v).map (·, st)
  | _ => none

/-- That some bytes are those of the list `l`, from the place `st` on. Where the list is an array, byte by byte, a piece says that they are the array's. -/
def Each.says (ctx : Ctx) (l : Each) (by_ : Option (String × List SVal)) (st : Row) : Says :=
  match l.env with
  | [(_, v)] => if (Says.value v st).list? ctx == some (l, st) then .value v st else .made l by_ st
  | _ => .made l by_ st

/-! ## What stands in memory, read; and what an instruction does -/

/-- Why bytes cannot be read of which nothing is known. -/
def notKnown : Area → String
  | .frame => "a read of the frame where nothing was written"
  | .out _ => "a byte of the run is not known written"

/-- A number that was read where a word of the table is known to stand is that word. -/
def Sym.isTerm (s : Sym) (r : Row) (id : Nat) : Sym :=
  match (if r.constant == 0 then varIdx r.coeff 0 else none) with
  | some v => if (knownVarTerm v s.known).isSome || s.tab.arr[id]? == some (.atom r) || (s.tab (.atom r)).isSome then s
    else { s with known := .termVal v id :: .word32 v (v + 1) :: s.known }
  | none => s

/-- The number of `size` bytes at `o`, which this piece has: a number that was written, an element of a list, words, a byte
of a value, in this order. (Eight bytes are two words before they are bytes of a value.) -/
def Piece.number (ctx : Ctx) (p : Piece) (s : Sym) (o : Row) (size : Nat) : V (Row × Sym) :=
  let find (which : SVal → Bool) := (p.values s.facts).find? fun (v, _) => which v
  let words := match constOf s.facts (Lin.sub o p.lo) with
    | some k => p.says.findSome? fun x => match x with | .words ids => partOfWords s ids k.toNat size | _ => none
    | none => none
  let bytes := find fun v => match v with | .mutCall .. => true | _ => false
  match p.num?, constOf s.facts (Lin.sub o p.lo), Lin.isConst p.len with
  | some x, some k, some n => pure (partOf s x k.toNat n.toNat size)
  | _, _, _ =>
    match p.says.findSome? fun x => match x with | .made l _ st => if l.array?.isSome && (find fun _ => true).isSome then none else some (l, st) | _ => none with
    | some (l, st) => readMade ctx (opener ctx DEEP) l size s (Lin.sub o st) size
    | none =>
      match (if size = 8 && words.isSome then none else bytes), words, find fun _ => true with
      | some (v, st), _, _ => readArray ctx (opener ctx DEEP) s v (Lin.sub o st) size
      | none, some r, _ => pure r
      | none, none, some (v, st) => readArray ctx (opener ctx DEEP) s v (Lin.sub o st) size
      | none, none, none => refuse (notKnown p.area)

/-- The state where the number `r` was read at `o` in this piece: where a word of the table is known to stand there, the number is that word. -/
def Sym.wasRead (s : Sym) (p : Piece) (o : Row) (size : Nat) (r : Row) : Sym :=
  match if size = 4 ∧ p.hasWords then (Lin.isConst o).bind (wordAt s p.area) else none with
  | some id => s.isTerm r id
  | none => s

/-- Read `size` bytes from `p` at `o` and record word-table correspondence where one stands there. -/
def Piece.read (ctx : Ctx) (p : Piece) (s : Sym) (o : Row) (size : Nat) : V (Row × Sym) := do
  let (r, s) ← p.number ctx s o size
  pure (r, s.wasRead p o size r)

/-- The number of `size` bytes that stands at `o`, stretch by stretch. Where it is not seen at once which of the bytes a piece
has, the proof says so: two places of one byte are compared, and any other is shown to lie in the piece. -/
def loadIn (ctx : Ctx) (a : Area) : Nat → Sym → Row → Nat → V (Row × Sym)
  | 0, _, _, _ => refuse "a read of memory comes to no end"
  | fuel + 1, s, o, size =>
    let top := Lin.add o (Lin.const (size : Int))
    let after (r : Row) := constOf s.facts (Lin.sub r o)
    let first := match stretches s.facts a s.mem o top with
      | ⟨lo, hi, some p⟩ :: _ => match after lo, after hi with
        | some 0, some n => if 0 < n then some (p, n.toNat) else none
        | _, _ => none
      | _ => none
    match first with
    | some (p, n) =>
      if size ≤ n then p.read ctx s o size
      else do
        let (x, s) ← p.read ctx s o n
        let (y, s) ← loadIn ctx a fuel s (Lin.add o (Lin.const n)) (size - n)
        pure (Lin.add x (Lin.scale (256 ^ n : Nat) y), s)
    | none =>
      match s.mem.find? fun p => p.area == a && !p.apart s.facts o top && !(p.clip s.facts o top).any fun (l, h) => (after l).isSome && (after h).isSome with
      | none => refuse (notKnown a)
      | some p =>
        if size = 1 ∧ Lin.isConst p.len = some 1 then do
          let c ← compare s.facts o p.lo
          let facts := match c with
            | .eq => [Lin.sub p.lo o, Lin.sub o p.lo]
            | .lt => [Lin.sub p.lo top]
            | .gt => [Lin.sub o p.hi]
          loadIn ctx a fuel { s with facts := facts ++ s.facts } o size
        else do
          entail s.facts (Lin.sub o p.lo)
          entail s.facts (Lin.sub p.hi top)
          loadIn ctx a fuel { s with facts := [Lin.sub o p.lo, Lin.sub p.hi top] ++ s.facts } o size

/-- Each step reads a byte, or settles which of these bytes one piece has. -/
def loadAt (ctx : Ctx) (a : Area) (s : Sym) (o : Row) (size : Nat) : V (Row × Sym) := loadIn ctx a (size + s.mem.length + 1) s o size

/-- How far an address is from where the stack pointer was at entry, where it is counted from there. -/
def frameOff (addr : Row) : Option Row :=
  if addr.coeff.getD RSP 0 == 1 then some (Lin.sub addr (Lin.var RSP)) else none

/-- From where to where a function may write now: of a run, all of it; of the frame, what lies above the stack pointer, where that
stands at a known place in the frame that the contract allows. -/
def Area.span (ctx : Ctx) (s : Sym) : Area → Option (Int × Row)
  | .frame => s.sp.bind fun sp => if sp ≤ 0 ∧ -(ctx.contract.stack : Int) ≤ sp then some (sp, Lin.const 0) else none
  | .out w => (ctx.contract.outs[w]?).map fun (_, _, len) => (0, len.row)

/-- `size` bytes from `o` on lie in the area: in the run, or in the frame in use. What is shown of a place that is no
number is kept, so that others are seen to be apart from it. -/
def inArea (ctx : Ctx) (s : Sym) (a : Area) (o : Row) (size : Nat) : V Sym :=
  match a.span ctx s with
  | none => refuse "the stack pointer is not at a known place in the frame that the contract allows"
  | some (lo, hi) => do
    let a := Lin.sub o (Lin.const lo)
    let b := Lin.sub (Lin.sub hi (Lin.const (size : Int))) o
    entail s.facts a
    entail s.facts b
    pure (if (Lin.isConst o).isSome then s else { s with facts := [a, b] ++ s.facts })

def symLoad (ctx : Ctx) (s : Sym) (addr : Row) (size : Nat) : V (EV × Sym) :=
  match locate ctx addr with
  | some (.region r o) =>
    if !still ctx s.facts s.mem r o (Lin.add o (Lin.const (size : Int))) then refuse mayHaveChanged
    else if size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 then do
      let (v, s) ← readArray ctx (opener ctx DEEP) s (.region r) o size
      pure (.lin v, s)
    else refuse "a read of a run of bytes that is not one, two, four or eight bytes: not here yet"
  | some (.out w o) =>
    if !(Area.out w).readable ctx then refuse "a read of a run given only to write"
    else do
      let s ← inArea ctx s (.out w) o size
      let (v, s) ← loadAt ctx (.out w) s o size
      pure (.lin v, s)
  | _ =>
    match frameOff addr with
    | some o => do
      let (v, s) ← loadAt ctx .frame s o size
      pure (.lin v, s)
    | none => refuse "a read that is neither of the frame nor of a run given"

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
    | .lin x => if f == "on16" then symOn16 ctx s x else symPrim1 f s x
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
        else symPrim2 f s x y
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

/-- An address with no scale consists of a base register, a displacement and an optional index register. -/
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

def wSri32Lane (a b n : Nat) (t : Tab) : Nat × Tab :=
  if n == 0 then (b, t)
  else if 32 ≤ n then (a, t)
  else
    let matched := match t.arr[a]? with
      | some (.shift .shl x k) => x == b && k + n == 32
      | _ => false
    if matched then wRotr b n t
    else
      let (mask, t) := wAtom (Lin.const ((W32 - 2 ^ (32 - n)) % W32)) t
      let (hi, t) := wAnd a mask t
      let (lo, t) := wShr b n t
      wOr hi lo t

def wSri32 (x y : List Nat) (n : Nat) (t : Tab) : List Nat × Tab :=
  let (r0, t) := wSri32Lane (x.getD 0 0) (y.getD 0 0) n t
  let (r1, t) := wSri32Lane (x.getD 1 0) (y.getD 1 0) n t
  let (r2, t) := wSri32Lane (x.getD 2 0) (y.getD 2 0) n t
  let (r3, t) := wSri32Lane (x.getD 3 0) (y.getD 3 0) n t
  ([r0, r1, r2, r3], t)

/-- `pick4`, `blend4`, `blend_halves`, `xar64`, `sri32`: words of two registers, moved or bit-inserted. -/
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
      else if f == "sri32" then withTab s (wSri32 x y i)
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
      else if f == "in_quarters" then
        match symNumber bind i with
        | some n =>
          let m := n.toNat
          pure (inQuarters x y [m % 4, m / 4 % 4, 4 + m / 16 % 4, 4 + m / 64 % 4], s)
        | none => refuse "shuffling within quarters needs an immediate"
      else refuse "no proof rule for this 512-bit shuffle"
  | _ => refuse "no proof rule for this 512-bit value"

/-- Sixty-four bytes of memory as sixteen words. -/
def symMem512 (ctx : Ctx) (bind : Bind) (s : Sym) (f : String) (args : List Expr) : V (List Nat × Sym) :=
  if f == "mem512" then symMemWords ctx bind s args 16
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
    | .call f args => do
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
    else if f == "mem512" then symMem512 ctx bind s f args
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

/-- Keep only the lanes the machine model preserves across `above128 = unknown`. -/
def forgetHigh (vec : List (Nat × List Nat)) : List (Nat × List Nat) :=
  vec.map fun (r, lanes) => (r, if r < 16 then lanes.take 4 else lanes)

/-- Which area an address lies in, and where. -/
def areaOf (ctx : Ctx) (addr : Row) : Option (Area × Row) :=
  match findOut addr ctx.contract.outs 0 with
  | some (.out w off) => some (.out w, off)
  | _ => (frameOff addr).map fun o => (.frame, o)

/-- The known words of a vector register are written. -/
def symStoreWords (ctx : Ctx) (s : Sym) (addr : Row) (l : List Nat) (width : Nat) : V Sym :=
  match areaOf ctx addr with
  | some (a, o) =>
    if l.length != width then refuse "the vector store's width does not match its known lanes"
    else do
      let s ← inArea ctx s a o (4 * width)
      pure (s.write ⟨a, o, Lin.const (4 * width : Nat), [.words l], false⟩)
  | none => refuse s!"{4 * width} bytes written to what is no run given to write"

/-- A number is written. One byte is taken modulo 256 so `valueAt` can put it into an array value; wider stores stay whole pieces. -/
def symMemStore (ctx : Ctx) (s : Sym) (f : String) (addr x : Row) (clean : Bool := false) : V Sym :=
  match areaOf ctx addr, memSize f with
  | some (a, o), some size => do
    let s ← inArea ctx s a o size
    let (v, s) := if size == 1 then let (_, r, s) := symDivByte s x; (r, s) else (x, s)
    pure (s.write ⟨a, o, Lin.const (size : Int), [.num v], clean⟩)
  | some _, none => refuse "a write that is not one, two, four or eight bytes"
  | none, _ => refuse "a write to a run given only to read, or to no run given"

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
          if isAligned ctx.contract addr 64 then symStoreWords ctx s addr l 16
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

/-- After an instruction the stack pointer is at a known place in the frame that the contract allows, and nothing is remembered
below it. -/
def settle (ctx : Ctx) (s : Sym) : V Sym :=
  match Area.frame.span ctx s with
  | some (sp, _) => pure (s.forgetBelow sp)
  | none => refuse "the stack pointer is not at a known place in the frame that the contract allows"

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
          if Arithmetic.refutes (rows ++ starts.filter (plain s.facts)) starts steps then pure none
          else refuse "a proof of arithmetic does not show that no input goes this way"
        | _ => refuse "a proof of arithmetic is expected"
      else refuse "live or dead is expected"
    | some _ => refuse "live or dead is expected"
    | none => need "branch" (rows ++ s.facts) []

def openCall (ctx : Ctx) (s : Sym) (c : SCall) : V Sym := do
  let (s', _) ← openCallWith ctx (opener ctx DEEP) s c
  pure s'

def holdsSpec (facts : List SFact) : SFact → Bool
  | .same a b => (reach facts (facts.length + 1) [a]).contains b
  | .value c v => (reach facts (facts.length + 1) [c]).any fun c' => facts.contains (.value c' v)
  | .number c => (reach facts (facts.length + 1) [c]).any fun c' => (knownValue facts c').isSome || (knownDefinedNat facts c').isSome
  | .neq _ => false
  | .definedNat _ _ => false

def callsIn : SFact → List SCall
  | .same a b => [a, b]
  | .value c _ => [c]
  | .number c => [c]
  | .neq _ => []
  | .definedNat _ _ => []

def callsOf (facts : List SFact) (goal : SFact) : List SCall :=
  ((facts.reverse ++ [goal]).map callsIn).flatten.foldl (fun l c => insert c l) []

/-- A fact of a value, from the K-th value held: that one is of a use with the same value, and the two values are shown equal. -/
def carry (ctx : Ctx) (s : Sym) (goal : SFact) (k : Nat) : V Unit :=
  match goal, (heldValues s.spec)[k]? with
  | .value c v, some (c', v') => do
    sameUse ctx s c c'
    withMeta ctx s (entail s.facts (Lin.sub v v'))
    withMeta ctx s (entail s.facts (Lin.sub v' v))
  | _, _ => refuse "no such value is held, or the fact is not of a value"

/-- Quick filter: can two numbers possibly be shown equal? -/
def rowCouldMatch (linFacts : Facts) (a b : Row) : Bool :=
  let d := Lin.sub a b
  match Lin.isConst d with
  | some k => k == 0
  | none => !(plain linFacts (Lin.sub d (Lin.const 1)) || plain linFacts (Lin.sub (Lin.sub b a) (Lin.const 1)))

mutual
/-- Quick syntactic/linear filter: can two symbolic arguments possibly be shown equal by `sameUse`?
(Prover advice only: never affects verifier soundness.) -/
def svalCouldMatch (linFacts : Facts) : SVal → SVal → Bool
  | .lin a, .lin b => rowCouldMatch linFacts a b
  | .slice k1 _ _, .slice k2 _ _ | .inSlice k1 _ _, .inSlice k2 _ _ => k1 == k2
  | .region k1, .slice k2 _ _ | .slice k1 _ _, .region k2 | .inRun k1, .inSlice k2 _ _ | .inSlice k1 _ _, .inRun k2 => k1 == k2
  | .made m1 a1 x1 b1 n1 e1, .made m2 a2 x2 b2 n2 e2 => m1 == m2 && x1 == x2 && b1 == b2 && n1 == n2 && e1 == e2 && callArgsCouldMatch linFacts a1 a2
  | .items a, .items b => callArgsCouldMatch linFacts a b
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2 => n1 == n2 && f1 == f2 && callArgsCouldMatch linFacts a1 a2
  | .put b1 o1 v1, .put b2 o2 v2 =>
      svalCouldMatch linFacts b1 b2 && rowCouldMatch linFacts o1 o2 && rowCouldMatch linFacts v1 v2
  | a, b => a == b

def callArgsCouldMatch (linFacts : Facts) : List SVal → List SVal → Bool
  | [], [] => true
  | a :: as, b :: bs => svalCouldMatch linFacts a b && callArgsCouldMatch linFacts as bs
  | _, _ => false
end

/-- Pairs `(i, j)` of distinct calls of the same specification function whose arguments are not
already ruled unequal and which are not yet equated in `facts` (prover advice only). -/
def samePairs (linFacts : Facts) (facts : List SFact) (calls : List SCall) : String :=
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

/-- What an order between two numbers says, as a row. -/
def orderRow (op : String) (x y : Row) : V Row :=
  if op == "<=" then pure (Lin.sub y x)
  else if op == "<" then pure (Lin.sub (Lin.sub y x) (Lin.const 1))
  else if op == ">=" then pure (Lin.sub x y)
  else if op == ">" then pure (Lin.sub (Lin.sub x y) (Lin.const 1))
  else refuse s!"a fact with {op}: not here yet"

def envNonnegB (s : Sym) (env : List (String × SVal)) : Bool :=
  env.all fun (_, v) => match v with | .lin r => knownNonneg s r | .items _ => false | _ => true

def SVal.isFlatBytes : SVal → Bool
  | .region _ | .slice _ _ _ | .inRun _ | .inSlice _ _ _ | .mutCall _ _ _ => true
  | .put base _ _ => base.isFlatBytes
  | _ => false

def SExpr.alwaysInt (env : List (String × SVal)) : SExpr → Bool
  | .num n => decide (0 ≤ n)
  | .name x => (env.lookup x).any fun | .lin _ => true | _ => false
  | _ => false

def SExpr.scalarVal (env : List (String × SVal)) : SExpr → Bool
  | .num _ | .bin _ _ _ => true
  | .name x => (env.lookup x).any fun | .lin _ => true | .bool _ => true | _ => false
  | .index (.name x) _ => (env.lookup x).any SVal.isFlatBytes
  | .call f (.cons _ (.cons _ .nil)) => viewWidth f != 0
  | .call "len" _ => true
  | _ => false

/-- A comparison that bounds a product of two non-negative numbers below 2^64 says the same of their 64-bit product. -/
def smallProd : SExpr → SExpr
  | .bin op a b =>
    match a, b with
    | .bin mop x y, .num n =>
      if mop == "*" && ((op == "<" && n ≤ M64) || (op == "<=" && n < M64)) then .bin op (.bin "*%" x y) (.num n)
      else .bin op (.bin mop x y) (.num n)
    | .num n, .bin mop x y =>
      if mop == "*" && ((op == ">" && n ≤ M64) || (op == ">=" && n < M64)) then .bin op (.num n) (.bin "*%" x y)
      else .bin op (.num n) (.bin mop x y)
    | _, _ => .bin op a b
  | e => e

/-- What a comparison says: rows, and facts of the specification. An equation says of the use of a definition what it is, and an order is one of
two numbers. -/
def assertion (assumed : Bool := false) (promised : Bool := false) (ctx : Ctx) (env : List (String × SVal)) (s : Sym) : SExpr → V (List Row × List SFact × Sym)
  | .bin op a b => do
    let hold := assumed && envNonnegB s env &&
      (op != "==" || (if promised then a.scalarVal env || b.scalarVal env else a.alwaysInt env || b.alwaysInt env))
    let (x, s) ← sevalWith ctx (opener ctx DEEP) hold env s a
    let (y, s) ← sevalWith ctx (opener ctx DEEP) hold env s b
    if op == "==" then
      match x, y with
      | .val (.lin x), .val (.lin y) => pure ([Lin.sub x y, Lin.sub y x], [], s)
      | .tail c _, .tail c' _ => pure ([], [.same c c'], s)
      | .tail c _, .val (.lin v) => pure ([], [.value c v], s)
      | .val (.lin v), .tail c _ => pure ([], [.value c v], s)
      | _, _ => refuse "a fact about what is no number"
    else do
      let (x, s) ← numberVWith ctx (opener ctx DEEP) hold s x
      let (y, s) ← numberVWith ctx (opener ctx DEEP) hold s y
      pure ([← orderRow op x y], [], s)
  | _ => refuse "a fact that is no comparison"

/-- What is to be shown for the facts of an assertion: of two uses that a contract promises to be equal, also that they have a value. -/
def asked (promised : Bool) (facts : List SFact) : List SFact :=
  if promised then facts ++ facts.filterMap fun | .same a _ => some (.number a) | _ => none else facts

/-- Show `g ≥ 0` in `s`: a word is known below `2^32` without a proof. -/
def entailRow (s : Sym) (g : Row) : V Unit :=
  let r := Lin.sub (Lin.const g.constant) g
  if decide (W32i - 1 ≤ g.constant) && (isWord32Row s r || knownBelow s r W32i) then pure ()
  else entail s.facts g

/-- Show what an atomic assertion says of `s`: one that a contract promises, or else one of a place or a call. -/
def establishAtom (promised : Bool) (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V Sym := do
  let (rows, facts, s) ← assertion false false ctx env s e
  each (entailRow s) rows
  fold (specGoal ctx SPEC_FUEL) s (asked promised facts)

/-- Take what a comparison says as known, of the state `s`. -/
def supposeAtom (promised : Bool) (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V Sym := do
  let (rows, facts, s) ← assertion true promised ctx env s (if envNonnegB s env then smallProd e else e)
  pure { s with facts := rows ++ s.facts, spec := facts ++ s.spec }

/-- Take an assertion as known. A choice, `a || b`, is kept as it is said. The proof takes it apart where it uses it (`byCases`). -/
def suppose (promised : Bool) (ctx : Ctx) (env : List (String × SVal)) : Sym → SExpr → V Sym
  | s, .bin op a b =>
    if op == "&&" then do
      let s ← suppose promised ctx env s a
      suppose promised ctx env s b
    else if op == "||" then pure { s with choices := s.choices ++ [⟨promised, env, a, b⟩] }
    else supposeAtom promised ctx env s (.bin op a b)
  | s, e => supposeAtom promised ctx env s e

/-- Which two cases the proof makes: the two sides of a choice that is known; or that a row is no less than zero, or is less: row `k` of what is to be shown, or
one that is written out. -/
inductive Cases where
  | either (k : Nat)
  | row (k : Nat)
  | split (r : Row)

/-- The cases that the proof makes next (`cases`: also of a row of the assertion), if it makes any. -/
def popCases (cases : Bool := true) : V (Option Cases) := fun items =>
  match items.line items.next with
  | some (.tag "done" _) => .ok (none, { items with next := items.next + 1 })
  | some (.tag "either" k) => .ok (some (.either k), { items with next := items.next + 1 })
  | some (.tag "cases" k) => if cases then .ok (some (.row k), { items with next := items.next + 1 }) else .ok (none, items)
  | some (.tag "split" _) =>
    match items.line (items.next + 1) with
    | some (.know r) => .ok (some (.split r), { items with next := items.next + 2 })
    | _ => .error "refused: split expects a row (`k ...`)"
  | _ => .ok (none, items)

/-- How many rows the proof file may give at one point, at most. -/
def KNOWN : Nat := 200

/-- Two reads of one array, of as many bytes, at places that are shown to be one place: they read one number. `r` is the one less the other. (Each was given an
unknown of its own, where it was not known at the time that the places are one. In a case that the proof makes it may be.) -/
def Sym.alike (s : Sym) (r : Row) : V Sym :=
  match findSpanVar (r.coeff.findIdx (· == 1)) s.spans, findSpanVar (r.coeff.findIdx (· == -1)) s.spans with
  | some (src, o, w), some (src', o', w') =>
    if r == Lin.sub (Lin.var (r.coeff.findIdx (· == 1))) (Lin.var (r.coeff.findIdx (· == -1))) && src' == src && w' == w then do
      entail s.facts (tightenRow (Lin.sub o o'))
      entail s.facts (tightenRow (Lin.sub o' o))
      pure { s with facts := [r, Lin.scale (-1) r] ++ s.facts }
    else refuse "alike: these are not two reads of one array, of as many bytes"
  | _, _ => refuse "alike: these are not two reads of one array, of as many bytes"

/-- As many `t alike` steps as the proof gives here, at most `fuel` of them. -/
def symAlike : Nat → Sym → V Sym
  | 0, s => pure s
  | fuel + 1, s => fun items =>
    match items.line items.next with
    | some (.tag "alike" _) =>
      match items.line (items.next + 1) with
      | some (.know r) => (s.alike r >>= symAlike fuel) { items with next := items.next + 2 }
      | _ => .error "refused: alike expects a row (`k ...`)"
    | _ => .ok (s, items)

/-- How many cases may lie within one another, for one thing to be shown. -/
def CASES_DEPTH : Nat := 8

/-- The row that two cases are about, and the state in which it was worked out. `row`: the rows of what is to be shown, by their numbers. -/
def Cases.about (row : Sym → Nat → V (Row × Sym)) (s : Sym) : Cases → V (Row × Sym)
  | .row k => row s k
  | .split r => if r.coeff.length ≤ s.nvars then pure (r, s) else refuse "split row references an unknown variable"
  | .either _ => refuse "a choice is no row"

/-- The rows of a thing that has none of its own. -/
def noRow (_ : Sym) (_ : Nat) : V (Row × Sym) := refuse "what is to be shown here has no such row"

/-- Show something of the state `s` (`goal`), or show it in two cases, one after the other. Both begin with what is known in `s`; and only the thing shown is
taken on from them. -/
def byCases (ctx : Ctx) (row : Option (Sym → Nat → V (Row × Sym))) (goal : Sym → V Sym) : Nat → Sym → V Sym
  | 0, s => do goal (← symAlike KNOWN s)
  | fuel + 1, s => do
    let s ← symAlike KNOWN s
    match ← popCases row.isSome with
    | none => goal s
    | some (.either k) =>
      match s.choices[k]? with
      | none => refuse "no such choice is known"
      | some c => do
        let a ← suppose c.promised ctx c.env s c.left
        let _ ← byCases ctx row goal fuel a
        let b ← suppose c.promised ctx c.env s c.right
        let _ ← byCases ctx row goal fuel b
        pure s
    | some c => do
      let (r, s) ← c.about (row.getD noRow) s
      let _ ← byCases ctx row goal fuel { s with facts := [r] ++ s.facts }
      let _ ← byCases ctx row goal fuel { s with facts := [Lin.sub (Lin.const (-1)) r] ++ s.facts }
      pure s

/-- The comparisons of an assertion, from left to right. -/
def comparisons : SExpr → List SExpr
  | .bin op a b => if op == "&&" || op == "||" then comparisons a ++ comparisons b else [.bin op a b]
  | e => [e]

/-- Row `k` of an assertion: of comparison `k / 2` the first or the second. (An equation has two, an order one.) -/
def rowOf (ctx : Ctx) (env : List (String × SVal)) (e : SExpr) (s : Sym) (k : Nat) : V (Row × Sym) :=
  match (comparisons e)[k / 2]? with
  | none => refuse "the assertion has no such comparison"
  | some c => do
    let (rows, _, s) ← assertion false false ctx env s c
    match rows[k % 2]? with
    | some r => pure (r, s)
    | none => refuse "the comparison has no such row"

/-- Show what an assertion says of `s`. Of `a || b` the proof says which is shown, in cases if need be. -/
def establish (promised : Bool) (ctx : Ctx) (env : List (String × SVal)) : Sym → SExpr → V Sym
  | s, .bin op a b =>
    if op == "&&" then do
      let s ← establish promised ctx env s a
      establish promised ctx env s b
    else if op == "||" then byCases ctx (some (rowOf ctx env (.bin op a b))) (fun s => do
      match ← pop with
      | none => need s!"disj\nc {(comparisons (.bin op a b)).length * 2}" s.facts []
      | some (.tag "left" _) => establish promised ctx env s a
      | some (.tag "right" _) => establish promised ctx env s b
      | some _ => refuse "left or right is expected") CASES_DEPTH s
    else establishAtom promised ctx env s (.bin op a b)
  | s, e => establishAtom promised ctx env s e

/-- Show a list of assertions of `s`, in cases of what is known if need be. -/
def establishAll (promised : Bool) (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (facts : List SExpr) : V Sym :=
  byCases ctx none (fun s => fold (establish promised ctx env) s facts) CASES_DEPTH s

def LIST : Nat := 100

def NO_LIST : String := "an `ensures`: no list made thing by thing"

/-! ## Return, places, paths -/

/-- The contract's names at the return: those at entry, and the name `returns` gives the number returned. -/
def symEnvAfter (c : Contract) (s : Sym) : List (String × SVal) :=
  match c.result with
  | some name => (name, .lin (s.reg c.retReg)) :: symEnv c
  | none => symEnv c

/-- The run given to write of that name: which it is, and its length. -/
def findOutNamed (name : String) : List (String × Nat × RegionLen) → Nat → Option (Nat × RegionLen)
  | [], _ => none
  | (x, _, n) :: more, k => if x == name then some (k, n) else findOutNamed name more (k + 1)

/-- Where the range of an `ensures` begins: at a number, and its end is shown to lie `len` bytes on. -/
abbrev evalEnsureBounds (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (len : Int) : V (Nat × Sym) := do
  let (lo, s) ← seval ctx env s e.lo
  let (lo, s) ← numberV ctx (opener ctx DEEP) s lo
  let (hi, s) ← seval ctx env s e.hi
  let (hi, s) ← numberV ctx (opener ctx DEEP) s hi
  match Lin.isConst lo with
  | some (.ofNat o) => do
    entail s.facts (Lin.sub hi (Lin.const (o + len)))
    entail s.facts (Lin.sub (Lin.const (o + len)) hi)
    pure (o, s)
  | _ => refuse "an `ensures`: its range does not begin at a number"

/-- Is an expression, by its text, an array itself, or a part of one? -/
def SExpr.isArray : SExpr → Bool
  | .name _ | .slice (.name _) _ _ => true
  | _ => false

/-- The definitions that an expression is a use of in the end: behind its `let`s, either way of an `if`, and in what `le_bytes` is given. -/
def SExpr.ends : SExpr → List String
  | .letx _ _ rest => rest.ends
  | .ifx _ a b => a.ends ++ b.ends
  | .call "le_bytes" (.cons _ (.cons e .nil)) => e.ends
  | .call f _ => [f]
  | _ => []

/-- Is it a list in the end, by its text? -/
def SExpr.isList : SExpr → Bool
  | .list _ | .each _ _ _ _ | .slice _ _ _ | .withx _ _ => true
  | .letx _ _ rest => rest.isList
  | .ifx _ a b => a.isList || b.isList
  | .call f _ => f == "le_bytes"
  | _ => false

/-- Is it worked out without a choice: with no `if` in it, and no list made thing by thing? -/
def SExpr.isPlain : SExpr → Bool
  | .name _ | .num _ | .nil => true
  | .ifx _ _ _ | .each _ _ _ _ => false
  | .bin _ a b | .index a b | .cons a b | .letx _ a b | .withx a b => a.isPlain && b.isPlain
  | .slice a b c => a.isPlain && b.isPlain && c.isPlain
  | .list a | .call _ a => a.isPlain

/-- Is it worked out without a choice, with the definitions that it uses? None of them uses itself, or gives a list that is not written out. -/
def pureVal (ctx : Ctx) (e : SExpr) : Bool :=
  e.isPlain && (reached SExpr.calls ctx.defs e.calls).all fun d => d.body.isPlain && !d.usesItself &&
    (d.body.isWritten || !(d.body.isList || (reached SExpr.ends ctx.defs d.body.ends).any (·.body.isList)))

/-- Is each of its ends a list made thing by thing, an array or a list written out, or the use of a definition? What comes before is worked out without a choice. -/
def endsEach (ctx : Ctx) (of : Nat) : SExpr → Bool
  | .letx _ val rest => pureVal ctx val && endsEach ctx of rest
  | .ifx _ a b => endsEach ctx of a && endsEach ctx of b
  | .call "le_bytes" (.cons (.num size) (.cons inner .nil)) =>
    of == 1 && (size == 1 || size == 2 || size == 4 || size == 8) && endsEach ctx size.toNat inner
  | .call f args => !native f && (findDef ctx.defs f).isSome && pureVal ctx args
  | e => (thingsOf of e).isSome || match e with
    | .list xs => pureVal ctx xs
    | e => e.isArray

/-- Is an expression, by its text, a list made thing by thing, or an array or a list written out, of numbers (as `eachOf` follows it)? What a definition gives
that uses itself is one value. -/
def isEach (ctx : Ctx) (e : SExpr) : Bool :=
  endsEach ctx 1 e && (reached SExpr.ends ctx.defs e.ends).all fun d => !d.usesItself && endsEach ctx 1 d.body

/-- The value that `e` is, an array or a list written out of such things, as a list made thing by thing. -/
def valueOf (ctx : Ctx) (errMsg : String) (of : Nat) (env : List (String × SVal)) (s : Sym) (e : SExpr) : V (Each × Sym) := do
  let (res, s) ← seval ctx env s e
  match res with
  | .val v => match itself ctx of v <|> (if of = 1 then ofGiven ctx v else none) with
    | some l => pure (l, s)
    | none => refuse errMsg
  | _ => refuse errMsg

/-- The list of such things that `e` is, as one made thing by thing; and, where a definition makes it so and gives its bytes, the use of that. `e` may be
such a list, an array, a list written out, a `let` or an `if` before one, or the use of a definition or of one of the language's own functions that gives
one: through at most `fuel` of all these. What each is used with is worked out on the way. -/
def eachOf (ctx : Ctx) (errMsg : String) : Nat → Nat → List (String × SVal) → Sym → SExpr → V (Each × Option (String × List SVal) × Sym)
  | 0, _, _, _, _ => refuse "a list defined deeper than this verifier follows"
  | fuel + 1, of, env, s, e => match e with
    | .letx x e rest => do
      let (v, s) ← seval ctx env s e
      match v with
      | .val (.bool _) => refuse "a boolean value cannot be bound by `let`"
      | v => do
        let (v, s) ← argumentV ctx (opener ctx DEEP) s v
        eachOf ctx errMsg fuel of ((x, v) :: env) s rest
    | .ifx c a b => do
      let (c, s) ← seval ctx env s c
      match c with
      | .val (.bool t) => eachOf ctx errMsg fuel of env s (if t then a else b)
      | _ => refuse "a condition that is not true or false"
    | .call f args =>
      if native f then match givenOf of f args with
        | none => refuse errMsg
        | some (given, e) =>
          eachOf ctx errMsg fuel given env s e
      else match findDef ctx.defs f with
        | none => refuse s!"no definition {f}"
        | some d => do
          let (vs, s) ← seval ctx env s args
          match vs with
          | .list vs =>
            if d.params.length != vs.length then refuse errMsg
            else do
              let (l, by_, s) ← eachOf ctx errMsg fuel of (d.params.zip vs) s d.body
              pure (l, if of == 1 && (thingByThing d.body).isSome then some (f, vs) else by_, s)
          | _ => refuse "a definition used with what is no list of things"
    | e => match thingsOf of e with
      | some (x, b, n, eb) => pure (⟨env, x, b, n, eb⟩, none, s)
      | none => do
        let (l, s) ← valueOf ctx errMsg of env s e
        pure (l, none, s)

/-- Does `s.spec` hold any specification call value (scalar or sequence) that `filled` can match via `specGoal`? -/
def hasSeqHeld (sp : List SFact) : Bool :=
  !(heldValues sp).isEmpty

/-- The numbers among these values are no less than zero. -/
def valuesNonneg (s : Sym) : List SVal → V Unit
  | [] => pure ()
  | .lin r :: more => do
    nonneg s r
    valuesNonneg s more
  | _ :: more => valuesNonneg s more

/-- Is something that the list is made of a list written out? (Its things are then known by their numbers only.) -/
def Each.writtenOut (l : Each) : Bool := l.env.any fun (_, v) => match v with | .items _ => true | _ => false

/-- An array is said to hold a list made thing by thing. `useSpec`: an element that is a use of a definition is shown as such. -/
structure Listed where
  a : Area          -- where it stands, and the place of its first byte there
  o : Int
  list : Each
  useSpec : Bool

/-- What is still to be shown of that. -/
inductive Owed where
  | part (lo hi : Row)                                  -- the bytes from `lo` to before `hi` are the list's
  | element (j : Row)                                   -- element `j` stands at its place
  | run (v : SVal) (j : Row) (size : Nat)               -- so do so many from `j` on, the list being the bytes of the array `v`: they are one number
  | alike (l : Each) (j : Row)                          -- element `j` of `l` is element `j` of the list
  | fact (within : Option Sym) (goal : SFact)           -- this fact of the specification (in a state of its own, of which nothing is kept)

/-- Element `idx` of the list `l`, of which it is known that it has one: what its text comes to. -/
def Each.at (ctx : Ctx) (l : Each) (idx : Row) (s : Sym) : V (SRes × Sym) := sevalAssume ctx ((l.x, .lin idx) :: l.env) s l.b

/-- Element `idx` of the list `m`, an unknown that stands for each, or a number, is compared with what stands at its place. -/
def sameElement (ctx : Ctx) (m : Each) (idx : Row) (stands : SRes) (s : Sym) : V (List Owed) := do
  let (resE, s) ← seval ctx ((m.x, .lin idx) :: m.env) s m.b
  match stands, resE with
  | .val (.lin a), .val (.lin b) => do
    entail s.facts (Lin.sub a b)
    entail s.facts (Lin.sub b a)
    pure []
  | .tail c _, .val (.lin a) | .val (.lin a), .tail c _ => pure [.fact (some s) (.value c a)]
  | .tail c _, .tail d _ =>
    let v := Lin.var s.nvars
    let bound : Nat := 256 ^ m.eb
    pure [.fact (some { s with
        nvars := s.nvars + 1,
        facts := [v, Lin.sub (Lin.const ((bound : Int) - 1)) v] ++ s.facts,
        spec := .value c v :: .definedNat c (some bound) :: s.spec }) (.value d v)]
  | _, _ => refuse "an `ensures`: an element of a list is no number"

/-- Whether the proof says `each` here. -/
def saysEach : V Bool := fun items => match items.line items.next with
  | some (.tag "each" _) => .ok (true, { items with next := items.next + 1 })
  | _ => .ok (false, items)

/-- So many elements of `b` bytes, and so many bytes more: how much a row is, where the facts say how many bytes that are. -/
def inElements (facts : Facts) (b : Nat) (o : Row) : Option (Row × Nat) :=
  let (q, r) := Lin.splitMod o b
  (constOf facts r).bind fun k => if 0 ≤ k ∧ k < b then some (q, k.toNat) else none

/-- How many elements of the list come before a place, and how many bytes of the next. Where the place's own form does not say that, the end of a piece
that is seen to be the same place may, or what a fact says that it is. -/
def Listed.before (m : Listed) (s : Sym) (t : Row) : Option (Row × Nat) :=
  let of_ (x : Row) := inElements s.facts m.list.eb (Lin.sub x (Lin.const m.o))
  match of_ t with
  | some at_ => some at_
  | none => (((s.mem.filter (·.area == m.a)).flatMap fun p => [p.lo, p.hi]) ++ s.facts.list.map (Lin.sub t)).findSome? fun e =>
      if constOf s.facts (Lin.sub t e) == some 0 then of_ e else none

/-- Two symbolic values that denote the same semantic value under `facts`. -/
def SVal.sameAs (facts : Facts) : SVal → SVal → Bool
  | .lin a, .lin b => plainEq facts a b
  | a, b => a == b

/-- Two specification expressions that evaluate identically in `(env1, env2)` under `facts`, up to alpha-renaming of bound names in `pairs`. -/
def SExpr.sameAs (facts : Facts) (env1 env2 : List (String × SVal)) : List (String × String) → SExpr → SExpr → Bool
  | _, .num a, .num b => a == b
  | _, .nil, .nil => true
  | pairs, .name x, .name y =>
    match pairs.find? fun p => p.1 == x || p.2 == y with
    | some (a, b) => a == x && b == y
    | none => match env1.lookup x, env2.lookup y with
      | some v1, some v2 => v1.sameAs facts v2
      | none, none => true
      | _, _ => false
  | pairs, .bin o1 a1 b1, .bin o2 a2 b2 => o1 == o2 && sameAs facts env1 env2 pairs a1 a2 && sameAs facts env1 env2 pairs b1 b2
  | pairs, .ifx c1 a1 b1, .ifx c2 a2 b2 => sameAs facts env1 env2 pairs c1 c2 && sameAs facts env1 env2 pairs a1 a2 && sameAs facts env1 env2 pairs b1 b2
  | pairs, .index a1 b1, .index a2 b2 => sameAs facts env1 env2 pairs a1 a2 && sameAs facts env1 env2 pairs b1 b2
  | pairs, .call f1 a1, .call f2 a2 => f1 == f2 && sameAs facts env1 env2 pairs a1 a2
  | pairs, .list a1, .list a2 => sameAs facts env1 env2 pairs a1 a2
  | pairs, .cons a1 b1, .cons a2 b2 => sameAs facts env1 env2 pairs a1 a2 && sameAs facts env1 env2 pairs b1 b2
  | pairs, .letx x1 r1 b1, .letx x2 r2 b2 => sameAs facts env1 env2 pairs r1 r2 && sameAs facts env1 env2 ((x1, x2) :: pairs) b1 b2
  | pairs, .each b1 x1 lo1 hi1, .each b2 x2 lo2 hi2 =>
    sameAs facts env1 env2 pairs lo1 lo2 && sameAs facts env1 env2 pairs hi1 hi2 && sameAs facts env1 env2 ((x1, x2) :: pairs) b1 b2
  | pairs, .slice a1 lo1 hi1, .slice a2 lo2 hi2 => sameAs facts env1 env2 pairs a1 a2 && sameAs facts env1 env2 pairs lo1 lo2 && sameAs facts env1 env2 pairs hi1 hi2
  | pairs, .withx a1 p1, .withx a2 p2 => sameAs facts env1 env2 pairs a1 a2 && sameAs facts env1 env2 pairs p1 p2
  | _, _, _ => false

/-- `l` evaluates to the same elements as `m` on `0 ..< m.n`: same element width, at least as long, and alpha-equivalent bodies under `facts`. -/
def Each.sameAs (facts : Facts) (l m : Each) : Bool :=
  l.eb == m.eb && decide (m.n ≤ l.n) && SExpr.sameAs facts l.env m.env [(l.x, m.x)] l.b m.b

/-- Does `e` end in a byte-packed (`le_bytes`) or written-out (`.list`) list? -/
def SExpr.isListBody : SExpr → Bool
  | .letx _ _ rest => rest.isListBody
  | .ifx _ a b => a.isListBody || b.isListBody
  | .call f _ => f == "le_bytes"
  | .list _ => true
  | _ => false

/-- Does `e` call a user definition whose body returns a list (which `seval` cannot index symbolically)? -/
def SExpr.callsListDef (defs : List Def) : SExpr → Bool
  | .call f args =>
    (defs.find? (·.name == f)).any (fun d => d.body.isListBody) || args.callsListDef defs
  | .bin _ a b | .index a b | .cons a b | .letx _ a b | .withx a b => a.callsListDef defs || b.callsListDef defs
  | .ifx c a b | .slice c a b | .each c _ a b => c.callsListDef defs || a.callsListDef defs || b.callsListDef defs
  | .list a => a.callsListDef defs
  | .num _ | .name _ | .nil => false

/-- What is to be shown so that the elements that begin in this stretch stand at their places. The stretch says the same list; or it was
written as numbers or words, and its elements are shown one by one, but those of an array that were written as one number together, as
one read of the array; or one element stands for all of those that lie in the stretch as a whole, and is compared with that of the list which the
stretch says (or, where the proof says `each`, every one is), or with the number that is read there. One that reaches beyond is shown by itself. -/
def Listed.stretch (ctx : Ctx) (m : Listed) (s : Sym) (t : Stretch) : V (List Owed) := do
  match t.piece, m.before s t.lo, m.before s t.hi with
  | none, _, _ =>
    let gone := tightenRow (Lin.sub t.lo t.hi)              -- (nothing is known of these bytes: there have to be none)
    if (Lin.isConst gone).any (· < 0) then refuse (notKnown m.a)
    else do
      entail s.facts gone
      pure []
  | some p, some (q, r), some (z, over) =>
    let first := if r = 0 then q else Lin.add q (Lin.const 1)       -- (the first element that begins in the stretch)
    let inside := constOf s.facts (Lin.sub z first)                 -- (how many of these end in it too)
    let last := if over = 0 || inside.any (· < 0) then [] else [Owed.element z]
    let j := Lin.var s.nvars                                        -- (one that stands for all of these)
    let own (_ : Unit) : Sym := { s with nvars := s.nvars + 1, facts := [j, Lin.sub (Lin.const ((m.list.n : Int) - 1)) j, Lin.sub j first, Lin.sub (Lin.sub z j) (Lin.const 1)] ++ s.facts }
    if p.says.any fun y => (y.list? ctx).any fun (l, st) =>
        (l == m.list || (m.list.b.callsListDef ctx.defs && l.sameAs s.facts m.list)) && st == Lin.const m.o then pure last
    else match p.says.findSome? fun y => (y.list? ctx).filter fun (l, st) =>
        l.eb == m.list.eb && decide (m.list.n ≤ l.n) && st == Lin.const m.o && !l.writtenOut && !m.list.writtenOut, inside with
    | none, some n =>
      match m.list.array?, p.num?, n == 2 || n == 4 || n == 8 with
      | some v, some _, true => pure (.run v first n.toNat :: last)
      | _, _, _ => pure ((List.range n.toNat).map (fun k => .element (Lin.add first (Lin.const (k : Nat)))) ++ last)
    | none, none => do
      let (x, own) ← p.read ctx (own ()) (Lin.add (Lin.const m.o) (Lin.scale (m.list.eb : Int) j)) m.list.eb
      pure ((← sameElement ctx m.list j (.val (.lin x)) own) ++ last)
    | some (l, _), _ => do
      valuesNonneg s (l.env.map (·.2))
      if ← saysEach then
        match inside.filter (· ≤ 32) with
        | some n => pure ((List.range n.toNat).map (fun k => .alike l (Lin.add first (Lin.const (k : Nat)))) ++ last)
        | none => refuse "each is only for ranges of at most 32 elements"
      else do
        let (x, own) ← l.at ctx j (own ())
        pure ((← sameElement ctx m.list j x own) ++ last)
  | _, _, _ => refuse (notKnown m.a)

/-- Show a fact about an element in a state of its own, in cases if need be. (The element may stand for many, and an `if` in the text choose between them.) -/
def showOwn (ctx : Ctx) (within : Sym) (goal : SFact) : V Sym :=
  if holdsSpec within.spec goal then pure within else byCases ctx none (fun s => specGoal ctx SPEC_FUEL s goal) CASES_DEPTH within

/-- One of these is shown; what it leaves to be shown is given back. Of a part each stretch is looked at: an element is shown where its
first byte lies. -/
def Listed.show1 (ctx : Ctx) (m : Listed) (s : Sym) : Owed → V (List Owed × Sym)
  | .element j => do
    let (n, s) ← loadAt ctx m.a s (Lin.add (Lin.const m.o) (Lin.scale (m.list.eb : Int) j)) m.list.eb
    let (res, s) ← seval ctx ((m.list.x, .lin j) :: m.list.env) s m.list.b
    match res with
    | .tail c hi =>
      if m.useSpec then pure ([.fact none (.value c n)], s)
      else do
        let (v, s) ← numberV ctx (opener ctx DEEP) s (.tail c hi)
        entail s.facts (Lin.sub v n)
        entail s.facts (Lin.sub n v)
        pure ([], s)
    | .val (.lin v) => do
      entail s.facts (Lin.sub v n)
      entail s.facts (Lin.sub n v)
      pure ([], s)
    | _ => refuse "a number is expected (or a use of a definition whose value is held)"
  | .run v j size => do
    let (n, s) ← loadAt ctx m.a s (Lin.add (Lin.const m.o) j) size
    let (x, s) ← readArray ctx (opener ctx DEEP) s v j size
    entail s.facts (Lin.sub x n)
    entail s.facts (Lin.sub n x)
    pure ([], s)
  | .alike l j => do
    let (x, own) ← l.at ctx j s
    pure (← sameElement ctx m.list j x own, s)
  | .fact (some within) goal => do
    let _ ← showOwn ctx within goal
    pure ([], s)
  | .fact none goal => do pure ([], ← specGoal ctx SPEC_FUEL s goal)
  | .part lo hi =>
    let parts := stretches s.facts m.a s.mem lo hi
    match parts.findSome? fun t => if t.piece.isSome then none else (s.mem.find? fun p => p.area == m.a && !p.apart s.facts t.lo t.hi).map (t, ·) with
    | some (t, p) => do      -- (it is not seen which of these bytes the piece has: it is shown to have all of them)
      entail s.facts (Lin.sub t.lo p.lo)
      entail s.facts (Lin.sub p.hi t.hi)
      let more ← if atOnce s.facts (Lin.sub t.hi t.lo) then pure [] else do
        entail s.facts (Lin.sub t.hi t.lo)
        pure [Lin.sub t.hi t.lo]
      pure ([.part lo hi], { s with facts := [Lin.sub t.lo p.lo, Lin.sub p.hi t.hi] ++ more ++ s.facts })
    | none => do pure ((← mapV (m.stretch ctx s) parts).flatten, s)

/-- All of these are shown, and what each leaves to be shown before the next. -/
def showsIn (ctx : Ctx) (m : Listed) : Nat → List Owed → Sym → V Sym
  | 0, owed, s => if owed.isEmpty then pure s else refuse "an array comes to no end"
  | fuel + 1, owed, s => fold (fun s o => do let (more, s) ← m.show1 ctx s o; showsIn ctx m fuel more s) s owed

/-- A part leaves itself once for each piece of which it was not seen which bytes it has; then elements; and an element a fact. -/
def shows (ctx : Ctx) (m : Listed) (owed : List Owed) (s : Sym) : V Sym := showsIn ctx m (s.mem.length + 3) owed s

/-- Peel all outer `.put` layers from a mutable byte-list `SVal`, returning `(base, putsNewestFirst)`. -/
def peelPuts : SVal → SVal × List (Row × Row)
  | .put base o v =>
    let (b, rest) := peelPuts base
    (b, (o, v) :: rest)
  | v => (v, [])

def mutArgPlainNeq (facts : Facts) : SVal → SVal → Bool
  | .lin r1, .lin r2 =>
    plain facts (Lin.sub r1 (Lin.add r2 (Lin.const 1))) ||
    plain facts (Lin.sub r2 (Lin.add r1 (Lin.const 1)))
  | .bool b1, .bool b2 => b1 != b2
  | .region k1, .region k2 => k1 != k2
  | .inRun w1, .inRun w2 => w1 != w2
  | _, _ => false

def mutArgsPlainNeq (facts : Facts) : List SVal → List SVal → Bool
  | a :: ra, b :: rb => mutArgPlainNeq facts a b || mutArgsPlainNeq facts ra rb
  | _, _ => false

mutual
/-- Prove two `SVal` call arguments denote the same mathematical value using `entail`. -/
def mutArgEq (facts : Facts) : SVal → SVal → V Unit
  | .lin r1, .lin r2 => do
    entail facts (Lin.sub r1 r2)
    entail facts (Lin.sub r2 r1)
  | .slice k1 o1 l1, .slice k2 o2 l2 | .inSlice k1 o1 l1, .inSlice k2 o2 l2 =>
    if k1 != k2 then refuse "mutable byte-list call arguments differ"
    else do
      entail facts (Lin.sub o1 o2); entail facts (Lin.sub o2 o1)
      entail facts (Lin.sub l1 l2); entail facts (Lin.sub l2 l1)
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2 =>
    if n1 == n2 && f1 == f2 then mutArgsEq facts a1 a2
    else refuse "mutable byte-list call arguments differ"
  | .put b1 o1 v1, .put b2 o2 v2 => do
    mutArgEq facts b1 b2
    entail facts (Lin.sub o1 o2); entail facts (Lin.sub o2 o1)
    entail facts (Lin.sub v1 v2); entail facts (Lin.sub v2 v1)
  | .items l1, .items l2 => mutArgsEq facts l1 l2
  | .made m1 a1 x1 b1 n1 e1, .made m2 a2 x2 b2 n2 e2 =>
    if m1 == m2 && x1 == x2 && b1 == b2 && n1 == n2 && e1 == e2 then mutArgsEq facts a1 a2
    else refuse "mutable byte-list call arguments differ"
  | a, b =>
    if a == b then pure () else refuse "mutable byte-list call arguments differ"

def mutArgsEq (facts : Facts) : List SVal → List SVal → V Unit
  | [], [] => pure ()
  | a :: ra, b :: rb => do
    mutArgEq facts a b
    mutArgsEq facts ra rb
  | _, _ => refuse "mutable byte-list call argument count differs"
end

/-- Does the expression come to a use of the definition `f`, through `let`, `if` and the definitions it uses? -/
def comesTo (ctx : Ctx) (f : String) (e : SExpr) : Bool := (reached SExpr.ends ctx.defs e.ends).any (·.name == f)

/-- The definitions that a value is made of. -/
def SVal.uses : SVal → List String
  | .mutCall _ f args => f :: (args.map SVal.uses).flatten
  | .put base _ _ => base.uses
  | _ => []

/-- The text of a definition through its `let`s to its last value. What each part gives is made a value by `arg`. -/
def throughLets (ctx : Ctx) (arg : Sym → SRes → V (SVal × Sym)) : List (String × SVal) → Sym → SExpr → V (SVal × Sym)
  | env, s, .letx x a rest => do
    let (r, s) ← seval ctx env s a
    let (v, s) ← arg s r
    throughLets ctx arg ((x, v) :: env) s rest
  | env, s, e => do
    let (r, s) ← seval ctx env s e
    arg s r

/-- A value inside the text of a promise on an array that holds `actBase`: a use of a definition is the part of `actBase` that it is, where it is one. Where
it is none, but its text comes to a definition that `actBase` is made of, the text is followed. -/
def evalMutArg (ctx : Ctx) (actBase : SVal) : Nat → Sym → SRes → V (SVal × Sym)
  | fuel + 1, s, .tail c hi =>
    match findAnyMutCallIn s.facts c.f c.args actBase with
    | some m => pure (m, s)
    | none =>
      match (findDef ctx.defs c.f).filter fun d => d.params.length == c.args.length && !d.usesItself && actBase.uses.any fun g => comesTo ctx g d.body with
      | some d => throughLets ctx (evalMutArg ctx actBase fuel) (d.params.zip c.args) s d.body
      | none => argumentV ctx (opener ctx DEEP) s (.tail c hi)
  | _, s, r => argumentV ctx (opener ctx DEEP) s r

/-- Evaluate an argument list for a mutable byte-list specification call. -/
def evalMutArgList (ctx : Ctx) (actBase : SVal) (env : List (String × SVal)) :
    Sym → SExpr → V (List SVal × Sym)
  | s, .nil => pure ([], s)
  | s, .cons a rest => do
    let (va, s1) ← seval ctx env s a
    let (v, s2) ← evalMutArg ctx actBase DEEP s1 va
    let (vs, s3) ← evalMutArgList ctx actBase env s2 rest
    pure (v :: vs, s3)
  | _, _ => refuse "what a definition is used with is no list of things"

/-- Mode for the shared lazy mutable byte-list evaluator `evalMut`:
- `spec actBase`: checks an `ensures` or place-arrival `mut` clause against `actBase`, unfolding
  definition calls lazily and matching `actBase` `.mutCall` by plain equality or `held`/`open`.
- `place allowCall`: constructs a deferred `.mutCall` at a generalized loop/join head or post-call
  (`allowCall := false` inside a `.withx` base so a nested call without a witness cannot hide out-of-range
  elements overwritten by outer puts). -/
inductive MutMode where
  | spec (actBase : SVal)
  | place (allowCall : Bool)

/-- What an expression is that is followed as one value: a value, or from here on a list by its text (with what the names in it stand for). -/
abbrev Followed := SVal ⊕ List (String × SVal) × SExpr

/-- An expression that gives `n` bytes, followed as one value: through `let`, `if` and the definitions it uses, until it is a value or a list. -/
def evalMut (ctx : Ctx) (n : Nat) : MutMode → Nat → List (String × SVal) → Sym → SExpr → V (Followed × Sym)
  | _, 0, _, _, _ => refuse "mutable byte-list expression exceeded expansion depth"
  | mode, fuel + 1, env, s, e =>
    match e with
    | .name _ | .slice .. => do
      let (v, s) ← seval ctx env s e
      match v with
      | .val v =>
        if mutValLen ctx v == some n then pure (.inl v, s)
        else refuse "a mutable byte-list expression expects a byte list of the run's length"
      | _ => refuse "a mutable byte-list expression expects a byte list"
    | .letx x rhs rest => do
      let (rv, s1) ← seval ctx env s rhs
      let (v, s2) ← match mode with
        | .spec actBase => evalMutArg ctx actBase DEEP s1 rv
        | .place _ => argumentV ctx (opener ctx DEEP) s1 rv
      evalMut ctx n mode fuel ((x, v) :: env) s2 rest
    | .ifx c a b => do
      let (cv, s1) ← seval ctx env s c
      match cv with
      | .val (.bool t) => evalMut ctx n mode fuel env s1 (if t then a else b)
      | .bit r => do
        let lt ← isBelow s1.facts r (Lin.const 1)
        evalMut ctx n mode fuel env s1 (if lt then b else a)
      | _ => refuse "a condition that is not true or false"
    | .withx a puts => do
      let baseMode := match mode with | .spec ab => .spec ab | .place _ => .place false
      let (base, s1) ← evalMut ctx n baseMode fuel env s a
      let (pv, s2) ← seval ctx env s1 puts
      match base, pv with
      | .inl base, .list ps => do
        let (mv', s2) ← applyPuts n base ps s2
        pure (.inl mv', s2)
      | .inr _, _ => refuse "places are replaced in what is a list in the end: say the list with the new things in it"
      | _, _ => refuse "a list with places replaced expects index-value pairs"
    | .call f args =>
      if f == "len" || own.contains f then pure (.inr (env, e), s)
      else match mode with
      | .place false =>
        refuse "a place says that an array holds what a definition gives, with places replaced: a definition has to give all of it"
      | .place true =>
        match findDef ctx.defs f with
        | some d => do
          let (av, s1) ← seval ctx env s args
          match av with
          | .list vs =>
            if d.params.length != vs.length then refuse s!"{f} takes another number of things"
            else pure (.inl (((sameArray d vs).filter fun v => mutValLen ctx v == some n).getD (.mutCall n f vs)), s1)
          | _ => refuse "a definition used with what is no list of things"
        | none => refuse s!"no definition {f}"
      | .spec actBase =>
        match findDef ctx.defs f with
        | some d => do
          let (vs, s1) ← evalMutArgList ctx actBase env s args
          if d.params.length != vs.length then refuse s!"{f} takes another number of things"
          else
            match actBase with
            | .mutCall n' f' vs' =>
              if n' == n && f' == f && vs'.length == vs.length then
                if mutArgsPlainEq s1.facts vs' vs then pure (.inl actBase, s1)
                else if mutArgsPlainNeq s1.facts vs' vs then
                  evalMut ctx n (.spec actBase) fuel (d.params.zip vs) s1 d.body
                else do
                  match ← pop with
                  | some (.tag tnm 0) =>
                    if tnm == "held" then do
                      mutArgsEq s1.facts vs' vs
                      pure (.inl actBase, s1)
                    else if tnm == "open" then
                      evalMut ctx n (.spec actBase) fuel (d.params.zip vs) s1 d.body
                    else refuse "expected `held` or `open` for a mutable byte-list call"
                  | some _ => refuse "expected `held` or `open` for a mutable byte-list call"
                  | none => fun _ => .error "need mut_match\n"
              else
                evalMut ctx n (.spec actBase) fuel (d.params.zip vs) s1 d.body
            | _ =>
              evalMut ctx n (.spec actBase) fuel (d.params.zip vs) s1 d.body
        | none => refuse s!"no definition {f}"
    | _ => pure (.inr (env, e), s)

/-- Fast linear check when actual and spec `.put` histories have the same length and matching offsets newest-first. -/
def mutLinearMatch (facts : Facts) : List (Row × Row) → List (Row × Row) → Bool
  | [], [] => true
  | (o1, _) :: r1, (o2, _) :: r2 =>
    plain facts (Lin.sub o1 o2) && plain facts (Lin.sub o2 o1) && mutLinearMatch facts r1 r2
  | _, _ => false

def entailPutPairs (facts : Facts) : List (Row × Row) → List (Row × Row) → V Unit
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
      let (v1, s1) ← readByte ctx (opener ctx DEEP) sCur mv1 p
      let (v2, s2) ← readByte ctx (opener ctx DEEP) s1 mv2 p
      entail s2.facts (Lin.sub v1 v2)
      entail s2.facts (Lin.sub v2 v1)
      pure s2) s touched

/-- Maximum expression-AST nesting depth (`let`/`if`/`with`/unfold) for `evalMut`. Matches `verify2-rs` (`200`). -/
def MUT_FUEL : Nat := 200

/-- Put the lowest `n` bytes of `x` into `base` from `o` on, the lowest first. -/
def Sym.putBytes (s : Sym) (base : SVal) (o x : Row) : Nat → SVal × Sym
  | 0 => (base, s)
  | n + 1 =>
    let (q, r, s) := symDivByte s x
    let v := SVal.put base o r
    if n = 0 then (v, s) else s.putBytes v (Lin.add o (Lin.const 1)) q n

/-- Like `valueAt`, and puts wide numbers (`2`, `4`, `8` bytes) into the value byte by byte. -/
def valueAtBytes (ctx : Ctx) (s : Sym) (a : Area) (lo : Row) (n : Nat) (one : Bool) : List Piece → Option (SVal × Bool × Sym)
  | [] => none
  | p :: older =>
    let hi := Lin.add lo (Lin.const (n : Int))
    if p.area != a || p.apart s.facts lo hi then valueAtBytes ctx s a lo n one older
    else if p.lo == lo && Lin.isConst p.len == some (n : Int) then
      (p.wholeVal ctx s.facts lo n one).map (·, p.quiet, s)
    else match p.numIn s.facts lo hi, valueAtBytes ctx s a lo n one older with
      | some (r, k), some (base, q, s) =>
        let (v, s) := s.putBytes base (Lin.sub p.lo lo) r k
        some (v, p.quiet && q, s)
      | _, _ => none

/-- Is it, by its text, an array with some places replaced? -/
def SExpr.isReplaced : SExpr → Bool
  | .withx _ _ => true
  | .letx _ _ rest => rest.isReplaced
  | _ => false

/-- An array that is known as what a definition gives, to be compared with `e`: where the definition replaces some places of an array and `e` does not come
to it, it is that array with these places replaced. -/
def opened (ctx : Ctx) (n : Nat) (s : Sym) (whole : SVal) (e : SExpr) : V (SVal × Sym) :=
  match whole with
  | .mutCall _ f vs =>
    match (findDef ctx.defs f).filter fun d => d.body.isReplaced && !comesTo ctx f e with
    | some d => do
      match ← evalMut ctx n (.place true) MUT_FUEL (d.params.zip vs) s d.body with
      | (.inl v, s) => pure (v, s)
      | (.inr _, s) => pure (whole, s)
    | none => pure (whole, s)
  | _ => pure (whole, s)

/-- What an array holds at `a` from `o` for `n` bytes is the value that `e` is; or `e` is a list in the end: this is left to be shown, thing by thing, without splitting stored numbers into bytes. -/
def sameAt (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (a : Area) (o : Int) (n : Nat) (e : SExpr) : V (Option (Bool × Option (List (String × SVal) × SExpr)) × Sym) :=
  match baseAt ctx s a (Lin.const o) n false s.mem with
  | none => pure (none, s)
  | some whole => do
    let (base, s) ← opened ctx n s whole e
    match ← evalMut ctx n (.spec (peelPuts base).1) MUT_FUEL env s e with
    | (.inr l, s) => pure (some (true, some l), s)
    | (.inl w, s) =>
      match valueAtBytes ctx s a (Lin.const o) n false s.mem with
      | some (v, known, s) => do pure (some (known, none), ← mutEq ctx s (if v = whole then base else v) w)
      | none => pure (none, s)

/-- Is what an output holds known as what a definition gives that the text comes to? -/
def standsAs (ctx : Ctx) (s : Sym) (w n : Nat) (e : SExpr) : Bool :=
  match baseAt ctx s (.out w) (Lin.const 0) n false s.mem with
  | some (.mutCall _ f _) => comesTo ctx f e
  | _ => false

/-- `[e for x in lo..hi]`, or the bytes of such a list: how many of them each element has, and the parts of the list. -/
def SExpr.each? : SExpr → Option (Nat × SExpr × String × SExpr × SExpr)
  | .each b x first last => some (1, b, x, first, last)
  | .call f args => match givenOf 1 f args with
    | some (of, .each b x first last) => some (of, b, x, first, last)
    | _ => none
  | _ => none

/-- `ensures a[lo..hi] == [e for x in lo..hi]`, where the length of the array is given with it: element `x` stands at place `x`. All is counted in bytes. -/
def ensureGiven (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) (w : Nat) (len : Row) : V (Option (Listed × List Owed) × Sym) :=
  match e.value.each? with
  | some (of, b, x, first, last) => do
    let num (e : SExpr) (s : Sym) : V (Row × Sym) := do
      let (v, s) ← seval ctx env s e
      numberV ctx (opener ctx DEEP) s v
    let (lo, s) ← num e.lo s
    let (hi, s) ← num e.hi s
    let (first, s) ← num first s
    let (last, s) ← num last s
    let (first, last) := (Lin.scale of first, Lin.scale of last)
    each (entail s.facts) ([Lin.sub first lo, Lin.sub lo first, Lin.sub last hi, Lin.sub hi last].filter fun r => Lin.isConst r != some 0)
    each (entail s.facts) ([lo, Lin.sub hi lo, Lin.sub len hi].filter fun r => !(Lin.isConst r).any (0 ≤ ·))
    pure (some ((⟨.out w, 0, ⟨env, x, b, ANY / of, of⟩, hasSeqHeld s.spec⟩ : Listed), [Owed.part lo hi]), s)
  | none => refuse "an `ensures`: of an array whose length is given with it, each element has to be said by its number, `[E for i in lo..hi]`"

/-- One `ensures` of what a run given to write holds. Of a list made thing by thing: what is to be shown. Any other is one value, and is compared at once
where what all of the array holds is known as one too. -/
def ensureStart (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) : V (Option (Listed × List Owed) × Sym) :=
  match findOutNamed e.run ctx.contract.outs 0 with
  | none => refuse "an `ensures` of what is no run given to write"
  | some (w, len@(.reg ..)) => ensureGiven ctx env s e w len.row
  | some (w, .const n) =>
    let stands := standsAs ctx s w n e.value
    let one := (stands || !isEach ctx e.value) && e.lo == .num 0 && e.hi == .num (n : Int)
    let list (names : List (String × SVal)) (x : SExpr) (s : Sym) := do
      let (l, _, s) ← eachOf ctx NO_LIST LIST 1 names s x
      let (o, s) ← evalEnsureBounds ctx env s e (l.n * l.eb)
      if n < o + l.n * l.eb then refuse "an `ensures`: list longer than the run"
      else pure (some ((⟨.out w, o, l, hasSeqHeld s.spec⟩ : Listed), [Owed.part (Lin.const o) (Lin.const (o + l.n * l.eb : Nat))]), s)
    if one then do
      match ← sameAt ctx env s (.out w) 0 n e.value with
      | (some (_, none), s) => pure (none, s)
      | (some (_, some (names, x)), s) => list names x s
      | (none, s) =>
        list env e.value s
    else list env e.value s

/-! ## The specification, on words

What an `ensures` of a whole run of words says is worked out on the terms of the table, and only looked up
there: the function has made every term the specification's words are, or the function is refused. So
nothing is added to the state here, and no line of the proof is read. -/

/-- A value of the specification where a word is terms. -/
inductive WVal where
  | int (n : Int)                 -- a number the specification's text gives
  | bool (b : Bool)
  | num (r : Row)                 -- a number the verifier holds as a row
  | word (w : WordSum)            -- a word
  | counter (r : Row)             -- the counter of a number that is no less than zero
  | list (l : List WVal)
  | run (r n : Nat)               -- the `n` bytes at the address register `r` held at entry, as they were at entry
  | part (r off n : Nat)          -- `n` of those bytes, from place `off` on
  | pbyte (r off : Nat)           -- one byte of run `r`, at byte offset `off`, as it was at entry
  | aword                         -- a word that is not followed: nothing is known of it but that it is one
  | pword (r k : Nat)             -- word `k` of run `r`, as it was at entry, where it is no term and no number yet
  | region (r l : Nat)            -- the bytes at the address register `r` held at entry, as many as register `l` held then, as they were at entry
  | span (r : Nat) (off len : Row)    -- `len` of the bytes at the address register `r` held at entry, from place `off` on, as they were at entry (place and length are rows)
  | wbytes (l : List WVal)        -- the bytes of these words, four a word, the lowest first
  | other                         -- a thing that is not followed here
  deriving Inhabited

/-- The bytes of the words of these terms. -/
def WVal.ofIds (ids : List Nat) : WVal := .wbytes (ids.map fun i => .word (.one i))

/-- The term a word is: the one term, or the sum, which must be in the table. (`look`: where a term is in
the table, if it is there. Here and below the table is only looked up in, through this.) -/
def idOfTerms (look : Tab) : List (Nat × Nat) → Option Nat
  | [] => look (.atom (Lin.const 0))
  | [(a, 1)] => some a
  | xs => look (.add xs)

/-- The term of a sum, where it is in the table: found as `wSum` makes it. -/
def wordId (look : Tab) (w : WordSum) : Option Nat :=
  let go :=
    let ⟨ts, r⟩ := w.flat look
    if r == Lin.const 0 then idOfTerms look ts
    else (look (.atom r)).bind fun i => idOfTerms look (mergeAdd [(i, 1)] ts)
  match w.ts with
  | [(a, 1)] => if w.row == Lin.const 0 then some a else go
  | _ => go

/-- A row with the remainder by `m` of its number of the table in that number's place: the row is this and a multiple of `m`. -/
def Lin.rest (x : Row) (m : Int) : Row := ⟨x.coeff, x.constant % m⟩

/-- A row seen at once to lie from 0 to `m - 1`. -/
def within (facts : Facts) (y : Row) (m : Int) : Bool := plain facts y && plain facts (Lin.sub (Lin.const (m - 1)) y)

/-- The remainder by a number above zero, where it is known without a new unknown (as `symLow` has it). -/
def lowOf (s : Sym) (x : Row) (m : Int) : Option Row :=
  if x.coeff.all (fun c => c % m == 0) then some (Lin.const (x.constant % m))
  else if knownNonneg s x && plain s.facts (Lin.sub (Lin.const (m - 1)) x) then some x     -- (a number seen at once to be below the divisor is its own remainder)
  else if m == W32i && isWord32Row s x then some x
  else
    match symSplit s.facts s.known x m with
    | some (_, rem) => some rem
    | none =>
      let w := wrapBy x m
      match divided s w.2.1 w.2.2 with
      | some q => some (Lin.scale w.1 (Lin.var (q + 1)))
      | none =>
        -- a multiple of the divisor and a number seen at once to lie from 0 to below the divisor: that number
        if within s.facts (Lin.rest x m) m then some (Lin.rest x m)
        else if knownBelow s x m then some x
        else none

/-- The quotient by a number above zero, where it is known without a new unknown: the unknown the state
knows as that quotient; or, of a multiple of the divisor and a number seen at once to lie from 0 to below
the divisor, the multiple's quotient. -/
def quotOf (s : Sym) (x : Row) (m : Int) : Option Row :=
  match symSplit s.facts s.known x m with
  | some (q, _) => some q
  | none =>
    match divided s x m with
    | some q => some (Lin.var q)
    | none => if within s.facts (Lin.rest x m) m then some (Lin.const (x.constant / m)) else none

/-- The quotient by 2^32, where it is known without a new unknown (as the halves of a register are found). -/
def highOf (s : Sym) (r : Row) : Option Row :=
  if Lin.high r == Lin.const 0 && (Lin.isConst r).isNone then
    (divided s r W32i).map Lin.var <|> quotOf s r W32i
  else if isWord32Row s (Lin.word r) then some (Lin.high r)
  else (divided s r W32i).map Lin.var <|> quotOf s r W32i

/-- Seen at once, a fact being taken more than once: a number not below zero; or so many times a fact (no
fewer than none) and such a number. -/
def plainTimes (facts : Facts) (g : Row) : Bool :=
  plain facts g ||
    -- (the number's own last multiple is looked for once, and no fact is gone through where `|b| ≤ 1`)
    match g.coeff.getLast? with
    | none => false
    | some b => decide (1 < b.natAbs) && facts.list.any fun f =>
      match f.coeff.getLast? with
      | some a =>
        a != 0 && b % a == 0 && decide (0 ≤ b / a) &&
          (match Lin.lessTimes g (b / a) f with
           | some k => decide (0 ≤ k)
           | none => false)
      | none => false

/-- Two rows are one number: the same row, or each seen at once to be no less than the other. -/
def sameRow (facts : Facts) (a b : Row) : Bool := a == b || (plainTimes facts (Lin.sub a b) && plainTimes facts (Lin.sub b a))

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
    else match knownBin .or r (Lin.const m) s.known with
      | some v => some (.num (Lin.var v))
      | none =>
        if 0 ≤ m ∧ knownNonneg s r = true ∧
            ((disjointOr s.facts s.known r (Lin.const m)).isSome ||
             (disjointOr s.facts s.known (Lin.const m) r).isSome) then
          some (.num (Lin.add r (Lin.const m)))
        else none
  else if op == "&" then
    if m = 0 ∧ knownNonneg s r = true then some (.num (Lin.const 0))
    else match knownBin .and r (Lin.const m) s.known with
      | some v => some (.num (Lin.var v))
      | none =>
        match maskSpan m with
        | some (0, w) => if knownNonneg s r = true then (lowOf s r ((2 : Int) ^ w)).map .num else none
        | _ => none
  else if op == "^" then
    if m = 0 ∧ knownNonneg s r = true then some (.num r)
    else (knownBinEq .xor s.facts r (Lin.const m) s.known).map fun v => .num (Lin.var v)
  else none

/-- A defined word may have no term in the code. Keep its position, but
    never use it to justify an operation, a call argument or an output. -/
def wordValue : Option Nat → WVal
  | some i => .word (.one i)
  | none => .aword

/-- Is row `r` known nonnegative under the word evaluator's plain facts? -/
def wNonneg (s : Sym) (r : Row) : Bool :=
  plain s.facts r || (plain s.facts (Lin.word r) && plain s.facts (Lin.high r)) || partsNonneg s.facts s.known r

/-- Coerce any nonnegative `WVal` to a 32-bit `WordSum` (taking `mod 2^32`). -/
def toWordMod (s : Sym) : WVal → Option WordSum
  | .word w => some w
  | .int n => if 0 ≤ n then some ⟨[], Lin.const n⟩ else none
  | .num r => if wNonneg s r then some (rowTerms s.known s.tab r) else none
  | .counter r => some (rowTerms s.known s.tab r)
  | _ => none

/-- Coerce a `WVal` already known to lie in `0 .. 2^32 - 1` to its exact `WordSum`. -/
def toWordExact (s : Sym) : WVal → Option WordSum
  | .word w => some w
  | .int n => if 0 ≤ n ∧ n < W32i then some ⟨[], Lin.const n⟩ else none
  | .num r =>
    if wNonneg s r && (isWord32Row s r || plain s.facts (Lin.sub (Lin.const (W32i - 1)) r)) then
      some (rowTerms s.known s.tab r)
    else none
  | _ => none

/-- Recover the underlying row of a `.word` or `.counter` when it is an exact atom/64-bit row. -/
def wordAsNum (look : Tab) (s : Sym) : WVal → Option WVal
  | .word xs =>
    match (wordId look xs).bind fun i => s.tab.arr[i]? with
    | some (.atom r) => if isWord32Row s r then some (.num r) else none
    | _ => none
  | .counter r => if plain s.facts (Lin.sub (Lin.const top) r) then some (.num r) else none
  | v => some v

/-- The word that a row is, as a term, where that is in the table: found as `wAtomK` makes it. -/
def atomId (look : Tab) (s : Sym) (r : Row) : Option Nat := wordId look (rowTerms s.known s.tab r)

/-- The high word of a counter that is a number and a number of the text more (`t + 5`), as code works it
out from the two words of the first number: the low words summed wrap exactly where the sum comes out below
the low word it was made from, and there the high word is one more. So it is the high word of the first
number, or that and one, by whether the one low word is below the other. Every term must be in the table. -/
def hiPlus (look : Tab) (s : Sym) (r : Row) : Option Nat :=
  if 0 < r.constant ∧ r.constant < W32i ∧ knownNonneg s ⟨r.coeff, 0⟩ = true then
    match atomId look s r, atomId look s ⟨r.coeff, 0⟩,
          (highOf s ⟨r.coeff, 0⟩).bind (atomId look s), look (.atom (Lin.word (Lin.const 1))) with
    | some a, some l, some h, some one =>
      (look (.bin .ult a l)).bind fun m =>
        (wordId look (.add s.tab (.one h) (.one one))).bind fun h1 => look (.sel m h1 h)
    | _, _, _, _ => none
  else none

/-- The high word of the counter `r`, as a term. -/
def highWord (look : Tab) (s : Sym) (r : Row) : Option Nat :=
  match (highOf s r).bind (atomId look s) with
  | some i => some i
  | none => hiPlus look s r

/-- Coerce any nonnegative `WVal` to a counter (taking `mod 2^64`). -/
def toCounter (look : Tab) (s : Sym) : WVal → Option Row
  | .counter r => some r
  | .int n => if 0 ≤ n then some (Lin.const n) else none
  | .num r => if wNonneg s r then some r else none
  | .word xs => match wordAsNum look s (.word xs) with
    | some (.num r) => some r
    | _ => none
  | _ => none

/-- The quotient of a number by `m`, where it is known; or, by 2^32 of a number below 2^64, its high word. -/
def wquot (look : Tab) (s : Sym) (r : Row) (m : Int) : Option WVal :=
  match quotOf s r m with
  | some q => some (.num q)
  | none => if m == W32i && wNonneg s r && plain s.facts (Lin.sub (Lin.const top) r) then (hiPlus look s r).map fun i => .word (.one i) else none

def WVal.isCounter : WVal → Bool
  | .counter _ => true
  | _ => false

/-- Is it the number `n`? -/
def WVal.isInt (n : Int) : WVal → Bool
  | .int m => m == n
  | _ => false

def wbin (look : Tab) (s : Sym) (op : String) (va vb : WVal) : Option WVal :=
  if op == "+32" then
    match toWordMod s va, toWordMod s vb with
    | some x, some y => some (.word (.add s.tab x y))
    | _, _ => none
  else if op == "-32" then
    match toWordMod s va, vb with
    | some x, .int k => if 0 ≤ k then some (.word (.add s.tab x ⟨[], Lin.const ((-(k : Int)) % W32i)⟩)) else none
    | some x, _ => (toWordMod s vb).map fun y => .word (.add s.tab x (.scale s.tab (W32 - 1) y))
    | none, _ => none
  else if op == "*32" then
    match va, vb with
    | .int n, _ => if 0 ≤ n then (toWordMod s vb).map fun x => .word (.scale s.tab (n.toNat % W32) x) else none
    | _, .int n => if 0 ≤ n then (toWordMod s va).map fun x => .word (.scale s.tab (n.toNat % W32) x) else none
    | _, _ =>
      match toWordMod s va, toWordMod s vb with
      | some x, some y => some (wordValue (do let a ← wordId look x; let b ← wordId look y; look (.bin .mul (min a b) (max a b))))
      | _, _ => none
  else if op == ">>>32" then
    match toWordExact s va, vb with
    | some x, .int n =>
      if 0 ≤ n ∧ n ≤ 32 then
        some (if n = 0 ∨ n = 32 then .word x else wordValue ((wordId look x).bind fun a => look (.shift .rotr a n.toNat)))
      else none
    | _, _ => none
  else if op == ">>32" then
    match toWordExact s va, vb with
    | some x, .int n =>
      if 0 ≤ n ∧ n < 32 then some (wordValue ((wordId look x).bind fun a => look (.shift .shr a n.toNat))) else none
    | _, _ => none
  else if op == "+64" then
    match va, vb with
    | .int a, .int b => if 0 ≤ a ∧ 0 ≤ b then some (.int ((a.toNat + b.toNat) % M64 : Nat)) else none
    | .counter r, .int n => if 0 ≤ n then some (.counter (if n = 0 then r else Lin.add r (Lin.const n))) else none
    | .num r, .int n => if 0 ≤ n ∧ wNonneg s r then some (.counter (if n = 0 then r else Lin.add r (Lin.const n))) else none
    | _, _ => none
  else if op == "%" && vb.isInt W32i then (toWordMod s va).map .word
  else if op == "%" && vb.isInt M64 then (toCounter look s va).map .counter
  else if op == "/" && vb.isInt W32i && va.isCounter then
    ((toCounter look s va).bind (highWord look s)).map fun i => .word (.one i)
  else if (op == "^" || op == "&" || op == "|") && (match va, vb with | .word _, _ | _, .word _ => true | _, _ => false) then
    match toWordExact s va, toWordExact s vb with
    | some x, some y =>
      if op == "^" then some (wordValue (do let a ← wordId look x; let b ← wordId look y; look (.bin .xor (min a b) (max a b))))
      else if op == "&" then some (wordValue (do let a ← wordId look x; let b ← wordId look y; look (.bin .band (min a b) (max a b))))
      else some (match (do let a ← wordId look x; let b ← wordId look y; look (.bin .band (min a b) (max a b))) with
        | some c => .word (.add s.tab (.add s.tab x y) (.scale s.tab (W32 - 1) (.one c)))
        | none => .aword)
    | _, _ => none
  else
    match wordAsNum look s va, wordAsNum look s vb with
    | some (.int a), some (.int b) =>
      match binop op (.int a) (.int b) with
      | some (.int n) => some (.int n)
      | some (.bool c) => some (.bool c)
      | _ => none
    | some (.num r), some (.int m) =>
      if op == "*" ∧ 0 ≤ m then some (.num (Lin.scale m r))
      else if op == "%" then (if 0 < m then (lowOf s r m).map .num else none)
      else if op == "/" then (if 0 < m then wquot look s r m else none)
      else if op == "|" || op == "&" || op == "^" then wbinBitNumInt s op r m
      else wnum s op r (Lin.const m)
    | some (.int m), some (.num r) =>
      if op == "*" ∧ 0 ≤ m then some (.num (Lin.scale m r))
      else if op == "|" || op == "&" || op == "^" then wbinBitNumInt s op r m
      else wnum s op (Lin.const m) r
    | some (.num x), some (.num y) =>
      if op == "|" then
        if x == y && knownNonneg s x then some (.num x)
        else (knownBin .or x y s.known).map fun v => .num (Lin.var v)
      else if op == "&" then
        if x == y && knownNonneg s x then some (.num x)
        else (knownBin .and x y s.known).map fun v => .num (Lin.var v)
      else if op == "^" then
        if x == y && knownNonneg s x then some (.num (Lin.const 0))
        else (knownBinEq .xor s.facts x y s.known).map fun v => .num (Lin.var v)
      else wnum s op x y
    | _, _ => none

/-- The unknown the state has for the `w`-byte span at `r + off`, where it has one. -/
def spanVar (ctx : Ctx) (s : Sym) (r off w : Nat) : Option Nat :=
  (s.spans.find? fun (_, src, o, w') =>
    w' == w && o == Lin.const off &&
    match src with
    | .region j => (ctx.contract.regions[j]?.map Prod.fst) == some r
    | .inRun w => (ctx.contract.outs[w]?.map (·.2.1)) == some r
    | _ => false).map Prod.fst

/-- The unknown the state has for the byte at `r + off`, where it has one. -/
def byteVar (ctx : Ctx) (s : Sym) (r off : Nat) : Option Nat := spanVar ctx s r off 1

/-- Find word `k` of the array whose address was in `r` in the term table: as `Node.input r k` (four bytes or more
were read there as words), as a half of eight bytes that were read as a number (`Known.load`) at `4 * k` or at
`4 * (k - 1)`, as a 4-byte span at `4 * k`, or as four bytes read from a byte region at `4 * k .. 4 * k + 3`. -/
def inputWordId (ctx : Ctx) (look : Tab) (s : Sym) (r k : Nat) : Option Nat :=
  match look (.input r k) with
  | some i => some i
  | none =>
    let eight (o : Nat) := spanVar ctx s r o 8
    match (eight (4 * k)).bind (fun v => atomId look s (Lin.var v)) with
    | some i => some i
    | none =>
      match (if 0 < k then
          (eight (4 * (k - 1))).bind fun v =>
            (highOf s (Lin.var v)).bind (atomId look s)
        else none) with
      | some i => some i
      | none =>
        match (spanVar ctx s r (4 * k) 4).bind (fun v => atomId look s (Lin.var v)) with
        | some i => some i
        | none =>
          match byteVar ctx s r (4 * k), byteVar ctx s r (4 * k + 1),
                byteVar ctx s r (4 * k + 2), byteVar ctx s r (4 * k + 3) with
          | some b0, some b1, some b2, some b3 =>
            let row := Lin.add (Lin.var b0) (Lin.scale 256 (Lin.add (Lin.var b1)
              (Lin.scale 256 (Lin.add (Lin.var b2) (Lin.scale 256 (Lin.var b3))))))
            atomId look s row
          | _, _, _, _ => none

/-- That word as a value: the term; or the number it was read as, where that is no term yet. -/
def entryWordValue (ctx : Ctx) (look : Tab) (s : Sym) (r k : Nat) : WVal :=
  match inputWordId ctx look s r k with
  | some i => .word (.one i)
  | none => match spanVar ctx s r (4 * k) 4 with
    | some v => .num (Lin.var v)
    | none => .pword r k

/-- Keep the positions of all words. A word that the code did not load
    can be passed over, but supplies no term to an operation or output. -/
def inputWords (ctx : Ctx) (look : Tab) (s : Sym) (r count k : Nat) : List WVal :=
  (List.range' k count).map fun pos => entryWordValue ctx look s r pos

/-- The terms of a list of 32-bit words (a sum must be in the table). -/
def wordIds (look : Tab) (s : Sym) : List WVal → Option (List Nat)
  | [] => some []
  | v :: rest =>
    match (toWordExact s v).bind (wordId look), wordIds look s rest with
    | some i, some is => some (i :: is)
    | _, _ => none

/-- The four bytes from the place `k` on of an array, as a word. -/
def wordOf (ctx : Ctx) (look : Tab) (s : Sym) (k : Int) : WVal → Option WVal
  | .run r n => if 0 ≤ k ∧ k % 4 = 0 ∧ k + 4 ≤ n then some (entryWordValue ctx look s r (k.toNat / 4)) else none
  | .part r off n => if 0 ≤ k ∧ (off + k) % 4 = 0 ∧ k + 4 ≤ n then some (entryWordValue ctx look s r ((off + k.toNat) / 4)) else none
  | .region r l =>
    if 0 ≤ k ∧ k % 4 = 0 ∧ plain s.facts (Lin.sub (Lin.var l) (Lin.const (k + 4))) = true then some (entryWordValue ctx look s r (k.toNat / 4)) else none
  | .span r off len => (Lin.isConst off).bind fun o =>
    if 0 ≤ o ∧ 0 ≤ k ∧ (o + k) % 4 = 0 ∧ plain s.facts (Lin.sub len (Lin.const (k + 4))) = true then some (entryWordValue ctx look s r ((o + k).toNat / 4)) else none
  | .wbytes l => if 0 ≤ k ∧ k % 4 = 0 then l[k.toNat / 4]? else none
  | _ => none

/-- Is this a word, or a word that is not followed? -/
def WVal.isWord (s : Sym) : WVal → Bool
  | .aword | .pword _ _ => true
  | v => (toWordExact s v).isSome

/-- The language's own names (`builtin` of the account), on words. -/
def wown (ctx : Ctx) (look : Tab) (s : Sym) (f : String) : List WVal → Option WVal
  | [.int 4, .list l] => if f == "le_bytes" && l.all (·.isWord s) then some (.wbytes l) else none
  | [v, .int k] => if f == ".u32" then wordOf ctx look s k v else none
  | _ => none

/-- The words that an array of whole words is. -/
def WVal.toWords (ctx : Ctx) (look : Tab) (s : Sym) : WVal → Option (List WVal)
  | .run r n => if n % 4 = 0 then some (inputWords ctx look s r (n / 4) 0) else none
  | .part r off n => if off % 4 = 0 ∧ n % 4 = 0 then some (inputWords ctx look s r (n / 4) (off / 4)) else none
  | .wbytes l => some l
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

def wputAll : List WVal → List WVal → Option (List WVal)
  | l, [] => some l
  | l, .int i :: x :: rest => if 0 ≤ i ∧ i.toNat < l.length then wputAll (l.set i.toNat x) rest else none
  | _, _ => none

/-- The words with some of them replaced. -/
def wputWords (isW : WVal → Bool) (ev : SExpr → Option WVal) : List WVal → SExpr → Option (List WVal)
  | l, .nil => some l
  | l, .cons (.call ".u32" (.cons k .nil)) (.cons v rest) =>
    match ev k, ev v with
    | some (.int k), some v => if 0 ≤ k ∧ k % 4 = 0 ∧ k.toNat / 4 < l.length ∧ isW v then wputWords isW ev (l.set (k.toNat / 4) v) rest else none
    | _, _ => none
  | _, _ => none

/-- Canonical key for a 32-bit `WordSum`: collapses pure-row / constant / single-atom-32-bit sums to `Key.num`,
keeping non-atom word-DAG terms (`input`, `bin`, `shift`, multi-term sums) as `Key.word`. -/
def flatWordKey (look : Tab) (s : Sym) (w : WordSum) : Key :=
  let w' := w.flat look
  match w'.ts with
  | [] =>
    match Lin.isConst w'.row with
    | some c => .num (Lin.const (c % W32i))
    | none => if isWord32Row s w'.row then .num w'.row else .word w'
  | [(i, 1)] =>
    if w'.row == Lin.const 0 then
      match s.tab.arr[i]? with
      | some (.atom r) => if isWord32Row s r then .num r else .word w'
      | _ => .word w'
    else .word w'
  | _ => .word w'

/-- A thing a definition is used with, as a key: a number, a counter, or a list of words by their terms.
(Two things of one key are one value.) -/
def flatKey (look : Tab) (s : Sym) : WVal → Option Key
  | .int n => some (.num (Lin.const n))
  | .num r => some (.num r)
  | .counter r =>
    match lowOf s r M64 with
    | some r' => some (.num r')
    | none => some (.counter r)
  | .word w => some (flatWordKey look s w)
  | .list l => (wordIds look s l).map .words
  | .wbytes l => (wordIds look s l).map .wbytes
  | .span r off len => some (.span r off len)
  | .region r l => some (.span r (Lin.const 0) (Lin.var l))      -- (a whole run of bytes is the part of it from 0 on, as long as it is)
  | .run r n => some (.span r (Lin.const 0) (Lin.const n))
  | .part r off n => some (.span r (Lin.const off) (Lin.const n))
  | _ => none

def flatKeys (look : Tab) (s : Sym) : List WVal → Option (List Key)
  | [] => some []
  | v :: rest =>
    match flatKey look s v, flatKeys look s rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- A key speaks only of unknowns in use (`n` of them) and of terms of the table (`t` of them). -/
def Key.ok (n t : Nat) : Key → Bool
  | .num r => decide (r.coeff.length ≤ n)
  | .counter r => decide (r.coeff.length ≤ n)
  | .word w => w.ts.all (·.1 < t) && decide (w.row.coeff.length ≤ n)
  | .words ids => ids.all (· < t)
  | .wbytes ids => ids.all (· < t)
  | .span _ off len => decide (off.coeff.length ≤ n) && decide (len.coeff.length ≤ n)

/-- Two keys are one thing: the same key; or two numbers, or the counters of two numbers, that the facts
say at once are one number; or a 32-bit row and a flattened word term with the same term sum. -/
def sameKey (ctx : Ctx) (look : Tab) (s : Sym) : Key → Key → Bool
  | .wbytes ids, .span r a l | .span r a l, .wbytes ids =>
    match Lin.isConst a, Lin.isConst l with
    | some a, some l => decide (0 ≤ a) && a % 4 == 0 && l == 4 * (ids.length : Int) && ids.zipIdx.all fun (i, k) => inputWordId ctx look s r (a.toNat / 4 + k) == some i
    | _, _ => false
  | .num a, .num b => sameRow s.facts a b
  | .counter a, .counter b => sameRow s.facts a b
  | .word a, .word b => a.ts == b.ts && sameRow s.facts a.row b.row
  | .num r, .word w | .word w, .num r =>
    isWord32Row s r &&
    let rw := (rowTerms s.known s.tab r).flat look
    rw.ts == w.ts && sameRow s.facts rw.row w.row
  | .span r a l, .span r' a' l' => decide (r = r') && sameRow s.facts a a' && sameRow s.facts l l'
  | a, b => a == b

def sameKeys (ctx : Ctx) (look : Tab) (s : Sym) : List Key → List Key → Bool
  | [], [] => true
  | a :: as, b :: bs => sameKey ctx look s a b && sameKeys ctx look s as bs
  | _, _ => false

/-- The words whose bytes the state knows the definition `f` to give of these things. -/
def heldVal (ctx : Ctx) (look : Tab) (s : Sym) (f : String) (keys : List Key) : List Known → Option (List Nat)
  | [] => none
  | .held f' keys' ids :: more => if f' = f ∧ sameKeys ctx look s keys' keys = true then some ids else heldVal ctx look s f keys more
  | _ :: more => heldVal ctx look s f keys more

/-- Whether the state knows the words, or the bytes, of a use of the definition `f`. (Asked before the look
above, which first works out what the use is given: the kernels' states know nothing of any definition, and
their specification uses definitions in every round of every lane's compression. Where this says no, the
look would find nothing.) -/
def knowsOf (f : String) : List Known → Bool
  | [] => false
  | .held f' _ _ :: more => f' == f || knowsOf f more
  | _ :: more => knowsOf f more

/-- A byte of a run as a number: the unknown the state has for it, where it has one. -/
def byteNum (ctx : Ctx) (s : Sym) : WVal → WVal
  | .pbyte r off =>
    match byteVar ctx s r off with
    | some v => .num (Lin.var v)
    | none => .pbyte r off
  | .pword _ _ => .aword
  | w => w

/-- The unknown the state has for the byte at `r + off`, where it has one. -/
def byteNumAt (ctx : Ctx) (s : Sym) (r : Nat) (off : Row) : Option WVal :=
  match s.spans.find? fun (_, src, o, w) =>
    w == 1 && sameRow s.facts o off &&
    match src with
    | .region j => (ctx.contract.regions[j]?.map Prod.fst) == some r
    | _ => false with
  | some (v, _, _, _) => some (.num (Lin.var v))
  | none => none

/-- The value of an expression on words (as `evalSpec` of the account has it on numbers), where it is
followed: `none` where it is not. A use of a definition whose value the state knows (a called function's
contract has said it) has that value; any other use is worked out by the definition. -/
def weval (ctx : Ctx) (look : Tab) (s : Sym) : Nat → List (String × WVal) → SExpr → Option WVal
  | 0, _, _ => none
  | fuel + 1, env, e =>
    match e with
    | .num n => if 0 ≤ n then some (.int n) else none
    | .name x => env.lookup x
    | .bin op a b =>
      match weval ctx look s fuel env a, weval ctx look s fuel env b with
      | some x, some y => wbin look s op (byteNum ctx s x) (byteNum ctx s y)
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
      | some (.run r n), some (.num k) =>
        if plain s.facts k && plain s.facts (Lin.sub (Lin.const ((n : Int) - 1)) k) then
          byteNumAt ctx s r k
        else none
      | some (.part r off n), some (.int k) => if 0 ≤ k ∧ k.toNat < n then some (.pbyte r (off + k.toNat)) else none
      | some (.part r off n), some (.num k) =>
        if plain s.facts k && plain s.facts (Lin.sub (Lin.const ((n : Int) - 1)) k) then
          byteNumAt ctx s r (Lin.add (Lin.const off) k)
        else none
      | some (.region r l), some (.int k) =>
        if 0 ≤ k ∧ plain s.facts (Lin.sub (Lin.var l) (Lin.const (k + 1))) = true then some (.pbyte r k.toNat) else none
      | some (.region r l), some (.num k) =>
        if plain s.facts k && plain s.facts (Lin.sub (Lin.var l) (Lin.add k (Lin.const 1))) then
          byteNumAt ctx s r k
        else none
      | some (.span r off slen), some (.int k) =>
        match Lin.isConst off with
        | some c => if 0 ≤ c ∧ 0 ≤ k ∧ plain s.facts (Lin.sub slen (Lin.const (k + 1))) = true then some (.pbyte r (c.toNat + k.toNat)) else none
        | none => none
      | some (.span r off slen), some (.num k) =>
        if plain s.facts k && plain s.facts (Lin.sub slen (Lin.add k (Lin.const 1))) then
          byteNumAt ctx s r (Lin.add off k)
        else none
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
          | [.wbytes l] => some (.int (4 * l.length))
          | _ => none
        else if own.contains f then wown ctx look s f (vs.map (byteNum ctx s))
        else if !knowsOf f s.known then
          -- the state knows nothing of this definition: its text is followed
          match findDef ctx.defs f with
          | some d => if d.params.length == vs.length then weval ctx look s fuel (d.params.zip vs) d.body else none
          | none => none
        else
          let ks := flatKeys look s (vs.map (byteNum ctx s))
          match ks.bind fun keys => heldVal ctx look s f keys s.known with
          | some ids => some (.ofIds ids)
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
        if 65536 < hi - lo then none else (wevalEach (fun i => weval ctx look s fuel ((x, .int i) :: env) e) (hi - lo).toNat lo).map .list
      | _, _ => none
    | .withx a puts => if puts.wide then
        match (weval ctx look s fuel env a).bind (·.toWords ctx look s) with
        | some l => (wputWords (·.isWord s) (weval ctx look s fuel env) l puts).map .wbytes
        | _ => none
      else match weval ctx look s fuel env a, wevalList (weval ctx look s fuel env) puts with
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
      | some (.wbytes l), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ i % 4 = 0 ∧ j % 4 = 0 ∧ j.toNat / 4 ≤ l.length then
          some (.wbytes ((l.drop (i.toNat / 4)).take ((j - i).toNat / 4)))
        else none
      | some (.list l), some (.int i), some (.int j) =>
        if 0 ≤ i ∧ i ≤ j ∧ j.toNat ≤ l.length then
          some (.list ((l.drop i.toNat).take (j - i).toNat))
        else none
      | _, _, _ => none
    | _ => none

/-- What a name stands for, where words are spoken of: a number, or an array as it was at entry. -/
def SVal.onWords (c : Contract) : SVal → WVal
  | .lin r => .num r
  | .region k => match c.regions[k]? with
    | some (r, .const n) => .run r n
    | some (r, .reg l 1) => .region r l
    | _ => .other
  | .inRun w => match c.outs[w]? with
    | some (_, r, .const n) => .run r n
    | _ => .other
  | _ => .other

/-- The same names, where words are spoken of. -/
def namesOnWords (c : Contract) (env : List (String × SVal)) : List (String × WVal) := env.map fun (x, v) => (x, v.onWords c)

/-- The names of the contract, where it speaks of words. -/
def wenv (c : Contract) : List (String × WVal) := namesOnWords c (symEnv c)

def WFUEL : Nat := 1000

/-- Each word of the list, from the place `o` on, is the term that is known to stand there. -/
def wordsWritten (s : Sym) (a : Area) : Int → List WVal → Bool
  | _, [] => true
  | o, v :: rest =>
    (match (toWordExact s v).bind (wordId s.tab) with
     | some i => wordAt s a o == some i
     | none => false) && wordsWritten s a (o + 4) rest

/-- Get the terms for the promised bytes. For a copy, use the words of
that input run or slice. Check the count before expanding the input. -/
def promisedWords (ctx : Ctx) (s : Sym) (v : WVal) : Option (List Nat) :=
  match v with
  | .wbytes l => wordIds s.tab s l
  | _ =>
    let fits := match v with
      | .run _ n | .part _ _ n => ctx.contract.outs.any fun o => o.2.2.const?.any (n ≤ ·)
      | _ => false
    if fits then (v.toWords ctx s.tab s).bind (wordIds s.tab s) else none

/-- The `n` bytes from the place `o` on are the words that `x` gives: worked out on the terms, these are as many, and each is the term that is known to
stand there. -/
def wordsStandAt (ctx : Ctx) (env : List (String × WVal)) (s : Sym) (a : Area) (o : Int) (n : Nat) (x : SExpr) : Bool :=
  match (weval ctx s.tab s WFUEL env x).bind (promisedWords ctx s) with
  | some ids => ids.length * 4 == n && wordsWritten s a o (ids.map fun i => WVal.word (.one i))
  | none => false

/-- All the promised bytes occupy the specified words of the output. -/
def symEnsureBytesW (ctx : Ctx) (s : Sym) (e : Ensure) : Bool :=
  ctx.contract.result.isNone && match findOutNamed e.run ctx.contract.outs 0, e.lo, e.hi with
    | some (w, .const n), .num a, .num b =>
      decide (0 ≤ a ∧ a % 4 = 0 ∧ a ≤ b ∧ (b - a) % 4 = 0 ∧ b ≤ (n : Int)) && wordsStandAt ctx (wenv ctx.contract) s (.out w) a (b - a).toNat e.value
    | _, _, _ => false

/-! ### Rows that the proof gives

A rule looks among the facts, and does not search for what follows from them. Where a fact is missing that follows, the proof gives it as a row: before an
instruction (`t at PC`, see `symBefore`), or before an `ensures` of a run of words. The verifier shows the row, in cases if need be, and then it is a fact. Which
rows to give is the prover's business.

Before an `ensures`, rows are taken at the first such point the verifier comes to. Where they are meant for a later one, the proof says `next` first. -/

/-- Where the proof has run out, a prover's helper may say which rows it would give before a call. (`t next`: none of them. The verifier's program asks for none.) -/
def rowsWanted (facts : Facts) (rows : List Row) : V Unit := fun items =>
  match items.line items.next with
  | some (.tag "next" _) => .ok ((), { items with next := items.next + 1 })
  | some _ => .ok ((), items)
  | none => if rows.isEmpty then .ok ((), items) else need "know" facts rows items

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

/-- A row that the proof gives is shown to follow from the facts, in cases if need be, and joins them. It speaks only of unknowns that are in use. -/
def withRow (ctx : Ctx) (s : Sym) (g : Row) : V Sym :=
  if g.coeff.length ≤ s.nvars then do
    let _ ← byCases ctx none (fun s => do entail s.facts g; pure s) CASES_DEPTH s
    pure { s with facts := [g] ++ s.facts }
  else refuse "a row the proof gives speaks of an unknown that is not in use"

/-- The rows the proof file gives here, at most `fuel` of them. -/
def symKnow (ctx : Ctx) (advice : Sym → List Row) : Nat → Sym → V Sym
  | 0, s => pure s
  | fuel + 1, s => do
    match ← popKnow advice s with
    | none => pure s
    | some g => do
      let s ← withRow ctx s g
      symKnow ctx advice fuel s

/-- Is an array to be known by its words from here on, or is this to be shown by them? The proof says `t words` or `t value` at each such point. It is a choice
of a way and no assumption: a word of an array is a read of it. A prover's helper may say what it would choose (`want`). -/
def popWords (want : Unit → String) : V Bool := fun items =>
  match items.line items.next with
  | some (.tag "words" _) => .ok (true, { items with next := items.next + 1 })
  | some (.tag "value" _) => .ok (false, { items with next := items.next + 1 })
  | some _ => .error "refused: the proof has to say here whether an array is known by its words"
  | none => .error s!"need {want ()}\n"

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
  if ctx.contract.retRange == ⟨0, some W32⟩ && isWord32Row s (s.reg ctx.contract.retReg) then pure ()
  else each (entail s.facts) (ctx.contract.retRange.rows (s.reg ctx.contract.retReg))

/-- The run of that name with its words in the table. -/
def Sym.touchNamed (ctx : Ctx) (s : Sym) (run : String) : Sym :=
  match findOutNamed run ctx.contract.outs 0 with
  | some (w, _) => s.touch ctx w
  | none => s

/-- The numbers that stand at the places of which a contract's promises speak, by their names: they are loaded, as an instruction would. `lies`: where in
memory a run lies. -/
def leftAt (ctx : Ctx) (lies : String → Option (Area × Int)) : List (String × String × Nat × Nat) → Sym → V (List (String × SVal) × Sym)
  | [], s => pure ([], s)
  | (x, run, off, sz) :: more, s =>
    match lies run with
    | none => refuse s!"a promise about `{run}`, of which it is not known where it lies"
    | some (a, lo) =>
      if sz = 0 then refuse "a promise about no bytes" else do
      let (r, s) ← loadAt ctx a s (Lin.const (lo + (off : Int))) sz
      let (env, s) ← leftAt ctx lies more s
      pure ((x, .lin r) :: env, s)

/-- Where the runs lie that this function is given to write. -/
def ownRun (ctx : Ctx) (run : String) : Option (Area × Int) := (findOutNamed run ctx.contract.outs 0).map fun (w, _) => (.out w, 0)

/-- The function returns a 32-bit word of its specification, and the register holds that word. -/
def returnsWord (ctx : Ctx) (s : Sym) (e : SExpr) : Bool :=
  let r := s.reg ctx.contract.retReg
  isWord32Row s r &&
  match weval ctx s.tab s WFUEL (wenv ctx.contract) e with
  | some (.word xs) =>
    match wordId s.tab xs with
    | some id => decide (id < s.tab.arr.size) && (wAtomK s.known r s.tab).1 == id
    | none => false
  | _ => false

/-- The number returned is what the contract says it is. What this shows is known of what else is promised. -/
def showReturns (ctx : Ctx) (s : Sym) : V Sym :=
  match ctx.contract.returns with
  | none => pure s
  | some e => if returnsWord ctx s e then pure s else do
    let (res, s) ← seval ctx (symEnv ctx.contract) s e
    let r := s.reg ctx.contract.retReg
    match res with
    | .val (.lin v) => do
      withMeta ctx s (entail s.facts (Lin.sub v r))
      withMeta ctx s (entail s.facts (Lin.sub r v))
      pure s
    | .tail c _ => specGoal ctx SPEC_FUEL s (.value c r)
    | _ => refuse "a function returns a number"

/-- An `ensures`: by the words of the table, or as `ensureStart` says. Of an array of 32-bit elements the proof may first give rows that decide what a
condition in the text compares. -/
def ensureOne (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) : V (Option (Listed × List Owed) × Sym) := do
  if ← popWords fun _ => ctx.advice.returned s e then do
    let s ← symKnow ctx (ctx.advice.ensures · e) KNOWN (s.touchNamed ctx e.run)
    if symEnsureBytesW ctx s e then pure (none, s) else refuse "an `ensures`: the words that the array holds are not seen to be the ones that it says"
  else ensureStart ctx env s e

def symEnsure (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : Ensure) : V Sym := do
  match ← ensureOne ctx env s e with
  | (none, s) => pure s
  | (some (m, owed), s) => shows ctx m owed s

def symReturnBody (ctx : Ctx) (s : Sym) : V Unit := do
  let env := symEnvAfter ctx.contract s
  let s ← fold (symEnsure ctx env) s ctx.contract.ensures
  symRetRange ctx s
  let s ← showReturns ctx s
  let (left, s) ← leftAt ctx (ownRun ctx) ctx.contract.places s
  let _ ← fold (establish true ctx (ctx.contract.withResult (.lin (s.reg ctx.contract.retReg)) (left ++ symEnv ctx.contract))) s ctx.contract.postFacts
  pure ()

/-- A return, without cases. -/
def symReturnOne (ctx : Ctx) (s : Sym) : V Unit :=
  if s.sp != some 0 then refuse "at the return the stack pointer is not where it was at entry"
  else if !(ctx.contract.keeps.all fun r => s.reg r == Lin.var r) then refuse (keptRegRefusal ctx.contract s)
  else if !(ctx.contract.keepsVec.all fun r => s.vecIntact.contains r) then refuse "at the return a callee-saved vector register was modified"
  else symReturnBody ctx s

def symReturn (ctx : Ctx) (s : Sym) : V Unit := do
  let _ ← byCases ctx none (fun s => do symReturnOne ctx s; pure s) CASES_DEPTH s
  pure ()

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

/-- A span `[o, o + size)` of run `r` is recorded in `s.spans` (hence shown within the run). -/
def hasSpan (ctx : Ctx) (r : Nat) (o : Row) (size : Nat) (s : Sym) : Bool :=
  (lookupSpan s.facts (.region r) o size s.spans).isSome || (givenWord ctx s (.region r) o size).isSome

/-- A load of `size` bytes at `a + b` reads memory that is given to read only and is not hidden: bytes
of a run of bytes that the contract does not say is hidden, at places the statement has shown to be
within the run (`s1` is the state after the statement: the span is known there); or bytes at a place that is a number, within a run of a fixed count
that the contract does not say is hidden. Such bytes are not marked at entry, and nothing can write them. -/
def publicLoad (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (a b : Expr) : Bool :=
  match plainRow ctx bind s a, plainRow ctx bind s b with
  | some x, some y =>
    let addr := Lin.add (signed x) (signed y)
    match locate ctx addr with
    | some (.region r o) =>
      validWidth size && hasSpan ctx r o size s1 && still ctx s1.facts s.mem r o (Lin.add o (Lin.const (size : Int))) true &&
        match ctx.contract.regions[r]? with
        | some (base, _) => !ctx.contract.hiddenAt base
        | none => false
    | _ =>
      match areaOf ctx addr with
      | some (a, o) => quietAt s1.facts a o (Lin.add o (Lin.const (size : Int))) s.mem
      | none => false
  | _, _ => false

mutual
  /-- May what the expression stands for be marked? No answer: an address in it is made of something that may be marked. -/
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

/-- Is the lowest byte of what the expression stands for known not to be marked? Only of `setlow8(x, w)`,
whose lowest byte is `w`'s, with `w` known not to be marked. -/
def lowClean (ctx : Ctx) (bind : Bind) (s s1 : Sym) : Expr → Bool
  | .call f [_, w] => f == "setlow8" && markOf ctx bind s s1 w == some false
  | _ => false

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
      | .call _ args => if cleanAll bind s.q.regq args then some s.q else none
      | _ => none
  | .vset place v | .vset512 place v =>
    if quietExprS bind s.q.regq v then
      match place with
      | .call _ args => if cleanAll bind s.q.regq args then some s.q else none
      | _ => some s.q
    else none
  | _ => none

/-- What the marks of a statement are worked out from, of the state before it: its registers and what is
known not to be marked. (So that the state before need not be kept while the statement is gone through:
its table of words is then changed where it is, not copied.) -/
def Sym.light (s : Sym) : Sym :=
  { reg := s.reg, zf := .unknown, cf := .unknown, facts := {}, spans := [], spec := [], nvars := 0, q := s.q, mem := s.mem }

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
    | .equal a b, .below a' b' => if a == a' && b == b' then .below b a else .unknown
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
  let before := s.reg
  { s with reg := fun r => if r == d then v else before r, q := q }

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
    pure [({ noteWords i s2 with q := s1.q }, .at i.next)]

/-! ## A call, by the called function's contract -/

/-- The registers a function with this contract may leave anything in: every general register of the
machine except `RSP` and those listed in `c.keeps`. -/
def Contract.scratch (c : Contract) : List Nat :=
  (List.range c.regs).filter fun r => r != RSP && !c.keeps.contains r

/-- Among the runs of bytes this function was given: the one whose address register `b` holds and whose
length `lenRow` holds, both as they were at entry. -/
def findRunIn (s : Sym) (b : Nat) (lenRow : Row) : List (Nat × RegionLen) → Nat → Option Nat
  | [], _ => none
  | (b0, l0) :: more, k => if s.reg b == Lin.var b0 && lenRow == l0.row then some k else findRunIn s b lenRow more (k + 1)

/-- The same, where its bytes are as they were at entry too. -/
def findRun (ctx : Ctx) (s : Sym) (b : Nat) (lenRow : Row) (quiet : Bool := false) : Option Nat :=
  (findRunIn s b lenRow ctx.contract.regions 0).filter fun k => still ctx s.facts s.mem k (Lin.const 0) lenRow quiet

/-- Locate `(b, lenRow)` as a sub-slice `[off, off + lenRow)` of some caller read-only region `k` (`(b0, l0)`),
when `s.facts` immediately shows `0 ≤ off`, `0 ≤ lenRow`, and `off + lenRow ≤ l0`, and its bytes are as they were at entry. -/
def findRunSlice (ctx : Ctx) (s : Sym) (b : Nat) (lenRow : Row) (quiet : Bool := false) : Option (Nat × Row × Row) :=
  match findRegion (s.reg b) ctx.contract.regions 0 with
  | some (.region k off) =>
    match ctx.contract.regions[k]? with
    | some (_, l0) =>
      if plain s.facts off && plain s.facts lenRow &&
         plain s.facts (Lin.sub l0.row (Lin.add off lenRow)) && still ctx s.facts s.mem k off (Lin.add off lenRow) quiet then
        some (k, off, lenRow)
      else none
    | none => none
  | _ => none

/-- So many bytes from where the stack pointer was at entry: where a register points, if into the frame. -/
def frameAt (s : Sym) (r : Nat) : Option Int := Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP))

/-- The fixed byte length of a read region when constant, or when its length register holds a constant row. -/
def RegionLen.constIn (s : Sym) : RegionLen → Option Nat
  | .const n => some n
  | .reg lr w => match Lin.isConst (s.reg lr) with
    | some (.ofNat n) => some (w * n)
    | _ => none

/-- Check that every fixed-length read-only region of `c` pointing into the caller's stack frame is disjoint from `[cw, cw + n)`. -/
def frameReadDisjoint (c : Contract) (s : Sym) (cw : Int) (n : Nat) : Bool :=
  c.regions.all fun (ri, li) =>
    match li.constIn s, frameAt s ri with
    | some ni, some cf => decide (cf + (ni : Int) ≤ cw) || decide (cw + (n : Int) ≤ cf)
    | _, _ => true

/-- The array that a called function may change: all of a run whose whole value this function's contract speaks of, or
`n` bytes of the frame. Where it is, what it holds as one value, and whether that is known not to depend on values
kept out of the trace. -/
def callerMutAt (ctx : Ctx) (s : Sym) (r n : Nat) : Option (Area × Int × SVal × Bool) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    if (Area.out w).readable ctx && Lin.isConst off == some 0 && ctx.outSize w == some n then
      (valueAt ctx s (.out w) (Lin.const 0) n false s.mem).map fun (v, q) => (.out w, 0, v, q)
    else none
  | _ =>
    match frameAt s r, s.sp with
    | some cw, some sp =>
      if decide (sp ≤ cw) && decide (cw + (n : Int) ≤ 0) && decide (0 < n) then
        (valueAt ctx s .frame (Lin.const cw) n false s.mem).map fun (v, q) => (.frame, cw, v, q)
      else none
    | _, _ => none

/-- A called function writes one run, and what its contract says of all of it is `clean`. -/
def Contract.writesOnly (c : Contract) (clean : SExpr → Bool) : Bool :=
  match c.outs, c.ensures with
  | [(_, _, .const n)], [e] => c.result.isNone && e.lo == .num 0 && e.hi == .num (n : Int) && clean e.value
  | _, _ => false

/-- By what they hold in `s`. -/
abbrev RegionLen.rowIn (s : Sym) (l : RegionLen) : Row := l.at s.reg

/-- Is external caller mutable run `w` (from offset `off`, length `lenRow`), passed as read-only argument `r`, disjoint from
every output of callee `c` (or allowed by `c.shared` to overlap or be the same array)? -/
def outMutReadSafe (ctx : Ctx) (c : Contract) (s : Sym) (w : Nat) (off : Row) (r : Nat) (lenRow : Row) : Bool :=
  c.outs.all fun (x, ro, lo) =>
    match findOut (s.reg ro) ctx.contract.outs 0 with
    | some (.out w' off') =>
      w' != w ||
      atOnce s.facts (Lin.sub off (Lin.add off' (lo.rowIn s))) ||
      atOnce s.facts (Lin.sub off' (Lin.add off lenRow)) ||
      c.mayShare x r true ||
      (c.mayShare x r false && plainEq s.facts (s.reg ro) (s.reg r) && plainEq s.facts (lo.rowIn s) lenRow)
    | _ => (frameAt s ro).isSome

/-- The caller's readable mutable run `w` (and offset `off`, and whether whole) containing `(r, lenRow)`, where those bytes are still as at entry (`quiet`: also without marks). -/
def entryMutAt (ctx : Ctx) (s : Sym) (r : Nat) (lenRow : Row) (quiet : Bool := false) : Option (Nat × Row × Bool) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match ctx.contract.outs[w]? with
    | some (_, _, len) =>
      let hi := Lin.add off lenRow
      if (Area.out w).readable ctx && atOnce s.facts off && atOnce s.facts lenRow &&
          atOnce s.facts (Lin.sub len.row hi) && asAtEntry s.facts w len off hi quiet s.mem then
        some (w, off, plainEq s.facts off (Lin.const 0) && plainEq s.facts lenRow len.row)
      else none
    | none => none
  | _ => none

/-- Collect `k` adjacent `eb`-byte `Piece.num` values in `.frame` starting at `cw + off`, each known in `[0, 256^eb)`. -/
def frameChunks (s : Sym) (cw : Int) (eb : Nat) : Nat → Nat → Option (List SVal)
  | 0, _ => some []
  | k + 1, off =>
    let lo := cw + (off : Int)
    match wholeAt s.facts .frame (Lin.const lo) (Lin.const (lo + (eb : Int))) s.mem with
    | some p =>
      if Lin.isConst p.lo == some lo && Lin.isConst p.len == some (eb : Int) then
        p.num?.bind fun r =>
          if eb == 8 || rowBoundedBy s.facts r ((256 ^ eb : Nat) - 1) then
            (frameChunks s cw eb k (off + eb)).map (.lin r :: ·)
          else none
      else none
    | none => none

/-- Wrap `n` collected `eb`-byte elements into `SVal.made`: a single constant body when every row has the same
constant and coefficients (so symbolic indexing works directly), or an indexed `.items` list otherwise. -/
def frameList (vs : List SVal) (n eb : Nat) : SVal :=
  match vs with
  | .lin r :: rest =>
    if rest.all fun v => match v with | .lin r' => r'.constant == r.constant && Lin.sameCoeff r'.coeff r.coeff | _ => false then
      .made ["v"] [.lin r] "x" (.name "v") n eb
    else .made ["a"] [.items vs] "x" (.index (.name "a") (.name "x")) n eb
  | _ => .made ["a"] [.items vs] "x" (.index (.name "a") (.name "x")) n eb

/-- A fixed-size frame slice `[cw, cw + n)` built from uniform 8-, 4-, 2-, or 1-byte stores. -/
def frameUniform (s : Sym) (cw : Int) (n : Nat) : Option SVal :=
  [8, 4, 2, 1].findSome? fun eb =>
    if n % eb == 0 then
      (frameChunks s cw eb (n / eb) 0).map fun vs => frameList vs (n / eb) eb
    else none

/-- First piece in `mem` overlapping `.frame` byte `pos`: `none` if not written,
`some (some (o, w, r))` if covered by a `w`-byte `Piece.num r` (`w ∈ {1, 2, 4, 8}`), `some none` if blocked. -/
def frameBytePiece (facts : Facts) (pos : Int) : List Piece → Option (Option (Int × Nat × Row))
  | [] => none
  | p :: older =>
    let lo := Lin.const pos
    let hi := Lin.const (pos + 1)
    if p.area != .frame || p.apart facts lo hi then frameBytePiece facts pos older
    else match Lin.isConst p.lo, Lin.isConst p.len, p.num? with
      | some o, some w, some r =>
        if (w == 1 || w == 2 || w == 4 || w == 8) && decide (o ≤ pos ∧ pos < o + w) then
          some (some (o, w.toNat, r))
        else some none
      | _, _, _ => some none

/-- Extract byte `pos` of `.frame` as a row in `[0, 255]` together with whether a store wrote it:
allocates a fresh byte unknown for padding not written, folds constants directly, and uses memoized `/ 256` steps
(`symTopByte` / `symByteLane`) for symbolic multi-byte pieces. -/
def frameByteAt (s : Sym) (pos : Int) : Option (Row × Sym × Bool) :=
  match frameBytePiece s.facts pos s.mem with
  | none =>
    let v := s.nvars
    let r := Lin.var v
    some (r, { s with nvars := v + 1, facts := [r, Lin.sub (Lin.const 255) r] ++ s.facts }, false)
  | some none => none
  | some (some (o, w, r)) =>
    let lane := (pos - o).toNat
    match Lin.isConst r with
    | some c => some (Lin.const ((c.toNat / 256 ^ lane) % 256), s, true)
    | none =>
      if lane + 1 == w && (w == 8 || rowBoundedBy s.facts r ((256 ^ w : Nat) - 1)) then
        let (q, s1) := symTopByte s r lane
        let hi := Lin.sub (Lin.const 255) q
        let fs := if plain s1.facts q then s1.facts else [q] ++ s1.facts
        let fs := if plain fs hi then fs else [hi] ++ fs
        some (q, { s1 with facts := fs }, true)
      else
        let (b, s1) := symByteLane s r lane
        some (b, s1, true)

/-- Collect `k` consecutive bytes of `.frame` starting at `cw + off`, allowing at most 7 consecutive padding bytes
(max scalar alignment) and requiring at least one written byte. -/
def frameByteList (s : Sym) (cw : Int) : Nat → Nat → Nat → Bool → Option (List SVal × Sym)
  | 0, _, _, hit => if hit then some ([], s) else none
  | k + 1, off, gap, hit =>
    (frameByteAt s (cw + (off : Int))).bind fun (b, s1, wrote) =>
      let gap' := if wrote then 0 else gap + 1
      if gap' < 8 then
        (frameByteList s1 cw k (off + 1) gap' (hit || wrote)).map fun (rest, s2) => (.lin b :: rest, s2)
      else none

/-- A fixed-size frame slice `[cw, cw + n)` assembled from individual stores (uniform chunks first;
mixed-width or padded records up to 64 bytes byte-by-byte when `alloc` is true). -/
def frameArg (s : Sym) (cw : Int) (n : Nat) (alloc : Bool) : Option (SVal × Sym) :=
  match frameUniform s cw n with
  | some v => some (v, s)
  | none =>
    if alloc && n ≤ 64 then
      (frameByteList s cw n 0 0 false).map fun (bs, s') => (frameList bs n 1, s')
    else none

/-- What a called function is given to read where the register `r` points, as many bytes as `l` says: one of the runs this
function was itself given, whole or a part that is seen to lie in it; and, of a fixed count, the value that stands there in the
frame (as a whole or assembled from stores), or an array that this function may change and the called one does not. -/
def readArg (ctx : Ctx) (c : Contract) (s : Sym) (r : Nat) (l : RegionLen) (alloc : Bool) : Option (SVal × Sym) :=
  match findRun ctx s r (l.rowIn s) with
  | some j => some (.region j, s)
  | none =>
    match findRunSlice ctx s r (l.rowIn s) with
    | some (j, off, n) => some (.slice j off n, s)
    | none =>
      (match l.constIn s with
       | none => none
       | some n =>
         (match frameAt s r, s.sp with
          | some cw, some sp =>
            if sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ 0 < n then
              ((valueAt ctx s .frame (Lin.const cw) n true s.mem).map fun p => (p.1, s)) <|> frameArg s cw n alloc
            else none
          | _, _ => none) <|>
         (match callerMutAt ctx s r n with
          | some (.out w, offc, v, _) => if outMutReadSafe ctx c s w (Lin.const offc) r (l.rowIn s) then some (v, s) else none
          | _ => none)) <|>
      ((entryMutAt ctx s r (l.rowIn s)).filter (fun (w, off, _) => outMutReadSafe ctx c s w off r (l.rowIn s)) |>.map fun (w, off, whole) =>
        (if whole then .inRun w else .inSlice w off (l.rowIn s), s))

/-- What stands in the array that a called function may change, as one value: a value that is known of all of it, or, in the frame, what was stored there,
or a dynamic mutable array (or sub-slice) of the caller that is still as at entry. -/
def changedArg (ctx : Ctx) (s : Sym) (r : Nat) (l : RegionLen) (alloc : Bool) : Option (SVal × Sym) :=
  (l.constIn s).bind (fun n =>
    match callerMutAt ctx s r n, frameAt s r, s.sp with
    | some m, _, _ => some (m.2.2.1, s)
    | none, some cw, some sp => if sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ 0 < n then frameArg s cw n alloc else none
    | _, _, _ => none) <|>
  ((entryMutAt ctx s r (l.rowIn s)).map fun (w, off, whole) => (if whole then .inRun w else .inSlice w off (l.rowIn s), s))

/-- What a called function's names are, on symbols: a number is what its register holds at the call, a run of bytes to read
what `readArg` says, an array to change the value that it has. -/
def calleeEnv (ctx : Ctx) (c : Contract) (alloc : Bool) : Sym → List (String × Kind) → List Nat → Option (List (String × SVal) × Sym)
  | s, (x, .number) :: args, r :: regs => (calleeEnv ctx c alloc s args regs).map fun (e, s') => ((x, .lin (s.reg r)) :: e, s')
  | s, (_, .array .out _) :: args, _ :: regs => calleeEnv ctx c alloc s args regs
  | s, (x, .array m e) :: args, r :: regs => match c.lenOf e with
    | some l => (if m = .read then readArg ctx c s r l alloc else changedArg ctx s r l alloc).bind fun (v, s1) =>
      (calleeEnv ctx c alloc s1 args regs).map fun (e, s2) => ((x, v) :: e, s2)
    | none => calleeEnv ctx c alloc s args regs
  | s, _, _ => some ([], s)

/-- Why a call is refused where that is not known of each argument: the first of which it is not. -/
def notOneArray (ctx : Ctx) (c : Contract) (s : Sym) : String :=
  let which := (c.args.zip c.argRegs).find? fun (a, r) => (calleeEnv ctx c true s [a] [r]).isNone
  s!"what a called function is given as `{(which.map (·.1.1)).getD ""}` is not known as one array"

/-- The state after a call, before anything is known of what was returned: the stack pointer and the
registers a callee keeps are as before; every other register holds a number below 2^64 and no more is
known; nothing is known of the flags; of the frame, only what lies above the stack pointer is kept (the
called function's frame and its return address were below). -/
def Sym.afterCall (c : Contract) (s : Sym) (sp : Int) : Sym :=
  let (before, unknowns) := (s.reg, s.nvars)
  { reg := fun r => if c.scratch.contains r then Lin.var (unknowns + r) else before r,
    zf := .unknown, cf := .unknown,
    facts := (c.scratch.map fun r => ranged (s.nvars + r)).flatten ++ s.facts,
    spans := s.spans, spec := s.spec, nvars := s.nvars + c.regs, mem := (s.forgetBelow sp).mem,
    tab := s.tab,
    vecIntact := s.vecIntact.filter c.keepsVec.contains,
    known := s.known, choices := s.choices }

abbrev noStack : V Unit := refuse "a call needs more stack than this function's contract allows"

/-- The least entry argument which pays for d+1 steps. -/
def StackBits.edge (b : StackBits) (d : Nat) : Nat :=
  b.sub + b.div * (if b.linear then d + 1 else 2 ^ d)

def StackBits.below (b : StackBits) (arg : Row) (d : Nat) : Row :=
  Lin.sub (Lin.const ((b.edge d : Int) - 1)) arg

def StackBits.above (b : StackBits) (arg : Row) (d : Nat) : Row :=
  Lin.sub arg (Lin.const (b.edge d))

/-- Compare two variable terms by monotonicity, a decrease by one unit, or a boundary between the two arguments. -/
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

/-- When a fixed callee needs more than the base, invert the caller's formula. An entry register cannot supply more than 64 bits. -/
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

/-- At an ordinary call, extra pays for the return slot; at a tail call it is zero. The caller's argument is its
entry value, the child's argument is the value at the call. -/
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

/-- After a call of `c` that returned the number `v`, `rv` as it stands in the register: one that has a name already, or is a constant, is what the register
holds from here on. Of any other the two are equal. -/
def Sym.returned (s : Sym) (c : Contract) (rv v : Row) : Sym :=
  if (Lin.isConst v).isSome || (v.constant == 0 && (varIdx v.coeff 0).isSome) then { s.put c.retReg v with facts := c.retRange.rows v ++ s.facts }
  else { s with facts := [Lin.sub v rv, Lin.sub rv v] ++ s.facts }

/-- Record the result interval and equation (`returns`) of a called function `c`,
evaluating `c.returns` in the pre-call environment `env?` (or `calleeEnv` with `alloc = false`) and binding `s0.nvars + c.retReg`. -/
def assumeCallRet (ctx : Ctx) (c : Contract) (env? : Option (List (String × SVal))) (s0 s1 : Sym) : V Sym :=
  let rv := s0.nvars + c.retReg
  let s1 := { s1 with facts := c.retRange.rows (Lin.var rv) ++ s1.facts }
  match c.returns with
  | none => pure s1
  | some e =>
    let resolved := match env? with
      | some env => some env
      | none => (calleeEnv ctx c false s0 c.args c.argRegs).map (·.1)
    match resolved with
    | none => refuse (notOneArray ctx c s0)
    | some env => do
      let (res, s2) ← sevalAssume ctx env s1 e
      match res with
      | .val (.lin v) => pure (s2.returned c (Lin.var rv) v)
      | .tail call _ => do
        let (v, s2) ← heldNew ctx c.retRange.hi (some (Lin.var rv)) s2 call
        let s2 := { s2 with spec := .value call v :: .definedNat call c.retRange.hi :: s2.spec }
        pure (if v == Lin.var rv then s2 else s2.returned c (Lin.var rv) v)
      | _ => refuse "a function returns a number"

/-- A call of a function that writes nothing for its caller. -/
def symCallPlain (ctx : Ctx) (s : Sym) (c : Contract) : V Sym :=
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp =>
    match calleeEnv ctx c true s c.args c.argRegs with
    | none => refuse (notOneArray ctx c s)
    | some (env, s1) => assumeCallRet ctx c (some env) s1 (s1.afterCall c sp)

/-! ## A call of a function that writes an array for its caller

The called function writes one array, and may read it and other arrays; its contract says what each part of that array then holds. What the contract asks is
shown first. After the call the array is known by its value, the use of a definition with what the function was given; or by its words, each a new unknown of
which it is known that the definition gives it; or by both. -/

/-! ### A part of the frame handed to a called function to read

A called function that reads a run of a fixed count may be given a part of the frame, in whole words, each of them known. -/

/-- The runs of a fixed count given only to read: the register with the address, how many bytes. -/
def Contract.frameReads (c : Contract) : List (Nat × Nat) :=
  c.regions.filterMap fun
    | (r, .const n) => some (r, n)
    | _ => none

def touchFrameArg (ctx : Ctx) (s : Sym) (arg : Nat × Nat) : Sym :=
  let (r, n) := arg
  match frameAt s r, s.sp with
  | some k, some sp =>
    if sp ≤ k ∧ k + n ≤ 0 ∧ n % 4 = 0 then s.touchFrame ctx k (k + n) else s
  | _, _ => s

def callFrameTouch (ctx : Ctx) (s : Sym) (c : Contract) : Sym :=
  (c.frameReads ++ c.inouts.filterMap fun (_, r, l) => l.const?.map (r, ·)).foldl (touchFrameArg ctx) s

/-- The part of the frame a called function is given: the register `r` holds an address at or above the
stack pointer, `n` bytes from there (whole words) lie below the address to return to, and every word of
the part is known and is in the table. Where it lies, and the words' terms. -/
def frameRun (s : Sym) (r n : Nat) : Option (Int × List Nat) :=
  match frameAt s r, s.sp with
  | some c, some sp =>
    if sp ≤ c ∧ c + n ≤ 0 ∧ 0 < n ∧ n % 4 = 0 then
      (wordsAt s .frame c (n / 4)).map fun ids => (c, ids)
    else none
  | _, _ => none

/-- The terms of `count` words of the frame from `cw` on that a called function may write: where it is not known what a word is, a new
unknown stands for what memory holds there. -/
def frameFill (s : Sym) (cw : Int) : Nat → Nat → List Nat × Sym
  | 0, _ => ([], s)
  | count + 1, k =>
    match wordAt s .frame (cw + 4 * (k : Int)) with
    | some id =>
      let (rest, s') := frameFill s cw count (k + 1)
      (id :: rest, s')
    | none =>
      let v := s.nvars
      let (id, t') := wAtom (Lin.var v) s.tab
      let (rest, s') := frameFill { s with nvars := v + 1, tab := t' } cw count (k + 1)
      (id :: rest, s')

/-- The words of the runs given to write are put into the table, for the called function to read. -/
def callTouch (ctx : Ctx) (s : Sym) (c : Contract) : Sym :=
  let given (w : Nat) := c.argRegs.any fun r => match findOut (s.reg r) ctx.contract.outs 0 with | some (.out w' _) => w' == w | _ => false
  ((List.range ctx.contract.outs.length).filter given).foldl (fun s w => s.touch ctx w) s

/-- None of the `n` bytes from the place `c` of the area `a` on is written. -/
def Target.apart (t : Target) (a : Area) (c : Int) (n : Nat) : Bool := a != t.a || decide (c + n ≤ t.o) || decide (t.o + t.n ≤ c)

/-- A part of a run that this function may write, in whole words: the register `r` points so many bytes behind where the run
begins, and `n` bytes from there lie in it. The run's number, and the place. -/
def outPart (ctx : Ctx) (s : Sym) (r n : Nat) : Option (Nat × Int) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match Lin.isConst off, ctx.outSize w with
    | some o, some size =>
      if 0 ≤ o ∧ o % 4 = 0 ∧ o + n ≤ size ∧ n % 4 = 0 ∧ 0 < n then some (w, o) else none
    | _, _ => none
  | _ => none

/-- Such a part of a run that this function may read too, each word of it known: the words' terms with it. -/
def runWords (ctx : Ctx) (s : Sym) (r n : Nat) : Option (Nat × Int × List Nat) :=
  (outPart ctx s r n).bind fun (w, o) =>
    if (Area.out w).readable ctx then (wordsAt s (.out w) o (n / 4)).map ((w, o, ·)) else none

/-- Words that a called function is given to read, `n` bytes of them where the register `r` points: a part of the frame, or of
a run that this function may read and write; each word known, and none of it written by the called function. -/
def wordRun (ctx : Ctx) (s : Sym) (t : Target) (r n : Nat) : Option (List Nat) :=
  match frameRun s r n with
  | some (o, ids) => if t.apart .frame o n then some ids else none
  | none => (runWords ctx s r n).bind fun (w, o, ids) => if t.apart (.out w) o n then some ids else none

/-- The part of a run of bytes with a length that a called function is given as such a run: the register
`r` holds an address so far from where a run of this function's begins, `lenRow` holds the length, and the
facts say at once that the place is no less than zero and that the part ends within the run, where its bytes are as they were at entry. (The register
the run's address was in at entry, the place and the length.) -/
def regionPart (ctx : Ctx) (s : Sym) (r : Nat) (lenRow : Row) : Option (Nat × Row × Row) :=
  match findRegion (s.reg r) ctx.contract.regions 0 with
  | some (.region k off) =>
    match ctx.contract.regions[k]? with
    | some (b, lb) =>
      if plain s.facts off = true ∧ plain s.facts (Lin.sub lb.row (Lin.add off lenRow)) = true ∧ still ctx s.facts s.mem k off (Lin.add off lenRow) = true then some (b, off, lenRow)
      else none
    | none => none
  | _ => none

/-- A called function's names on words, where its arguments are numbers, parts of runs that this function was given to read,
known words of the frame or of a run that it may read and write (`wordRun`; `t` is what the called function writes), and the run
that it reads and writes (`ids`). -/
def calleeW (ctx : Ctx) (c : Contract) (s : Sym) (ids : List Nat) (t : Target) : List (String × Kind) → List Nat → Option (List (String × WVal))
  | (x, .number) :: args, r :: regs => (calleeW ctx c s ids t args regs).map ((x, .num (s.reg r)) :: ·)
  | (_, .array .out _) :: args, _ :: regs => calleeW ctx c s ids t args regs
  | (x, .array m e) :: args, r :: regs => match c.lenOf e with
    | some l =>
      (if m = .read then ((regionPart ctx s r (l.rowIn s)).map fun (b, off, n) => WVal.span b off n) <|> l.const?.bind fun n => (wordRun ctx s t r n).map WVal.ofIds
        else some (.ofIds ids)).bind fun v => (calleeW ctx c s ids t args regs).map ((x, v) :: ·)
    | none => calleeW ctx c s ids t args regs
  | _, _ => some []

/-- What a called function's contract says of `n` of the words it writes, from number `lo` of them on: they
are what the definition `g` gives of the things `keys` stands for. -/
structure CallPromise where
  lo : Nat
  n : Nat
  g : String
  keys : List Key

/-- The items of a list that a promise speaks of. -/
def CallPromise.of {α : Type} (p : CallPromise) (l : List α) : List α := (l.drop p.lo).take p.n

/-- What a call adds to what is known, `ids` being the terms of all the words it writes: one fact for each promise. -/
def promiseFacts (ps : List CallPromise) (ids : List Nat) : List Known :=
  ps.map fun p => Known.held p.g p.keys (p.of ids)

/-- `m` words are new unknowns, and of each promise it is known what it says of its words. -/
abbrev Sym.newWords (s : Sym) (m : Nat) (ps : List CallPromise) : List Nat × Sym :=
  let made := termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + k)) s.tab
  (made.1,
    { s with
      nvars := s.nvars + m,
      tab := made.2,
      known := promiseFacts ps made.1 ++ .word32 s.nvars (s.nvars + m) :: s.known })

/-- The state after a call that writes `m` words. -/
abbrev Sym.afterCallWords (c : Contract) (s : Sym) (sp : Int) (m : Nat) (ps : List CallPromise) : List Nat × Sym :=
  (s.afterCall c sp).newWords m ps

/-- What a call is taken by where the words of the array that the function writes are named: where the array is, what the contract promises of these words, the
table with the words of what it is given to read put in, and what else is so of the bytes written. -/
structure CallW where
  t : Target
  promises : List CallPromise
  tab : Tab
  says : List Says := []

/-- The state after such a call: a piece says what was written, and whether that is known not to depend on values kept out of the trace (`quiet`). -/
def Sym.afterCallW (c : Contract) (s : Sym) (sp : Int) (plan : CallW) (quiet : Bool) : Sym :=
  let (ids, st) := ({ s with tab := plan.tab } : Sym).afterCallWords c sp (plan.t.n / 4) plan.promises
  st.write ⟨plan.t.a, Lin.const plan.t.o, Lin.const (plan.t.n : Int), .words ids :: plan.says, quiet⟩

/-- The words at entry among these things that are no terms yet. -/
def WVal.unread : WVal → List Node
  | .pword r k => [.input r k]
  | .wbytes l | .list l => l.filterMap fun v => match v with | .pword r k => some (.input r k) | _ => none
  | _ => []

/-- The table with the words at entry that what a definition is used with speaks of. -/
def withUnread (ctx : Ctx) (s : Sym) (T : Tab) (env : List (String × WVal)) (args : SExpr) : Tab :=
  match wevalList (weval ctx T { s with tab := T } WFUEL env) args with
  | some vs => (termsOf intern (vs.map WVal.unread).flatten T).2
  | none => T

/-- One promise of the called function, `n` words from number `lo` on being what `g` gives of `args`: its things
are worked out in the state at the call. -/
def callPromise (ctx : Ctx) (s : Sym) (T : Tab) (env : List (String × WVal)) (lo n : Nat) (g : String) (args : SExpr) :
    Except String CallPromise :=
  if own.contains g || g == "len" then
    .error "a called function's `ensures` that is not what a definition gives: not here yet"
  else match wevalList (weval ctx T { s with tab := T } WFUEL env) args, findDef ctx.defs g with
  | some vs, some d =>
    match flatKeys T { s with tab := T } (vs.map (byteNum ctx s)) with
    | some keys =>
      if !(keys.all (Key.ok s.nvars T.size)) then .error "what a called function's contract says of its arguments is not followed"
      else if d.params.length == keys.length then .ok ⟨lo, n, g, keys⟩
      else .error "a called function's contract uses a definition with another number of things"
    | none => .error "what a called function's contract says of its arguments is not followed"
  | _, _ => .error "what a called function's contract says of its arguments is not followed"

/-- What the contract promises of each part of the array: of whole words. -/
def callPromises (ctx : Ctx) (s : Sym) (T : Tab) (env : List (String × WVal)) : List (Nat × Nat × Ensure) → Except String (List CallPromise)
  | [] => .ok []
  | (o, m, e) :: more =>
    if !(o % 4 = 0 ∧ m % 4 = 0) then .error "a called function's `ensures` speaks of what is not whole words of the array it writes"
    else match e.value with
    | .call g args =>
      match callPromise ctx s T env (o / 4) (m / 4) g args, callPromises ctx s T env more with
      | .ok p, .ok ps => .ok (p :: ps)
      | .error what, _ | _, .error what => .error what
    | _ => .error "a called function's `ensures` that is not what a definition gives: not here yet"

/-- What a definition was used with, said on words, as a value for what is said on bytes. -/
def keyToSVal (ctx : Ctx) (s : Sym) : Key → Option SVal
  | .num r => some (.lin r)
  | .span b off len =>
    match ctx.contract.regions.findIdx? (fun p => p.1 == b) with
    | some k =>
      match ctx.contract.regions[k]? with
      | some (_, rlen) =>
        if off == Lin.const 0 && len == rlen.row then some (.region k)
        else some (.slice k off len)
      | none => none
    | none => none
  | .wbytes ids =>
    -- (what these words are as one value: what stands in the frame where these words do,
    -- or the words themselves when each is a known 32-bit row in the term table)
    (s.mem.findSome? fun p =>
      match p.area, Lin.isConst p.lo with
      | .frame, some o =>
        if p.says.contains (.words ids) && wordsAt s .frame o ids.length == some ids then
          (valueAt ctx s .frame (Lin.const o) (4 * ids.length) true s.mem).map (·.1)
        else none
      | _, _ => none) <|>
    (ids.mapM fun id =>
      match s.tab.arr[id]? with
      | some (Node.atom r) =>
        if isWord32Row s r then some (SVal.lin r)
        else (divided s r W32i).map fun q => SVal.lin (Lin.var (q + 1))
      | _ => none).map fun vs => frameList vs ids.length 4
  | _ => none

def listMapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: more =>
    match f a, listMapOption f more with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- That `n` bytes from the place `o` on are the list which a definition makes, by its text, thing by thing. -/
def listsBy (ctx : Ctx) (g : String) (vs : List SVal) (n : Nat) (o : Int) : List Says :=
  match (madeBy ctx g vs).filter fun l => l.n * l.eb == n with
  | some l => [.made l (some (g, vs)) (Lin.const o)]
  | none => match (madeByCall ctx g vs).filter fun l => l.n * l.eb == n with
    | some l => [.made l none (Lin.const o)]
    | none => []

/-- What else is so of the array that a call has written, beside the words that it is, where one promise is of all of it: the list that its definition makes; and,
in the frame, what the definition gives, as one value. -/
def callSays (ctx : Ctx) (s : Sym) (t : Target) : List CallPromise → List Says
  | [p] =>
    if p.lo == 0 && 4 * p.n == t.n then match listMapOption (keyToSVal ctx s) p.keys with
      | some vs => listsBy ctx p.g vs t.n t.o ++ if t.a == .frame then [.value (.mutCall t.n p.g vs) (Lin.const t.o)] else []
      | none => []
    else []
  | _ => []

/-- The words that a called function finds where it writes, if it reads them too (`changes`). A word of the frame of which nothing is known is a new unknown
(`frameFill`). -/
def wordsFound (s : Sym) (changes : Bool) (t : Target) : Except String (List Nat × Sym) :=
  if t.n % 4 != 0 then .error "a called function is given an array to write that is not whole words"
  else if !changes then .ok ([], s)
  else match t.a with
    | .frame => .ok (frameFill s t.o (t.n / 4) 0)
    | .out _ => match wordsAt s t.a t.o (t.n / 4) with
      | some ids => .ok (ids, s)
      | none => .error "a called function is given an array to change of which it is not known what words it holds"

/-- How a call is taken by words, where it can be, and the state in which it is; else why not. (No proof is read here.) What the function is given to read is
known by its words, or lies in what this function was given to read; and what it promises of each part is what a definition gives. -/
def callWords (ctx : Ctx) (s : Sym) (c : Contract) (changes : Bool) (t : Target) (parts : List (Nat × Nat × Ensure)) : Except String (Sym × CallW) :=
  match wordsFound (callFrameTouch ctx (callTouch ctx s c) c) changes t with
  | .error what => .error what
  | .ok (ids, s) =>
    match calleeW ctx c s ids t c.args c.argRegs with
    | none => .error "a called function is given a run that is no part of a run this function was given to read, or that what it writes overlaps"
    | some env =>
      let T := parts.foldl (fun T (_, _, e) => match e.value with | .call _ args => withUnread ctx s T env args | _ => T) s.tab
      match callPromises ctx s T env parts with
      | .ok ps => .ok (s, { t, promises := ps, tab := T, says := callSays ctx { s with tab := T } t ps })
      | .error what => .error what

/-- Does an expression, by its text, give what is known as one value: an array, a part of one, or the use of a definition? -/
def SExpr.isValue : SExpr → Bool
  | .call f _ => !native f
  | e => e.isArray

/-- After a call: what the contract says of the `n` bytes that the called function has written from the place `lo` on, its names standing for the values of
`env`: that they are the list which `e` gives, or the value of an array or of the use of a definition; and where the text of that definition makes a list, both.
(What a definition gives is worked out where it is asked for, not here.) -/
def promised (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (e : SExpr) (a : Area) (lo : Int) (n : Nat) (quiet : Bool) : V Sym := do
  let says (l : List Says) (s : Sym) : Sym := s.write ⟨a, Lin.const lo, Lin.const (n : Int), l, quiet⟩
  let list (env : List (String × SVal)) (s : Sym) (e : SExpr) := do
    let (l, by_, s) ← eachOf ctx NO_LIST LIST 1 env s e
    pure (says [l.says ctx by_ (Lin.const lo)] s)
  if !e.isValue && isEach ctx e then list env s e
  else match ← evalMut ctx n (.place true) MUT_FUEL env s e with
    | (.inl v, s) => match v with
      | .mutCall _ f vs => pure (says (listsBy ctx f vs n lo ++ [.value v (Lin.const lo)]) s)
      | .put .. => pure (s.lay a (Lin.const lo) n quiet v)
      | _ => pure (says [.value v (Lin.const lo)] s)
    | (.inr (env, x), s) => list env s x

/-- The part of its array that an `ensures` speaks of, where its ends are numbers of the text: the first byte, and how many. -/
def Ensure.part (e : Ensure) : Option (Nat × Nat) :=
  match e.lo, e.hi with
  | .num (.ofNat a), .num (.ofNat b) => if a < b then some (a, b - a) else none
  | _, _ => none

/-- What a function writes for its caller, where that is one array: the register with its address, how many bytes it has, and each part of which the contract
says what it holds: the first byte, how many, and the promise. -/
def Contract.writes (c : Contract) : Option (Nat × Nat × List (Nat × Nat × Ensure)) :=
  match c.outs with
  | [(run, r, .const n)] =>
    let part (e : Ensure) := e.part.bind fun (o, m) => if e.run == run && decide (o + m ≤ n) then some (o, m, e) else none
    if c.result.isNone && 0 < n then (listMapOption part c.ensures).map fun parts => (r, n, parts) else none
  | _ => none

/-- The promise that is of all `n` bytes of the array, where there is one and no other. -/
def ofAll (n : Nat) : List (Nat × Nat × Ensure) → Option Ensure
  | [(0, m, e)] => if m = n then some e else none
  | _ => none

/-- A called function has written there: what was known of these bytes is so no more. -/
def Sym.hide (s : Sym) (a : Area) (lo : Int) (n : Nat) : Sym := s.write ⟨a, Lin.const lo, Lin.const (n : Int), [], false⟩

/-- What the contract says of each of the parts, one after another. -/
def promisedParts (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (a : Area) (lo : Int) (quiet : Bool) (parts : List (Nat × Nat × Ensure)) : V Sym :=
  fold (fun t (o, m, e) => promised ctx env t e.value a (lo + o) m quiet) s parts

/-- A call of a function that writes the `n` bytes from the place `lo` of the area `a` on, and may read them. What it is given is known as values, and its
contract says of each of the parts what it holds. Where these are not all of the array, a piece that says nothing of it is written first. -/
def symCallArray (ctx : Ctx) (s : Sym) (c : Contract) (n : Nat) (parts : List (Nat × Nat × Ensure)) (a : Area) (lo : Int) (quiet : Bool) : V Sym :=
  match s.sp, calleeEnv ctx c true s c.args c.argRegs with
  | none, _ => refuse "at a call the stack pointer is not known"
  | _, none => refuse (notOneArray ctx c s)
  | some sp, some (env, s1) => do
    let t ← assumeCallRet ctx c (some env) s1 (s1.afterCall c sp)
    match ofAll n parts with
    | some e => promised ctx env t e.value a lo n quiet
    | none => promisedParts ctx env (t.hide a lo n) a lo quiet parts

/-- Where the `n` bytes lie that a called function is given to write: in a run given to write, or in the frame, above the stack pointer. -/
def arrayPlace (ctx : Ctx) (s : Sym) (sp : Int) (r n : Nat) : Option (Area × Int) :=
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match Lin.isConst off, ctx.outSize w with
    | some o, some size => if 0 ≤ o ∧ o + n ≤ size then some (.out w, o) else none
    | _, _ => none
  | _ => (frameAt s r).bind fun o => if sp ≤ o ∧ o + n ≤ 0 then some (.frame, o) else none

/-- The reads that the unknowns from `first` on are named for: four bytes each of the `n` bytes of an array that has this value. -/
def readsOf (first n : Nat) (v : SVal) : List (Nat × SVal × Row × Nat) := (List.range (n / 4)).map fun k => (first + k, v, Lin.const (4 * (k : Int)), 4)

/-- The array that was written last, by its words too: new unknowns, of which it is known what they are. Where the array has a value, each is the read of
four bytes of that. -/
def Sym.nameWords (ctx : Ctx) (s : Sym) (a : Area) (lo : Int) (n : Nat) (promises : List CallPromise) : Sym :=
  match s.mem with
  | p :: _ =>
    if p.area == a && Lin.isConst p.lo == some lo && Lin.isConst p.len == some (n : Int) then
      let (ids, t) := s.newWords (n / 4) promises
      let value := p.says.findSome? fun x => match x with
        | .value v st => if Lin.isConst st == some lo && mutValLen ctx v == some n then some v else none
        | _ => none
      ({ t with spans := (value.map (readsOf s.nvars n)).getD [] ++ t.spans } : Sym).write { p with says := p.says ++ [.words ids] }
    else s
  | [] => s

/-- Is each of the `n` bytes from the place `lo` of the area `a` on known as a part of a word now: of a word of the table, of a number of four bytes, or of an
array as it was at entry? -/
def wordsStand (s : Sym) (a : Area) (lo : Int) (n : Nat) : Bool :=
  (stretches s.facts a s.mem (Lin.const lo) (Lin.const (lo + n))).all fun t => match t.piece with
    | some p => p.hasWords || (p.num?.isSome && Lin.isConst p.len == some 4) || p.says.any fun x => match x with | .value (.inRun _) _ => true | _ => false
    | none => false

/-- Is the array that a call writes to be known by its words? Where it is known as a value too (`valued`), the proof says so. (With one promise the words come
beside the value. With several they come in its place, so a prover may have to try both.) -/
def namesWords (ctx : Ctx) (parts : List (Nat × Nat × Ensure)) (valued : Bool) : V Bool :=
  if valued then popWords fun _ => if parts.any fun (_, _, e) => ctx.advice.named e.value != "words" then "value" else if parts.length = 1 then "words" else "either"
  else pure true

/-- Where the `len` bytes lie that a called function is given to write, when their count is not written out: in a run given to write, or in the frame above the stack pointer. -/
def dynPlace (ctx : Ctx) (s : Sym) (sp : Int) (r : Nat) (len : Row) : V (Area × Row) :=
  let no := "a called function is given bytes to write that are not seen to lie in a run given to write, or in the frame in use"
  match findOut (s.reg r) ctx.contract.outs 0 with
  | some (.out w off) =>
    match ctx.contract.outs[w]? with
    | some (_, _, callerLen) => do
      entail s.facts (tightenRow off)
      entail s.facts (tightenRow len)
      entail s.facts (tightenRow (Lin.sub callerLen.row (Lin.add off len)))
      pure (.out w, off)
    | none => refuse no
  | _ =>
    match frameAt s r with
    | some cw =>
      if sp ≤ cw then do
        entail s.facts (tightenRow len)
        entail s.facts (tightenRow (Lin.sub (Lin.const (-cw)) len))
        pure (.frame, Lin.const cw)
      else refuse no
    | none => refuse no

/-- Check that every read-only region of `c` pointing into the caller's stack frame is disjoint from `[cw, cw + len)` (or allowed to share with `run`). -/
def frameReadDisjointDyn (c : Contract) (run : String) (s : Sym) (cw : Int) (len : Row) : Bool :=
  c.regions.all fun (ri, li) =>
    match frameAt s ri with
    | some cf =>
      let liRow := li.rowIn s
      c.mayShare run ri true ||
      (c.mayShare run ri false && plainEq s.facts (Lin.const cw) (Lin.const cf) && plainEq s.facts len liRow) ||
      atOnce s.facts (Lin.sub (Lin.const cw) (Lin.add (Lin.const cf) liRow)) ||
      atOnce s.facts (Lin.sub (Lin.const cf) (Lin.add (Lin.const cw) len))
    | none => true

/-- One `ensures` of a called function that writes an array whose length is given with it: `lo` and `hi` lie in `[0, len)`, and the elements of `[lo, hi)` stand at `base + lo`. -/
def promisedDyn (ctx : Ctx) (env : List (String × SVal)) (a : Area) (base len : Row) (quiet : Bool) (s : Sym) (e : Ensure) : V Sym :=
  match e.value.each? with
  | some (of, b, x, first, last) => do
    let num (e : SExpr) (s : Sym) : V (Row × Sym) := do
      let (v, s) ← seval ctx env s e
      numberV ctx (opener ctx DEEP) s v
    let (elo, s) ← num e.lo s
    let (ehi, s) ← num e.hi s
    let (efirst, s) ← num first s
    let (elast, s) ← num last s
    let (ef, el) := (Lin.scale of efirst, Lin.scale of elast)
    each (entail s.facts) ([Lin.sub ef elo, Lin.sub elo ef, Lin.sub el ehi, Lin.sub ehi el].filter fun r => Lin.isConst r != some 0)
    each (entail s.facts) ([elo, Lin.sub ehi elo, Lin.sub len ehi].filter fun r => !(Lin.isConst r).any (0 ≤ ·))
    pure (s.write ⟨a, Lin.add base elo, Lin.sub ehi elo, [.made ⟨env, x, b, ANY / of, of⟩ none base], quiet⟩)
  | none =>
    match e.part with
    | some (o, n) => do
      let (elo, ehi) := (Lin.const (o : Int), Lin.const ((o + n : Nat) : Int))
      each (entail s.facts) ([Lin.sub len ehi].filter fun r => !(Lin.isConst r).any (0 ≤ ·))
      match ← evalMut ctx n (.place true) MUT_FUEL env s e.value with
      | (.inl v, s) =>
        let start := Lin.add base elo
        pure (s.write ⟨a, start, Lin.const (n : Int), [.value v start], quiet⟩)
      | (.inr _, _) => refuse "a called function's `ensures` of an array whose length is given with it has to say each element by its number"
    | none => refuse "a called function's `ensures` of an array whose length is given with it has to say each element by its number"

/-- A call of a function that writes one array whose length is given with it (or whose `ensures` bounds are not constants), and may read it. -/
def symCallDyn (ctx : Ctx) (s : Sym) (sp : Int) (c : Contract) (quiet : Bool) : V Sym :=
  let no := "a called function that writes for its caller, but not one array of which its contract says by numbers what each part holds: not here yet"
  match c.outs with
  | [(run, r, len)] =>
    if c.result.isSome || !c.ensures.all (fun e => e.run == run && (e.value.each?.isSome || e.part.isSome)) then refuse no
    else do
      let lenRow := len.rowIn s
      let (a, lo) ← dynPlace ctx s sp r lenRow
      if !c.inouts.isEmpty && !a.readable ctx then refuse "a called function is given an array to change that this function is given only to write"
      else if a == .frame && !frameReadDisjointDyn c run s (Lin.isConst lo |>.getD 0) lenRow then refuse "a called function is given bytes of the frame to write that it is given to read too"
      else match calleeEnv ctx c true s c.args c.argRegs with
        | none => refuse (notOneArray ctx c s)
        | some (env, s1) => do
          let t ← assumeCallRet ctx c (some env) s1 (s1.afterCall c sp)
          let t := t.write ⟨a, lo, lenRow, [], false⟩
          fold (promisedDyn ctx env a lo lenRow quiet) t c.ensures
  | _ => refuse no

/-- A call of a function that writes one array for its caller, and may read it. What the array holds afterwards is known as values, where all that the function is
given is; and by its words, where these are known. Where both are, the proof says whether to go by words: one promise of all the array then gives both, and
promises of its parts give the words alone. -/
def symCallWrites (ctx : Ctx) (s : Sym) (c : Contract) (quiet : Bool) : V Sym :=
  match s.sp, c.writes with
  | none, _ => refuse "at a call the stack pointer is not known"
  | some sp, none => symCallDyn ctx s sp c quiet
  | some sp, some (r, n, parts) =>
    match arrayPlace ctx s sp r n with
    | none =>
      let dynOut : Bool := match findOut (s.reg r) ctx.contract.outs 0 with
        | some (.out w off) => match ctx.contract.outs[w]? with
          | some (_, _, cap) => (Lin.isConst off).isNone || (Lin.isConst cap.row).isNone
          | none => false
        | _ => false
      if dynOut then symCallDyn ctx s sp c quiet
      else refuse s!"a called function is given {n} bytes to write that are not seen to lie in a run given to write, or in the frame in use"
    | some (a, lo) =>
      let changes := !c.inouts.isEmpty
      if changes && !a.readable ctx then refuse "a called function is given an array to change that this function is given only to write"
      else if a == .frame && !frameReadDisjoint c s lo n then refuse "a called function is given bytes of the frame to write that it is given to read too"
      else do
        let valued := (calleeEnv ctx c true s c.args c.argRegs).isSome
        let words ← namesWords ctx parts valued
        let plan := if words && !(valued && changes && !wordsStand s a lo n) then callWords ctx s c changes ⟨a, lo, n⟩ parts else .error "not asked for"
        match plan with
        | .ok (s1, plan) =>
          if valued && (ofAll n parts).isSome then do
            let t ← symCallArray ctx { s1 with tab := plan.tab } c n parts a lo quiet
            pure (t.nameWords ctx a lo n plan.promises)
          else assumeCallRet ctx c none s1 (s1.afterCallW c sp plan quiet)
        | .error what => if valued then symCallArray ctx s c n parts a lo quiet else refuse s!"{notOneArray ctx c s}; and by its words: {what}"

/-! ## What a called function's contract asks of its arguments -/

/-- Where the array of that name begins, and how many bytes it has, by what the registers hold. (`Contract.bufSpan`) -/
def spanRow (c : Contract) (reg : Nat → Row) (name : String) : Option (Row × Row) := (c.runs.find? (·.name == name)).map fun a => (reg a.base, a.len.at reg)

/-- Check that `[b, b + l)` lies within caller buffer `name`'s entry extent. -/
def subSpanOf (ctx : Ctx) (s : Sym) (b l : Row) (name : String) : Bool :=
  match spanRow ctx.contract Lin.var name with
  | some (bu, lu) =>
    atOnce s.facts (Lin.sub b bu) && atOnce s.facts (Lin.sub (Lin.add bu lu) (Lin.add b l))
  | none => false

/-- Check that `[b, b + l)` lies inside this function's stack frame `[sp, 0)`. -/
def inFrameSpan (s : Sym) (b l : Row) : Bool :=
  match s.sp, Lin.isConst (Lin.sub b (Lin.var RSP)) with
  | some sp, some cf => decide (sp ≤ cf) && plain s.facts (Lin.sub (Lin.const (-cf)) l)
  | _, _ => false

/-- Check that `[b, b + l)` lies within some caller buffer parameter (`bytes`, `out`, `inout`). -/
def anyBufSubSpan (ctx : Ctx) (s : Sym) (b l : Row) : Bool :=
  ctx.contract.runs.any fun a => subSpanOf ctx s b l a.name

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

/-- Each argument of which the called function's contract says so is seen to be a multiple of that many bytes, at a call or a tail call. -/
def callAlignsOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit :=
  match c.aligns.find? fun (x, al) => al != 0 && (c.regOf x).any fun r => !isAligned ctx.contract (s.reg r) al with
  | some (x, al) => refuse s!"argument `{x}` is not shown to be {al}-byte aligned"
  | none => pure ()

/-- Two arguments of the called function are seen to have no block of `L` bytes in common, or one of these is no argument of it. -/
def argsApart (ctx : Ctx) (s : Sym) (c : Contract) (x y : String) (L : Nat) : Bool :=
  match spanRow c s.reg x, spanRow c s.reg y with
  | some (bx, lx), some (by_, ly) => disjointPairOk ctx s bx lx by_ ly L
  | _, _ => (c.regOf x).isNone || (c.regOf y).isNone

/-- The contract says of each array that the function may write and each that it is given to read that they have no byte in common. -/
def Contract.exclusive (c : Contract) : Bool :=
  decide (c.args.map (·.1)).Nodup && c.runs.all fun a => decide (a.mode = .read) || c.runs.all fun b => decide (b.mode ≠ .read) || c.disjoint.contains (a.name, b.name, 1) || c.disjoint.contains (b.name, a.name, 1)

/-- The same of each two arguments of which the called function's contract says that they are so. Where two arrays that this function is given may have bytes in common, that is
how it is known that the called one is given none twice. -/
def callDisjointOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit :=
  match c.disjoint.find? fun (x, y, L) => L != 0 && !argsApart ctx s c x y L with
  | some (x, y, L) => refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
  | none => if ctx.contract.shared.isEmpty || c.exclusive then pure () else refuse "a called function that lets two arrays have bytes in common: not here yet"

/-- The arguments of `c` that `c.asks` mentions, resolved to caller `SVal`s. -/
def callAsksEnv (ctx : Ctx) (s : Sym) (c : Contract) : V (List (String × SVal) × Sym) :=
  if !c.asksOk ctx.defs then refuse "a called function's contract uses definitions other than this statement's"
  else
    let used := (c.args.zip c.argRegs).filter fun (a, _) => c.asks.any fun e => !e.namesOk (· != a.1) []
    match calleeEnv ctx c true s (used.map (·.1)) (used.map (·.2)) with
    | none => refuse (notOneArray ctx c s)
    | some given => pure given

/-- Show every assertion in `c.asks` at a call or tail call. -/
def callAsksOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit :=
  if c.asks.isEmpty then pure () else do
    let (env, s1) ← callAsksEnv ctx s c
    let _ ← establishAll true ctx env s1 c.asks
    pure ()

/-- Stack budget, parameter alignments, and recursive `decreases` at a call, before `c.asks`. -/
def callPreHead (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V Unit := do
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some sp => stackFitsM ctx s sp c
  callAlignsOk ctx s c
  if ctx.selfName == some name then
    match c.decreases with
    | some d =>
      match c.regOf d with
      | some r => entail s.facts (Lin.sub (Lin.sub (Lin.var r) (s.reg r)) (Lin.const 1))
      | none => refuse "recursive call: decreasing argument is not a parameter of the function"
    | none => refuse "recursive call: function has no `decreases` argument"
  else pure ()

/-- Check stack budget, alignments, recursive decrease, and callee `asks`. -/
def callPreOk (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V Unit := do
  callPreHead ctx s name c
  callAsksOk ctx s c

/-- What a called function is given, by the names of its contract, where what it promises beside equations speaks of it. -/
def givenAtCall (ctx : Ctx) (s : Sym) (c : Contract) : V (List (String × SVal) × Sym) :=
  if c.postFacts.isEmpty then pure ([], s) else
  match s.sp with
  | none => refuse "at a call the stack pointer is not known"
  | some _ =>
    match calleeEnv ctx c true s c.args c.argRegs with
    | none => refuse (notOneArray ctx c s)
    | some given => pure given

/-- A called function writes an array for its caller, or nothing. -/
def symCallRule (ctx : Ctx) (s : Sym) (c : Contract) (quiet : Bool) : V Sym :=
  if c.outs.isEmpty && c.ensures.isEmpty then symCallPlain ctx s c else symCallWrites ctx s c quiet

/-- What a call does, and what the called function was given. -/
def symCall' (ctx : Ctx) (s : Sym) (c : Contract) (quiet : Bool) : V (List (String × SVal) × Sym) := do
  let (given, s) ← givenAtCall ctx s c
  let s' ← symCallRule ctx s c quiet
  pure (given, s')

/-- Where a run lies that a function called in this state is given to write. -/
def runLies (ctx : Ctx) (s : Sym) (c : Contract) (run : String) : Option (Area × Int) :=
  match s.sp, c.outs.find? (·.1 == run) with
  | some sp, some (_, r, .const n) => arrayPlace ctx s sp r n
  | _, _ => none

/-- The state after a call, in which what it promises beside equations is known. `s0`: the state at the call. -/
def promisesKnown (ctx : Ctx) (c : Contract) (s0 : Sym) (given : List (String × SVal)) (s : Sym) : V Sym := do
  if c.postFacts.isEmpty then pure s else
  let (left, s) ← leftAt ctx (runLies ctx s0 c) c.places s
  fold (suppose true ctx (c.withResult (.lin (s.reg c.retReg)) (left ++ given))) s c.postFacts

/-- Does this function's contract cover processor feature `what`, by the table's declared feature order? -/
def needCovered (ctx : Ctx) (what : String) : Bool :=
  ctx.contract.needs.any fun h => featureCovers ctx.features h what

/-- What a called function needs of the processor (`needs avx512`), this function's contract covers too (under the
table's feature order). (The machine of the account has every row of the table,
so no theorem asks this. A reader of this function's contract is told what processor it wants, and that must
cover both its own instructions and the functions it calls.) -/
def needsOf (ctx : Ctx) (c : Contract) : V Unit :=
  if c.needs.all (needCovered ctx) then pure ()
  else refuse "a called function needs a processor feature the caller's contract does not cover"

/-- Are the `n` bytes where the register points known not to depend on what is kept out of the trace: in the frame, or in an array that this function may change? -/
def arrayQuiet (ctx : Ctx) (s : Sym) (r n : Nat) : Bool :=
  (match frameAt s r with
   | some o => quietAt s.facts .frame (Lin.const o) (Lin.const (o + (n : Int))) s.mem
   | none => false) ||
  match callerMutAt ctx s r n with
  | some (_, _, _, quiet) => quiet
  | none => false

/-- Is `(r, l)` a clean whole region, a clean sub-slice of a clean caller read-only region,
or a fixed-size slice inside an unmarked frame byte interval above the live stack pointer? -/
def runClean (ctx : Ctx) (s : Sym) (r : Nat) (l : RegionLen) : Bool :=
  let lenClean := match l with | .reg lr _ => s.q.regq.contains lr | .const _ => true
  let lenRow := l.rowIn s
  s.q.regq.contains r && lenClean &&
  match findRun ctx s r lenRow true with
  | some j =>
    match ctx.contract.regions[j]? with
    | some (base, _) => !ctx.contract.hiddenAt base
    | none => false
  | none =>
    match findRunSlice ctx s r lenRow true with
    | some (j, _, _) =>
      match ctx.contract.regions[j]? with
      | some (base, _) => !ctx.contract.hiddenAt base
      | none => false
    | none =>
      (match l with
       | .const n => arrayQuiet ctx s r n
       | .reg .. => false) || (entryMutAt ctx s r lenRow true).isSome

/-- Is `x` a callee argument whose value at the call is already unmarked in `s`? -/
def callArgClean (ctx : Ctx) (s : Sym) (c : Contract) (x : String) : Bool :=
  let rec go : List (String × Kind) → List Nat → Bool
    | (n, .number) :: args, r :: regs => if n == x then s.q.regq.contains r else go args regs
    | (_, .array .out _) :: args, _ :: regs => go args regs
    | (n, .array m e) :: args, r :: regs =>
      if n == x then (c.lenOf e).any fun l => if m = .read then runClean ctx s r l else s.q.regq.contains r && l.const?.any (arrayQuiet ctx s r)
      else go args regs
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

/-- First `.number` argument of `c` in register `r0` (provided no earlier argument shares its name). -/
def callerNumName (c : Contract) (r0 : Nat) : Option String :=
  let rec go (seen : List String) : List (String × Kind) → List Nat → Option String
    | (x, .number) :: args, r :: regs => if r == r0 && !seen.contains x then some x else go (x :: seen) args regs
    | (x, _) :: args, _ :: regs => go (x :: seen) args regs
    | _, _ => none
  go [] c.args c.argRegs

/-- Name of the `j`-th run of `c.regions` (provided no earlier argument shares its name). -/
def callerRegionName (c : Contract) (j : Nat) : Option String :=
  let rec go (seen : List String) : List (String × Kind) → List Nat → Nat → Option String
    | (x, .array .read e) :: args, _ :: regs, k =>
      if (c.lenOf e).isSome then if k == j && !seen.contains x then some x else go (x :: seen) args regs (k + 1)
      else go (x :: seen) args regs k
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
    | (_, .array .out _) :: args, _ :: regs => go args regs
    | (n, .array m e) :: args, r :: regs =>
      if n == x then
        if m = .read ∧ ctx.contract.shared = [] then
          match (c.lenOf e).bind fun l => findRun ctx s r (l.rowIn s) with
          | some j => (callerRegionName ctx.contract j).map .name
          | none => none
        else none
      else go args regs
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

/-- Is a callee expression `e` guaranteed to take the same value in any two runs agreeing at this call? -/
def callExprClean (ctx : Ctx) (s : Sym) (c : Contract) (e : SExpr) : Bool :=
  callAllClean ctx s c [] e ||
  (!hasSelect ctx.code &&
    match substCallExpr ctx s c [] e with
    | some e' => ctx.contract.traceClean e'
    | none => false)

/-- What the called function writes depends on nothing that is kept out of the trace: its contract computes all of it from what its own trace may
depend on, or from what this function gives it here and may show. -/
def callWritesClean (ctx : Ctx) (s : Sym) (c : Contract) : Bool :=
  c.writesOnly fun e => c.traceClean e || callExprClean ctx s c e

/-- A call (after `symKnow`): what the called function's contract asks is so, what it promises is known then, and what has to lie apart does. -/
def symCall (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V (List (String × SVal) × Sym) := do
  callPreOk ctx s name c
  let r ← symCall' ctx s c (callWritesClean ctx s c)
  callDisjointOk ctx s c
  pure r

/-- The callee may base its trace on certain registers, buffers and expressions. Show that those inputs
respect the caller's trace contract. -/
def callQuiet (ctx : Ctx) (s : Sym) (c : Contract) : Bool :=
  c.cleanAtEntry.all s.q.regq.contains &&
  c.inouts.all (fun x => c.hidden.contains x.1 || x.2.2.const?.any (arrayQuiet ctx s x.2.1) || (entryMutAt ctx s x.2.1 (x.2.2.rowIn s) true).isSome) &&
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
`cleanRet` holds; and each register a callee keeps that was not marked before. -/
def afterCallQ (cleanRet : Bool) (c : Contract) (s : Sym) : SMarks :=
  { regq := (if cleanRet then [c.retReg, RSP] else [RSP]) ++ s.q.regq.filter c.keeps.contains }

def callTraceRefusal (s : Sym) (c : Contract) : String :=
  match c.cleanAtEntry.find? (fun r => !s.q.regq.contains r) with
  | some r => s!"the callee's contract lets its trace depend on {c.regName r}, which may depend on values kept out of the trace by the caller"
  | none => "cannot show that the callee's buffers, frame writes and trace expressions respect the caller's trace contract"

/-- The machine and return link agree. The stack pointer has moved from entry by a multiple of 16 bytes on AArch64 or 8 on x86-64. -/
def callFits (ctx : Ctx) (s : Sym) (i : Instr) (c : Contract) : Bool :=
  c.arm64 == ctx.contract.arm64 && (callLink i == c.link &&
    match s.sp with
    | some sp => decide (sp % (if c.arm64 then 16 else 8) = 0)
    | none => false)

/-- Check whether a tail call to `c` is valid at state `s`: non-self target, same architecture, stack pointer
restored to entry (`sp = 0`) and clean, AArch64 link register restored and clean, every register and
vector register this function promises to preserve restored and also preserved by `c`. (With the stack pointer at entry no byte of
the frame can be handed on: the rules for calls refuse it.) -/
def tailFits (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : Bool :=
  ctx.selfName != some name &&
  c.arm64 == ctx.contract.arm64 &&
  s.sp == some 0 &&
  s.q.regq.contains RSP &&
  (!ctx.contract.arm64 || (s.reg LINK == Lin.var LINK && s.q.regq.contains LINK)) &&
  (ctx.contract.keeps.all fun r => s.reg r == Lin.var r && c.keeps.contains r) &&
  (ctx.contract.keepsVec.all fun v => s.vecIntact.contains v && c.keepsVec.contains v)

/-- Stack budget and alignments at a tail call (`extra = 0`), before `c.asks`. -/
def tailPreHead (ctx : Ctx) (s : Sym) (c : Contract) : V Unit := do
  stackFitsMAt ctx s 0 0 c
  callAlignsOk ctx s c

/-- Entry preconditions at a tail call: callee stack fits with zero extra return-address slot (`extra = 0`),
plus callee `aligns` and `asks`. -/
def tailPreOk (ctx : Ctx) (s : Sym) (c : Contract) : V Unit := do
  tailPreHead ctx s c
  callAsksOk ctx s c

/-- A tail call: checks `tailFits`, `needsOf`, `tailPreOk`, `symCall'`, `callDisjointOk`,
`callQuiet`, `resultFollowsTrace` on `retReg`, and `symReturn` on the resulting post-call state. -/
def symTail (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : V Unit := do
  if !tailFits ctx s name c then
    refuse "a tail call requires the same machine, sp at entry, and preserved registers and link restored and kept by the callee"
  else do
    needsOf ctx c
    rowsWanted s.facts (ctx.advice.call s c)
    tailPreOk ctx s c
    let (given, s') ← symCall' ctx s c (callWritesClean ctx s c)
    callDisjointOk ctx s c
    if !callQuiet ctx s c then
      refuse s!"at a tail call, {callTraceRefusal s c}"
    else
      let cleanRet := callReturnsClean ctx s c
      let q' := afterCallQ cleanRet c s
      if ctx.contract.resultFollowsTrace && !q'.regq.contains ctx.contract.retReg then
        refuse "at a tail call, the returned value may depend on data kept out of the trace"
      else do
        let g ← promisesKnown ctx c s given s'
        symReturn ctx { g with q := q' }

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
      needsOf ctx c
      rowsWanted s.facts (ctx.advice.call s c)
      let (given, s') ← symCall ctx s name c
      if !callQuiet ctx s c then
        refuse s!"at a call, {callTraceRefusal s c}"
      else
        let g ← promisesKnown ctx c s given s'
        pure [({ g with q := afterCallQ (callReturnsClean ctx s c) c s }, .at i.next)]
  | none =>
    match tailTarget i with
    | some name =>
      match ctx.callees.lookup name with
      | none => refuse s!"a tail call of {name}, which is not a function shown before this one"
      | some c => do
        symTail ctx s name c
        pure []
    | none => symInstr ctx s i

/-- The same state. What its registers hold, each a question to all the instructions before, is worked out once. -/
def Sym.worked (s : Sym) : Sym :=
  let before := s.reg
  let held := Array.ofFn fun r : Fin 32 => before r
  { s with reg := fun r => if h : r < held.size then held[r] else before r }

/-- An instruction: check its processor feature requirement (same coverage rule as calls), then run it. -/
def symNext (ctx : Ctx) (s : Sym) (i : Instr) : V (List (Sym × Next)) :=
  let s := s.worked
  match i.need with
  | some what =>
    if !needCovered ctx what then
      refuse s!"instruction needs `{what}` of the processor, which this function's contract does not cover"
    else symNextBody ctx s i
  | none => symNextBody ctx s i

def Place.genFrameVars (p : Place) : List Int :=
  (p.frameVars.filter fun no => !p.frameKeep.contains no.2).map Prod.snd

def frameVarsPresent (fvs : List (String × Int)) (s : Sym) : Bool :=
  fvs.all fun no => (cellAt s no.2).isSome

abbrev localEnv (ctx : Ctx) (names : List (String × Nat)) (frameVars : List (String × Int)) (s : Sym) : List (String × SVal) :=
  names.map (fun (n, r) => (n, SVal.lin (s.reg r))) ++
  frameVars.map (fun (n, o) => (n, SVal.lin ((cellAt s o).getD (Lin.const 0)))) ++
  symEnv ctx.contract

def placeEnv (ctx : Ctx) (p : Place) (s : Sym) : List (String × SVal) :=
  localEnv ctx p.names p.frameVars s

/-- What is known at entry before `asks`: each register a number below 2^64; the frame the contract allows and
the return address lie in memory; so does each run given, to read or to write.
An arithmetic proof cites the rows themselves, not their positions in this list. -/
def entryFacts (ctx : Ctx) : List Row :=
  ((List.range ctx.nreg).map ranged).flatten ++
  [Lin.sub (Lin.var RSP) (Lin.const ctx.contract.stack), Lin.sub (Lin.const (2 ^ 64 - 1 - (ctx.contract.slot : Int))) (Lin.var RSP)] ++
  (ctx.contract.regions.map fun (base, len) => Lin.sub (Lin.sub (Lin.const (2 ^ 64)) (Lin.var base)) len.row) ++
  (ctx.contract.outs.map fun (_, base, len) => Lin.sub (Lin.sub (Lin.const (2 ^ 64)) (Lin.var base)) len.row)

def entrySym (ctx : Ctx) : Sym :=
  { reg := Lin.var, zf := .unknown, cf := .unknown, facts := entryFacts ctx ++ ({} : Facts), spans := [], spec := [], nvars := ctx.nreg,
    mem := (ctx.contract.outs.zipIdx.filter fun (o, _) => ctx.contract.inouts.contains o).map fun ((x, _, len), w) =>
      ⟨.out w, Lin.const 0, len.row, .value (.inRun w) (Lin.const 0) :: ((ofGiven ctx (.inRun w)).map fun l => .made l none (Lin.const 0)).toList,
        !ctx.contract.hidden.contains x⟩,
    vecIntact := ctx.contract.keepsVec,
    q := { regq := ctx.contract.cleanAtEntry ++ ctx.contract.link.toList } }      -- (and the register that holds the address to return to, where one does)

/-- Check whether one word-table node at index `i` is well-formed over variables `< n`. -/
def nodeOk (n i : Nat) : Node → Bool
  | .atom r => decide (r.coeff.length ≤ n)
  | .shift .rotr a k => decide (a < i) && decide (k ≤ 32)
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

/-- Where an array begins, and its length from there on. -/
def arrayAt (ctx : Ctx) : String ⊕ Int → Option (Area × Int × RegionLen)
  | .inl run => (findOutNamed run ctx.contract.outs 0).map fun (w, len) => (.out w, 0, len)
  | .inr o => if -(ctx.contract.stack : Int) ≤ o ∧ o ≤ 0 then some (.frame, o, .const (-o).toNat) else none

def placeAt (ctx : Ctx) (arr : String ⊕ Int) (off sz : Nat) : Option (Area × Int) :=
  (arrayAt ctx arr).bind fun (a, base, len) => if validWidth sz && len.const?.any (off + sz ≤ ·) then some (a, base + (off : Int)) else none

def placesDisjoint (ctx : Ctx) (frameVars : List (String × Int)) : List (String × (String ⊕ Int) × Nat × Nat × Bool) → Bool
  | [] => true
  | (x, arr, off, sz, _) :: rest =>
    (placeAt ctx arr off sz).any fun (a, lo) =>
      (a != .frame || frameVars.all fun (_, fo) => decide (lo + (sz : Int) ≤ fo) || decide (fo + 8 ≤ lo)) &&
      (rest.all fun (x', arr', off', sz', _) => x' != x && (placeAt ctx arr' off' sz').any fun (a', lo') =>
        a != a' || decide (lo + (sz : Int) ≤ lo') || decide (lo' + (sz' : Int) ≤ lo)) &&
      placesDisjoint ctx frameVars rest

def atQuiet (ctx : Ctx) (quiet : Bool) : Bool := quiet || (ctx.resultPass && ctx.contract.hidden.isEmpty)

def loadPlaceAt (ctx : Ctx) (kind : String) (pc : Nat) : List (String × (String ⊕ Int) × Nat × Nat × Bool) → Sym → V (List (String × SVal) × Sym)
  | [], s => pure ([], s)
  | (x, arr, off, sz, quiet) :: more, s =>
    match placeAt ctx arr off sz with
    | none => refuse s!"at the {kind} {pc} `{x}` is not within a written array or the frame"
    | some (a, lo) => do
      let (r, s) ← loadAt ctx a s (Lin.const lo) sz
      if atQuiet ctx quiet && !quietAt s.facts a (Lin.const lo) (Lin.const (lo + (sz : Int))) s.mem then
        refuse s!"at the {kind} {pc} what `{x}` holds may depend on values kept out of the trace"
      else do
        let (env, s) ← loadPlaceAt ctx kind pc more s
        pure ((x, .lin r) :: env, s)

def generalPlaceEnv (ctx : Ctx) (p : Place) (baseNvars : Nat) (g : Sym) : List (String × SVal) :=
  let pBase := baseNvars + ctx.nreg + p.genFrameVars.length
  (p.places.zipIdx.map fun ((x, _), k) => (x, .lin (Lin.var (pBase + k)))) ++ placeEnv ctx p g

/-- The state that stands for every coming to the place on a path that first came there in `s`: the kept
registers, kept vector registers, the frame and the runs given to write as in `s`, every other register any number
below 2^64. What `s` knows of the unknowns it has (its facts, the bytes of the runs given, the values of uses of
definitions) is still so: those unknowns are what they were. -/
def Sym.general (ctx : Ctx) (p : Place) (s : Sym) : Sym :=
  let n := ctx.nreg
  let fBase := s.nvars + n
  let gSlots := p.genFrameVars
  let pBase := fBase + gSlots.length
  let (before, unknowns) := (s.reg, s.nvars)
  { reg := fun r => if p.keep.contains r then before r else Lin.var (unknowns + r),
    zf := .unknown, cf := .unknown,
    spans := s.spans, spec := s.spec,
    nvars := pBase + p.places.length,
    -- (a slot or array place that the place names and does not keep holds any number of its width)
    mem :=
      let front :=
        (p.places.zipIdx.filterMap fun ((_, arr, off, sz, quiet), k) =>
          (placeAt ctx arr off sz).map fun (a, lo) =>
            ⟨a, Lin.const lo, Lin.const (sz : Int), [.num (Lin.var (pBase + k))], atQuiet ctx quiet⟩) ++
        (List.range gSlots.length).map (fun k =>
          let o := gSlots.getD k 0
          let (lo, hi) := (Lin.const o, Lin.const (o + 8))
          ⟨.frame, lo, Lin.const 8, [.num (Lin.var (fBase + k))], quietAt s.facts .frame lo hi s.mem⟩)
      front ++ s.mem.filter fun q => !front.any (·.under q),
    tab := s.tab,   -- (kept vector registers from `first.vec` survive; other vectors are said by the place's lanes)
    vec := s.vec,
    vecIntact := s.vecIntact,
    known := s.known, choices := s.choices,
    facts :=
      (((List.range n).filter fun r => !p.keep.contains r).map fun r => ranged (s.nvars + r)).flatten ++
      ((List.range gSlots.length).map fun k => ranged (fBase + k)).flatten ++
      (p.places.zipIdx.map fun ((_, _, _, sz, _), k) =>
        [Lin.var (pBase + k), Lin.sub (Lin.const (((256 ^ sz : Nat) : Int) - 1)) (Lin.var (pBase + k))]).flatten ++
      s.facts }

/-! ### What a place says of vector registers -/

/-- Where the array begins that a place speaks of, and its length from there on. -/
def PlaceArray.place (ctx : Ctx) (c : PlaceArray) : Option (Area × Int × RegionLen) := arrayAt ctx c.array

/-- Is it a list, by its text? Then it is shown element by element, and any part of it may be said. Any other is one value, of which all has to be said. -/
def PlaceArray.isList (ctx : Ctx) (c : PlaceArray) : Bool := isEach ctx c.what

/-- Why it is refused that what the array holds there may show in the trace. -/
def PlaceArray.mayShow (p : Place) (c : PlaceArray) : String :=
  s!"at the place {p.pc} what `{match c.array with | .inl run => run | .inr o => toString o}` holds may depend on values kept out of the trace"

/-- What a place says of an array, worked out in the state `s`, where it is a list, or one value that is a list in the end, `x` (whose names stand for what
`names` has): where the array is, from which byte to before which, and the list, with the use of a definition that gives its bytes. (`env`: what the names of
the place stand for.) -/
def PlaceArray.said (ctx : Ctx) (env names : List (String × SVal)) (x : SExpr) (s : Sym) (c : PlaceArray) :
    V ((Area × Int × RegionLen) × Row × Row × Each × Option (String × List SVal) × Sym) :=
  match c.place ctx with
  | none => refuse "a place says what is held by what is no run given to write, and no part of the frame"
  | some at_ => do
    let (lo, s) ← seval ctx env s c.lo
    let (lo, s) ← numberV ctx (opener ctx DEEP) s lo
    let (hi, s) ← seval ctx env s c.hi
    let (hi, s) ← numberV ctx (opener ctx DEEP) s hi
    let (l, by_, s) ← eachOf ctx "a place says that an array holds what is no list made thing by thing from 0 on" LIST 1 names s x
    pure (at_, lo, hi, l, by_, s)

/-- What is to be shown of this state, so that the array holds this part of the list. -/
def listStart (ctx : Ctx) (p : Place) (env names : List (String × SVal)) (x : SExpr) (s : Sym) (c : PlaceArray) : V ((Listed × List Owed) × Sym) := do
  let ((a, o, len), lo, hi, l, _, s) ← c.said ctx env names x s
  let (m, first, last) := ((⟨a, o, l, false⟩ : Listed), Lin.add (Lin.const o) lo, Lin.add (Lin.const o) hi)
  if [first, last].any fun t => (m.before s t).all (·.2 != 0) then
    refuse s!"a place says what an array holds from within an element on, or up to within one: its elements are of {l.eb} bytes"
  else do
    entail s.facts lo                                             -- (both the array and the list have these bytes)
    match len with
    | .const n => entail s.facts (Lin.sub (Lin.const (min n (l.n * l.eb) : Nat)) hi)
    | .reg .. => do
      entail s.facts (Lin.sub len.row hi)
      entail s.facts (Lin.sub (Lin.const (l.n * l.eb : Nat)) hi)
    if c.quiet && !quietAt s.facts a first last s.mem then refuse (c.mayShow p)
    else pure ((m, [.part first last]), s)

/-- Where the place says all of what an array holds, from 0 to a number: where the array begins, and how many bytes that is. -/
def PlaceArray.whole (ctx : Ctx) (c : PlaceArray) : Option (Area × Int × Nat) :=
  match c.all, c.place ctx, c.lo, c.hi with
  | true, some (a, o, .const n), .num 0, .num h => if 0 ≤ h ∧ h ≤ n then some (a, o, h.toNat) else none
  | _, _, _, _ => none

/-- Why it is refused that the place does not say so of one value, or says so where that is not all. -/
def NOT_ALL : String := "a place says that an array holds one value: then it has to say all of it, from 0 to the number of its bytes"
def NOT_THE_END : String := "a place says that this is all of what an array holds: then it goes from 0 to the number of its bytes"

/-- What is to be shown of this state, so that the array holds what the place says. Of a list that is said thing by thing. One value is compared with what is
known of the array as one, and nothing is left to show; where it is a list in the end, or nothing is known of the array as one, it is shown thing by thing. -/
def arrayStart (ctx : Ctx) (p : Place) (env : List (String × SVal)) (s : Sym) (c : PlaceArray) : V (Option (Listed × List Owed) × Sym) :=
  let list (names : List (String × SVal)) (x : SExpr) (s : Sym) := do
    let (m, s) ← listStart ctx p env names x s c
    if c.all && c.whole ctx != some (m.1.a, m.1.o, m.1.list.n * m.1.list.eb) then refuse NOT_THE_END else pure (some m, s)
  if c.isList ctx then list env c.what s
  else match c.whole ctx with
  | none => refuse NOT_ALL
  | some (a, o, n) => do
    let stand (words : Sym) := n % 4 == 0 && o % 4 == 0 && wordsStandAt ctx (namesOnWords ctx.contract env) words a o n c.what
    if ← popWords fun _ => ctx.advice.placed c.what fun _ => stand (s.touchAt ctx o n a) then
      let words := s.touchAt ctx o n a
      if !stand words then refuse s!"the words that an array holds at the place {p.pc} are not seen to be the ones that it says"
      else if c.quiet && !quietAt s.facts a (Lin.const o) (Lin.const (o + n)) s.mem then refuse (c.mayShow p) else pure (none, words)
    else do
      match ← sameAt ctx env s a o n c.what with
      | (some (known, none), s) => if c.quiet && !known then refuse (c.mayShow p) else pure (none, s)
      | (some (_, some (names, x)), s) => list names x s
      | (none, s) => list env c.what s

/-- What the place says an array holds is so of this state. -/
def arrayShown (ctx : Ctx) (p : Place) (env : List (String × SVal)) (s : Sym) (c : PlaceArray) : V Sym := do
  match ← arrayStart ctx p env s c with
  | (none, s) => pure s
  | (some (m, owed), s) => shows ctx m owed s

/-- In the state that stands for every coming to the place: what the place says an array holds is taken as known. -/
def supposeArray (ctx : Ctx) (env : List (String × SVal)) (g : Sym) (c : PlaceArray) : V Sym :=
  let list (names : List (String × SVal)) (x : SExpr) (g : Sym) := do
    let ((a, o, _), lo, hi, l, by_, g) ← c.said ctx env names x g
    pure (g.write ⟨a, Lin.add (Lin.const o) lo, Lin.sub hi lo, [l.says ctx by_ (Lin.const o)], c.quiet⟩)
  if c.isList ctx then list env c.what g
  else match c.whole ctx with
  | none => refuse NOT_ALL
  | some (a, o, n) => do
      match ← evalMut ctx n (.place true) MUT_FUEL env g c.what with
      | (.inl v, g) =>
        let g := g.lay a (Lin.const o) n c.quiet v
        match c.what with
        | .call f args =>
          if n % 4 != 0 then pure g else if !(← popWords fun _ => ctx.advice.named c.what) then pure g else
          let g := { g with tab := withUnread ctx g g.tab (namesOnWords ctx.contract env) args }
          match callPromise ctx g g.tab (namesOnWords ctx.contract env) 0 (n / 4) f args with
          | .ok p => pure (g.nameWords ctx a o n [p])
          | .error _ => pure g
        | _ => pure g
      | (.inr (names, x), g) => list names x g

/-- The state that stands for every coming to the place `p`, where `first` is known on all of them: as `general` makes it, and with what the place says. -/
def buildGeneralPlace (ctx : Ctx) (kind : String) (p : Place) (first : Sym) : V (Sym × Sym) := do
  let g0 := first.general ctx p
  if !frameVarsPresent p.frameVars g0 then
    refuse s!"at the {kind} {p.pc} a stack slot is not initialized"
  else do
    let env := generalPlaceEnv ctx p first.nvars g0
    let g ← fold (suppose false ctx env) g0 p.facts
    let g ← fold (supposeArray ctx env) g p.arrays
    pure (g0, g)

/-- What one piece says another says too. -/
def Says.same (facts : Facts) : Says → Says → Bool
  | .num a, .num b => a == b || plainEq facts a b
  | a, b => a == b

/-- What `p` says of its bytes `q` says of the same bytes too. -/
def Piece.saidBy (facts : Facts) (p q : Piece) : Bool :=
  (!p.quiet || q.quiet) && (p.says.isEmpty ||
    (q.lo == p.lo || plainEq facts q.lo p.lo) && (q.len == p.len || plainEq facts q.len p.len) &&
    p.says.all (fun x => q.says.any (x.same facts)))

/-- The pieces of `old` that do not stand any more in the list `now`: somewhere where no newer piece of `old` lies over the
piece, another one lies open now that does not say the same. -/
def fallen (facts : Facts) (now old : List Piece) : List Piece :=
  (old.zipIdx.filter fun (p, k) =>
    !(stretches facts p.area (old.take k) p.lo p.hi).all fun t =>
      t.piece.isSome || (stretches facts p.area now t.lo t.hi).all fun u => match u.piece with
        | some r => p.saidBy facts r
        | none => p.says.isEmpty && !p.quiet).map (·.1)

/-- Whether `s` holds everything that `first` holds of what was written. -/
def writtenMatches (first s : Sym) : Bool := (fallen s.facts s.mem first.mem).isEmpty

/-- What the place says is so of this state. -/
def placeShown (ctx : Ctx) (kind : String) (p : Place) (s : Sym) : V (List (String × SVal) × Sym) := do
  let (left, s0) ← loadPlaceAt ctx kind p.pc p.places s
  let env := left ++ placeEnv ctx p s
  let s1 ← establishAll false ctx env s0 p.facts
  let s2 ← fold (arrayShown ctx p env) s1 p.arrays
  pure (left, s2)

/-- Shared arrival checks for loop places (`kind = "place"`) and join places (`kind = "join place"`). -/
def arriveCommon (ctx : Ctx) (kind vecMsg : String) (p : Place) (first s : Sym) : V (List (String × SVal) × Sym) :=
  match p.keep.find? fun r => s.reg r != first.reg r with
  | some r => refuse s!"at the {kind} {p.pc} register {r} does not hold what it held on first coming there"
  | none =>
  if !(first.q.regq.all s.q.regq.contains) then refuse s!"at the {kind} {p.pc} register {(first.q.regq.find? fun r => !s.q.regq.contains r).getD 0} may depend on values kept out of the trace, which it did not on first coming there"
  else
  if !writtenMatches first s then refuse s!"at the {kind} {p.pc} something written before the {kind} was modified"
  else if !(frameVarsPresent p.frameVars s) then refuse s!"at the {kind} {p.pc} a stack slot is not initialized"
  else if !(first.vecIntact.all s.vecIntact.contains) then refuse vecMsg
  else if !(first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) then
    refuse s!"at the {kind} {p.pc} vector register {(first.vec.find? fun kv => s.vec.lookup kv.1 != some kv.2).map Prod.fst |>.getD 0} does not hold what it held on first coming there"
  else if !tabExtCheck first.tab s.tab then
    refuse s!"at the {kind} {p.pc} the table of words changed across arrivals"
  else placeShown ctx kind p s

/-- The number of a place that decreases, in the state that stands for every coming there: it is no less than zero. -/
def evalGeneralDecreases (ctx : Ctx) (p : Place) (baseNvars : Nat) (g0 g : Sym) : V (Sym × Row) := do
  let (d, g) ← seval ctx (generalPlaceEnv ctx p baseNvars g0) g p.decreases
  match d with
  | .val (.lin d) => do
    entail g.facts d
    pure (g, d)
  | _ => refuse "a place's number that decreases is no number"

/-- What is known of memory where a place begins: nothing of the slots of the frame that it drops or that it names and
does not keep, nothing of the array places that it names, and of each slot that it says may be marked later not that it is quiet. The rest as it was. -/
def Place.remembers (ctx : Ctx) (p : Place) (facts : Facts) (mem : List Piece) : List Piece :=
  let slot (quiet : Bool) (o : Int) : Piece := ⟨.frame, Lin.const o, Lin.const 8, [], quiet⟩
  let mask : List Piece := p.places.filterMap fun (_, arr, off, sz, _) =>
    (placeAt ctx arr off sz).map fun (a, lo) => ⟨a, Lin.const lo, Lin.const (sz : Int), [], false⟩
  let marked := if ctx.resultPass then p.markedFrameResult else p.markedFrame
  mask ++ (p.frameDrop.map (slot false) ++ p.genFrameVars.map (fun o => slot (quietAt facts .frame (Lin.const o) (Lin.const (o + 8)) mem) o) ++ mem).map fun q =>
    if q.area == .frame && marked.any (fun o => !q.apart {} (Lin.const o) (Lin.const (o + 8))) then { q with quiet := false } else q

/-- What a loop's place keeps of the state `s` in which a path first comes there: every later coming is compared with that. -/
def Place.keptOf (ctx : Ctx) (p : Place) (s : Sym) : Sym :=
  { s with
    mem := p.remembers ctx s.facts (s.outputs (p.carries ctx)).mem,
    vec := keptVecOf p.keepVec s.tab.arr.size s.vec }

/-- On first coming to the place: what holds there is shown of this state; then the state(s) that stand for
every coming there, of which the place's facts are taken as known, and each branch's number that decreases,
shown to be no less than zero. Given back with them: the state as it first came, with which every later
coming is compared. -/
def generalize (ctx : Ctx) (p : Place) (s : Sym) : V ((Sym × Row) × Sym) :=
  if !p.keep.contains RSP || p.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
     !frameVarsPresent p.frameVars s || !placesDisjoint ctx p.frameVars p.places then
    refuse "a place must keep the stack pointer, name registers, and have initialized stack slots"
  else do
    let (_, s1) ← placeShown ctx "place" p s
    let first := p.keptOf ctx s1
    if !(p.keepVec.all fun r => first.vec.any fun kv => kv.1 == r) then
      refuse s!"at the place {p.pc} vector register {(p.keepVec.find? fun r => !first.vec.any fun kv => kv.1 == r).getD 0} is not initialized"
    else do
      let (g0, g) ← buildGeneralPlace ctx "place" p first
      let gd ← evalGeneralDecreases ctx p first.nvars g0 g
      pure (gd, first)

/-- On coming to the place again: this state is one the general state stands for (it keeps what the first
coming had in the kept registers and the frame, and the place's facts are shown of it), and the number is
less than `d`, the number of the general state the path began in. -/
def arrive (ctx : Ctx) (p : Place) (first : Sym) (d : Row) (s : Sym) : V Unit := do
  let (left, s1) ← arriveCommon ctx "place" "at the place a callee-saved vector register was modified in the loop" p first s
  let (d', s2) ← seval ctx (left ++ placeEnv ctx p s) s1 p.decreases
  match d' with
  | .val (.lin d') => entail s2.facts (Lin.sub (Lin.sub d d') (Lin.const 1))
  | _ => refuse "a place's number that decreases is no number"

/-- A place a path has come to: the place, the number of its general state, and the state as the path first came there. -/
structure Seen where
  place : Place
  d : Row
  first : Sym

/-- A join place already verified in the current scope, with the scope-bounded snapshot `first` shared by all paths arriving there. -/
structure JoinEntry where
  place : Place
  first : Sym

/-- Of the registers known not to be marked on first coming to a place, those the place does not say may be
marked on a later coming (using `markedResult` during the second pass for `result depends on`). -/
def placeQuiet (ctx : Ctx) (p : Place) (regq : List Nat) : List Nat :=
  let m := if ctx.resultPass then p.markedResult else p.marked
  regq.filter fun r => !m.contains r

mutual
def svalScoped (nvars : Nat) : SVal → Bool
  | .lin r => decide (r.coeff.length ≤ nvars)
  | .region _ => true
  | .slice _ o l | .inSlice _ o l => decide (o.coeff.length ≤ nvars) && decide (l.coeff.length ≤ nvars)
  | .bool _ => true
  | .inRun _ => true
  | .put base o v => svalScoped nvars base && decide (o.coeff.length ≤ nvars) && decide (v.coeff.length ≤ nvars)
  | .mutCall _ _ args | .made _ args _ _ _ _ => svalListScoped nvars args
  | .items l => svalListScoped nvars l

def svalListScoped (nvars : Nat) : List SVal → Bool
  | [] => true
  | v :: rest => svalScoped nvars v && svalListScoped nvars rest
end

/-- The piece where only the first `n` unknowns and the first `t` terms are in use. Where nothing is left to say of it,
it still hides what lies under it (all of the area, where its place cannot be said any more). -/
def Piece.scoped (ctx : Ctx) (n t : Nat) (p : Piece) : Piece :=
  if p.lo.coeff.length ≤ n && p.len.coeff.length ≤ n then
    { p with says := p.says.filter fun x => match x with
        | .num r => decide (r.coeff.length ≤ n)
        | .words ids => ids.all (· < t)
        | .value v st => svalScoped n v && decide (st.coeff.length ≤ n)
        | .made l by_ st => l.env.all (svalScoped n ·.2) && by_.all (svalListScoped n ·.2) && decide (st.coeff.length ≤ n) }
  else match p.area with
    | .frame => ⟨.frame, Lin.const LOWEST, Lin.const (-LOWEST), [], false⟩
    | .out w => ⟨.out w, Lin.const 0, ((ctx.contract.outs[w]?).map (·.2.2.row)).getD (Lin.const 0), [], false⟩

/-- The pieces of `old` that say something which none in the list `now` says. -/
def unsaid (facts : Facts) (now old : List Piece) : List Piece :=
  old.filter fun p => !(p.says.isEmpty || now.any fun q => q.area == p.area && p.saidBy facts q)

/-- Build the scope-bounded snapshot `first` for a join place `p` from the enclosing scope's `base` state and
the first arriving path state `s`. All kept registers and what is known of memory
are checked to refer solely to unknowns already in `base` (`< base.nvars`), so
`first` never leaks branch-specific facts or variables from the first arriving path to sibling paths. (The words
of a run are those known in `base`: a branch makes terms of its own.) Every sibling arrival is then checked by
`arriveCommon` to hold all of it. -/
def joinFirst (ctx : Ctx) (base s : Sym) (p : Place) : Option Sym :=
  let keptOk := p.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)
  let firstTab := if p.keepVec.isEmpty then base.tab else tabPrefixBounded base.nvars s.tab
  let tabOk := p.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)
  let keptVec := keptVecOf p.keepVec firstTab.arr.size s.vec
  let keptVecOk := p.keepVec.all fun r => keptVec.any fun kv => kv.1 == r
  let normRow (r : Row) : Row := match constOf s.facts r with | some k => Lin.const k | none => r
  let mem := (p.remembers ctx s.facts (s.outputs (p.carries ctx)).mem).map fun q =>
    ({ q with lo := normRow q.lo, says := q.says.map fun x => match x with | .num r => if q.area == .frame then x else .num (normRow r) | x => x } : Piece).scoped ctx base.nvars firstTab.arr.size
  -- (a piece that lies wholly under newer ones is left out, unless it was known before the paths parted and only single bytes were
  -- put over it: then it is still the value under them)
  let mem := (mem.zipIdx.filter fun (q, k) =>
    let over := stretches s.facts q.area (mem.take k) q.lo q.hi
    over.any (·.piece.isNone) || base.mem.contains q && over.all fun t => t.piece.any fun r => r.num?.isSome && Lin.isConst r.len == some 1).map (·.1)
  let keptFrameOk := p.frameKeep.all fun o => (cellAt { base with mem := mem } o).isSome
  if !keptOk || !keptFrameOk || !tabOk || !keptVecOk || !p.keep.contains RSP || p.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
     !frameVarsPresent p.frameVars s || !placesDisjoint ctx p.frameVars p.places then none
  else
    let regq := placeQuiet ctx p s.q.regq
    let (here, before) := (s.reg, base.reg)
    some { base with
      reg := fun r => if p.keep.contains r then here r else before r,
      mem := mem,
      tab := firstTab,
      vec := keptVec,
      vecIntact := base.vecIntact.filter s.vecIntact.contains,
      q := { regq := regq } }

/-- Check that an arriving state `s` at join place `p` satisfies the shared snapshot `first` and every
assertion of `p` (no `decreases` check: join places are acyclic). What `first` says was so on the path that came
first: each thing is asked of this path too, also where newer pieces lie over it, for a value under bytes put into
it (`with`) must be one on every path. -/
def arriveJoin (ctx : Ctx) (p : Place) (first : Sym) (s : Sym) : V Unit := do
  let _ ← arriveCommon ctx "join place" "at the join place a callee-saved vector register was modified" p first s
  if (unsaid s.facts s.mem first.mem).isEmpty then pure ()
  else refuse s!"at the join place {p.pc} something written before the join place is not known on every path"

/-- What a proof does before an instruction: a register loses its mark, or a row becomes a fact. -/
inductive Before where
  | clear (r : Nat) (e : SExpr)
  | row (g : Row)

/-- What the proof does next, where that is before the instruction at `pc`. -/
def popBefore (pc : Nat) : V (Option Before) := fun items =>
  match items.line items.next with
  | some (.clear atPc r e) => if atPc == pc then .ok (some (.clear r e), { items with next := items.next + 1 }) else .ok (none, items)
  | some (.tag "at" atPc) =>
    if atPc == pc then
      match items.line (items.next + 1) with
      | some (.know g) => .ok (some (.row g), { items with next := items.next + 2 })
      | _ => .error "refused: a row is expected"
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

/-- What the proof does before the instruction at `pc`, at most `fuel` things. -/
def symBefore (ctx : Ctx) (pc : Nat) : Nat → Sym → V Sym
  | 0, s => pure s
  | fuel + 1, s => do
    match ← popBefore pc with
    | none => pure s
    | some (.clear r e) => do
      let s ← symRevealReg ctx s r e
      symBefore ctx pc fuel s
    | some (.row g) => do
      let s ← withRow ctx s g
      symBefore ctx pc fuel s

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
              arriveJoin ctx p first next.1
              let (_, g) ← buildGeneralPlace ctx "join place" p first
              let jdone' ← go false base seen (pc' :: jstack) jdone { g with q := { regq := first.q.regq } } pc'
              pure (⟨p, first⟩ :: jdone')
      else
        match seen.find? (fun e => e.place.pc == pc') with
        | some e => do arrive ctx e.place e.first e.d next.1; pure jdone
        | none => do
          let q0 : SMarks := { regq := placeQuiet ctx p next.1.q.regq }
          let ((g, d), first) ← generalize ctx p next.1
          let g := { g with q := q0 }
          let _ ← go true g (⟨p, d, { first with q := q0 }⟩ :: seen) [] [] g pc'
          pure jdone

/-- Explore successor states sequentially; while on the straight-line trunk (`trunk = true` and no
enclosing join entry in `jdone`), advance the join scope `base` to the sole surviving successor so
what was known before the paths parted is known at `join invariant` places after them. -/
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
    let _ ← establishAll false ctx (checkEnv ctx c s) s c.facts
    pure ()

/-- Verify all non-generalizing `check` blocks attached to `pc`. -/
def runChecks (ctx : Ctx) (pc : Nat) (s : Sym) : V Unit :=
  each (runCheck ctx s) (ctx.checks.filter fun c => c.pc == pc)

/-- An instruction after which there is one way on: no jump, call or return, and no choice of a value. -/
def Instr.straight (i : Instr) : Bool :=
  (callTarget i).isNone && (tailTarget i).isNone && match shape i.effect with | .plain => true | _ => false

/-- Every path from `pc`: each to the function's return, a previously verified join place, or an enclosing
loop place. Returns the updated list of join places verified in the current scope `base`. The first number is
how many instructions the path may still take (`Ctx.steps`). -/
def explore (ctx : Ctx) : Nat → Bool → Sym → List Seen → List Nat → List JoinEntry → Sym → Nat → V (List JoinEntry)
  | 0, _, _, _, _, _, _, pc => refuse s!"a loop with no place, at {pc}"
  | fuel + 1, trunk, base, seen, jstack, jdone, s, pc =>
    match ctx.found[pc]? with
    | none => refuse s!"no instruction at {pc}"
    | some i => do
      let s ← symBefore ctx pc KNOWN s
      runChecks ctx pc s
      -- (the state before is then not needed again: what it holds is changed where it is, and not copied)
      if trunk && jdone.isEmpty && i.straight then
        match ← symNext ctx s i with
        | [next] => onward ctx true next.1 seen jstack (explore ctx fuel) [] next
        | _ => refuse s!"there is no one way on from {pc}"
      else
        let base' := if trunk && jdone.isEmpty then s else base
        let nexts ← symNext ctx s i
        exploreNexts ctx (explore ctx fuel) trunk base' seen jstack jdone nexts

/-- How many instructions a path can take. Where every loop has a place, a path is at no instruction twice between
one first coming to a place and the next. (And one more, which finds out where the path leaves the code.) -/
def Ctx.steps (ctx : Ctx) : Nat := ctx.code.length * (ctx.places.length + 1) + 1

/-- The verifier. -/
def verify (ctx : Ctx) : V Unit := do
  let s0 ← fold (suppose true ctx (symEnv ctx.contract)) (entrySym ctx) ctx.contract.asks
  let _ ← explore ctx ctx.steps true s0 [] [] [] s0 0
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

/-- What a contract says of an array that may be read and written is said either on words or on bytes, and on bytes of all of it. -/
def Contract.inoutClausesOk (c : Contract) : Bool :=
  c.inouts.all fun (nm, _, n) =>
    n.const?.all fun n => c.ensures.all fun e => e.run != nm || match e.lo, e.hi with | .num a, .num b => 0 ≤ a ∧ a ≤ b ∧ b ≤ (n : Int) | _, _ => false

/-- Entry conditions on the context, before any instruction is followed. -/
def passIssue (ctx : Ctx) : Option String :=
  if !ctx.contract.callingOk then
    some "refused: invalid custom calling convention (register out of range, duplicate, RSP/LINK, or return register preserved)"
  else if !ctx.contract.stackBitsOk then
    some "refused: stack bits argument must be a parameter listed in `trace depends on` with a positive divisor"
  else if !ctx.contract.decreasesOk then
    some "refused: `decreases` argument must be a parameter listed in `trace depends on`"
  else if !ctx.contract.inoutClausesOk then
    some "refused: what a contract says of an array that is changed in place is said on words, or on bytes of all of it"
  else if hasSelect ctx.code && !ctx.contract.traceExprs.isEmpty then
    some "refused: conditional select cannot be combined with computed `trace depends on` values"
  else if !ctx.contract.asksOk ctx.defs then
    some "refused: `ask` uses definitions other than this statement's"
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

/-- A function of a statement: its name, its instructions and its contract; and, the maker's, its places and its proof. -/
structure Fn where
  name : String
  code : List (Nat × Instr) := []
  contract : Contract := { args := [], returns := none, stack := 0 }
  features : List (String × List String) := []
  places : List Place := []
  checks : List Check := []
  proof : List Item := []

/-- Check functions in order, using only the named contracts in `done` for calls to other functions.
A direct self-call may use its own contract when the function declares `decreases` and the call proves
a strict decrease. A complete statement starts with no premises. -/
def verdictFrom (defs : List Def) : List (String × Contract) → List Fn → Option String
  | _, [] => none
  | done, f :: more =>
    if done.any (fun d => d.1 == f.name) then some s!"refused: two functions are named {f.name}"
    else
      let callees := if f.contract.decreases.isSome then (f.name, f.contract) :: done else done
      let selfName := if f.contract.decreases.isSome then some f.name else none
      match verdict { code := f.code, contract := f.contract, defs := defs, places := f.places, checks := f.checks, callees := callees,
                      selfName := selfName, features := f.features } f.proof with
      | some why => some s!"{why}\nin {f.name}"
      | none => verdictFrom defs ((f.name, f.contract) :: done) more

/-- Do the functions of a statement meet their contracts, by these proofs? `none`: yes, every one. -/
def verdictAll (defs : List Def) (fns : List Fn) : Option String := verdictFrom defs [] fns

end Ode
