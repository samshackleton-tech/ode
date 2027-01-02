import Accord1
import Contract
/-!
# Does a contract in the terms of the proof say what the contract of Accord 1 says?

A proof is about a `Contract` of `Contract.lean`: the restated contract. It comes with the proof, and nobody relies on who
wrote it. `restates` compares the two, expression by expression. Where it says yes, whatever the restated contract promises
makes true what the contract of Accord 1 promises (`SoundAccord1Same.lean`). Where it does not know a form, it says no.

An expression of the restated contract is called `s` here, and one of Accord 1 `e`.
-/
namespace Accord

/-- The number that an expression of numbers alone is. -/
def Expr.const : Expr → Option Nat
  | .num n => some n
  | .op .add a b => do return (← a.const) + (← b.const)
  | .op .mul a b => do return (← a.const) * (← b.const)
  | .op .sub a b => do let x ← a.const; let y ← b.const; if y ≤ x then some (x - y) else none
  | .op .div a b => do let x ← a.const; let y ← b.const; if 0 < y then some (x / y) else none
  | .op .mod a b => do let x ← a.const; let y ← b.const; if 0 < y then some (x % y) else none
  | .op .pow a b => do let x ← a.const; let y ← b.const; if y ≤ 256 then some (x ^ y) else none
  | _ => none

/-- The same of one that may be below 0, as `-1` is. -/
def Expr.whole : Expr → Option Int
  | .neg a => a.whole.map (- ·)
  | e => e.const.map fun (n : Nat) => (n : Int)

/-- How many numbers a word of 32 bits can be. -/
def word32 : Nat := 4294967296

/-- A word of 32 bits that is turned, `x * 2**n mod 2**32 + x div 2**k` where n + k = 32: what `x` is, and 2**k. -/
def Expr.turned : Expr → Option (Expr × Nat)
  | .op .add (.op .mod (.op .mul x p) q) (.op .div y r) => match p.const, q.const, r.const with
    | some p, some q, some r => if x == y && p * r == word32 && q == word32 then some (x, r) else none
    | _, _, _ => none
  | _ => none

/-- An expression with the parameters replaced by what a definition is applied to. Only forms that definitions of words of a cipher need. -/
def Expr.put (args : List Expr) : Expr → Option Expr
  | .num n => some (.num n)
  | .truth b => some (.truth b)
  | .param k => args[k]?
  | .not a => (a.put args).map .not
  | .neg a => (a.put args).map .neg
  | .op o a b => do return .op o (← a.put args) (← b.put args)
  | .ite c a b => do return .ite (← c.put args) (← a.put args) (← b.put args)
  | .len a => (a.put args).map .len
  | .index a i => do return .index (← a.put args) (← i.put args)
  | _ => none

def Expr.toList : Expr → Option (List Expr)
  | .nil => some []
  | .cons a r => r.toList.map (a :: ·)
  | _ => none

/-- Does it speak of no variable but the first `n`? Then it has the same value where there are more. -/
def Expr.fixed (n : Nat) : Expr → Bool
  | .var k => k < n
  | .num _ | .truth _ | .param _ | .old _ | .result | .here _ | .nil => true
  | .not a | .neg a | .len a | .part a _ | .list a | .record _ a | .use _ a => a.fixed n
  | .op _ a b | .index a b | .cons a b => a.fixed n && b.fixed n
  | .ite c a b => c.fixed n && a.fixed n && b.fixed n
  | .through _ _ _ => false

/-- The same of the places in the array `a`, where it was of the elements: `a[v0]` for `v0`. -/
def Expr.at (e : Expr) (v : Nat) (a : Expr) : Expr :=
  match e with
  | .var k => if k = v then .index a (.var v) else .var k
  | .not e => .not (e.at v a) | .neg e => .neg (e.at v a) | .len e => .len (e.at v a) | .list e => .list (e.at v a)
  | .op o x y => .op o (x.at v a) (y.at v a) | .index x y => .index (x.at v a) (y.at v a) | .cons x y => .cons (x.at v a) (y.at v a)
  | .ite c x y => .ite (c.at v a) (x.at v a) (y.at v a) | .through w l e => .through w (l.at v a) (e.at v a)
  | .part e n => .part (e.at v a) n | .record ns e => .record ns (e.at v a) | .use k e => .use k (e.at v a)
  | e => e

/-- What is true where `e` has the value `yes`. -/
def Expr.known : Bool → Expr → List Expr
  | yes, .not a => a.known (!yes)
  | true, .op .and a b => a.known true ++ b.known true
  | false, .op .or a b => a.known false ++ b.known false
  | true, e => [e]
  | false, .op .lt a b => [.op .le b a]
  | false, .op .le a b => [.op .lt b a]
  | false, .op .eq a b => [.op .ne a b]
  | false, .op .ne a b => [.op .eq a b]
  | false, e => [.not e]

/-- A parameter that is not changed is what it was: `p1` and `old p1` are one value, and it is written `old p1` here. An array that is changed is as long
as it was. -/
def Expr.unchanged (changed : List Nat) : Expr → Expr
  | .param k => if changed.contains k then .param k else .old k
  | .len (.param k) => .len (.old k)
  | .not a => .not (a.unchanged changed) | .neg a => .neg (a.unchanged changed) | .len a => .len (a.unchanged changed) | .list a => .list (a.unchanged changed)
  | .op o a b => .op o (a.unchanged changed) (b.unchanged changed) | .index a b => .index (a.unchanged changed) (b.unchanged changed)
  | .cons a b => .cons (a.unchanged changed) (b.unchanged changed) | .through w a b => .through w (a.unchanged changed) (b.unchanged changed)
  | .ite c a b => .ite (c.unchanged changed) (a.unchanged changed) (b.unchanged changed)
  | .part a n => .part (a.unchanged changed) n | .record ns a => .record ns (a.unchanged changed) | .use k a => .use k (a.unchanged changed)
  | e => e

/-- Are these one kind? (No record is compared here.) -/
def Kind.same : Kind → Kind → Bool
  | .int, .int | .bool, .bool => true
  | .unsigned a, .unsigned b | .signed a, .signed b => a == b
  | .list n k, .list m j => n == m && k.same j
  | _, _ => false

namespace Same

open Ode (SExpr Def Contract Ensure)

/-- What a name of the restated contract stands for. -/
inductive Means where
  | array (e : Expr) (w : Nat)                 -- this array, as its bytes: `w` for each element
  | words (e : Expr) (n w : Nat)               -- this array, as its `n` elements (each `0 ≤ x < 256^w`)
  | value (e : Expr) (c : Int)                 -- this number and `c` more
  | low (e : Expr) (w : Nat)                   -- a number whose lowest `w` bytes are this one
  | signed (e : Expr) (w : Nat)                -- a number whose lowest `w` bytes, read with a sign, are this one
  | flag (e : Expr)                            -- a number whose lowest byte is 1 where this is true, and 0 where it is false
  | bit (e : Expr)                             -- 1 where this is true, and 0 where it is false
  | other                                      -- nothing that is known here
  deriving DecidableEq

def Means.fixed (n : Nat) : Means → Bool
  | .array e _ | .words e _ _ | .value e _ | .low e _ | .signed e _ | .flag e | .bit e => e.fixed n
  | .other => true

/-- What is known where two expressions are compared. -/
structure Known where
  takes : List Kind                            -- the kinds of the parameters
  returns : Option Kind := none                -- and of the result, where there is one
  names : List (String × Means)
  here : List Expr := []                       -- what `where` gives
  hereArr : List (Nat × Nat × Nat) := []       -- `(k, n, w)` where `here[k]` is an `[n]u{8w}` list
  given : List Expr := []                      -- what is true
  vars : Nat := 0                              -- how many variables there are
  old : Bool := true                           -- is there an `old`? (Inside of a definition there is none.)
  self : Option (Nat × String × Nat × Nat × List (String × Means)) := none  -- active recursive definition in `bytes`

/-- The same where these are true too. -/
def Known.and (K : Known) (more : List Expr) : Known := { K with given := more.filter (·.fixed K.vars) ++ K.given }

/-- The same for an expression that `where` gives: it knows no variable. -/
def Known.closed (K : Known) : Known :=
  { K with names := K.names.map fun (x, m) => (x, if m.fixed 0 then m else .other), given := K.given.filter (·.fixed 0), vars := 0 }

/-- The kind of each element of an array that is a parameter or `where` list. -/
def Known.element (K : Known) : Expr → Option Kind
  | .param k | .old k => match K.takes[k]? with | some (.list _ el) => some el | _ => none
  | .here k => (K.hereArr.find? (·.1 == k)).map fun (_, _, w) => .unsigned w
  | _ => none

/-- If this is an array of numbers: how long it is, where its kind says that. -/
def Known.array (K : Known) (e : Expr) : Option (Option Nat) :=
  match e with
  | .param k => elements K.takes[k]?
  | .old k => if K.old then elements K.takes[k]? else none
  | .here k => (K.hereArr.find? (·.1 == k)).map fun (_, n, _) => some n
  | _ => none
where
  elements : Option Kind → Option (Option Nat)
    | some (.list n (.unsigned _)) | some (.list n (.signed _)) => some n
    | _ => none

/-! ## Expressions that have a value, whatever is passed -/

/-- Is this, where it has a value, not below 0? -/
def natural (K : Known) : Expr → Bool
  | .num _ | .len _ | .op .mod _ _ => true
  | .param k | .old k => number K.takes[k]?
  | .result => number K.returns
  | .index (.param k) _ | .index (.old k) _ => match K.takes[k]? with | some (.list _ k) => number (some k) | _ => false
  | .op .add a b | .op .mul a b | .op .div a b | .ite _ a b => natural K a && natural K b
  | .var k => K.given.any fun g => match g with | .op .le (.num _) (.var j) => j == k | _ => false
  | _ => false
where
  number : Option Kind → Bool
    | some (.unsigned _) => true
    | _ => false

/-- Is `i` a place in the array `a`, by what is given? -/
def isPlace (K : Known) (a i : Expr) : Bool :=
  natural K i && match K.array a with
    | some n => K.given.contains (.op .lt i (.len a)) || n.any fun n => i.const.any (· < n) || K.given.any fun g => match g with
      | .op .lt x m => x == i && m.const.any (· ≤ n)
      | .op .le x m => x == i && m.const.any (· < n)
      | _ => false
    | none => false

inductive Sure where
  | number | truth
  deriving DecidableEq

/-- Has this a value, where all that is given is true, and is it a number, or true or false? -/
def sure : Nat → Known → Expr → Option Sure
  | 0, _, _ => none
  | fuel + 1, K, e => match e with
    | .num _ => some .number
    | .truth _ => some .truth
    | .param k => kind K.takes[k]?
    | .old k => if K.old then kind K.takes[k]? else none
    | .result => kind K.returns
    | .here k => K.here[k]?.bind (sure fuel K.closed)
    | .len a => if (K.array a).isSome then some .number else none
    | .index a i => if sure fuel K i == some .number && isPlace K a i then some .number else none
    | .not a => if sure fuel K a == some .truth then some .truth else none
    | .neg a => if sure fuel K a == some .number then some .number else none
    | .ite c a b =>
      let x := sure fuel (K.and (c.known true)) a
      if sure fuel K c == some .truth && x == sure fuel (K.and (c.known false)) b then x else none
    | .op .and a b => if sure fuel K a == some .truth && sure fuel (K.and (a.known true)) b == some .truth then some .truth else none
    | .op .or a b => if sure fuel K a == some .truth && sure fuel (K.and (a.known false)) b == some .truth then some .truth else none
    | .op o a b =>
      if sure fuel K a == some .number && sure fuel K b == some .number then match o with
        | .add | .sub | .mul => some .number
        | .div | .mod => if b.const.any (0 < ·) || K.given.contains (.op .lt (.num 0) b) then some .number else none
        | .pow => if natural K b then some .number else none
        | .xor | .bitand | .bitor => if natural K a && natural K b then some .number else none
        | .lt | .le | .eq | .ne => some .truth
        | _ => none
      else if (o == .eq || o == .ne) && sure fuel K a == some .truth && sure fuel K b == some .truth then some .truth else none
    | _ => none
where
  kind : Option Kind → Option Sure
    | some (.unsigned _) | some (.signed _) => some .number
    | some .bool => some .truth
    | _ => none

/-! ## The cases in which a test holds

A test of the restated contract is taken apart into its cases. A `Fact` is a test and the value that it has. -/

abbrev Fact := SExpr × Bool

/-- How many cases there are at most. There may be no more than 64. -/
def few (s : SExpr) : Bool := ways s ≤ 64
where
  ways : SExpr → Nat
    | .ifx c a b => ways c * (ways a + ways b)
    | .bin o a b => if o == "||" then ways a + ways b else ways a * ways b
    | _ => 1

/-- Of two numbers that are written out it is known whether this can be. -/
def leaf (t : Bool) (s : SExpr) : List (List Fact) :=
  match s with
  | .bin o (.num a) (.num b) => match Ode.binop o (.int a) (.int b) with
    | some (.bool r) => if r == t then [[(s, t)]] else []
    | _ => [[(s, t)]]
  | _ => [[(s, t)]]

/-- Each case of the one with each of the other. -/
def joined {α : Type} (l m : List (List α)) : List (List α) := l.flatMap fun A => m.map (A ++ ·)

/-- The same of a test of Accord 1: the cases in which `e` has the value `yes`, and what is true in each of them. -/
def _root_.Accord.Expr.cases : Bool → Expr → List (List Expr)
  | yes, .not a => a.cases (!yes)
  | yes, .op .and a b => if yes then joined (a.cases true) (b.cases true) else a.cases false ++ b.cases false
  | yes, .op .or a b => if yes then a.cases true ++ b.cases true else joined (a.cases false) (b.cases false)
  | yes, .ite c a b => joined (c.cases true) (a.cases yes) ++ joined (c.cases false) (b.cases yes)
  | yes, e => [e.known yes]

def _root_.Accord.Expr.few (e : Expr) : Bool := ways e ≤ 64
where
  ways : Expr → Nat
    | .not a => ways a
    | .op .and a b | .op .or a b => max (ways a * ways b) (ways a + ways b)
    | .ite c a b => ways c * (ways a + ways b)
    | _ => 1

mutual
/-- The cases in which `s` has the value `t`, and what is so in each of them. -/
def cases : Bool → SExpr → List (List Fact)
  | t, .ifx c a b => joined (cases true c) (cases t a) ++ joined (cases false c) (cases t b)
  | t, .bin o a b =>
    if t && o == "||" then cases true a ++ cases true b
    else if t && o == "&&" then joined (cases true a) (cases true b)
    else
      let ends := branches a
      if ends.all fun (_, l) => match l with | .num _ => true | _ => false then ends.flatMap fun (A, l) => (leaf t (.bin o l b)).map (A ++ (.bin o a b, t) :: ·)
      else [[(.bin o a b, t)]]
  | t, s => [[(s, t)]]
/-- The cases in which `s` comes to each of its ends. -/
def branches : SExpr → List (List Fact × SExpr)
  | .ifx c a b => (cases true c).flatMap (fun A => (branches a).map fun (B, l) => (A ++ B, l)) ++
      (cases false c).flatMap (fun A => (branches b).map fun (B, l) => (A ++ B, l))
  | s => [([], s)]
end

/-- The comparison that a test is, by `<`, `<=`, `=` or `!=`, and the two that are compared. -/
def comparison (s : SExpr) : Option (Op × SExpr × SExpr) :=
  match s with
  | .bin o a b =>
    if o == "<" then some (.lt, a, b) else if o == "<=" then some (.le, a, b) else if o == ">" then some (.lt, b, a) else if o == ">=" then some (.le, b, a)
    else if o == "==" then some (.eq, a, b) else if o == "!=" then some (.ne, a, b) else none
  | _ => none

/-- The comparison that is true where this one is false. -/
def opposite : Op × SExpr × SExpr → Op × SExpr × SExpr
  | (.lt, a, b) => (.le, b, a)
  | (.le, a, b) => (.lt, b, a)
  | (.eq, a, b) => (.ne, a, b)
  | (.ne, a, b) => (.eq, a, b)
  | c => c

/-- Is this 1 where `e` is true, and 0 where it is false: the lowest byte of what stands for the flag `e`, or a number that stands for it? -/
def isFlag (K : Known) (e : Expr) (s : SExpr) : Bool :=
  match s with
  | .bin o (.name x) (.num m) => o == "%" && m == 256 && K.names.lookup x == some (.flag e)
  | .name x => K.names.lookup x == some (.bit e)
  | _ => false

/-! ## Numbers

No number is below 0 there. So a number that has a sign here is there so many more, and what is asked of two numbers is how much more the one
there is, if that is known and is the same whatever they are. They are the same number where that is 0.

Each number is a sum, of parts that are compared one with one. So it does not matter in what order they are added, nor on which side of a
comparison they stand. -/

/-- A sum: its parts, each with how many times it counts, and a number. -/
structure Sum (α : Type) where
  parts : List (Int × α)
  more : Int

def Sum.one {α : Type} (a : α) : Sum α := ⟨[(1, a)], 0⟩
def Sum.plus {α : Type} (a b : Sum α) : Sum α := ⟨a.parts ++ b.parts, a.more + b.more⟩
def Sum.times {α : Type} (k : Int) (a : Sum α) : Sum α := ⟨a.parts.map fun (j, x) => (k * j, x), k * a.more⟩
def Sum.less {α : Type} (a b : Sum α) : Sum α := a.plus (b.times (-1))

/-- `e` as a sum. What is not added, taken away, or multiplied by a number that is written out, is one part. `array`: how long an array is, if
it is one, and its kind says that. `here`: what `where` gives. -/
def sum (array : Expr → Option (Option Nat)) (here : List Expr) : Nat → Expr → Sum Expr
  | 0, e => .one e
  | fuel + 1, e => match e with
    | .op .add a b => if (Expr.op .add a b).turned.isSome then .one (.op .add a b) else (sum array here fuel a).plus (sum array here fuel b)
    | .op .sub a b => (sum array here fuel a).less (sum array here fuel b)
    | .neg a => (sum array here fuel a).times (-1)
    | .op .mul a b => match a.whole, b.whole with
      | _, some n => (sum array here fuel a).times n
      | some n, none => (sum array here fuel b).times n
      | none, none => .one (.op .mul a b)
    | .len a => match array a with
      | some (some n) => ⟨[], n⟩
      | _ => .one (.len a)
    | .here k => match here[k]?.map (sum array here fuel) with
      | some s => if s.parts.all (·.2.fixed 0) then s else .one (.here k)
      | none => .one (.here k)
    | e => match e.const with
      | some n => ⟨[], n⟩
      | none => .one e

/-- A part of a number there: an expression, or what a name stands for here. -/
abbrev Part := SExpr ⊕ Expr

/-- The number that is written out. -/
def literal : SExpr → Option Int
  | .num n => some n
  | _ => none

/-- `s` as a sum. A name is what it stands for, and so is the length of an array that has one. -/
def sumThere (K : Known) (fuel : Nat) : SExpr → Sum Part
  | .num n => ⟨[], n⟩
  | .name x => match K.names.lookup x with
    | some (.value e c) => named e c
    | _ => .one (.inl (.name x))
  | .call f (.cons (.name x) .nil) => match K.names.lookup x with
    | some (.array a w) => if f == "len" && w == 1 then named (.len a) 0 else .one (.inl (.call f (.cons (.name x) .nil)))
    | _ => .one (.inl (.call f (.cons (.name x) .nil)))
  | .bin o a b =>
    if o == "+" then (sumThere K fuel a).plus (sumThere K fuel b) else if o == "-" then (sumThere K fuel a).less (sumThere K fuel b) else
    if o == "*" then match literal a, literal b with
      | _, some n => (sumThere K fuel a).times n
      | some n, none => (sumThere K fuel b).times n
      | none, none => .one (.inl (.bin o a b))
    else if o == "/" then match a, b with
      | .call f (.cons (.name x) .nil), .num m => match K.names.lookup x with      -- (so many elements are so many bytes)
        | some (.array a w) => if f == "len" && m == (w : Int) && 0 < w then named (.len a) 0 else .one (.inl (.bin o (.call f (.cons (.name x) .nil)) (.num m)))
        | _ => .one (.inl (.bin o (.call f (.cons (.name x) .nil)) (.num m)))
      | a, b => .one (.inl (.bin o a b))
    else .one (.inl (.bin o a b))
  | s => .one (.inl s)
where
  named (e : Expr) (c : Int) : Sum Part :=
    let s := sum K.array K.here fuel e
    ⟨s.parts.map fun (k, e) => (k, .inr e), s.more + c⟩

/-- How much more a part there is than `e`. -/
def one (off : Expr → SExpr → Option Int) (e : Expr) : Part → Option Int
  | .inl s => off e s
  | .inr x => if e == x then some 0 else none

/-- The first of these that is the part `e`, as many times: how much more it is, and the others. -/
def take (off : Expr → SExpr → Option Int) (k : Int) (e : Expr) : List (Int × Part) → Option (Int × List (Int × Part))
  | [] => none
  | (j, s) :: m => match if j == k then one off e s else none with
    | some c => some (c, m)
    | none => (take off k e m).map fun (c, m) => (c, (j, s) :: m)

/-- Each part of the one sum is one of the other. How much more do these come to? -/
def paired (off : Expr → SExpr → Option Int) : List (Int × Expr) → List (Int × Part) → Option Int
  | [], [] => some 0
  | [], _ :: _ => none
  | (k, e) :: l, m => (take off k e m).bind fun (c, m) => (paired off l m).map (k * c + ·)

/-- How much more the one sum is than the other. -/
def Sum.over (off : Expr → SExpr → Option Int) (s : Sum Part) (e : Sum Expr) : Option Int := (paired off e.parts s.parts).map (· + s.more - e.more)

/-- Is it as far from `x` to `y` as from `a` to `b`? Then `x` and `y` compare as `a` and `b` do. -/
def level (K : Known) (fuel : Nat) (off : Expr → SExpr → Option Int) (x y : Expr) (a b : SExpr) : Bool :=
  ((sumThere K fuel b).less (sumThere K fuel a)).over off ((sum K.array K.here fuel y).less (sum K.array K.here fuel x)) == some 0

/-! One rule for each form of a part. In each, `off` compares what it is made of, or `same` does, which asks for 0. -/

/-- A number in the lowest bytes of what has a name. One with a sign is there as `x +% 2**63`, or where it has fewer bytes, as
`(x +% 2**31) % 2**32`. -/
def low (K : Known) (e : Expr) (s : SExpr) : Option Int :=
  match s with
  | .bin o (.name x) (.num m) => match K.names.lookup x with
    | some (.low e' w) => if o == "%" && m == ((256 ^ w : Nat) : Int) && e == e' then some 0 else none
    | some (.signed e' w) => if o == "+64" && w == 8 && ((256 ^ w : Nat) : Int) == 2 * m && e == e' then some m else none
    | _ => none
  | .bin o (.bin o' (.name x) (.num h)) (.num m) => match K.names.lookup x with
    | some (.signed e' w) => if o == "%" && o' == "+64" && w ≤ 8 && m == ((256 ^ w : Nat) : Int) && m == 2 * h && e == e' then some h else none
    | _ => none
  | _ => none

/-- Flatten nested `+32` into an ordinary sum of its leaves. -/
def sum32 : SExpr → SExpr
  | .bin o a b => if o == "+32" then .bin "+" (sum32 a) (sum32 b) else .bin o a b
  | s => s

/-- The operation that `s` is, and its two sides. What moves a number to the right by `k` divides it by 2**k, and `+32` adds modulo 2**32. -/
def parted : SExpr → Option (Op × SExpr × SExpr)
  | .bin o a b =>
    if o == "*" then some (.mul, a, b) else if o == "/" then some (.div, a, b) else if o == "%" then some (.mod, a, b)
    else if o == "^" then some (.xor, a, b) else if o == "&" then some (.bitand, a, b) else if o == "|" then some (.bitor, a, b)
    else if o == "+32" then some (.mod, .bin "+" (sum32 a) (sum32 b), .num (word32 : Int))
    else if o == ">>32" then (literal b).bind fun k => if 0 ≤ k && k < 32 then some (.div, a, .num ((2 ^ k.toNat : Nat) : Int)) else none
    else none
  | _ => none

/-- An operation that is the same on both sides. A remainder is the same too where so many more is a multiple of what it is divided by, and a
quotient is that many more. -/
def operation (off : Expr → SExpr → Option Int) (e : Expr) (s : SExpr) : Option Int :=
  match e, parted s with
  | .op p x y, some (q, a, b) => if p == q && off y b == some 0 then (off x a).bind fun c =>
      if c == 0 then some 0 else y.const.bind fun m => if 0 < m && c % m == 0 then match p with
        | .div => some (c / m)
        | .mod => some 0
        | _ => none
      else none
    else none
  | _, _ => none

/-- A 32-bit word turned right by `k`. -/
def turned (word : Expr → Bool) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Bool :=
  match e.turned, s with
  | some (x, r), .bin o (.bin o' a (.num m)) (.num k) => o == ">>>32" && o' == "%" && m == (word32 : Int) && word x && same x a && 0 < k && k < 32 && r == 2 ^ k.toNat
  | _, _ => false

/-- Is `s` what the bytes of an element are as a number without a sign? How many bytes are these? -/
def placed (K : Known) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Option Nat :=
  match e, s with
  | .index a j, .index (.name x) i => if K.names.lookup x == some (.array a 1) && same j i then some 1 else none
  | .index a j, .call v (.cons (.name x) (.cons i .nil)) =>
    match K.names.lookup x with
    | some (.array a' w) => if a == a' && (w == 2 && v == ".u16" || w == 4 && v == ".u32" || w == 8 && v == ".u64") && at_ same w j i then some w else none
    | _ => none
  | _, _ => none
where
  /-- Is `i` the place of the first byte of element `j`, `w` bytes each? -/
  at_ (same : Expr → SExpr → Bool) (w : Nat) (j : Expr) (i : SExpr) : Bool :=
    (match i with | .num n => j.const.any fun (m : Nat) => n == ((w * m : Nat) : Int) | _ => false) ||
    (match i with | .bin o (.num n) i => o == "*" && n == (w : Int) && same j i | _ => false)

/-- An element of an array. One with a sign is there as so many more, as `low` has it. -/
def place (K : Known) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Option Int :=
  match e with
  | .index a _ => match K.element a with
    | some (.unsigned w) => if placed K same e s == some w then some 0 else none
    | some (.signed w) => match s with
      | .bin o (.bin o' t (.num h)) (.num m) => if o == "%" && o' == "+64" && w ≤ 8 && m == ((256 ^ w : Nat) : Int) && m == 2 * h && placed K same e t == some w then some h else none
      | .bin o t (.num h) => if o == "+64" && w == 8 && ((256 ^ w : Nat) : Int) == 2 * h && placed K same e t == some w then some h else none
      | _ => none
    | _ => none
  | _ => none

/-- `s` is `.u16`/`.u32`/`.u64` on a `u8` array `x` at byte offset `i`, and `sum_e` is the little-endian sum of those `w` bytes. -/
def leWord (K : Known) (same : Expr → SExpr → Bool) (sum_e : Sum Expr) (s : SExpr) : Option Int :=
  match s with
  | .call v (.cons (.name x) (.cons i .nil)) =>
    let w := if v == ".u16" then 2 else if v == ".u32" then 4 else if v == ".u64" then 8 else 0
    if w == 0 || sum_e.more != 0 || sum_e.parts.length != w then none else
    match K.names.lookup x with
    | some (.array a 1) =>
      if (K.element a).any (·.same (.unsigned 1)) && (List.range w).all fun k =>
          sum_e.parts.any fun (c, p) => c == ((256 ^ k : Nat) : Int) && match p with
            | .index a' j => a' == a && same j (if k == 0 then i else .bin "+" i (.num (k : Int)))
            | _ => false
      then some 0 else none
    | _ => none
  | _ => none

/-- Is `sum_e` a little-endian sum of `w'` bytes (each a `u8` element) with `w' ≤ w`? -/
def isLeBytes (w : Nat) (K : Known) (sum_e : Sum Expr) : Bool :=
  let n := sum_e.parts.length
  0 < n && n ≤ w && sum_e.more == 0 && (List.range n).all fun k =>
    sum_e.parts.any fun (c, p) => c == ((256 ^ k : Nat) : Int) && match p with
      | .index a _ => (K.element a).any (·.same (.unsigned 1))
      | _ => false

/-- Is this, where it has a value, a number of `w` bytes? -/
def fits (defs : List Definition) (w : Nat) : Nat → Known → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, K, e => e.const.any (· < 256 ^ w) || w == 4 && e.turned.any (fun (x, _) => fits defs w fuel K x) ||
    isLeBytes w K (sum K.array K.here fuel e) || match e with
    | .param k | .old k => kind K.takes[k]?
    | .result => kind K.returns
    | .index (.param k) _ | .index (.old k) _ => match K.takes[k]? with | some (.list _ k) => kind (some k) | _ => false
    | .index (.here k) _ => kind (K.element (.here k))
    | .op .mod _ m => m.const.any fun n => 0 < n && n ≤ 256 ^ w
    | .op .div a b => b.const.any fun m => 0 < m && [1, 2, 4, 8].any fun u => 256 ^ u ≤ m * 256 ^ w && fits defs u fuel K a
    | .op .add a (.op .div x b) =>
      natural K a && natural K x && b.const.any fun m => 0 < m && K.given.any fun g => match g with
        | .op .lt (.op .add a' (.op .div hi b')) top =>
          a' == a && b' == b && top.const.any (· ≤ 256 ^ w) && K.given.contains (.op .lt x hi)
        | _ => false
    | .op .xor a b | .op .bitand a b | .op .bitor a b | .ite _ a b => fits defs w fuel K a && fits defs w fuel K b
    | .here k => K.here[k]?.any (fits defs w fuel K.closed)
    | .use k args => match defs[k]?, args.toList with | some d, some as => (d.body.put as).any (fits defs w fuel K) | _, _ => false
    | _ => false
where
  kind : Option Kind → Bool
    | some (.unsigned u) => u ≤ w
    | _ => false

/-- Does this calculate with parameter `i` whatever the numbers are? Then it has a value only where that has one. -/
def calculates (i : Nat) : Expr → Bool
  | .op o a b => (match o with | .add | .sub | .mul | .div | .mod | .xor | .bitand | .bitor => true | _ => false)
      && (a == .param i || b == .param i || calculates i a || calculates i b)
  | _ => false

/-- A definition is what its body is with the values in the places of its parameters. What it requires has to be of numbers alone,
and it has to calculate with each argument that is no number written out. -/
def unfolded (defs : List Definition) (K : Known) (word : Expr → Bool) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Bool :=
  match e with
  | .use k args => match defs[k]?, args.toList with
    | some d, some as => d.params.length == as.length && d.names.isEmpty && (d.requires.all fun r => met (r.put as))
        && ((d.params.zip as).zipIdx.all fun ((k, a), i) => match k with
          | .int => a.const.isSome
          | .unsigned 4 => word a && calculates i d.body
          | .list n el => K.array a == some n && (K.element a).any (·.same el)
          | _ => false)
        && (match d.body.put as with | some b => same b s | none => false)
    | _, _ => false
  | _ => false
where
  /-- A comparison of two numbers that are written out, and true. -/
  met : Option Expr → Bool
    | some (.op .le a b) => match a.const, b.const with | some x, some y => x ≤ y | _, _ => false
    | some (.op .lt a b) => match a.const, b.const with | some x, some y => x < y | _, _ => false
    | _ => false

/-- The rules that ask for nothing but the parts. -/
def alike (defs : List Definition) (fuel : Nat) (K : Known) (off : Expr → SExpr → Option Int) (e : Expr) (s : SExpr) : Option Int :=
  let same (e : Expr) (s : SExpr) : Bool := off e s == some 0
  let word := fits defs 4 fuel K
  low K e s <|> operation off e s <|> place K same e s <|>
  if turned word same e s || unfolded defs K word same e s then some 0 else none

/-! ## What one fact says -/

/-- Has `e` the value `yes` where the test `s` has the value `t`? -/
def told (level : Expr → Expr → SExpr → SExpr → Bool) (K : Known) (yes : Bool) (e : Expr) : Fact → Bool
  | (s, t) =>
    (match e, (comparison s).map fun c => if t == yes then c else opposite c with
      | .op o x y, some (o', a, b) => o == o' && (level x y a b || (o == .eq || o == .ne) && level x y b a)
      | _, _ => false) ||
    (match e, (comparison s).map fun c => if t then c else opposite c with     -- what is below another is not equal to it
      | .op .eq x y, some (.lt, a, b) => !yes && (level x y a b || level x y b a)
      | _, _ => false) ||
    (match s with                                                                -- a flag, which is 0 or 1
      | .bin o (.num n) a => isFlag K e a && (!may o t n 0 || !yes) && (!may o t n 1 || yes)
      | .bin o a (.num n) => isFlag K e a && (!may o t 0 n || !yes) && (!may o t 1 n || yes)
      | _ => false)
where
  /-- Has `a o b` the value `t`? -/
  may (o : String) (t : Bool) (a b : Int) : Bool := match Ode.binop o (.int a) (.int b) with | some (.bool r) => r == t | _ => false

/-! ## Definitions that are there as definitions -/

def args : SExpr → Option (List SExpr)
  | .nil => some []
  | .cons a r => (args r).map (a :: ·)
  | _ => none

/-- Is `s` 1 where `e` is true, and 0 where it is false? -/
def isBit (shows : List Fact → Bool → Expr → Bool) (K : Known) (e : Expr) (s : SExpr) : Bool :=
  isFlag K e s || few s && (branches s).all fun (A, l) => l == .num 1 && shows A true e || l == .num 0 && shows A false e

/-- What the parameter `j`, of kind `k`, stands for there, where it is `a` here and `s` there. -/
def parameter (defs : List Definition) (fuel : Nat) (off : Expr → SExpr → Option Int) (shows : List Fact → Bool → Expr → Bool)
    (arr : Nat → Nat → Expr → SExpr → Bool) (K : Known) (j : Nat) (k : Kind) (a : Expr) (s : SExpr) : Option Means :=
  match k, s with
  | .bool, s => if isBit shows K a s then some (.bit (.param j)) else none
  | .int, s => (off a s).map (.value (.param j))
  | .unsigned w, s => if fits defs w fuel K a then (off a s).map (.value (.param j)) else none
  | .signed w, s => if within w a then (off a s).map (.value (.param j)) else none
  | .list n el, s =>
    let byName := match s with
      | .name x => match K.names.lookup x, K.array a with
        | some (.array a' w), some m => if a == a' && (n == none || n == m) && (K.element a).any (·.same el) then some (.array (.param j) w) else none
        | _, _ => none
      | .slice (.name x) loS hiS => match a, n, el with
        | .index base (.op .range lo hi), some m, .unsigned 1 =>
          if 0 < m && K.names.lookup x == some (.array base 1) && (K.element base).any (·.same (.unsigned 1)) &&
             off lo loS == some 0 && off hi hiS == some 0 && off lo hiS == some (m : Int)
          then some (.array (.param j) 1) else none
        | _, _, _ => none
      | _ => none
    byName <|> match n, el with
      | some m, .unsigned w => if 0 < m && 1 < w && arr m w a s then some (.array (.param j) w) else none
      | _, _ => none
  | _, _ => none
where
  /-- Is this a number of so many bytes, with a sign? -/
  within (w : Nat) (e : Expr) : Bool := e.whole.any (fun n => (Kind.signed w).has (.int n)) || match e with
    | .param k | .old k => isSigned w K.takes[k]?
    | .result => isSigned w K.returns
    | .index a _ => isSigned w (K.element a)
    | _ => false
  isSigned (w : Nat) (k : Option Kind) : Bool := match k with | some (.signed u) => u == w | _ => false

def parameters (defs : List Definition) (fuel : Nat) (off : Expr → SExpr → Option Int) (shows : List Fact → Bool → Expr → Bool)
    (arr : Nat → Nat → Expr → SExpr → Bool) (K : Known) : Nat → List Kind → List Expr → List String → List SExpr → Option (List (String × Means))
  | _, [], [], [], [] => some []
  | j, k :: ks, a :: as, x :: xs, s :: ss =>
    match parameter defs fuel off shows arr K j k a s, parameters defs fuel off shows arr K (j + 1) ks as xs ss with
    | some m, some names => if xs.contains x then none else some ((x, m) :: names)
    | _, _ => none
  | _, _, _, _, _ => none

/-- Is `r` (a `requires` of a definition, with `as` put in) sure to hold where `K` holds and each `a ∈ as` has a value? -/
def metArg (K : Known) (ps : List Kind) (as : List Expr) (r : Expr) : Bool :=
  let isNum (e : Expr) : Bool := (ps.zip as).any fun (k, a) => a == e && match k with | .int | .unsigned _ | .signed _ => true | _ => false
  unfolded.met (some r) || match r with
  | .op .le (.num 0) e => isNum e && (natural K e || match e with
    | .op .sub x (.num 1) => K.given.contains (.op .le (.num 0) x) &&
      (K.given.contains (.op .ne x (.num 0)) || K.given.contains (.op .ne (.num 0) x) || K.given.contains (.op .lt (.num 0) x))
    | _ => false)
  | .op .le (.op .mul c (.op .div x c')) x' =>
    x' == x && c' == c && c.const.any (0 < ·) && natural K x && isNum (.op .div x c)
  | .op .le (.op .mul c (.op .sub x (.num 1))) b =>
    c.const.any (0 < ·) && isNum (.op .sub x (.num 1)) && K.given.contains (.op .le (.op .mul c x) b)
  | .op .lt e b => isNum e && (K.given.contains (.op .lt e b) || match e, b.const with
    | .op .mod _ m, some d => m.const.any fun c => 0 < c && c ≤ d
    | .op .div x m, some d => natural K x && m.const.any fun c => 0 < c && K.given.any fun g => match g with
      | .op .lt x' hi => x' == x && hi.const.any (· ≤ c * d)
      | _ => false
    | _, some d => K.given.any fun g => match g with | .op .lt e' hi => e' == e && hi.const.any (· ≤ d) | _ => false
    | _, none => false)
  | _ => false

/-- What is known inside of the definition `k`, applied to `as`, and of the one that it is there, `f`, applied to `s`; and the two bodies. -/
def innerArr (defs : List Definition) (olds : List Def) (fuel : Nat) (off : Expr → SExpr → Option Int) (shows : List Fact → Bool → Expr → Bool)
    (arr : Nat → Nat → Expr → SExpr → Bool) (K : Known) (k : Nat) (as : Expr) (f : String) (s : SExpr) :
    Option (Known × Expr × SExpr) :=
  match defs[k]?, as.toList, Ode.findDef olds f, args s with
  | some d, some as, some o, some ss =>
    if !Ode.native f && d.requires.all fun r => (r.put as).any (metArg K d.params as) then
      (parameters defs fuel off shows arr K 0 d.params as o.params ss).map fun names =>
        ({ takes := d.params, names := names, here := d.names, given := d.requires.filter (·.fixed 0), old := false }, d.body, o.body)
    else none
  | _, _, _, _ => none

def inner (defs : List Definition) (olds : List Def) (fuel : Nat) (off : Expr → SExpr → Option Int) (shows : List Fact → Bool → Expr → Bool) (K : Known) (k : Nat) (as : Expr) (f : String) (s : SExpr) :
    Option (Known × Expr × SExpr) :=
  innerArr defs olds fuel off shows (fun _ _ _ _ => false) K k as f s

/-! ## Words that go through a list -/

/-- The numbers that an argument of a restated definition may be. -/
def simple (K : Known) : List Expr :=
  .result :: ((List.range K.takes.length).map .old ++ (List.range K.takes.length).map (fun k => .len (.old k)) ++ (List.range K.vars).map .var)

/-- What an argument of a restated definition is: what has that name, or one of the numbers above, or true or false where one of those is. -/
def binding (off : Expr → SExpr → Option Int) (shows : List Fact → Bool → Expr → Bool) (K : Known) (s : SExpr) : Option Means :=
  match s with
  | .name x => match K.names.lookup x with | some m => if m.fixed K.vars then some m else none | none => none
  | s => match (simple K).findSome? fun e => (off e s).map (.value e) with
    | some m => some m
    | none => ((simple K).find? fun e => isBit shows K e s).map .bit

/-- The same for each parameter. No name is there twice. -/
def bindings (off : Expr → SExpr → Option Int) (shows : List Fact → Bool → Expr → Bool) (K : Known) : List String → List SExpr → Option (List (String × Means))
  | [], [] => some []
  | p :: ps, s :: ss =>
    match bindings off shows K ps ss, binding off shows K s with
    | some names, some m => if ps.contains p then none else some ((p, m) :: names)
    | _, _ => none
  | _, _ => none

/-- The same definition of the number that comes next: below (`down`), or above. -/
def onwards (f : Def) (ps : List String) (n : String) (down : Bool) : SExpr :=
  .call f.name (applied (ps.map SExpr.name ++ [.bin (if down then "-" else "+") (.name n) (.num 1)]))
where
  applied : List SExpr → SExpr
    | [] => .nil
    | a :: as => .cons a (applied as)

/-- With one variable more. It is `n`, or where a definition goes down, what is below `n`. -/
def Known.next (K : Known) (names : List (String × Means)) (n : String) (down : Bool) : Known :=
  { K with names := (n, .value (.var K.vars) (if down then 1 else 0)) :: names, vars := K.vars + 1 }

/-- A definition that goes through the numbers of `lo ..< hi`, from the last one down or from the first one up. -/
structure Walk where
  one : Known                                  -- what is known where it has come to one of them
  on : SExpr                                   -- the same definition of the number that comes next
  last : Int                                   -- what it is where none is left,
  rest : SExpr                                 -- and where one is

/-- `f`, applied to `s`, as such a definition. -/
def walks (fuel : Nat) (off : Known → Expr → SExpr → Option Int) (shows : Known → List Fact → Bool → Expr → Bool) (K : Known) (lo hi : Expr) (f : Def) (s : List SExpr) : List Walk :=
  match f.params.reverse, s.reverse with
  | n :: ps, start :: ss =>
    if ps.contains n || !lo.fixed K.vars || !hi.fixed K.vars then [] else match bindings (off K) (shows K) K ps.reverse ss.reverse, f.body with
    | some names, .ifx (.bin o x y) (.num last) rest => [true, false].filterMap fun down =>
      let v := Expr.var K.vars
      let next := K.next names n down
      -- It begins at the one end, and the test says that it has come to the other.
      if off K (if down then hi else lo) start == some 0 && o == "<="
        && (if down then level next fuel (off next) (.op .add v (.num 1)) lo x y else level next fuel (off next) hi v x y)
      then some { one := next.and [.op .le lo v, .op .lt v hi], on := onwards f ps.reverse n down, last := last, rest := rest } else none
    | _, _ => []
  | _, _ => []

/-- `every v in lo ..< hi has body` (`all`), or `some v …`, against such a definition: it is 1 where that holds, and 0 where it does not or where a
place of an array is not there. With `yes`, that holds where the definition is 1; else it does not hold where the definition is 0. -/
def ranged (fuel : Nat) (off : Known → Expr → SExpr → Option Int) (shows : Known → List Fact → Bool → Expr → Bool) (yes : Bool) (K : Known) (all : Bool) (lo hi body : Expr) (f : Def) (s : List SExpr) : Bool :=
  (walks fuel off shows K lo hi f s).any fun w => w.last == (if all then 1 else 0) && few w.rest
    -- Each end is 0, 1, or what it is of the others. Where that settles it, it is known of this one.
    && (branches w.rest).all fun (A, l) =>
      if l == w.on then yes != all || shows w.one A yes body
      else if l == .num (if yes then 1 else 0) then yes != all && shows w.one A yes body || w.one.given.any (shows w.one A false)
      else l == .num (if yes then 0 else 1)

/-- The other parts, where this expression is one of them. -/
def others (x : SExpr) : List (Int × Part) → Option (List (Int × Part))
  | [] => none
  | p :: m => if p = (1, .inl x) then some m else (others x m).map (p :: ·)

/-- `sum v in lo ..< hi of body`, against such a definition: what it is of the others, and the number that `body` is. -/
def added (fuel : Nat) (off : Known → Expr → SExpr → Option Int) (shows : Known → List Fact → Bool → Expr → Bool) (K : Known) (lo hi body : Expr) (f : Def) (s : List SExpr) : Bool :=
  (walks fuel off shows K lo hi f s).any fun w =>
    let all := sumThere w.one fuel w.rest
    w.last == 0 && (others w.on all.parts).any fun l => (Sum.mk l all.more).over (off w.one) (sum w.one.array w.one.here fuel body) == some 0

/-! ## What is shown -/

/-- What these are, where they are all one. -/
def agreed : List (Option Int) → Option Int
  | some n :: l => if l.all (· == some n) then some n else none
  | _ => none

mutual
/-- **How much more is the value of `s`, where it has one, than the number that `e` is?** -/
def offset (defs : List Definition) (olds : List Def) : Nat → Known → Expr → SExpr → Option Int
  | 0, _, _, _ => none
  | fuel + 1, K, e, s =>
    let off := offset defs olds fuel
    let shows := shows defs olds fuel
    let sum_e := sum K.array K.here fuel e
    leWord K (fun e s => off K e s == some 0) sum_e s <|>
    (sumThere K fuel s).over (fun e s => alike defs fuel K (off K) e s <|> match e, s with
      | .here k, s => K.here[k]?.bind fun e => off K.closed e s
      | e, .ifx t a b => if few t then agreed ([(true, a), (false, b)].filterMap fun (v, s) =>
          -- On this side the test is `v`. What is given may rule out some of the cases of that, or all of them.
          let may := (cases v t).filter fun A => !K.given.any (shows K A false)
          if may.isEmpty then none else some (off K (match e with
            | .ite c x y => if may.all (shows K · true c) then x else if may.all (shows K · false c) then y else e
            | e => e) s)) else none
      | .use k as, .call f ss => (inner defs olds fuel (off K) (shows K) K k as f ss).bind fun (K, e, s) => off K e s
      | .through .sum (.op .range lo hi) body, .call f ss => match Ode.findDef olds f, args ss with
        | some d, some ss => if !Ode.native f && added fuel off shows K lo hi body d ss then some 0 else none
        | _, _ => none
      | .through .sum a body, s => if (K.array a).isSome then off K (.through .sum (.op .range (.num 0) (.len a)) (body.at K.vars a)) s else none
      | _, _ => none) sum_e

/-- **Do these facts show that `e` has the value `yes`?** -/
def shows (defs : List Definition) (olds : List Def) : Nat → Known → List Fact → Bool → Expr → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, K, A, yes, e =>
    let off := offset defs olds fuel
    let shows := shows defs olds fuel
    A.any (told (level K fuel (off K)) K yes e) || yes && K.given.contains e ||
    match e with
    | .truth b => b == yes
    | .not a => shows K A (!yes) a
    | .op .and a b => if yes then shows K A true a && shows K A true b else shows K A false a || shows K A false b
    | .op .or a b => if yes then shows K A true a || shows K A true b else shows K A false a && shows K A false b
    | .ite c a b => shows K A true c && shows K A yes a || shows K A false c && shows K A yes b ||
        sure fuel K c == some .truth && shows (K.and (c.known true)) A yes a && shows (K.and (c.known false)) A yes b
    | .op .ne a b => shows K A (!yes) (.op .eq a b)
    | .op .eq a b => match K.array a, K.array b with
      | some n, some m =>                       -- two arrays: as long as each other, and each element the same
        let all := .through .all (.op .range (.num 0) (.len a)) (.op .eq (.index a (.var K.vars)) (.index b (.var K.vars)))
        shows K A yes (if n.isSome && n == m then all else .op .and (.op .eq (.len a) (.len b)) all)
      | _, _ => shows K A yes (.ite a b (.not b))            -- two tests
    | .here k => K.here[k]?.any (shows K.closed A yes)
    | .through w (.op .range lo hi) body =>
      !yes && (match w with                      -- it is not so of every one: of some it is not
        | .all => shows K A true (.through .any (.op .range lo hi) (.not body))
        | .any => shows K A true (.through .all (.op .range lo hi) (.not body))
        | _ => false) ||
      (w == .all || w == .any) && (yes == (w == .all) && shows K A true (.op .le hi lo) || A.any fun (s, t) => match s with       -- (of none it is so)
        | .bin o (.call f as) (.num n) => !told.may o t (if yes then 0 else 1) n && match Ode.findDef olds f, args as with
          | some d, some as => !Ode.native f && ranged fuel off shows yes K (w == .all) lo hi body d as
          | _, _ => false
        | _ => false)
    | .through w a body => (K.array a).isSome && shows K A yes (.through w (.op .range (.num 0) (.len a)) (body.at K.vars a))
    | .use k as => A.any fun (s, t) => match s with          -- a definition that is true or false is there one of 1 or 0
      | .bin o (.call f ss) (.num n) => (inner defs olds fuel (off K) (shows K) K k as f ss).any fun (K, e, s) => few s && (branches s).all fun (B, l) =>
          match l with | .num v => !told.may o t v n || shows K B yes e | _ => false
      | _ => false
    | _ => false
end

/-- Is the value of `s`, where it has one, the number that `e` is? -/
def number (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (e : Expr) (s : SExpr) : Bool := offset defs olds fuel K e s == some 0

/-- What is so where all these assertions hold, by those of them that have one case. -/
def together (facts : List SExpr) : List Fact :=
  facts.flatMap fun s => if few s then match cases true s with | [A] => A | _ => [] else []

/-- Is this true wherever all these assertions hold? It is found in each case of one of them. -/
def promised (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (facts : List SExpr) (e : Expr) : Bool :=
  facts.any fun s => few s && (cases true s).all fun A => shows defs olds fuel K (A ++ together facts) true e

/-- Is `s` the number `e`, or does a definition of the restated contract come to it? -/
def gives (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (e : Expr) (s : SExpr) : Bool :=
  number defs olds fuel K e s ||
  match s with
  | .call f as => match Ode.findDef olds f, args as with
    | some d, some as => !Ode.native f && match bindings (offset defs olds fuel K) (shows defs olds fuel K) K d.params as with
      | some names => number defs olds fuel { K with names := names } e d.body
      | none => false
    | _, _ => false
  | _ => false

/-! ## Arrays -/

/-- Hint for the `(length, width)` of a byte-packed list returned by an expression or `spec fn` (checked by `bytes`). -/
def shapeOf (olds : List Def) : Nat → SExpr → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, .letx _ _ rest => shapeOf olds fuel rest
  | fuel + 1, .ifx _ a b => shapeOf olds fuel a <|> shapeOf olds fuel b
  | _, .call f (.cons (.num w) (.cons l .nil)) =>
    if f == "le_bytes" && (w == 2 || w == 4 || w == 8) then
      match l with
      | .list xs => (lenS xs).map fun m => (m, w.toNat)
      | .each _ _ (.num 0) (.num n) => if 0 < n then some (n.toNat, w.toNat) else none
      | _ => none
    else none
  | fuel + 1, .call f _ =>
    if Ode.native f then none else (Ode.findDef olds f).bind fun o => shapeOf olds fuel o.body
  | _, _ => none
where
  lenS : SExpr → Option Nat
    | .nil => some 0
    | .cons _ r => (lenS r).map (· + 1)
    | _ => none

/-- Direct match of `e` against a name (`array`) or `le_bytes(w, name)` (`words`) without unfolding `.here`. -/
def bytesDirect (K : Known) (n w : Nat) : Expr → SExpr → Bool
  | e, .name x => K.names.lookup x == some (.array e w) && K.array e == some (some n) && (K.element e).any (·.same (.unsigned w))
  | e, .call f (.cons (.num m) (.cons (.name x) .nil)) => f == "le_bytes" && m == (w : Int) && K.names.lookup x == some (.words e n w)
  | _, _ => false

/-- Element-by-element matching of two written-out lists. -/
def listed (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) : Expr → SExpr → Bool
  | .nil, .nil => true
  | .cons a r, .cons x y => number defs olds fuel K a x && listed defs olds fuel K r y
  | _, _ => false

mutual
/-- Is `s` element `v0` of the list `e`, of `n` numbers of `w` bytes each? -/
def elem (defs : List Definition) (olds : List Def) (fuel : Nat) : Nat → Known → Nat → Nat → Expr → SExpr → Bool
  | 0, _, _, _, _, _ => false
  | depth + 1, K, n, w, e, s => match e, s with
    | .ite c a b, .ifx t x y => c.fixed 0 && few t && [(true, x), (false, y)].all fun (v, x) => (cases v t).all fun A =>
        shows defs olds fuel K A true c && elem defs olds fuel depth K n w a x || shows defs olds fuel K A false c && elem defs olds fuel depth K n w b x
    | .through .list (.op .range lo hi) body, s => lo == .num 0 && hi.const == some n &&
        (number defs olds fuel K body s || match body, s with
          | .index a j, .call v (.cons arrS (.cons idx .nil)) =>
            let u := if v == ".u16" then 2 else if v == ".u32" then 4 else if v == ".u64" then 8 else 0
            1 < u && u == w && placed.at_ (number defs olds fuel K) u j idx && match shapeOf olds 32 arrS with
              | some (m, u') => 0 < m && u' == u && bytes defs olds fuel depth K m u a arrS
              | none => false
          | _, _ => false)
    | .param _, s | .old _, s => K.array e == some (some n) && (K.element e).any (·.same (.unsigned w)) && number defs olds fuel K (.index e (.var 0)) s
    | _, _ => false

/-- Is `s` the list `e` of `n` numbers, made one by one, written out, or a `where`-bound list? -/
def items (defs : List Definition) (olds : List Def) (fuel : Nat) : Nat → Known → Nat → Nat → Expr → SExpr → Bool
  | 0, _, _, _, _, _ => false
  | depth + 1, K, n, w, e, s => match e, s with
    | e, .name x => K.names.lookup x == some (.words e n w)
    | e, .each x v (.num lo) (.num m) => lo == 0 && m == (n : Int) && K.vars == 0 && K.names.all (·.2.fixed 0)
        && elem defs olds fuel depth ({ K with names := (v, .value (.var 0) 0) :: K.names, vars := 1 }.and [.op .le (.num 0) (.var 0), .op .lt (.var 0) (.num n)]) n w e x
    | .list es, .list xs => (es.toList.any fun l => l.length == n) && listed defs olds fuel K es xs
    | _, _ => false

/-- Are the bytes that `s` is, `w` for each, those of the `n` elements of the list that `e` is? -/
def bytes (defs : List Definition) (olds : List Def) (fuel : Nat) : Nat → Known → Nat → Nat → Expr → SExpr → Bool
  | 0, _, _, _, _, _ => false
  | depth + 1, K, n, w, e, s =>
    bytesDirect K n w e s || match e, s with
    | .here k, s => K.here[k]?.any fun e => bytes defs olds fuel depth K.closed n w e s
    | e, .letx x d rest =>                                  -- a name that a `let` gives is one that `where` gives
      match (List.range K.here.length).find? (fun k => K.here[k]?.any fun e => number defs olds fuel K.closed e d) with
      | some k => bytes defs olds fuel depth { K with names := (x, .value (.here k) 0) :: K.names } n w e rest
      | none =>
        let asWords := match d with
          | .list xs => match shapeOf.lenS xs with
            | some m => if m == 0 then false else
              match (List.range K.here.length).findSome? (fun k => match (K.here[k]? : Option Expr) with
                | some (.list elts) =>
                  elts.toList.bind fun es =>
                    if es.length == m then
                      [1, 2, 4, 8].findSome? fun u =>
                        if es.all (fits defs u fuel K.closed) && items defs olds fuel depth K.closed m u (.list elts) d then some (k, u) else none
                    else none
                | _ => none) with
              | some (k, u) =>
                bytes defs olds fuel depth { K with names := (x, .words (.here k) m u) :: K.names, hereArr := (k, m, u) :: K.hereArr } n w e rest
              | none => false
            | none => false
          | .each _ _ (.num 0) (.num m) =>
            if m ≤ 0 then false else
            let mNat := m.toNat
            match (List.range K.here.length).findSome? (fun k => match (K.here[k]? : Option Expr) with
              | some (.through .list (.op .range (.num 0) hi) body) =>
                if hi.const == some mNat then
                  [1, 2, 4, 8].findSome? fun u =>
                    if fits defs u fuel { K.closed with vars := 1 } body && items defs olds fuel depth K.closed mNat u (.through .list (.op .range (.num 0) hi) body) d then some (k, u) else none
                else none
              | _ => none) with
            | some (k, u) =>
              bytes defs olds fuel depth { K with names := (x, .words (.here k) mNat u) :: K.names, hereArr := (k, mNat, u) :: K.hereArr } n w e rest
            | none => false
          | _ => false
        asWords || match shapeOf olds 32 d with
          | some (m, u) => if m == 0 || u ≤ 1 then false else
            match (List.range K.here.length).find? (fun k => K.here[k]?.any fun e_k => bytes defs olds fuel depth K.closed m u e_k d) with
            | some k => bytes defs olds fuel depth { K with names := (x, .array (.here k) u) :: K.names, hereArr := (k, m, u) :: K.hereArr } n w e rest
            | none => false
          | none => false
    | .ite c a b, .ifx t x y =>
      c.fixed 0 && few t && [(true, x), (false, y)].all fun (v, side) => (cases v t).all fun A =>
        shows defs olds fuel K A true c && bytes defs olds fuel depth (K.and (c.known true)) n w a side ||
        shows defs olds fuel K A false c && bytes defs olds fuel depth (K.and (c.known false)) n w b side
    | .use k as, .call f ss =>
      match innerArr defs olds fuel (offset defs olds fuel K) (shows defs olds fuel K) (bytes defs olds fuel depth K) K k as f ss with
      | some (K', e, s) =>
        if K.self == some (k, f, n, w, K'.names) then true
        else bytes defs olds fuel depth { K' with self := some (k, f, n, w, K'.names) } n w e s
      | none => false
    | e, s =>
      if w == 1 then items defs olds fuel depth K n w e s else match s with
        | .call f (.cons (.num m) (.cons l .nil)) => f == "le_bytes" && m == (w : Int) && items defs olds fuel depth K n w e l
        | _ => false
end

/-- Does `b` give the element `y` of `w` bytes: directly via `gives`, or as a `w`-byte little-endian read of a byte-packed list `bytes`? -/
def givesWord (defs : List Definition) (olds : List Def) (fuel depth : Nat) (K : Known) (w : Nat) (y : Expr) (b : SExpr) : Bool :=
  gives defs olds fuel K y b || match y, b with
    | .index a j, .call f (.cons arrS (.cons idx .nil)) =>
      let u := if f == ".u16" then 2 else if f == ".u32" then 4 else if f == ".u64" then 8 else 0
      1 < u && u == w && placed.at_ (number defs olds fuel K) u j idx && match shapeOf olds 32 arrS with
        | some (m, u') => 0 < m && u' == u && bytes defs olds fuel depth K m u a arrS
        | none => false
    | _, _ => false

/-! ## The whole contract -/

/-- What the restated contract says that the function does with the array `k`. -/
def use (p : Procedure) (k : Nat) : Ode.Mode := if p.mayChange.contains k then .inout else .read

/-- Is the array `k` one of numbers? (One whose numbers have a sign is only read, so far.) -/
def counted (p : Procedure) (k : Nat) : Kind → Bool
  | .unsigned w => 0 < w
  | .signed w => 0 < w && use p k == .read
  | _ => false

/-- The arguments of the restated contract that each parameter is given in, and what each of their names stands for. -/
def sameArgs (p : Procedure) : Nat → List Kind → List (String × Ode.Kind) → Option (List (String × Means))
  | _, [], [] => some []
  | k, .list none el :: ks, (x, .array m (.given l each)) :: (l', .number) :: as =>
    if counted p k el && each == el.bytes && l == l' && m == use p k
    then (sameArgs p (k + 1) ks as).map ((x, .array (.old k) each) :: (l, .value (.len (.old k)) 0) :: ·) else none
  | k, .list (some n) el :: ks, (x, .array m (.const size)) :: as =>
    if counted p k el && 0 < n && size == n * el.bytes && m == use p k
    then (sameArgs p (k + 1) ks as).map ((x, .array (.old k) el.bytes) :: ·) else none
  | k, .unsigned w :: ks, (x, .number) :: as => (sameArgs p (k + 1) ks as).map ((x, if w == 8 then .value (.old k) 0 else .low (.old k) w) :: ·)
  | k, .signed w :: ks, (x, .number) :: as => if 0 < w then (sameArgs p (k + 1) ks as).map ((x, .signed (.old k) w) :: ·) else none
  | k, .bool :: ks, (x, .number) :: as => (sameArgs p (k + 1) ks as).map ((x, .flag (.old k)) :: ·)
  | _, _, _ => none

/-- What the name of the result stands for, which is there as a number of at least 32 bits. (Where the restated contract gives an equation for it,
its name is `result`.) -/
def resultNames (c : Contract) (k : Option Kind) : List (String × Means) :=
  match k, c.result.or (if c.returns.isSome then some "result" else none) with
  | some (.unsigned w), some x => [(x, if w == 8 then .value .result 0 else .low .result (max w 4))]
  | some (.signed w), some x => [(x, .signed .result (max w 4))]
  | some .bool, some x => [(x, .flag .result)]
  | _, _ => []

/-- Has this a value whatever the numbers are that are passed? -/
def hasValue (c : Contract) : SExpr → Bool
  | .num n => 0 ≤ n
  | .name x => c.args.any fun (y, a) => y == x && match a with | .number => true | _ => false
  | .bin o a b => hasValue c a && ((o == "+" || o == "*" || o == "+64") && hasValue c b || match b with | .num m => (o == "%" || o == "/") && 0 < m | _ => false)
  | _ => false

/-- The comparison that is asked for. `a != b` is there as `a < b || b < a`. -/
def compares (s : SExpr) : Option (Op × SExpr × SExpr) :=
  match s with
  | .bin o (.bin p a b) (.bin q b' a') => if o == "||" && p == "<" && q == "<" && a == a' && b == b' then some (.ne, a, b) else comparison s
  | s => comparison s

/-- Is `s` true where this is, and has each side of it a value? -/
def owes (fuel : Nat) (off : Expr → SExpr → Option Int) (K : Known) (c : Contract) (e : Expr) (s : SExpr) : Bool :=
  (match e, compares s with
    | .op o x y, some (o', a, b) => o == o' && hasValue c a && hasValue c b && level K fuel off x y a b
    | _, _ => false) ||
  match s with                                                                   -- a flag, which is 1 where that is true
    | .bin o a (.num n) => hasValue c a && 0 ≤ n && (isFlag K e a && told.may o true 1 n || match e with | .not e => isFlag K e a && told.may o true 0 n | _ => false)
    | _ => false

/-- The same where all of these are true. -/
def owed (fuel : Nat) (off : Expr → SExpr → Option Int) (K : Known) (c : Contract) (A : List Expr) : SExpr → Bool
  | .bin o a b => A.any (fun e => owes fuel off K c e (.bin o a b)) ||
      o == "&&" && owed fuel off K c A a && owed fuel off K c A b || o == "||" && (owed fuel off K c A a || owed fuel off K c A b)
  | _ => false

/-- Does this hold of whatever a caller passes who keeps to what the contract requires? It may say that a flag is 0 or 1, which C sees to, and that an
array has at most 2^63 - 1 bytes. -/
def asked (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (c : Contract) (s : SExpr) : Bool :=
  (match s with
    | .bin o (.bin o' (.name x) (.num m)) (.num n) => o == "<=" && o' == "%" && m == 256 && n == 1 && match K.names.lookup x with | some (.flag _) => true | _ => false
    | .bin o (.name x) (.num n) => o == "<" && match K.names.lookup x with
      | some (.value (.len (.old k)) _) => match K.takes[k]? with | some (.list none el) => ((2 ^ 63 : Nat) : Int) ≤ n * el.bytes | _ => false
      | _ => false
    | _ => false) ||
  K.given.any fun e => e.few && (e.cases true).all fun A => owed fuel (offset defs olds fuel K) K c A s

/-- May the trace depend on no more there than here? What is not named there is named here; and each value that is named there is that of something
named here. (The length of an array may show.) -/
def reveals (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (c : Contract) (shown : List Expr) : Bool :=
  (K.names.all fun (x, m) => c.hidden.contains x || match m with
      | .array (.old k) _ | .value (.old k) _ => shown.contains (.param k)
      | .value (.len _) _ => true
      | _ => false)
    && c.traceExprs.all fun s => hasValue c s && shown.any fun e => (offset defs olds fuel K (e.unchanged []) s).isSome || isFlag K (e.unchanged []) s

/-- The length of an array, as `Expr.unchanged` writes it. -/
def length : Expr → Expr
  | .param k => .len (.old k)
  | a => .len a

/-- With one variable more, which is one of the numbers of `lo ..< hi`. -/
def Known.opened (K : Known) (lo hi : Expr) : Known :=
  ({ K with vars := K.vars + 1 } : Known).and [.op .le lo (.var K.vars), .op .lt (.var K.vars) hi]

/-- Is `s` the number `e`, or one that is equal to it by what is given? -/
def equals (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (e : Expr) (s : SExpr) : Bool :=
  number defs olds fuel K e s || K.given.any fun g => match g with
    | .op .eq x y => x == e && number defs olds fuel K y s || y == e && number defs olds fuel K x s
    | _ => false

/-- Is `t` one of the numbers of `lo ..< hi`, by what is given? -/
def between (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (t : Expr) (lo hi : SExpr) : Bool :=
  (lo == .num 0 && natural K t || K.given.any fun g => match g with | .op .le x m => m == t && equals defs olds fuel K x lo | _ => false)
    && K.given.any fun g => match g with | .op .lt m x => m == t && equals defs olds fuel K x hi | _ => false

/-- What an `ensures` says of an array of numbers of `w` bytes, where it does so one by one: number `v` of them is `b`, for each `v` in `lo ..< hi`. -/
def things (w : Nat) (s : Ensure) : Option (String × SExpr × SExpr × SExpr) :=
  (match s.value with
    | .each b v lo hi => if w == 1 then some (v, b, lo, hi) else none
    | .call f (.cons (.num m) (.cons (.each b v lo hi) .nil)) => if f == "le_bytes" && m == (w : Int) then some (v, b, lo, hi) else none
    | _ => none).filter fun (_, _, lo, _) => s.lo == SExpr.times w lo

/-- Does this promise, `e`, follow from those that are there, where this is known? (`K` has no name for the result.) -/
def follows (p : Procedure) (defs : List Definition) (olds : List Def) (fuel : Nat) (c : Contract) : Nat → Known → Expr → Bool
  | 0, _, _ => false
  | depth + 1, K, e =>
    let follows := follows p defs olds fuel c depth
    let truth (t : Expr) : Bool := sure fuel K t == some .truth
    let equation (e : Expr) : Bool := p.returns.any (·.same (.unsigned 8)) && (given e).any fun y => c.returns.any (gives defs olds fuel K y)
    promised defs olds fuel { K with names := resultNames c p.returns ++ K.names } c.postFacts e || equation e || K.given.contains e || match e with
    | .truth b => b
    | .ite t a b => a != .truth true && b != .truth true && follows K (.ite t a (.truth true)) && follows K (.ite t (.truth true) b) ||
        truth t && follows (K.and (t.known true)) a && follows (K.and (t.known false)) b
    | .op .and a b => follows K a && follows K b
    | .op .or a b => truth a && follows (K.and (a.known false)) b || truth b && follows (K.and (b.known false)) a
    | .here k => K.here[k]?.any (follows K.closed)
    | .op .eq x y => equal follows K x y || equal follows K y x || x == y && (sure fuel K x).isSome
    | .through .all (.op .range lo hi) body => lo.fixed K.vars && hi.fixed K.vars && sure fuel K lo == some .number && sure fuel K hi == some .number
        && K.names.all (·.2.fixed K.vars) && follows (K.opened lo hi) body
    | .through .all a body => (K.array a).isSome && follows K (.through .all (.op .range (.num 0) (length a)) (body.at K.vars a))
    | _ => false
where
  /-- Are these equal? Two arrays are if they are as long as each other, and each element is the same. -/
  equal (follows : Known → Expr → Bool) (K : Known) (x y : Expr) : Bool :=
    written K x y || element K x y || match y with
      | .ite c a b => follows K (.ite c (.op .eq x a) (.op .eq x b))
      | .through .list (.op .range lo hi) body => (K.array x).isSome &&
        lo == .num 0 && follows K (.op .eq (length x) hi) && follows K (.through .all (.op .range (.num 0) hi) (.op .eq (.index x (.var K.vars)) body))
      | y => (K.array x).isSome && (K.array y).isSome && follows K (.op .eq (length x) (length y)) &&
        follows K (.through .all (.op .range (.num 0) (length x)) (.op .eq (.index x (.var K.vars)) (.index y (.var K.vars))))
  /-- Is `x` an array that may change, and are its bytes there those of `y`? -/
  written (K : Known) (x y : Expr) : Bool :=
    match x with
    | .param k => match p.takes[k]? with
      | some (.list (some n) (.unsigned w)) => c.ensures.any fun s =>
          K.names.lookup s.run == some (.array (.old k) w) && s.lo == .num 0 && s.hi == .num ((n * w : Nat) : Int) && bytes defs olds fuel fuel K n w y s.value
      | _ => false
    | _ => false
  /-- Is `x` an element of an array that may change, and is `y` what it is there? -/
  element (K : Known) (x y : Expr) : Bool :=
    match x with
    | .index (.param k) t => match p.takes[k]? with
      | some (.list _ (.unsigned w)) => c.ensures.any fun s => K.names.lookup s.run == some (.array (.old k) w) && (things w s).any fun (v, b, lo, hi) =>
          between defs olds fuel K t lo hi && givesWord defs olds fuel fuel { K with names := (v, .value t 0) :: K.names } w y b
      | _ => false
    | _ => false
  /-- What this says that the result is. -/
  given : Expr → Option Expr
    | .op .eq x y => if x == .result then some y else if y == .result then some x else none
    | .ite t a b => match given a, given b with | some x, some y => some (.ite t x y) | _, _ => none
    | _ => none

/-- Is there a result wherever the restated contract is kept? Of fewer than 32 bits, it has to be promised that it fits: it is there as a number of 32. -/
def resultThere (p : Procedure) (c : Contract) : Bool :=
  match p.returns with
  | none => true
  | some (.unsigned w) => 4 ≤ w || below 0 (256 ^ w)
  | some (.signed w) => 4 ≤ w || 0 < w && below (256 ^ w / 2) (256 ^ w)
  | some .bool => below 0 2
  | _ => false
where
  /-- Is it promised that `up` more than the result is less than `n`, in 32 bits? -/
  below (up n : Nat) : Bool := c.postFacts.any fun s => match s with
    | .bin o (.bin o' e (.num m)) (.num k) => o == "<" && o' == "%" && m == (word32 : Int) && k == (n : Int) && match e with
      | .name x => up == 0 && isResult x
      | .bin o (.name x) (.num u) => o == "+64" && u == (up : Int) && isResult x
      | _ => false
    | _ => false
  isResult (x : String) : Bool := ((resultNames c p.returns).lookup x).isSome

/-- The parameters that may be other than they were when it returns: those that it may change, and the arrays that may have bytes in common with another. -/
def changed (p : Procedure) : List Nat := p.mayChange ++ p.shared.flatMap fun (k, j, _) => [k, j]

/-- What is known when it is called: a parameter and its `old` are one value, and what is required is true. -/
def atCall (p : Procedure) (names : List (String × Means)) : Known :=
  { takes := p.takes, names := names, here := p.names.map (·.unchanged []), given := (p.requires.map (·.unchanged [])).filter (·.fixed 0) }

/-- What is known when it has returned. What was required is still so, if `where` gives nothing that may have changed. -/
def atReturn (p : Procedure) (names : List (String × Means)) : Known :=
  let here := p.names.map (·.unchanged (changed p))
  let K := atCall p names
  { K with returns := p.returns, here := here, given := if here == K.here then K.given else [] }

/-- Does the restated contract promise this, which the contract of Accord 1 promises? -/
def promises (p : Procedure) (defs : List Definition) (olds : List Def) (c : Contract) (names : List (String × Means)) (e : Expr) : Bool :=
  follows p defs olds 64 c 8 (atReturn p names) (e.unchanged (changed p))

/-- **Does what the restated contract promises make true what the contract of Accord 1 promises, and does it ask for no more?** -/
def restates (p : Procedure) (defs : List Definition) (olds : List Def) (c : Contract) : Bool :=
  let fuel := 64
  match sameArgs p 0 p.takes c.args with
  | none => false
  | some names =>
    let K := atCall p names
    let array (x : String) : Option Nat := match names.lookup x with | some (.array (.old k) _) => some k | _ => none
    -- Every argument has a register and a name of its own, and no name of the result hides one.
    p.takes.all Kind.passed && (places p.takes (argRegs c.arm64)).isSome && decide (c.args.map (·.1)).Nodup
    && !(c.args.any fun (x, _) => x == "result" || c.result == some x) && c.places.isEmpty
    -- Called as C calls, and with no more stack than is allowed.
    && c.customArgs.isNone && c.customRet.isNone && c.customKeeps.isNone && c.customKeepsVec.isNone && c.stackBits.isNone
    && p.stack.const.any (c.stack ≤ ·)
    -- It asks for nothing of the caller but what C and Accord ask for, and the contract requires.
    && c.asks.all (asked defs olds fuel K c)
    && c.aligns.all (fun (x, a) => match names.lookup x with | some (.array _ w) => a == w | _ => false)
    && c.disjoint.all (fun (x, y, g) => g == 1 && x != y && match array x, array y with
      | some a, some b => (p.mayChange.contains a || p.mayChange.contains b) && !(p.shared.any fun (k, j, _) => k == a && j == b || k == b && j == a)
      | _, _ => false)
    -- It lets two arrays have bytes in common where the contract does: one that may change, and one that is only read.
    && p.shared.all (fun (k, j, any) => c.shared.any fun (x, y, any') => any == any' && match array x, array y with
      | some a, some b => p.mayChange.contains a && !p.mayChange.contains b && (k == a && j == b || k == b && j == a)
      | _, _ => false)
    && p.mayReveal.all (reveals defs olds fuel K c)
    && resultThere p c
    && p.ensures.all (promises p defs olds c names)

/-- The first promise that is missing there, by its number: for a refusal that says so. -/
def missing (p : Procedure) (defs : List Definition) (olds : List Def) (c : Contract) : Option Nat :=
  (sameArgs p 0 p.takes c.args).bind fun names => p.ensures.findIdx? fun e => !promises p defs olds c names e

end Same
end Accord
