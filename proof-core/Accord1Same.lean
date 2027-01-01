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
namespace Same

open Ode (SExpr Def Contract Ensure)

/-- What is known of the names. -/
structure Known where
  takes : List Kind                            -- the kinds of the parameters
  names : List (String × Nat)                  -- a parameter's name in the restated contract, and its place here
  lens : List (String × Nat) := []             -- the name of a slice's length
  old : Bool := false                          -- does a name of an array stand for what was there at the call?
  vars : List (String × Nat) := []             -- the variable of a word that goes through a list
  lets : List (String × Expr) := []            -- what a `let` of a restated definition stands for
  here : List Expr := []                       -- what `where` gives
  result : Option String := none               -- the name of the result
  last : Option (String × Nat) := none         -- inside the definition that stands for an `every`: `n - 1` is this variable

/-- The number that an expression of numbers alone is. -/
def _root_.Accord.Expr.const : Expr → Option Nat
  | .num n => some n
  | .op .add a b => do return (← a.const) + (← b.const)
  | .op .mul a b => do return (← a.const) * (← b.const)
  | .op .sub a b => do let x ← a.const; let y ← b.const; if y ≤ x then some (x - y) else none
  | .op .pow a b => do let x ← a.const; let y ← b.const; if y ≤ 256 then some (x ^ y) else none
  | _ => none

/-- An expression with the parameters replaced by what a definition is applied to. Only forms that definitions of words of a cipher need. -/
def _root_.Accord.Expr.put (args : List Expr) : Expr → Option Expr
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

def _root_.Accord.Expr.toList : Expr → Option (List Expr)
  | .nil => some []
  | .cons a r => r.toList.map (a :: ·)
  | _ => none

/-- How many bytes an element has, where this is an array of unsigned numbers. -/
def elementBytes : Option Kind → Option Nat
  | some (.list _ (.unsigned w)) => if w = 0 then none else some w
  | _ => none

/-- The parameter that an expression names, as it was at the call or, where `old` is false, as it is. -/
def Known.named? (K : Known) : Expr → Option Nat
  | .param k => if K.old then none else some k
  | .old k => if K.old then some k else none
  | _ => none

/-- If `e` is an array and `x` its name in the restated contract: how many bytes an element has. -/
def Known.array (K : Known) (e : Expr) (x : String) : Option Nat :=
  match K.named? e with
  | some k => if K.names.lookup x == some k && (K.vars.lookup x).isNone && (K.lets.lookup x).isNone then elementBytes K.takes[k]? else none
  | none => none

/-- Are these one kind? (No record is compared here.) -/
def _root_.Accord.Kind.same : Kind → Kind → Bool
  | .int, .int | .bool, .bool => true
  | .unsigned a, .unsigned b | .signed a, .signed b => a == b
  | .list n k, .list m j => n == m && k.same j
  | _, _ => false

/-- Is the kind that is there this one? -/
def isKind (there : Option Kind) (k : Kind) : Bool :=
  match there with | some j => j.same k | none => false

/-! ## Numbers

One rule for each form. In each, `same` compares the parts. -/

/-- A number that is written out. -/
def constant (e : Expr) (s : SExpr) : Bool :=
  match s with | .num n => e.const.any fun (m : Nat) => n == (m : Int) | _ => false

/-- A name whose value is a whole register, a length, the result, a variable, or what a `let` gives. -/
def named (K : Known) (e : Expr) (s : SExpr) : Bool :=
  match s with
  | .name x =>
    match K.vars.lookup x, K.lets.lookup x with
    | some v, _ => e == .var v
    | none, some d => e == d
    | none, none =>
      if K.result == some x then e == .result
      else match K.lens.lookup x, e with
        | some k, .len (.param j) | some k, .len (.old j) => j == k
        | none, .param k | none, .old k => K.names.lookup x == some k && isKind K.takes[k]? (.unsigned 8)
        | _, _ => false
  | _ => false

/-- Is `x` the name of this parameter, and hidden by no other? -/
def Known.register (K : Known) (x : String) (k : Nat) : Bool :=
  K.names.lookup x == some k && (K.vars.lookup x).isNone && (K.lets.lookup x).isNone && K.result != some x

/-- A narrow number: the lowest bytes of its register. -/
def narrow (K : Known) (e : Expr) (s : SExpr) : Bool :=
  match s, e with
  | .bin o (.name x) (.num m), .param k | .bin o (.name x) (.num m), .old k =>
    o == "%" && K.register x k && (match K.takes[k]? with | some (.unsigned w) => m == ((256 ^ w : Nat) : Int) | _ => false)
  | _, _ => false

/-- An operation that is the same on both sides. -/
def operation (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Bool :=
  match e, s with
  | .op p x y, .bin o a b => sign p == some o && same x a && same y b
  | _, _ => false
where
  sign : Op → Option String
    | .add => some "+" | .sub => some "-" | .mul => some "*" | .mod => some "%" | .xor => some "^" | .bitand => some "&" | .bitor => some "|" | _ => none

/-- `n - 1`, inside the definition that stands for an `every`: the variable. -/
def lastOne (K : Known) (e : Expr) (s : SExpr) : Bool :=
  match s, K.last with
  | .bin o (.name x) (.num m), some (n, v) => o == "-" && m == 1 && x == n && e == .var v
  | _, _ => false

/-- How many numbers a word of 32 bits can be. -/
def words : Nat := 4294967296

/-- A 32-bit word turned: `x * 2**n mod 2**32 + x div 2**k`, where n + k = 32. -/
def turned (word : Expr → Bool) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Bool :=
  match e, s with
  | .op .add (.op .mod (.op .mul x p) q) (.op .div y r), .bin o (.bin o' a (.num m)) (.num k) =>
    o == ">>>32" && o' == "%" && m == (words : Int) && x == y && word x && same x a && 0 < k && k < 32
      && q.const == some words && p.const == some (2 ^ (32 - k.toNat)) && r.const == some (2 ^ k.toNat)
  | _, _ => false

/-- An element of an array, which the restated contract has as its bytes. -/
def place (K : Known) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Bool :=
  match e, s with
  | .index a j, .index (.name x) i => K.array a x == some 1 && same j i
  | .index a j, .call v (.cons (.name x) (.cons i .nil)) =>
    match K.array a x with
    | some w => (w == 2 && v == ".u16" || w == 4 && v == ".u32" || w == 8 && v == ".u64") && at_ same w j i
    | none => false
  | _, _ => false
where
  /-- Is `i` the place of the first byte of element `j`, `w` bytes each? -/
  at_ (same : Expr → SExpr → Bool) (w : Nat) (j : Expr) (i : SExpr) : Bool :=
    (match i with | .num n => j.const.any fun (m : Nat) => n == ((w * m : Nat) : Int) | _ => false) ||
    (match i with | .bin o (.num n) i => o == "*" && n == (w : Int) && same j i | _ => false)

/-- Is this, where it has a value, a number below 2**32? -/
def word (defs : List Definition) (K : Known) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e => match e with
    | .op .mod _ m => m.const.any fun n => 0 < n && n ≤ 4294967296
    | .op .xor a b => word defs K fuel a && word defs K fuel b
    | .index (.param k) _ | .index (.old k) _ => (match K.takes[k]? with | some (.list _ (.unsigned w)) => w ≤ 4 | _ => false)
    | .here k => match K.here[k]? with | some x => word defs K fuel x | none => false
    | .use k args => match defs[k]?, args.toList with
      | some d, some as => match d.body.put as with
        | some (.op .add (.op .mod (.op .mul x p) q) (.op .div y r)) =>
          x == y && word defs K fuel x && (match p.const, q.const, r.const with | some p, some q, some r => p * r == 4294967296 && q == 4294967296 | _, _, _ => false)
        | _ => false
      | _, _ => false
    | _ => false

/-- Does this calculate with parameter `i` whatever the numbers are? Then it has a value only where that has one. -/
def calculates (i : Nat) : Expr → Bool
  | .op o a b => (match o with | .add | .sub | .mul | .div | .mod | .xor | .bitand | .bitor => true | _ => false)
      && (a == .param i || b == .param i || calculates i a || calculates i b)
  | _ => false

/-- A definition is what its body is with the values in the places of its parameters. What it requires has to be of numbers alone,
and it has to calculate with each argument that is no number written out. -/
def unfolded (defs : List Definition) (word : Expr → Bool) (same : Expr → SExpr → Bool) (e : Expr) (s : SExpr) : Bool :=
  match e with
  | .use k args => match defs[k]?, args.toList with
    | some d, some as => d.params.length == as.length && d.names.isEmpty && (d.requires.all fun r => met (r.put as))
        && ((d.params.zip as).zipIdx.all fun ((k, a), i) => match k with | .int => a.const.isSome | .unsigned 4 => word a && calculates i d.body | _ => false)
        && (match d.body.put as with | some b => same b s | none => false)
    | _, _ => false
  | _ => false
where
  /-- A comparison of two numbers that are written out, and true. -/
  met : Option Expr → Bool
    | some (.op .le a b) => match a.const, b.const with | some x, some y => x ≤ y | _, _ => false
    | some (.op .lt a b) => match a.const, b.const with | some x, some y => x < y | _, _ => false
    | _ => false

/-- **Is the value of `s`, where it has one, the number that `e` is?** -/
def number (defs : List Definition) (K : Known) : Nat → Expr → SExpr → Bool
  | 0, _, _ => false
  | fuel + 1, e, s =>
    let same := number defs K fuel
    constant e s || named K e s || narrow K e s || lastOne K e s || operation same e s || turned (word defs K fuel) same e s || place K same e s
      || unfolded defs (word defs K fuel) same e s

/-! ## Conditions -/

/-- Has this a number whatever the arguments are? -/
def _root_.Accord.Expr.always (takes : List Kind) (returned : Bool) : Expr → Bool
  | .num _ => true
  | .param k | .old k => match takes[k]? with | some (.unsigned _) => true | _ => false
  | .result => returned
  | .len (.param k) | .len (.old k) => match takes[k]? with | some (.list _ _) => true | _ => false
  | _ => false

/-- Is the test `s` true only where `e` is true (`yes`), or only where `e` is false? -/
def condition (defs : List Definition) (K : Known) (fuel : Nat) (yes : Bool) (e : Expr) (s : SExpr) : Bool :=
  let num := number defs K fuel
  match s, e with
  | .bin "<=" a b, .op .le x y => yes && num x a && num y b
  | .bin "<" a b, .op .lt x y => yes && num x a && num y b
  | .bin ">=" a b, .op .le x y => yes && num x b && num y a
  | .bin ">" a b, .op .lt x y => yes && num x b && num y a
  | .bin "<=" a b, .op .lt x y => !yes && num x b && num y a
  | .bin "<" a b, .op .le x y => !yes && num x b && num y a
  | .bin "==" a b, .op .eq x y => yes && num x a && num y b
  | .bin "!=" a b, .op .ne x y => yes && num x a && num y b
  | .bin "==" a b, .op .ne x y => !yes && num x a && num y b
  | .bin "!=" a b, .op .eq x y => !yes && num x a && num y b
  | _, _ => false

/-- Is the test `s` the flag `e` among the arguments? Its lowest byte is 1 where it is true. -/
def flag (K : Known) (e : Expr) (s : SExpr) : Bool :=
  match e, s with
  | .param k, .bin o (.bin o' (.name x) (.num m)) (.num n) | .old k, .bin o (.bin o' (.name x) (.num m)) (.num n) =>
    o == "==" && o' == "%" && m == 256 && n == 1 && K.register x k && isKind K.takes[k]? .bool
  | _, _ => false

def args : SExpr → Option (List SExpr)
  | .nil => some []
  | .cons a r => (args r).map (a :: ·)
  | _ => none

/-- The array that has this name, by its place. -/
def arrayNamed (K : Known) : SExpr → Option Nat
  | .name x => (List.range K.takes.length).find? fun k => (K.array (.old k) x).isSome
  | _ => none

/-- What an argument of a restated definition is here: an array, by its place, or a number, by what it is equal to. -/
def binding (defs : List Definition) (K : Known) (fuel : Nat) (s : SExpr) : Option (Nat × Bool) :=
  match arrayNamed K s with
  | some k => some (k, true)
  | none => ((List.range K.takes.length).find? fun k => number defs K fuel (.old k) s).map fun k => (k, false)

/-- The same for each parameter: the arrays and the numbers. No name is there twice. -/
def bindings (defs : List Definition) (K : Known) (fuel : Nat) : List String → List SExpr → Option (List (String × Nat) × List (String × Expr))
  | [], [] => some ([], [])
  | p :: ps, s :: ss =>
    match bindings defs K fuel ps ss, binding defs K fuel s with
    | some (arrays, numbers), some (k, array) =>
      if ps.contains p then none else if array then some ((p, k) :: arrays, numbers) else some (arrays, (p, .old k) :: numbers)
    | _, _ => none
  | _, _ => none

/-- The cases of the definition that stands for an `every`, behind the first. -/
def steps (defs : List Definition) (fuel : Nat) (inside : Known) (again : SExpr) (body : Expr) : Nat → SExpr → Bool
  | 0, _ => false
  | k + 1, .ifx t a b =>
    (a == .num 0 && steps defs fuel inside again body k b) ||     -- a case in which it does not hold: nothing has to be shown of it
    (a == again && b == .num 0 && condition defs inside fuel true body t)
  | _, _ => false

/-- `every v in lo ..< hi has body`, against a definition that takes the last number off: 1 where it holds, and 0 where it does
not or where a place of an array is not there. `f`: the definition. `s`: what it is applied to. -/
def everyLast (defs : List Definition) (K : Known) (fuel : Nat) (lo hi body : Expr) (f : Def) (s : List SExpr) : Bool :=
  match f.params.reverse, s.reverse with
  | n :: ps, top :: ss =>
    number defs K fuel hi top && !ps.contains n && K.vars.isEmpty && K.old && K.here.isEmpty &&
    match bindings defs K fuel ps.reverse ss.reverse, f.body with
    | some (arrays, numbers), .ifx (.bin o (.name m) low) (.num 1) rest =>
      let inside : Known := { takes := K.takes, names := arrays, old := true, lets := numbers }
      o == "<=" && m == n && number defs inside fuel lo low
        && steps defs fuel { inside with last := some (n, 0) } (.call f.name (applied (ps.reverse.map SExpr.name ++ [.bin "-" (.name n) (.num 1)]))) body 8 rest
    | _, _ => false
  | _, _ => false
where
  applied : List SExpr → SExpr
    | [] => .nil
    | a :: as => .cons a (applied as)

/-- Is `e` true wherever the assertion `s` holds? -/
def promise (defs : List Definition) (olds : List Def) (K : Known) (returned : Bool) (fuel : Nat) : Nat → Expr → SExpr → Bool
  | 0, _, _ => false
  | depth + 1, e, s =>
    condition defs K fuel true e s ||
    match s, e with
    | .bin "||" a b, .ite c x (.truth true) =>
      (match c with | .op _ l r => l.always K.takes returned && r.always K.takes returned | _ => false)
        && condition defs K fuel false c a && promise defs olds K returned fuel depth x b
    | .bin "||" a b, .op .or x y => promise defs olds K returned fuel depth x a && promise defs olds K returned fuel depth y b
    | .bin "&&" a b, .op .and x y => promise defs olds K returned fuel depth x a && promise defs olds K returned fuel depth y b
    | .bin "==" (.call f as) (.num 1), .through .all (.op .range lo hi) body =>
      match Ode.findDef olds f, args as with
      | some d, some as => !Ode.native f && everyLast defs K fuel lo hi body d as
      | _, _ => false
    | _, _ => false

/-! ## Arrays -/

/-- Is `s` element `v0` of the list `e`, of `n` numbers of `w` bytes each? -/
def elem (defs : List Definition) (K : Known) (fuel n w : Nat) : Nat → Expr → SExpr → Bool
  | 0, _, _ => false
  | depth + 1, e, s => match e with
    | .ite c a b => match s with
      | .ifx t x y => flag K c t && elem defs K fuel n w depth a x && elem defs K fuel n w depth b y
      | _ => false
    | .through .list (.op .range lo hi) body => lo == .num 0 && hi == .num n && number defs K fuel body s
    | .param k | .old k => isKind K.takes[k]? (.list (some n) (.unsigned w)) && number defs K fuel (.index e (.var 0)) s
    | _ => false

/-- Numbers written out. -/
def listed (defs : List Definition) (K : Known) (fuel : Nat) : Expr → SExpr → Bool
  | .nil, .nil => true
  | .cons a r, .cons x y => number defs K fuel a x && listed defs K fuel r y
  | _, _ => false

/-- Is `s` the list `e` of `n` numbers, made one by one? -/
def made (defs : List Definition) (K : Known) (fuel n w : Nat) (e : Expr) : SExpr → Bool
  | .each x v (.num lo) (.num m) => lo == 0 && m == (n : Int) && K.vars.isEmpty && K.last.isNone && elem defs { K with vars := [(v, 0)] } fuel n w 8 e x
  | _ => false

/-- Are the bytes that `s` is, `w` for each, those of the `n` elements of the list that `e` is? -/
def bytes (defs : List Definition) (olds : List Def) (fuel : Nat) : Nat → Known → Nat → Nat → Expr → SExpr → Bool
  | 0, _, _, _, _, _ => false
  | depth + 1, K, n, w, e, s =>
    match s with
    | .call f (.cons (.num m) (.cons l .nil)) => f == "le_bytes" && m == (w : Int) && w != 1 &&
      (made defs K fuel n w e l || match e, l with | .list items, .list xs => (items.toList.any fun l => l.length == n) && listed defs K fuel items xs | _, _ => false)
    | .letx x d rest =>                                     -- a name that a `let` gives is one that `where` gives
      match (List.range K.here.length).find? (fun k => K.here[k]?.any fun e => number defs K fuel e d) with
      | some k => K.vars.isEmpty && K.last.isNone && bytes defs olds fuel depth { K with lets := (x, .here k) :: K.lets } n w e rest
      | none => false
    | .call f (.cons (.name x) .nil) => match e with       -- a definition of one array, restated
      | .use k (.cons a .nil) => match defs[k]?, Ode.findDef olds f, K.named? a with
        | some d, some o, some j => !Ode.native f && (K.array a x).isSome && d.params.length == 1 && d.requires.isEmpty && o.params.length == 1
            && (match K.takes[j]?, d.params[0]? with
              | some (.list (some m) (.unsigned u)), some q => q.same (.list (some m) (.unsigned u))
              | _, _ => false)
            && bytes defs olds fuel depth { takes := d.params, names := o.params.map fun p => (p, 0), here := d.names } n w d.body o.body
        | _, _, _ => false
      | _ => false
    | s => w == 1 && made defs K fuel n w e s

/-! ## The whole contract -/

/-- A parameter that is not changed is what it was: `p1` and `old p1` are one value, and it is written `old p1` here. -/
def _root_.Accord.Expr.unchanged (changed : List Nat) : Expr → Expr
  | .param k => if changed.contains k then .param k else .old k
  | .not a => .not (a.unchanged changed) | .neg a => .neg (a.unchanged changed) | .len a => .len (a.unchanged changed) | .list a => .list (a.unchanged changed)
  | .op o a b => .op o (a.unchanged changed) (b.unchanged changed) | .index a b => .index (a.unchanged changed) (b.unchanged changed)
  | .cons a b => .cons (a.unchanged changed) (b.unchanged changed) | .through w a b => .through w (a.unchanged changed) (b.unchanged changed)
  | .ite c a b => .ite (c.unchanged changed) (a.unchanged changed) (b.unchanged changed)
  | .part a n => .part (a.unchanged changed) n | .record ns a => .record ns (a.unchanged changed) | .use k a => .use k (a.unchanged changed)
  | e => e

/-- The arguments of the restated contract that each parameter is given in: its name there and its place here, and the same for the length of a
slice. -/
def sameArgs (p : Procedure) : Nat → List Kind → List (String × Ode.Kind) → Option (List (String × Nat) × List (String × Nat))
  | _, [], [] => some ([], [])
  | k, .list none (.unsigned 1) :: ks, (x, .bytes l) :: (l', .number) :: as =>
    if l == l' && !p.mayChange.contains k then (sameArgs p (k + 1) ks as).map fun (ns, ls) => ((x, k) :: ns, (l, k) :: ls) else none
  | k, .list (some n) (.unsigned w) :: ks, (x, a) :: as =>
    if 0 < w && 0 < n && (match a with | .bytesConst m => m == n * w && !p.mayChange.contains k | .inout m => m == n * w && p.mayChange.contains k | _ => false)
    then (sameArgs p (k + 1) ks as).map fun (ns, ls) => ((x, k) :: ns, ls) else none
  | k, .unsigned _ :: ks, (x, .number) :: as | k, .bool :: ks, (x, .number) :: as => (sameArgs p (k + 1) ks as).map fun (ns, ls) => ((x, k) :: ns, ls)
  | _, _, _ => none

/-- Has this a value whatever the numbers are that are passed? A number that is passed, and what is left of such a one by a number above zero. -/
def hasValue (c : Contract) : SExpr → Bool
  | .name x => c.args.any fun (y, a) => y == x && match a with | .number => true | _ => false
  | .bin o a (.num m) => o == "%" && 0 < m && hasValue c a
  | _ => false

/-- A flag is 0 or 1, which C sees to: the lowest byte of its register. -/
def asksFlag (p : Procedure) (names : List (String × Nat)) : SExpr → Bool
  | .bin o (.bin o' (.name x) (.num m)) (.num n) => o == "<=" && o' == "%" && m == 256 && n == 1 && (names.lookup x).any fun k => isKind p.takes[k]? .bool
  | _ => false

/-- Is it an array? -/
def _root_.Accord.Procedure.takesArray (p : Procedure) (k : Nat) : Bool := match p.takes[k]? with | some (.list _ _) => true | _ => false

/-- May the trace depend on no more there than here? What is not named there is named here; and each value that is named there is that of something
named here. -/
def reveals (p : Procedure) (defs : List Definition) (fuel : Nat) (K : Known) (c : Contract) (shown : List Expr) : Bool :=
  K.names.all (fun (x, k) => c.hidden.contains x || shown.contains (.param k) && (p.takesArray k || isKind p.takes[k]? (.unsigned 8)))
    && c.traceExprs.all fun s => hasValue c s && shown.any fun e => number defs { K with result := none } fuel (e.unchanged p.mayChange) s

/-- Does this promise, `e`, follow from one of the promises there? -/
def follows (p : Procedure) (defs : List Definition) (olds : List Def) (fuel : Nat) (K : Known) (c : Contract) (e : Expr) : Bool :=
  c.postFacts.any (promise defs olds K p.returns.isSome fuel 8 (e.unchanged p.mayChange)) ||
  match e with
  | .op .eq (.param k) x => p.mayChange.contains k && (match p.takes[k]? with
    | some (.list (some n) (.unsigned w)) => c.ensures.any fun s =>
        K.names.lookup s.run == some k && s.lo == .num 0 && s.hi == .num ((n * w : Nat) : Int) && bytes defs olds fuel fuel K n w (x.unchanged p.mayChange) s.value
    | _ => false)
  | _ => false

/-- **Does what the restated contract promises make true what the contract of Accord 1 promises, and does it ask for no more?** -/
def restates (p : Procedure) (defs : List Definition) (olds : List Def) (c : Contract) : Bool :=
  let fuel := 64
  match sameArgs p 0 p.takes c.args with
  | none => false
  | some (names, lens) =>
    let K : Known := { takes := p.takes, names := names, lens := lens, old := true, result := c.result }
    -- Every argument has a register and a name of its own, and no name of the result hides one.
    p.takes.all Kind.passed && (places p.takes (argRegs c.arm64)).isSome && decide (c.args.map (·.1)).Nodup
    && !(c.args.any fun (x, _) => x == "result" || c.result == some x) && c.places.isEmpty
    -- Called as C calls, and with no more stack and no other feature than is allowed.
    && c.customArgs.isNone && c.customRet.isNone && c.customKeeps.isNone && c.customKeepsVec.isNone && c.stackBits.isNone
    && p.stack.const.any (c.stack ≤ ·)
    && p.requires.isEmpty && p.names.isEmpty                     -- (neither is compared yet)
    -- It asks for nothing of the caller but what C and Accord ask for.
    && c.asks.all (asksFlag p names)
    && c.aligns.all (fun (x, a) => (names.lookup x).any fun (k : Nat) => match (p.takes[k]? : Option Kind) with | some (.list _ (.unsigned w)) => a == w | _ => false)
    && c.disjoint.all (fun (x, y, g) => g == 1 && x != y && [x, y].all (fun x => (names.lookup x).any p.takesArray) && [x, y].any fun x => (names.lookup x).any p.mayChange.contains)
    && p.mayReveal.all (reveals p defs fuel K c)
    && (match p.returns with | none => c.result.isNone | some (.unsigned 8) => c.result.isSome && c.returns.isNone | _ => false)
    && p.ensures.all (follows p defs olds fuel K c)

end Same
end Accord
