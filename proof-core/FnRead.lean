import AccordRead
/-!
# The contract of a function, read from its own text

`readFunction` reads the canonical text of the contract Carol chose (`f(...)` definitions, then one `contract`) into the
definitions and the `Contract` that `Ode.verdictAll` is asked about. Nothing that comes with the code has a part in it.
What it does not read it refuses. Definitions and expressions are read by `AccordRead.lean`.
-/
namespace Ode

namespace FnRead

open AccordRead

/-! ## The text -/

/-- A parameter, or the result: its type, with what the type says beside the kind of value. -/
structure Param where
  name : String := "result"
  mode : String := ""                          -- `out`, `mut`, or neither: only read
  ty : OType := .prim ""
  vartime : Bool := false
  range : Option (Nat × Nat) := none           -- (the least value, and the first above the greatest)
  preds : List (String × OExpr) := []          -- (`{x: T | P}`)
  deriving Repr, Inhabited

structure OContract where
  params : List Param
  ret : Option Param := none
  requires : List OExpr := []
  ensures : List OExpr := []
  reveal : List OExpr := []
  needs : List String := []
  decreases : Option OExpr := none
  stack : Option OExpr := none
  deriving Repr, Inhabited

def bitsOf : String → Option Nat
  | "u8" => some 8 | "u16" => some 16 | "u32" => some 32 | "u64" => some 64 | _ => none

def parsePType : Nat → P Param
  | 0, _ => .error "contract: type exceeded parser fuel"
  | fuel + 1, toks => do
    let element (t : Param) : Except String Unit :=
      if t.range.isSome || !t.preds.isEmpty || t.ty == .prim "bool" then .error "contract: a bound on each element of an array is not read" else pure ()
    match toks with
      | .ident "vartime" :: rest => do
        let (t, rest) ← parsePType fuel rest
        pure ({ t with vartime := true }, rest)
      | .sym "[" :: .sym "]" :: rest => do
        let (t, rest) ← parsePType fuel rest
        element t
        pure ({ t with ty := .slice t.ty }, rest)
      | .sym "[" :: rest => do
        let (n, rest) ← AccordRead.parseExpr fuel 0 rest
        let ((), rest) ← expectSym "]" rest
        let (t, rest) ← parsePType fuel rest
        element t
        pure ({ t with ty := .array t.ty (← AccordRead.countOf (constOf n)) }, rest)
      | .sym "{" :: .ident x :: .sym ":" :: rest => do
        let (t, rest) ← parsePType fuel rest
        let ((), rest) ← expectSym "|" rest
        let (e, rest) ← AccordRead.parseExpr fuel 0 rest
        let ((), rest) ← expectSym "}" rest
        pure ({ t with preds := t.preds ++ [(x, e)] }, rest)
      | .ident nm :: .ident "in" :: rest => do
        let ((lo, hi, among), rest) ← parseRange fuel rest
        let some w := bitsOf nm | throw s!"contract: no range of `{nm}`"
        let (some lo, some hi) := (constOf (lo.getD (.num 0)), constOf (hi.getD (.num (2 ^ w)))) | throw "contract: a range between what is no number"
        let more := if among then 1 else 0
        if lo < hi + more && hi + more ≤ 2 ^ w then pure ({ ty := .prim nm, range := some (lo, hi + more) }, rest)
        else throw s!"contract: no such range of `{nm}`"
      | .ident nm :: rest => pure ({ ty := .prim nm }, rest)
      | _ => throw "contract: expected a type"

def parsePParams : Nat → P (List Param)
  | 0, _ => .error "contract: parameters exceeded fuel"
  | fuel + 1, toks => do
    if let .sym ")" :: rest := toks then return ([], rest)
    let (mode, toks) := match toks with
      | .ident "out" :: .ident x :: rest => ("out", .ident x :: rest)
      | .ident "mut" :: .ident x :: rest => ("mut", .ident x :: rest)
      | _ => ("", toks)
    let (nm, rest) ← parseIdent toks
    let ((), rest) ← expectSym ":" rest
    let (t, rest) ← parsePType fuel rest
    let p := { t with name := nm, mode := mode }
    match rest with
    | .sym "," :: rest => do
      let (more, rest) ← parsePParams fuel rest
      return (p :: more, rest)
    | .sym ")" :: rest => return ([p], rest)
    | _ => throw "contract: expected `,` or `)` after a parameter"

/-- Expressions with commas between them. -/
def parseExprs : Nat → P (List OExpr)
  | 0, _ => .error "contract: clause exceeded fuel"
  | fuel + 1, toks => do
    let (e, rest) ← AccordRead.parseExpr fuel 0 toks
    match rest with
    | .sym "," :: rest => do
      let (more, rest) ← parseExprs fuel rest
      return (e :: more, rest)
    | _ => return ([e], rest)

def parseClauses : Nat → OContract → P OContract
  | 0, _, _ => .error "contract: clauses exceeded fuel"
  | fuel + 1, c, toks =>
    match toks with
    | .sym "}" :: rest => .ok (c, rest)
    | .ident "requires" :: rest => do
      let (es, rest) ← parseExprs fuel rest
      parseClauses fuel { c with requires := c.requires ++ es } rest
    | .ident "ensures" :: rest => do
      let (es, rest) ← parseExprs fuel rest
      parseClauses fuel { c with ensures := c.ensures ++ es } rest
    | .ident "reveal" :: rest => do
      let (es, rest) ← parseExprs fuel rest
      parseClauses fuel { c with reveal := c.reveal ++ es } rest
    | .ident "needs" :: .sym "(" :: rest => do
      let (ws, rest) ← parseIdList fuel rest
      parseClauses fuel { c with needs := c.needs ++ ws } rest
    | .ident "decreases" :: rest => do
      let (e, rest) ← AccordRead.parseExpr fuel 0 rest
      if c.decreases.isSome then throw "contract: two `decreases`"
      parseClauses fuel { c with decreases := some e } rest
    | .ident "stack" :: .sym "(" :: rest => do
      let (e, rest) ← AccordRead.parseExpr fuel 0 rest
      let ((), rest) ← expectSym ")" rest
      if c.stack.isSome then throw "contract: two `stack(...)`"
      parseClauses fuel { c with stack := some e } rest
    | t :: _ => .error s!"contract: unexpected `{t.text}`"
    | [] => .error "contract: the text ends before the contract does"

def parseContract (toks : List Tok) : Except String (List OSpecFn × OContract) := do
  let fuel := toks.length * 8 + 64
  let (fns, rest) ← parseDefs fuel toks []
  let .ident "contract" :: .sym "(" :: rest := rest | throw "contract: expected `contract (...)`"
  let (params, rest) ← parsePParams fuel rest
  let (ret, rest) ← match rest with
    | .sym "->" :: rest => do
      let (t, rest) ← parsePType fuel rest
      pure (some t, rest)
    | _ => pure (none, rest)
  let ((), rest) ← expectSym "{" rest
  let (c, rest) ← parseClauses fuel { params := params, ret := ret } rest
  if !rest.isEmpty then throw "contract: text after the contract"
  return (fns, c)

/-! ## Its parameters -/

def Param.isArray (p : Param) : Bool :=
  match p.ty with
  | .slice _ | .array _ _ => true
  | _ => false

/-- How many bytes an array of fixed length has. -/
def Param.size (p : Param) : Nat :=
  match p.ty with
  | .array (.prim e) n => (bitsOf e).getD 0 / 8 * n
  | _ => 0

/-- Which parameters this account has. A number is a `u64`: a caller in C or Rust declares that type, and his compiler then gives
the whole register. (Of a narrower type it may leave anything in the upper bits.) -/
def Param.ok (p : Param) : Bool :=
  match p.ty with
  | .slice (.prim "u8") => p.mode == ""
  | .array (.prim e) n => (bitsOf e).isSome && n > 0
  | .prim t => p.mode == "" && t == "u64"
  | _ => false

/-- How many bits a result of this type has, if it is one. The function fills the register, so a result may be of any width. -/
def resultBits : OType → Option Nat
  | .prim "bool" => some 1
  | .prim t => bitsOf t
  | _ => none

/-- The arguments a parameter is: an array of a length given with it is two, its address and `a_len`. -/
def Param.args (p : Param) : List (String × Kind) :=
  match p.ty with
  | .slice _ => [(p.name, .bytes (p.name ++ "_len")), (p.name ++ "_len", .number)]
  | .array _ _ => [(p.name, if p.mode == "out" then .out p.size else if p.mode == "mut" then .inout p.size
      else .bytesConst p.size)]
  | _ => [(p.name, .number)]

/-! ## Conditions on numbers -/

/-- `e` with these names replaced. (No name of what they are replaced by is ever bound in `e` but where the name
itself is, and there it is left.) -/
def subst (m : List (String × SExpr)) : SExpr → SExpr
  | .name x => (m.lookup x).getD (.name x)
  | .num n => .num n
  | .nil => .nil
  | .bin op a b => .bin op (subst m a) (subst m b)
  | .ifx c a b => .ifx (subst m c) (subst m a) (subst m b)
  | .index a i => .index (subst m a) (subst m i)
  | .call f args => .call f (subst m args)
  | .list items => .list (subst m items)
  | .cons a rest => .cons (subst m a) (subst m rest)
  | .letx x e rest => .letx x (subst m e) (subst (m.filter (·.1 != x)) rest)
  | .each e x a b => .each (subst (m.filter (·.1 != x)) e) x (subst m a) (subst m b)
  | .slice a lo hi => .slice (subst m a) (subst m lo) (subst m hi)
  | .withx a puts => .withx (subst m a) (subst m puts)

/-- A number plus multiples of arguments. -/
def linear (nums : List String) : SExpr → Option (Int × List (String × Int))
  | .num n => some (n, [])
  | .name x => if nums.contains x then some (0, [(x, 1)]) else none
  | .bin op a b =>
    match linear nums a, linear nums b with
    | some (j, xs), some (k, ys) =>
      if op == "+" then some (j + k, xs ++ ys)
      else if op == "-" then some (j - k, xs ++ ys.map fun (x, c) => (x, -c))
      else if op == "*" && xs.isEmpty then some (j * k, ys.map fun (x, c) => (x, j * c))
      else if op == "*" && ys.isEmpty then some (j * k, xs.map fun (x, c) => (x, k * c))
      else none
    | _, _ => none
  | _ => none

/-- What the caller sees to, of numbers: a bound of one argument, or that a sum is no less than zero. -/
def require (c : Contract) (nums : List String) (e : SExpr) : Except String Contract := do
  let isNum (x : String) := nums.contains x
  match e with
  | .bin ">=" (.name x) (.num k) => if isNum x && 0 ≤ k && k < M64 then return { c with atLeast := c.atLeast ++ [(x, k.toNat)] }
  | .bin "<=" (.num k) (.name x) => if isNum x && 0 ≤ k && k < M64 then return { c with atLeast := c.atLeast ++ [(x, k.toNat)] }
  | .bin "<" (.num k) (.name x) => if isNum x && 0 ≤ k && k < M64 - 1 then return { c with atLeast := c.atLeast ++ [(x, k.toNat + 1)] }
  | .bin "<" (.name x) (.num k) => if isNum x && 0 ≤ k && k < M64 then return { c with bounds := c.bounds ++ [(x, k.toNat)] }
  | .bin "<=" (.name x) (.num k) => if isNum x && 0 ≤ k && k < M64 - 1 then return { c with bounds := c.bounds ++ [(x, k.toNat + 1)] }
  | .bin "<=" (.bin "+" (.bin "*" (.num m) (.name x)) (.num j)) (.num k) =>
    if isNum x && 0 < m && 0 ≤ j && j ≤ k && (k - j) / m < M64 - 1 then
      return { c with bounds := c.bounds ++ [(x, ((k - j) / m).toNat + 1)] }
  | _ => pure ()
  let .bin op a b := e | throw "contract: a condition that is no comparison of numbers"
  let (some a, some b) := (linear nums a, linear nums b) | throw "contract: a condition that is not linear in the numbers given"
  let atLeastZero (less more : Int × List (String × Int)) (by_ : Int) : Int × List (String × Int) :=
    (more.1 - less.1 - by_, nums.filterMap fun x =>
      let total (ts : List (String × Int)) := ((ts.filter (·.1 == x)).map (·.2)).sum
      let k := total more.2 - total less.2
      if k == 0 then none else some (x, k))
  let lines ← match op with
    | "<=" => pure [atLeastZero a b 0]
    | "<" => pure [atLeastZero a b 1]
    | ">=" => pure [atLeastZero b a 0]
    | ">" => pure [atLeastZero b a 1]
    | "==" => pure [atLeastZero a b 0, atLeastZero b a 0]
    | _ => throw s!"contract: a condition with `{op}`"
  return { c with preLines := c.preLines ++ lines }

/-- The stack a function may use: so many bytes, or so many more for each of `(x - S) / D`, or for each bit of it; each number below 2^63. -/
def stackOf (number : OExpr → Except String SExpr) (nums : List String) (e : OExpr) : Except String (Nat × Option StackBits) := do
  let constOf (e : OExpr) := (AccordRead.constOf e).filter (· < 2 ^ 63)
  if let some n := constOf e then
    return (n, none)
  match e with
  | .bin "+" base (.bin "*" step u) =>
    if let (some b, some st) := (constOf base, constOf step) then
      let (u, linear) := match u with | .call "bits" [u] => (u, false) | _ => (u, true)
      let (u, d) ← match u with
        | .bin "/" u d =>
          match constOf d with
          | some dv => if dv > 0 then pure (u, dv) else throw "contract: a `stack` that is not read"
          | none => throw "contract: a `stack` that is not read"
        | _ => pure (u, 1)
      let (u, s) ← match u with
        | .bin "-" u s =>
          match constOf s with
          | some sv => pure (u, sv)
          | none => throw "contract: a `stack` that is not read"
        | _ => pure (u, 0)
      match ← number u with
      | .name x => if nums.contains x then return (b, some ⟨st, x, s, d, linear⟩)
      | _ => pure ()
    throw "contract: a `stack` that is not read"
  | _ => throw "contract: a `stack` that is not read"

/-! ## Promises -/

def conj : OExpr → List OExpr
  | .bool true => []
  | .bin "&&" a b => conj a ++ conj b
  | e => [e]

/-- `a == E` or `a[LO..HI] == E`, where `a` is written: the array, the part if it is not all of it, and `E`. -/
def promise (written : List Param) (e : OExpr) : Except String (Option (String × Option (Nat × Nat) × OExpr)) := do
  match e with
  | .bin "==" (.ident a) v => return if written.any (·.name == a) then some (a, none, v) else none
  | .bin "==" (.slice (.ident a) lo hi) v =>
    match written.find? (·.name == a) with
    | none => return none
    | some p =>
      let .array (.prim _) n := p.ty | throw s!"contract: `{a}` is promised in parts, and only an array of numbers can be"
      let (some l, some h) := (constOf lo, constOf hi) | throw s!"contract: a part of `{a}` between what is no number"
      if l ≥ h || h > n then throw s!"contract: no such part of `{a}`"
      return some (a, if l == 0 && h == n then none else some (l, h), v)
  | _ => return none

/-- The promises about one array: one of all of it, or parts that make it up, in its order. -/
def whole (p : Param) (parts : List (Option (Nat × Nat))) : Bool :=
  match parts with
  | [none] => true
  | _ =>
    let done := parts.foldl (fun at_ part => match at_, part with
      | some k, some (l, h) => if l == k then some h else none
      | _, _ => none) (some 0)
    match p.ty with
    | .array _ n => done == some n
    | _ => false

/-- What a clause says of numbers alone, or (`neg`) that it is not so: comparisons, with `&&` and `||` between them. -/
def factOf (number : OExpr → Except String SExpr) (bools : List String) : Bool → OExpr → Except String SExpr
  | neg, .bool b => .ok (if b != neg then .bin "==" (.num 0) (.num 0) else .bin "<" (.num 0) (.num 0))
  | neg, .un "!" e => factOf number bools (!neg) e
  | neg, .ident x => if bools.contains x then .ok (.bin "==" (.name x) (.num (if neg then 0 else 1))) else .error "contract: a promise that is no comparison"
  | neg, .ifx c a b => do
    .ok (.bin "||" (both (← factOf number bools false c) (← factOf number bools neg a)) (both (← factOf number bools true c) (← factOf number bools neg b)))
  | neg, .bin op a b => do
    if op == "&&" || op == "||" then
      let x ← factOf number bools neg a
      let y ← factOf number bools neg b
      return if (op == "&&") != neg then both x y else .bin "||" x y
    let compare (o : String) : Except String SExpr := do return .bin o (← number a) (← number b)
    if (op == "==") && !neg || op == "!=" && neg then compare "=="
    else if op == "==" || op == "!=" then return .bin "||" (← compare "<") (← compare ">")
    else match op, neg with
      | "<", false | ">=", true => compare "<"
      | "<=", false | ">", true => compare "<="
      | ">", false | "<=", true => compare ">"
      | ">=", false | "<", true => compare ">="
      | _, _ => throw "contract: a promise that is no comparison"
  | _, _ => .error "contract: a promise that is no comparison"
where
  both (x y : SExpr) : SExpr :=
    let sure := SExpr.bin "==" (.num 0) (.num 0)
    if x == sure then y else if y == sure then x else .bin "&&" x y

/-- `a.u64(8)`, `a[3]`: the array, the number there, of how many bytes that is a multiple, and how many bytes are read. -/
def placeIn (arrays : List Param) : OExpr → Option (Param × OExpr × Nat × Nat)
  | .call f [.ident a, i] => (arrays.find? (·.name == a)).bind fun p =>
    if viewWidth f != 0 && p.ty.value matches .arr (.int 8) _ then some (p, i, 1, viewWidth f) else none
  | .index (.ident a) i => match arrays.find? (·.name == a) with
    | some p => match p.ty with
      | .array (.prim t) _ => let k := (bitsOf t).getD 0 / 8; some (p, i, k, k)
      | _ => none
    | none => none
  | _ => none

abbrev Places := List (String × String × Nat × Nat)

mutual
/-- A promise with a name for each element, at a number, of an array that is written: `d[3]` is the number that is left there. What `old(...)` has in it is
of the entry, and stays; and where a name is bound, it is that array no more. -/
def named (arrays : List Param) (e : OExpr) : StateT Places (Except String) OExpr := do
  if let some (p, i, unit, size) := placeIn arrays e then
    if let some i := constOf i then
      if i * unit + size > p.size then throw s!"contract: no such place in `{p.name}`"
      let x := s!"{p.name}.{i * unit}.{size}"
      modify fun l => if l.any (·.1 == x) then l else l ++ [(x, p.name, i * unit, size)]
      return .ident x
  match e with
  | .num _ | .bool _ | .ident _ | .const _ _ | .call "old" _ => return e
  | .un op a => return .un op (← named arrays a)
  | .bin op a b => return .bin op (← named arrays a) (← named arrays b)
  | .field a f => return .field (← named arrays a) f
  | .index a b => return .index (← named arrays a) (← named arrays b)
  | .slice a b c => return .slice (← named arrays a) (← named arrays b) (← named arrays c)
  | .call f es => return .call f (← namedAll arrays es)
  | .list es => return .list (← namedAll arrays es)
  | .withx a es => return .withx (← named arrays a) (← namedAll arrays es)
  | .comp a x b c => return .comp (← named (arrays.filter (·.name != x)) a) x (← named arrays b) (← named arrays c)
  | .ifx a b c => return .ifx (← named arrays a) (← named arrays b) (← named arrays c)
  | .letx x t a b => return .letx x t (← named arrays a) (← named (arrays.filter (·.name != x)) b)

def namedAll (arrays : List Param) : List OExpr → StateT Places (Except String) (List OExpr)
  | [] => return []
  | e :: es => return (← named arrays e) :: (← namedAll arrays es)
end

/-- `a.u64(8) < N`, `a[3] <= N`: the place in `a` as (its first byte, how many bytes), and the first number too great. -/
def fieldBound (arrays : List Param) (e : OExpr) : Except String (Option (String × Nat × Nat × Nat)) := do
  let .bin op place n := e | return none
  if op != "<" && op != "<=" then return none
  let some (p, i, unit, size) := placeIn arrays place | return none
  let (some i, some n) := (constOf i, constOf n) | throw s!"contract: a bound in `{p.name}` that is no number"
  let n := if op == "<=" then n + 1 else n
  if n == 0 || i * unit + size > p.size then throw s!"contract: no such bound in `{p.name}`"
  return some (p.name, i * unit, size, n)

def ENTRY : String := "contract: in a promise, an array that is written is named by its elements at numbers (`d[3]`), and what it held is `old(d)`; of an `out` array that is not known"

/-! ## The contract -/

/-- In a promise, `old(a)` is what `a` held; what it holds then is said of its elements, one by one (`named`). And nothing is said of what an `out` array held. -/
def entryOnly (c : OContract) (promised : Bool) (e : OExpr) : Bool :=
  let all := nodes e
  let uses (a : String) (es : List OExpr) := (es.filter fun | .ident x => x == a | _ => false).length
  let old := all.flatMap fun | .call "old" [x] => nodes x | _ => []
  c.params.all fun p => (p.mode != "out" || uses p.name all == 0) && (p.mode != "mut" || !promised || uses p.name all == uses p.name old)

/-- An expression and all that is in it, from left to right. -/
def within : SExpr → List SExpr
  | .name x => [.name x]
  | .num n => [.num n]
  | .nil => [.nil]
  | .call f a => .call f a :: within a
  | .list a => .list a :: within a
  | .bin o a b => .bin o a b :: (within a ++ within b)
  | .index a b => .index a b :: (within a ++ within b)
  | .cons a b => .cons a b :: (within a ++ within b)
  | .letx x a b => .letx x a b :: (within a ++ within b)
  | .withx a b => .withx a b :: (within a ++ within b)
  | .ifx a b c => .ifx a b c :: (within a ++ within b ++ within c)
  | .slice a b c => .slice a b c :: (within a ++ within b ++ within c)
  | .each a x b c => .each a x b c :: (within a ++ within b ++ within c)

/-- Has it an `if`, or a test as a value? -/
def tests (x : SExpr) : Bool := (within x).any fun | .ifx .. => true | _ => false

/-- A result with a test in it has the name `result`, which no definition of an author has: so a caller can hold it where
nothing says which way the test goes. (Not if it is `vartime` and is known from what `reveal` names alone.) `x`: the
result, on the arrays as the contract has them. What it is given stands in the order in which it is used. -/
def nameResult (vartime : Bool) (k : Contract) (x : SExpr) : List Def × Contract :=
  let given := ((within x).filterMap fun | .name a => (if k.args.any (·.1 == a) then some a else none) | _ => none).eraseDups
  if !tests x || vartime && given.any k.hidden.contains then ([], k)
  else ([⟨"result", given, x⟩], { k with returns := some (.call "result" (given.foldr (fun a rest => .cons (.name a) rest) .nil)) })

def contractOf (arm64 : Bool) (fns : List OSpecFn) (c : OContract) : Except String (List Def × Contract) := do
  for p in c.params do
    if !p.ok then throw (if (resultBits p.ty).isSome then s!"contract: a number that a caller gives is a `u64`, with a range if it needs one: `{p.name}`"
      else s!"contract: a parameter of a type that is not read: `{p.name}`")
  if ¬ (c.params.map (·.name)).Nodup then throw "contract: two parameters of one name"
  if c.params.any (·.name == "result") then throw "contract: a parameter may not be named `result`"
  let written := c.params.filter (·.mode != "")
  let says := c.ensures.flatMap conj
  let promises := (← says.mapM (promise written)).filterMap id
  for p in written do
    if !whole p ((promises.filter (·.1 == p.name)).map (·.2.1)) then throw s!"contract: `{p.name}` is not promised once and whole"
  let ds : Defs := defTypes fns
  let scope : Scope := c.params.flatMap fun p =>
    (match p.ty with | .slice _ => [(p.name ++ ".len", Ty.nat)] | _ => []) ++ [(p.name, p.ty.value)]
  let of (promised : Bool) (e : OExpr) (read : OExpr → Except String SExpr) : Except String SExpr := do
    if !entryOnly c promised e then throw ENTRY
    read e
  let number (sc : Scope) (promised : Bool) (e : OExpr) := of promised e (lower ds sc none)
  let args := c.params.flatMap Param.args
  if ¬ (args.map (·.1)).Nodup then throw "contract: a parameter has the name of a length"
  let nums := args.filterMap fun | (x, .number) => some x | _ => none
  let mut k : Contract := { args := args, returns := none, stack := 0, arm64 := arm64, needs := c.needs }
  if args.length > k.argRegs.length then throw "contract: too many parameters for this calling convention"
  -- What the types say.
  for p in c.params do
    if !p.isArray then
      let x := SExpr.name p.name
      if let some (lo, hi) := p.range then
        if lo > 0 then k ← require k nums (.bin ">=" x (.num lo))
        if hi < 2 ^ 64 then k ← require k nums (.bin "<" x (.num hi))
      for (v, e) in p.preds do
        for e in conj e do
          k ← require k nums (subst [(v, x)] (← lowerTest ds [(v, p.ty.value)] e))
  for (p, i) in c.params.zipIdx do
    for q in c.params.drop (i + 1) do
      if p.isArray && q.isArray && (p.mode != "" || q.mode != "") then k := { k with disjoint := k.disjoint ++ [(p.name, q.name, 1)] }
  -- What the caller sees to.
  let arrays := c.params.filter (·.isArray)
  for e in c.requires.flatMap conj do
    match e with
    | .call "aligned" [.ident x, n] =>
      let some n := constOf n | throw "contract: `aligned` to what is no number"
      if !args.any (·.1 == x) then throw s!"contract: `aligned` of what is no parameter: `{x}`"
      k := { k with aligns := k.aligns ++ [(x, n)] }
    | .call "disjoint" xs =>
      let some n := xs.getLast?.bind constOf | throw "contract: `disjoint` without its last number"
      let names := xs.dropLast.filterMap fun | .ident x => (if arrays.any (·.name == x) then some x else none) | _ => none
      if names.length + 1 != xs.length || ¬ names.Nodup then throw "contract: `disjoint` of what are not arrays"
      for (a, i) in names.zipIdx do
        for b in names.drop (i + 1) do
          if !k.disjoint.contains (a, b, n) then k := { k with disjoint := k.disjoint ++ [(a, b, n)] }
    | _ =>
      match ← fieldBound (arrays.filter (·.mode != "out")) e with
      | some b => k := { k with regBounds := k.regBounds ++ [b] }
      | none => k ← require k nums (← of false e (lowerTest ds scope))
  for p in arrays do
    if p.ty matches .array (.prim "u32") _ then k := { k with aligns := k.aligns ++ [(p.name, 4)] }
  k := { k with aligns := k.aligns.eraseDups }
  if k.aligns.any (fun a => a.2 == 0 || a.2.land (a.2 - 1) != 0) || k.disjoint.any (fun d => d.2.2 == 0 || d.2.2.land (d.2.2 - 1) != 0) then
    throw "contract: a boundary that is no power of two"
  if let some e := c.decreases then
    let .name x ← number scope false e | throw "contract: `decreases` of what is no argument"
    if !nums.contains x then throw "contract: `decreases` of what is no number"
    k := { k with decreases := some x }
  let some st := c.stack | throw "contract: no `stack(...)`"
  let (base, grows) ← stackOf (number scope false) nums st
  k := { k with stack := base, stackBits := grows }
  -- What the trace may depend on: `vartime` values, lengths, and what `reveal` names.
  let mut shown := (c.params.filter fun p => p.vartime && p.mode != "out").map (·.name) ++ nums.filter (fun x => !c.params.any (·.name == x))
  for e in c.reveal do
    match ← number scope false e with
    | .name x => shown := x :: shown
    | x => k := { k with traceExprs := k.traceExprs ++ [x] }
  k := { k with hidden := ((arrays.filter (·.mode != "out")).map (·.name) ++ nums).filter fun x => !shown.contains x }
  -- What the function gives.
  if let some r := c.ret then
    let some w := resultBits r.ty | throw "contract: a result of a type that is not read"
    if !r.preds.isEmpty then throw "contract: a result with a condition in its type"
    let (lo, hi) := r.range.getD (0, 2 ^ w)
    k := { k with retRange := ⟨lo, if hi < 2 ^ 64 then some hi else none⟩ }
  let withResult : Scope := match c.ret with
    | some r => ("result", r.ty.value) :: scope
    | none => scope
  let mut value := SExpr.nil
  let bools := (c.ret.toList.filter (·.ty == .prim "bool")).map fun _ => "result"
  for e in says do
    match ← promise written e with
    | some (a, part, v) =>
      let some p := c.params.find? (·.name == a) | throw "contract: a promise about what is no parameter"
      if !entryOnly c true v then throw ENTRY
      let .array t n := p.ty | throw "contract: a promise about what is no array"
      let each := p.size / max n 1
      let n := match part with | some (l, h) => h - l | none => n
      let want := Ty.arr t.value (some n)
      let x ← lower ds scope (some want) v
      let (l, h) := part.getD (0, p.size / max each 1)
      k := { k with ensures := k.ensures ++ [⟨a, .num (each * l), .num (each * h), x⟩] }
    | none =>
      let (e, places) ← (named written e).run k.places
      let isPlace := fun x => places.any (·.1 == x)
      let given := match e with
        | .bin "==" (.ident "result") v => if c.ret.isSome && k.returns.isNone && !(nodes v).any (fun | .ident x => isPlace x | _ => false) then some v else none
        | _ => none
      match given with
      | some v =>
        k := { k with returns := some (← number scope true v) }
        value ← lower ds scope none v
      | none =>
        let fact ← factOf (number (places.map (fun (x, _, _, n) => (x, Ty.int (8 * n))) ++ withResult) true) bools false e
        k := { k with places := places, postFacts := k.postFacts ++ [fact] }
  if let some r := c.ret then
    if k.returns.isNone then
      if !says.any (fun e => (nodes e).any fun | .ident "result" => true | _ => false) then throw "contract: nothing is said of the result"
      k := { k with result := some "result", resultHidden := if r.vartime then none else some [] }
  if k.returns.isNone && says.isEmpty then throw "contract: nothing is promised"
  if let (some r, some e) := (c.ret, k.returns) then
    if r.vartime && !k.traceClean e then throw "contract: a `vartime` result that depends on what is kept out of the trace"
  let named := nameResult (c.ret.any (·.vartime)) k value
  return ((← fns.mapM (lowerSpecFn ds)) ++ named.1, named.2)

/-- Every expression in a contract. -/
def expressions (c : Contract) : List SExpr :=
  c.returns.toList ++ c.traceExprs ++ c.postFacts ++ c.ensures.flatMap (fun e => [e.lo, e.hi, e.value])

/-- The contract and its definitions use only those definitions and the language's own. -/
def closed (defs : List Def) (c : Contract) : Bool :=
  let names := defs.map Def.name
  (expressions c).all (Ode.closedSExpr names) && defs.all fun d => Ode.closedSExpr names d.body

/-- The definitions and the contract that the bytes of a function's canonical contract say. -/
def readFunction (arm64 : Bool) (bytes : ByteArray) : Except String (List Def × Contract) := do
  let some text := String.fromUTF8? bytes | throw "contract: the bytes are not UTF-8"
  let (fns, c) ← parseContract (← tokenize text)
  let (defs, c) ← contractOf arm64 fns c
  if !closed defs c then throw "contract: it uses a definition that is not in it"
  return (defs, c)

end FnRead

end Ode
