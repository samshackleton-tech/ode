import ExecRead
import ExecVerify
/-!
# The contract of a function, read from its own text

`readFunction` reads the canonical text of the contract Carol chose (`f(...)` definitions, then one `contract`) into the
definitions and the `Contract` that `Ode.verdictAll` is asked about. Nothing that comes with the code has a part in it.
What it does not read it refuses. Definitions and expressions are read as for an executable (`ExecRead.lean`).
-/
namespace Ode

namespace FnRead

open ExecRead

/-! ## The text -/

/-- A parameter, or the result: its type, with what the type says beside the kind of value. -/
structure Param where
  name : String := "result"
  mode : String := ""                          -- `out`, `mut`, or neither: only read
  ty : OType := .prim ""
  vartime : Bool := false
  align : Nat := 0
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
  | "u8" => some 8 | "u16" => some 16 | "u32" => some 32 | "u64" | "usize" => some 64 | _ => none

def parsePType : Nat → P Param
  | 0, _ => .error "contract: type exceeded parser fuel"
  | fuel + 1, toks => do
    let element (t : Param) : Except String Unit :=
      if t.range.isSome || !t.preds.isEmpty || t.ty == .prim "bool" then .error "contract: a bound on each element of an array is not read" else pure ()
    let (t, rest) ← match toks with
      | .ident "vartime" :: rest => do
        let (t, rest) ← parsePType fuel rest
        pure ({ t with vartime := true }, rest)
      | .sym "[" :: .sym "]" :: rest => do
        let (t, rest) ← parsePType fuel rest
        element t
        pure ({ t with ty := .slice t.ty }, rest)
      | .sym "[" :: rest => do
        let (n, rest) ← ExecRead.parseExpr fuel 0 rest
        let ((), rest) ← expectSym "]" rest
        let (t, rest) ← parsePType fuel rest
        element t
        let some n := constOf n | throw "contract: the length of an array is no number"
        pure ({ t with ty := .array t.ty n }, rest)
      | .sym "{" :: .ident x :: .sym ":" :: rest => do
        let (t, rest) ← parsePType fuel rest
        let ((), rest) ← expectSym "|" rest
        let (e, rest) ← ExecRead.parseExpr fuel 0 rest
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
    match rest with
    | .ident "align" :: .sym "(" :: rest => do
      let (n, rest) ← parseNat rest
      let ((), rest) ← expectSym ")" rest
      return ({ t with align := max t.align n }, rest)
    | _ => return (t, rest)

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
    let (e, rest) ← ExecRead.parseExpr fuel 0 toks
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
      let (e, rest) ← ExecRead.parseExpr fuel 0 rest
      if c.decreases.isSome then throw "contract: two `decreases`"
      parseClauses fuel { c with decreases := some e } rest
    | .ident "stack" :: .sym "(" :: rest => do
      let (e, rest) ← ExecRead.parseExpr fuel 0 rest
      let ((), rest) ← expectSym ")" rest
      if c.stack.isSome then throw "contract: two `stack(...)`"
      parseClauses fuel { c with stack := some e } rest
    | t :: _ => .error s!"contract: unexpected `{repr t}`"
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

/-- Which parameters this account has. -/
def Param.ok (p : Param) : Bool :=
  match p.ty with
  | .slice (.prim "u8") => p.mode == ""
  | .array (.prim e) n => (bitsOf e).isSome && e != "usize" && n > 0
  | .prim t => p.mode == "" && p.align == 0 && ((bitsOf t).isSome || t == "bool")
  | _ => false

/-- The arguments a parameter is: an array of a length given with it is two, its address and `a_len`. -/
def Param.args (p : Param) (words : Bool) : List (String × Kind) :=
  match p.ty with
  | .slice _ => [(p.name, .bytes (p.name ++ "_len")), (p.name ++ "_len", .number)]
  | .array _ _ => [(p.name, if p.mode == "out" then .out p.size else if p.mode == "mut" then .inout p.size
      else if words then .fixed p.size else .bytesConst p.size)]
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
  | .slice a lo hi =>
    -- (a part of the words that bytes are: the words of that part of the bytes)
    match a with
    | .name x => match m.lookup x with
      | some (.call "words" (.cons a .nil)) => call1 "words" (.slice a (.bin "*" (.num 4) (subst m lo)) (.bin "*" (.num 4) (subst m hi)))
      | some y => .slice y (subst m lo) (subst m hi)
      | none => .slice (.name x) (subst m lo) (subst m hi)
    | a => .slice (subst m a) (subst m lo) (subst m hi)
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

/-- The stack a function may use: so many bytes, or so many more for each of `(x - S) / D`, or for each bit of it. -/
def stackOf (nums : List String) (e : SExpr) : Except String (Nat × Option StackBits) := do
  match e with
  | .num n => return (n.toNat, none)
  | .bin "+" (.num base) (.bin "*" (.num step) u) =>
    let (u, linear) := match u with | .call "bits" (.cons u .nil) => (u, false) | _ => (u, true)
    let (u, d) := match u with | .bin "/" u (.num d) => (u, d.toNat) | _ => (u, 1)
    let (u, s) := match u with | .bin "-" u (.num s) => (u, s.toNat) | _ => (u, 0)
    match u with
    | .name x => if nums.contains x && d > 0 then return (base.toNat, some ⟨step.toNat, x, s, d, linear⟩)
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
      let .array (.prim "u32") n := p.ty | throw s!"contract: `{a}` is promised in parts, and only an array of words can be"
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

/-- `a.u64(8) < N`, `a[3] <= N`: the place in `a` as (its first byte, how many bytes), and the first number too great. -/
def fieldBound (arrays : List Param) (e : OExpr) : Except String (Option (String × Nat × Nat × Nat)) := do
  let .bin op place n := e | return none
  if op != "<" && op != "<=" then return none
  let found : Option (Param × OExpr × Nat × Nat) := match place with
    | .call f [.ident a, i] => match arrays.find? (·.name == a) with
      | some p => match f with | ".u16" => some (p, i, 1, 2) | ".u32" => some (p, i, 1, 4) | ".u64" => some (p, i, 1, 8) | _ => none
      | none => none
    | .index (.ident a) i => match arrays.find? (·.name == a) with
      | some p => match p.ty with
        | .array (.prim t) _ => let k := (bitsOf t).getD 0 / 8; some (p, i, k, k)
        | _ => none
      | none => none
    | _ => none
  let some (p, i, unit, size) := found | return none
  let (some i, some n) := (constOf i, constOf n) | throw s!"contract: a bound in `{p.name}` that is no number"
  let n := if op == "<=" then n + 1 else n
  if n == 0 || i * unit + size > p.size then throw s!"contract: no such bound in `{p.name}`"
  return some (p.name, i * unit, size, n)

/-! ## The contract -/

/-- In a promise, `old(a)` is what `a` held; `a` alone would be what it holds then, which is not read. And nothing is
said of what an `out` array held. -/
def entryOnly (c : OContract) (promised : Bool) (e : OExpr) : Bool :=
  let all := nodes e
  let uses (a : String) (es : List OExpr) := (es.filter fun | .ident x => x == a | _ => false).length
  let old := all.flatMap fun | .call "old" [x] => nodes x | _ => []
  c.params.all fun p => (p.mode != "out" || uses p.name all == 0) && (p.mode != "mut" || !promised || uses p.name all == uses p.name old)

def contractOf (arm64 : Bool) (fns : List OSpecFn) (c : OContract) : Except String (List Def × Contract) := do
  for p in c.params do
    if !p.ok then throw s!"contract: a parameter of a type that is not read: `{p.name}`"
  if ¬ (c.params.map (·.name)).Nodup then throw "contract: two parameters of one name"
  let written := c.params.filter (·.mode != "")
  let says := c.ensures.flatMap conj
  let promises := (← says.mapM (promise written)).filterMap id
  for p in written do
    if !whole p ((promises.filter (·.1 == p.name)).map (·.2.1)) then throw s!"contract: `{p.name}` is not promised once and whole"
  let onWords := computeWordModeFns fns
  let counters := countersOf fns
  -- Arrays of `u32` are held as words where they are only read and something is written; with a `mut` one; and with an
  -- `out` one that is promised in parts or by a definition on words. (The form differs, never the value.)
  let wordsAs (mode : String) := c.params.any fun p => p.mode == mode && p.ty.isWordArray
  let words := wordsAs "mut" || wordsAs "out" && (promises.any (·.2.1.isSome) ||
    says.any fun | .bin "==" _ (.call f _) => onWords.contains f | _ => false)
  let clauses := c.requires ++ c.ensures ++ c.reveal ++ c.decreases.toList ++ c.stack.toList
  let counts (x : String) : Bool :=         -- (is the number used only for `lo` and `hi`, and by what does no more with it?)
    let isX : OExpr → Bool := fun | .ident s => s == x | _ => false
    let ns := allNodes clauses
    (ns.filter isX).length == (ns.flatMap fun
      | .call f args => args.zipIdx.filter fun p => isX p.1.first && (f == "lo" || f == "hi" || counters.contains (f, p.2))
      | _ => []).length
  let formOf (p : Param) : Form :=
    if p.ty.isWordArray then (if words || p.mode == "" && !written.isEmpty then .words else .bytes)
    else if p.isArray then p.ty.value.usual
    else if words && p.ty == .prim "u64" && counts p.name then .counter else .number
  let scope : Scope := c.params.flatMap fun p =>
    (match p.ty with | .slice _ => [(p.name ++ ".len", (Ty.nat, Form.number, none))] | _ => []) ++ [(p.name, (p.ty.value, formOf p, none))]
  -- What the names of words and counters stand for, on the bytes and numbers that are there.
  let kinds := c.params.filterMap fun p => match formOf p with
    | .words => some (p.name, call1 "words" (.name p.name))
    | .counter => some (p.name, call1 "counter" (.name p.name))
    | _ => none
  -- A definition that gives a whole array of words is on words.
  let marked := promises.filterMap fun
    | (a, _, .call f _) => if (c.params.any fun p => p.name == a && formOf p == .words) && fns.any (fun sf => sf.name == f && sf.retTy.isWordArray) then some f else none
    | _ => none
  let ds : Defs := ⟨fns.map fun sf => (sf.name, (takes onWords counters sf, sf.retTy.value)), onWords ++ marked⟩
  let number (sc : Scope) (promised : Bool) (e : OExpr) : Except String SExpr := do
    if !entryOnly c promised e then throw "contract: what an array held is `old(...)` in a promise, and of an `out` array it is not known"
    return subst kinds (← lowerNumber ds sc e)
  let args := c.params.flatMap fun p => p.args (formOf p == .words)
  if ¬ (args.map (·.1)).Nodup then throw "contract: a parameter has the name of a length"
  let nums := args.filterMap fun | (x, .number) => some x | _ => none
  let mut k : Contract := { args := args, returns := none, stack := 0, arm64 := arm64, needs := c.needs }
  -- What the types say.
  for p in c.params do
    if p.align != 0 then k := { k with aligns := k.aligns ++ [(p.name, p.align)] }
    if !p.isArray then
      let x := SExpr.name p.name
      let w := match p.ty with | .prim "bool" => 1 | .prim t => (bitsOf t).getD 0 | _ => 0
      if w < 64 && p.range.isNone then k ← require k nums (.bin "<" x (.num (2 ^ w : Nat)))
      if let some (lo, hi) := p.range then
        if lo > 0 then k ← require k nums (.bin ">=" x (.num lo))
        if hi < 2 ^ 64 then k ← require k nums (.bin "<" x (.num hi))
      for (v, e) in p.preds do
        for e in conj e do
          k ← require k nums (subst [(v, x)] (← lowerNumber ds [(v, (p.ty.value, .number, none))] e))
  for (p, i) in c.params.zipIdx do
    for q in c.params.drop (i + 1) do
      if p.isArray && q.isArray && (p.mode != "" || q.mode != "") then k := { k with disjoint := k.disjoint ++ [(p.name, q.name, 1)] }
  -- What the caller sees to.
  let arrays := c.params.filter (·.isArray)
  let ofBytes := arrays.filter fun p => formOf p != .words && p.size > 0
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
      match ← fieldBound (ofBytes.filter (·.mode != "out")) e with
      | some b => k := { k with regBounds := k.regBounds ++ [b] }
      | none => k ← require k nums (← number scope false e)
  for p in arrays do
    if formOf p == .words then k := { k with aligns := k.aligns ++ [(p.name, 4)] }
  k := { k with aligns := k.aligns.eraseDups }
  if k.aligns.any (fun a => a.2 == 0 || a.2.land (a.2 - 1) != 0) || k.disjoint.any (fun d => d.2.2 == 0 || d.2.2.land (d.2.2 - 1) != 0) then
    throw "contract: a boundary that is no power of two"
  if let some e := c.decreases then
    let .name x ← number scope false e | throw "contract: `decreases` of what is no argument"
    if !nums.contains x then throw "contract: `decreases` of what is no number"
    k := { k with decreases := some x }
  let some st := c.stack | throw "contract: no `stack(...)`"
  let (base, grows) ← stackOf nums (← number scope false st)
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
    if !r.ok || r.isArray then throw "contract: a result of a type that is not read"
    if !r.preds.isEmpty then throw "contract: a result with a condition in its type"
    let w := match r.ty with | .prim "bool" => 1 | .prim t => (bitsOf t).getD 0 | _ => 0
    let (lo, hi) := r.range.getD (0, 2 ^ w)
    k := { k with retRange := ⟨lo, if hi < 2 ^ 64 then some hi else none⟩ }
  let withResult : Scope := match c.ret with
    | some r => ("result", (r.ty.value, .number, none)) :: scope
    | none => scope
  let bools := ((c.params ++ c.ret.toList).filter (·.ty == .prim "bool")).map (·.name)
  for e in says do
    match ← promise written e with
    | some (a, part, v) =>
      let some p := c.params.find? (·.name == a) | throw "contract: a promise about what is no parameter"
      if !entryOnly c true v then throw "contract: what an array held is `old(...)` in a promise, and of an `out` array it is not known"
      let form := formOf p
      let .array t n := p.ty | throw "contract: a promise about what is no array"
      let n := match part with | some (l, h) => h - l | none => n
      let x := subst kinds (← heldAs (← lower ds scope (form == .words) v) (.arr t.value (some n)) form)
      if form == .words then
        k := { k with ensuresW := k.ensuresW ++ [⟨a, call1 "bytes_of" x, part.map fun (l, h) => (4 * l, 4 * (h - l))⟩] }
      else match x with
        | .call "bytes_of" _ => k := { k with ensuresW := k.ensuresW ++ [⟨a, x, none⟩] }
        | _ => k := { k with ensures := k.ensures ++ [⟨a, .num 0, .num p.size, x⟩] }
    | none =>
      match ← fieldBound (ofBytes.filter (·.mode != "")) e with
      | some b => k := { k with outBounds := k.outBounds ++ [b] }
      | none =>
        let value := match e with | .bin "==" (.ident "result") v => (if c.ret.isSome && k.returns.isNone then some v else none) | _ => none
        match value with
        | some v => k := { k with returns := some (← number scope true v) }
        | none => k := { k with postFacts := k.postFacts ++ [← factOf (number withResult true) bools false e] }
  if let some r := c.ret then
    if k.returns.isNone then
      if !says.any (fun e => (nodes e).any fun | .ident "result" => true | _ => false) then throw "contract: nothing is said of the result"
      k := { k with result := some "result", resultHidden := if r.vartime then none else some [] }
  if k.returns.isNone && says.isEmpty then throw "contract: nothing is promised"
  let defs ← fns.mapM (lowerSpecFn ds)
  return (defs, k)

/-- Every expression in a contract. -/
def expressions (c : Contract) : List SExpr :=
  c.returns.toList ++ c.traceExprs ++ c.postFacts ++ c.ensures.flatMap (fun e => [e.lo, e.hi, e.value]) ++ c.ensuresW.map (·.value)

/-- The contract and its definitions use only those definitions and the language's own. -/
def closed (defs : List Def) (c : Contract) : Bool :=
  let names := defs.map Def.name
  (expressions c).all (ExecVerify.closedSExpr names) && defs.all fun d => ExecVerify.closedSExpr names d.body

/-- The definitions and the contract that the bytes of a function's canonical contract say. -/
def readFunction (arm64 : Bool) (bytes : ByteArray) : Except String (List Def × Contract) := do
  let some text := String.fromUTF8? bytes | throw "contract: the bytes are not UTF-8"
  let (fns, c) ← parseContract (← tokenize text)
  let (defs, c) ← contractOf arm64 fns c
  if !closed defs c then throw "contract: it uses a definition that is not in it"
  return (defs, c)

end FnRead

end Ode
