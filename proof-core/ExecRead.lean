import Exec
/-!
# Direct Canonical Accord Reader for Executable Contracts (Grade A)

Parses canonical Ode 2.0 `.acc` UTF-8 bytes directly inside Lean into `(List Def × ExecSpec)` without
relying on any external contract translator.

Grammar covered:
- Zero or more `const NAME: T = E`
- Zero or more `spec fn NAME(p0: T0, ...) -> RT [decreases E] { let v = E ... E }`
- One `executable { [requires stdin.len <= N] ensures stdout == E stack(M) [needs(F, ...)] }`
-/
namespace Ode

namespace ExecRead

/-! ## Lexer -/

inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | sym (s : String)
  | lbrackNl          -- `[` and `(` that begin a line: they do not continue the expression before them
  | lparenNl
  | const (n : Nat) (ty : String)      -- the name of a constant, read as what it is
  deriving BEq, Repr, Inhabited

/-- A token as it is written. -/
def Tok.text : Tok → String
  | .ident s | .sym s => s
  | .num n | .const n _ => toString n
  | .lbrackNl => "["
  | .lparenNl => "("

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentCont (c : Char) : Bool := c.isAlphanum || c == '_'

def lexLoop : Nat → Bool → List Char → List Tok → Except String (List Tok)
  | 0, _, _, _ => .error "exec-accord: input exceeded lexer fuel"
  | _ + 1, _, [], acc => .ok acc.reverse
  | fuel + 1, atBol, c :: cs, acc =>
    if c == '\n' then
      lexLoop fuel true cs acc
    else if c == ' ' || c == '\t' || c == '\r' then
      lexLoop fuel atBol cs acc
    else if c == '/' && cs.head? == some '/' then
      let rest := cs.dropWhile (· != '\n')
      lexLoop fuel atBol rest acc
    else if isIdentStart c then
      let more := cs.takeWhile isIdentCont
      let rest := cs.dropWhile isIdentCont
      lexLoop fuel false rest (.ident (String.ofList (c :: more)) :: acc)
    else if c.isDigit then
      if c == '0' && (cs.head? == some 'x' || cs.head? == some 'X') then
        let hexChars := (cs.drop 1).takeWhile (fun ch => (hexDigit ch).isSome)
        let rest := (cs.drop 1).dropWhile (fun ch => (hexDigit ch).isSome)
        match readDigits 16 hexChars 0 with
        | some n => lexLoop fuel false rest (.num n :: acc)
        | none => .error "exec-accord: malformed hex literal"
      else
        let digs := cs.takeWhile Char.isDigit
        let rest := cs.dropWhile Char.isDigit
        match readDigits 10 (c :: digs) 0 with
        | some n => lexLoop fuel false rest (.num n :: acc)
        | none => .error "exec-accord: malformed decimal literal"
    else
      match c :: cs with
      | '>' :: '>' :: '>' :: rest => lexLoop fuel false rest (.sym ">>>" :: acc)
      | '=' :: '=' :: rest => lexLoop fuel false rest (.sym "==" :: acc)
      | '!' :: '=' :: rest => lexLoop fuel false rest (.sym "!=" :: acc)
      | '<' :: '=' :: rest => lexLoop fuel false rest (.sym "<=" :: acc)
      | '>' :: '=' :: rest => lexLoop fuel false rest (.sym ">=" :: acc)
      | '<' :: '<' :: rest => lexLoop fuel false rest (.sym "<<" :: acc)
      | '>' :: '>' :: rest => lexLoop fuel false rest (.sym ">>" :: acc)
      | '+' :: '%' :: rest => lexLoop fuel false rest (.sym "+%" :: acc)
      | '-' :: '%' :: rest => lexLoop fuel false rest (.sym "-%" :: acc)
      | '*' :: '%' :: rest => lexLoop fuel false rest (.sym "*%" :: acc)
      | '-' :: '>' :: rest => lexLoop fuel false rest (.sym "->" :: acc)
      | '.' :: '.' :: '=' :: rest => lexLoop fuel false rest (.sym "..=" :: acc)
      | '.' :: '.' :: rest => lexLoop fuel false rest (.sym ".." :: acc)
      | '&' :: '&' :: rest => lexLoop fuel false rest (.sym "&&" :: acc)
      | '|' :: '|' :: rest => lexLoop fuel false rest (.sym "||" :: acc)
      | '[' :: rest => lexLoop fuel false rest ((if atBol then .lbrackNl else .sym "[") :: acc)
      | '(' :: rest => lexLoop fuel false rest ((if atBol then .lparenNl else .sym "(") :: acc)
      | ch :: rest =>
        if "(){}[],:;.=+-*/%^&|!~<>".toList.contains ch then
          lexLoop fuel false rest (.sym (String.singleton ch) :: acc)
        else
          .error s!"exec-accord: unexpected character `{ch}`"
      | [] => .ok acc.reverse

def tokenize (text : String) : Except String (List Tok) :=
  lexLoop (text.length + 1) true text.toList []

/-! ## Surface AST -/

inductive OType where
  | prim (name : String)
  | slice (elem : OType)
  | array (elem : OType) (len : Nat)
  deriving BEq, Repr, Inhabited

def OType.isWordArray : OType → Bool
  | .array (.prim "u32") _ => true
  | _ => false

inductive OExpr where
  | num (n : Nat)
  | bool (b : Bool)
  | ident (s : String)
  | const (n : Nat) (ty : String)
  | un (op : String) (e : OExpr)
  | bin (op : String) (a b : OExpr)
  | field (e : OExpr) (f : String)
  | index (e i : OExpr)
  | slice (e lo hi : OExpr)
  | call (f : String) (args : List OExpr)
  | list (es : List OExpr)
  | withx (base : OExpr) (puts : List OExpr)
  | comp (body : OExpr) (var : String) (lo hi : OExpr)
  | ifx (c t e : OExpr)
  | letx (v : String) (ty : Option OType) (rhs body : OExpr)
  deriving Repr, Inhabited

structure OSpecFn where
  name : String
  params : List (String × OType)
  retTy : OType
  body : OExpr
  deriving Repr, Inhabited

structure OExecDecl where
  maxStdin : Option Nat
  outExpr : OExpr
  stack : Nat
  needs : List String
  deriving Repr, Inhabited

/-! ## Recursive-Descent Parser -/

abbrev P (α : Type) := List Tok → Except String (α × List Tok)

def expectSym (s : String) : P Unit
  | .sym t :: rest => if t == s then .ok ((), rest) else .error s!"exec-accord: expected `{s}`, got `{t}`"
  | t :: _ => .error s!"exec-accord: expected `{s}`, got `{t.text}`"
  | [] => .error s!"exec-accord: expected `{s}`, got end of file"

def expectKw (s : String) : P Unit
  | .ident t :: rest => if t == s then .ok ((), rest) else .error s!"exec-accord: expected `{s}`, got `{t}`"
  | t :: _ => .error s!"exec-accord: expected `{s}`, got `{t.text}`"
  | [] => .error s!"exec-accord: expected `{s}`, got end of file"

def parseIdent : P String
  | .ident s :: rest => .ok (s, rest)
  | t :: _ => .error s!"exec-accord: expected identifier, got `{t.text}`"
  | [] => .error "exec-accord: expected identifier, got end of file"

def parseNat : P Nat
  | .num n :: rest | .const n _ :: rest => .ok (n, rest)
  | t :: _ => .error s!"exec-accord: expected number, got `{t.text}`"
  | [] => .error "exec-accord: expected number, got end of file"

def parseType : Nat → P OType
  | 0, _ => .error "exec-accord: type exceeded parser fuel"
  | fuel + 1, toks =>
    match toks with
    | .ident "vartime" :: _ => .error "exec-accord: `vartime` is not allowed inside mode-neutral `spec fn`"
    | .ident "trace" :: _ => .error "exec-accord: legacy `trace` syntax is not accepted; use `vartime`"
    | .sym "&" :: _ => .error "exec-accord: legacy `&` syntax is not accepted in mode syntax"
    | .sym "[" :: .sym "]" :: rest | .lbrackNl :: .sym "]" :: rest => do
      let (elem, rest) ← parseType fuel rest
      .ok (.slice elem, rest)
    | .sym "[" :: rest | .lbrackNl :: rest => do
      let (n, rest) ← parseNat rest
      let ((), rest) ← expectSym "]" rest
      let (elem, rest) ← parseType fuel rest
      .ok (.array elem n, rest)
    | .ident nm :: rest => .ok (.prim nm, rest)
    | _ => .error "exec-accord: expected type"

def opPrec (op : String) : Option Nat :=
  match op with
  | "||" => some 1
  | "&&" => some 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => some 3
  | "|" => some 4
  | "^" => some 5
  | "&" => some 6
  | "<<" | ">>" | ">>>" => some 7
  | "+" | "-" | "+%" | "-%" => some 8
  | "*" | "/" | "%" | "*%" => some 9
  | _ => none

mutual
  def parseExpr (fuel : Nat) (minPrec : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: expression exceeded parser fuel"
    | fuel + 1 => do
      let (lhs, rest) ← parseUnary fuel toks
      parseBinRest fuel minPrec lhs rest

  def parseBinRest (fuel : Nat) (minPrec : Nat) (lhs : OExpr) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: expression exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym op :: rest =>
        match opPrec op with
        | some pr =>
          if pr ≥ minPrec then do
            let (rhs, rest') ← parseExpr fuel (pr + 1) rest
            if pr == 3 then if let .sym next :: _ := rest' then if opPrec next == some 3 then throw "exec-accord: comparisons do not chain"
            parseBinRest fuel minPrec (.bin op lhs rhs) rest'
          else .ok (lhs, toks)
        | none => .ok (lhs, toks)
      | _ => .ok (lhs, toks)

  def parseUnary (fuel : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: expression exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym "!" :: rest => do let (e, r) ← parseUnary fuel rest; .ok (.un "!" e, r)
      | .sym "~" :: rest => do let (e, r) ← parseUnary fuel rest; .ok (.un "~" e, r)
      | _ => do
        let (atom, rest) ← parseAtom fuel toks
        parsePostfix fuel atom rest

  def parsePostfix (fuel : Nat) (e : OExpr) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: expression exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym "." :: .ident fld :: .sym "(" :: rest => do          -- (`a.u64(8)`: the number that so many bytes are)
        let (args, rest) ← parseArgs fuel rest
        parsePostfix fuel (.call ("." ++ fld) (e :: args)) rest
      | .sym "." :: .ident fld :: rest => parsePostfix fuel (.field e fld) rest
      | .sym "[" :: rest => do
        let (first, rest) ← parseExpr fuel 0 rest
        match rest with
        | .sym ".." :: rest => do
          let (hi, rest) ← parseExpr fuel 0 rest
          let ((), rest) ← expectSym "]" rest
          parsePostfix fuel (.slice e first hi) rest
        | .sym "]" :: rest => parsePostfix fuel (.index e first) rest
        | _ => .error "exec-accord: expected `]` or `..` in index/slice"
      | .ident "with" :: .sym "[" :: rest => do
        let (puts, rest) ← parseWithItems fuel rest
        parsePostfix fuel (.withx e puts) rest
      | _ => .ok (e, toks)

  def parseWithItems (fuel : Nat) (toks : List Tok) : Except String (List OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: `with` exceeded parser fuel"
    | fuel + 1 => do
      let (idx, rest) ← parseExpr fuel 0 toks
      let ((), rest) ← expectSym ":" rest
      let (val, rest) ← parseExpr fuel 0 rest
      match rest with
      | .sym "]" :: rest => .ok ([idx, val], rest)
      | .sym "," :: .sym "]" :: rest => .ok ([idx, val], rest)
      | .sym "," :: rest => do
        let (more, rest') ← parseWithItems fuel rest
        .ok (idx :: val :: more, rest')
      | _ => .error "exec-accord: expected `,` or `]` in `with`"

  def parseArgs (fuel : Nat) (toks : List Tok) : Except String (List OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: args exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym ")" :: rest => .ok ([], rest)
      | _ => do
        let (a, rest) ← parseExpr fuel 0 toks
        match rest with
        | .sym "," :: rest => do
          let (more, rest') ← parseArgs fuel rest
          .ok (a :: more, rest')
        | .sym ")" :: rest => .ok ([a], rest)
        | _ => .error "exec-accord: expected `,` or `)` in argument list"

  def parseListItems (fuel : Nat) (first : OExpr) (toks : List Tok) : Except String (List OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: list exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym "]" :: rest => .ok ([first], rest)
      | .sym "," :: .sym "]" :: rest => .ok ([first], rest)
      | .sym "," :: rest => do
        let (nxt, rest) ← parseExpr fuel 0 rest
        let (more, rest') ← parseListItems fuel nxt rest
        .ok (first :: more, rest')
      | _ => .error "exec-accord: expected `,` or `]` in list literal"

  def parseAtom (fuel : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: atom exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .num n :: rest => .ok (.num n, rest)
      | .const n ty :: rest => .ok (.const n ty, rest)
      | .ident "true" :: rest => .ok (.bool true, rest)
      | .ident "false" :: rest => .ok (.bool false, rest)
      | .ident "if" :: rest => do
        let (c, rest) ← parseExpr fuel 0 rest
        let (t, rest) ← parseBlock fuel rest
        let ((), rest) ← expectKw "else" rest
        match rest with
        | .ident "if" :: _ => do
          let (e, rest) ← parseAtom fuel rest
          .ok (.ifx c t e, rest)
        | _ => do
          let (e, rest) ← parseBlock fuel rest
          .ok (.ifx c t e, rest)
      | .ident nm :: .sym "(" :: rest => do
        let (args, rest) ← parseArgs fuel rest
        .ok (.call nm args, rest)
      | .ident nm :: rest => .ok (.ident nm, rest)
      | .sym "(" :: rest | .lparenNl :: rest => do
        let (e, rest) ← parseExpr fuel 0 rest
        let ((), rest) ← expectSym ")" rest
        .ok (e, rest)
      | .sym "[" :: .sym "]" :: rest | .lbrackNl :: .sym "]" :: rest => .ok (.list [], rest)
      | .sym "[" :: rest | .lbrackNl :: rest => do
        let (first, rest) ← parseExpr fuel 0 rest
        match rest with
        | .ident "for" :: rest => do
          let (v, rest) ← parseIdent rest
          let ((), rest) ← expectKw "in" rest
          let (lo, rest) ← parseExpr fuel 0 rest
          let ((), rest) ← expectSym ".." rest
          let (hi, rest) ← parseExpr fuel 0 rest
          let ((), rest) ← expectSym "]" rest
          .ok (.comp first v lo hi, rest)
        | _ => do
          let (es, rest) ← parseListItems fuel first rest
          .ok (.list es, rest)
      | t :: _ => .error s!"exec-accord: unexpected token `{t.text}` in expression"
      | [] => .error "exec-accord: unexpected end of file in expression"

  def parseBlockBody (fuel : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: block exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .ident "let" :: rest => do
        let (v, rest) ← parseIdent rest
        let (tyOpt, rest) ← match rest with
          | .sym ":" :: r => do let (t, r') ← parseType fuel r; .ok (some t, r')
          | _ => .ok (none, rest)
        let ((), rest) ← expectSym "=" rest
        let (rhs, rest) ← parseExpr fuel 0 rest
        let rest := match rest with | .sym ";" :: r => r | r => r
        let (body, rest) ← parseBlockBody fuel rest
        .ok (.letx v tyOpt rhs body, rest)
      | _ => do
        let (e, rest) ← parseExpr fuel 0 toks
        let rest := match rest with | .sym ";" :: r => r | r => r
        .ok (e, rest)

  def parseBlock (fuel : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-accord: block exceeded parser fuel"
    | fuel + 1 => do
      let ((), rest) ← expectSym "{" toks
      let (e, rest) ← parseBlockBody fuel rest
      let ((), rest) ← expectSym "}" rest
      .ok (e, rest)
end

/-- `in LO..HI`, `in LO..=HI`, where either end may be left out: the ends, if given, and whether `HI` is among the
numbers. An end is a number, a name, or an expression in brackets. -/
def parseRange (fuel : Nat) (toks : List Tok) : Except String ((Option OExpr × Option OExpr × Bool) × List Tok) := do
  let bound (toks : List Tok) : Except String (Option OExpr × List Tok) :=
    match toks with
    | .num _ :: _ | .const _ _ :: _ | .sym "(" :: _ => do let (e, rest) ← parseAtom fuel toks; return (some e, rest)
    | _ => .ok (none, toks)
  let (lo, rest) ← bound toks
  let (among, rest) ← match rest with
    | .sym ".." :: rest => pure (false, rest)
    | .sym "..=" :: rest => pure (true, rest)
    | _ => throw "exec-accord: expected `..` or `..=` in a range"
  let (hi, rest) ← bound rest
  if among && hi.isNone then throw "exec-accord: `..=` without a last number"
  return ((lo, hi, among), rest)

def parseParams : Nat → P (List (String × OType))
  | 0, _ => .error "exec-accord: params exceeded fuel"
  | fuel + 1, toks =>
    match toks with
    | .sym ")" :: rest => .ok ([], rest)
    | _ => do
      let (nm, rest) ← parseIdent toks
      let ((), rest) ← expectSym ":" rest
      let (ty, rest) ← parseType fuel rest
      match rest with
      | .sym "," :: rest => do
        let (more, rest') ← parseParams fuel rest
        .ok ((nm, ty) :: more, rest')
      | .sym ")" :: rest => .ok ([(nm, ty)], rest)
      | _ => .error "exec-accord: expected `,` or `)` in parameter list"

/-- The measure of a recursion is for its readers: where the recursion does not end there is no value. -/
def skipMeasure (fuel : Nat) : P Unit
  | .ident "decreases" :: rest => do let (_, rest) ← parseExpr fuel 0 rest; return ((), rest)
  | rest => .ok ((), rest)

def parseSpecFn (fuel : Nat) (toks : List Tok) : Except String (OSpecFn × List Tok) := do
  let ((), rest) ← expectKw "spec" toks
  let ((), rest) ← expectKw "fn" rest
  let (name, rest) ← parseIdent rest
  let ((), rest) ← expectSym "(" rest
  let (params, rest) ← parseParams fuel rest
  if ¬ (params.map (·.1)).Nodup then throw s!"exec-accord: two parameters of `{name}` have one name"
  let ((), rest) ← expectSym "->" rest
  let (retTy, rest) ← parseType fuel rest
  let ((), rest) ← skipMeasure fuel rest
  let (body, rest) ← parseBlock fuel rest
  .ok (⟨name, params, retTy, body⟩, rest)

def parseIdList : Nat → P (List String)
  | 0, _ => .error "exec-accord: ident list exceeded fuel"
  | fuel + 1, toks =>
    match toks with
    | .sym ")" :: rest => .ok ([], rest)
    | _ => do
      let (w, rest) ← parseIdent toks
      match rest with
      | .sym "," :: rest => do
        let (more, rest') ← parseIdList fuel rest
        .ok (w :: more, rest')
      | .sym ")" :: rest => .ok ([w], rest)
      | _ => .error "exec-accord: expected `,` or `)` in needs list"

def parseExecClauses : Nat → Option Nat → Option OExpr → Option Nat → List String → P OExecDecl
  | 0, _, _, _, _, _ => .error "exec-accord: executable clauses exceeded fuel"
  | fuel + 1, maxIn, outE, stk, needs, toks =>
    match toks with
    | .sym "}" :: rest =>
      match outE, stk with
      | some oe, some s =>
        if s % 16 != 0 || s ≥ 2 ^ 63 then .error "exec-accord: executable `stack(...)` must be a multiple of 16, below 2^63"
        else .ok (⟨maxIn, oe, s, needs⟩, rest)
      | none, _ => .error "exec-accord: `executable` block missing `ensures stdout == ...`"
      | _, none => .error "exec-accord: `executable` block missing `stack(...)`"
    | .ident "requires" :: .ident "stdin" :: .sym "." :: .ident "len" :: .sym "<=" :: rest => do
      let (n, rest) ← parseNat rest
      if maxIn.isSome then .error "exec-accord: duplicate `requires stdin.len` clause"
      else parseExecClauses fuel (some n) outE stk needs rest
    | .ident "requires" :: .ident "stdin" :: .sym "." :: .ident "len" :: .sym "<" :: rest => do
      let (n, rest) ← parseNat rest
      if n == 0 then .error "exec-accord: `stdin.len < 0` is unsatisfiable"
      else if maxIn.isSome then .error "exec-accord: duplicate `requires stdin.len` clause"
      else parseExecClauses fuel (some (n - 1)) outE stk needs rest
    | .ident "ensures" :: .ident "stdout" :: .sym "==" :: rest => do
      let (e, rest) ← parseExpr fuel 0 rest
      if outE.isSome then .error "exec-accord: duplicate `ensures stdout == ...` clause"
      else parseExecClauses fuel maxIn (some e) stk needs rest
    | .ident "stack" :: .sym "(" :: rest => do
      let (n, rest) ← parseNat rest
      let ((), rest) ← expectSym ")" rest
      if stk.isSome then .error "exec-accord: duplicate `stack(...)` clause"
      else parseExecClauses fuel maxIn outE (some n) needs rest
    | .ident "needs" :: .sym "(" :: rest => do
      let (ws, rest) ← parseIdList fuel rest
      parseExecClauses fuel maxIn outE stk (needs ++ ws) rest
    | t :: _ => .error s!"exec-accord: unexpected token `{t.text}` in `executable` block"
    | [] => .error "exec-accord: unterminated `executable` block"

def constOf : OExpr → Option Nat
  | .num n | .const n _ => some n
  | .bin op a b =>
    match constOf a, constOf b with
    | some x, some y =>
      if op == "+" then some (x + y)
      else if op == "-" then (if y ≤ x then some (x - y) else none)
      else if op == "*" then some (x * y)
      else if op == "<<" then (if y ≤ 64 then some (x * 2 ^ y) else none)
      else if op == "/" then (if y == 0 then none else some (x / y))
      else if op == "%" then (if y == 0 then none else some (x % y))
      else none
    | _, _ => none
  | _ => none

/-- The constants and definitions with which a contract begins. From its line on, a constant's name is read as the
number and the type it stands for; so nothing else can have that name. -/
def parseDefs : Nat → List Tok → List OSpecFn → Except String (List OSpecFn × List Tok)
  | 0, _, _ => .error "exec-accord: file exceeded parser fuel"
  | fuel + 1, toks, fns =>
    match toks with
    | .ident "spec" :: _ => do
      let (sf, rest) ← parseSpecFn fuel toks
      if fns.any (·.name == sf.name) then throw s!"exec-accord: duplicate `spec fn {sf.name}`"
      if own.contains sf.name || ["len", "old", "bits", "u8", "u16", "u32", "u64"].contains sf.name then
        throw s!"exec-accord: `{sf.name}` has a meaning already"
      parseDefs fuel rest (sf :: fns)
    | .ident "const" :: .ident name :: .sym ":" :: .ident ty :: .sym "=" :: rest => do
      let (e, rest) ← parseExpr fuel 0 rest
      let some n := constOf e | throw s!"exec-accord: the constant `{name}` is no number"
      parseDefs fuel (rest.map fun t => if t == .ident name then .const n ty else t) fns
    | _ => .ok (fns.reverse, toks)

def parseFile (toks : List Tok) : Except String (List OSpecFn × OExecDecl) := do
  let fuel := toks.length * 8 + 64
  let (fns, rest) ← parseDefs fuel toks []
  match rest with
  | .ident "executable" :: .sym "{" :: rest =>
    let (ex, rest) ← parseExecClauses fuel none none none [] rest
    if !rest.isEmpty then throw "exec-accord: text after the `executable` block"
    return (fns, ex)
  | t :: _ => throw s!"exec-accord: unexpected top-level token `{t.text}`"
  | [] => throw "exec-accord: missing `executable { ... }` block"

/-! ## Lowering Surface AST to `Ode.Def` and `Ode.ExecSpec` -/

mutual
  /-- An expression and all expressions in it. -/
  def nodes (e : OExpr) : List OExpr := e :: match e with
    | .num _ | .bool _ | .ident _ | .const _ _ => []
    | .un _ a | .field a _ => nodes a
    | .bin _ a b | .index a b | .letx _ _ a b => nodes a ++ nodes b
    | .slice a b c | .comp a _ b c | .ifx a b c => nodes a ++ nodes b ++ nodes c
    | .list es | .call _ es => allNodes es
    | .withx a es => nodes a ++ allNodes es
  def allNodes : List OExpr → List OExpr
    | [] => []
    | e :: es => nodes e ++ allNodes es
end

/-! ## Surface types and direct lowering

Every type has one fixed representation in `SExpr`:
- Scalars (`nat`, `bool`, `u8`, `u16`, `u32`, `u64`) are `Val.int` (or `Val.bool` for tests).
- `[N]u8`/`[]u8` are lists of bytes; `[N]u32`/`[]u32` are lists of 32-bit integers.
- `[N]u16`/`[]u16` and `[N]u64`/`[]u64` are little-endian packed byte lists (`2` or `8` bytes per element). -/

inductive Ty where
  | lit | nat | bool | other
  | int (bits : Nat)
  | arr (elem : Ty) (len : Option Nat)
  | list (elem : Ty) (len : Option Nat)      -- one written out: `[x, y]`, `[e for i in 0..n]`
  deriving BEq, Repr, Inhabited

def OType.value : OType → Ty
  | .prim "u8" => .int 8
  | .prim "u16" => .int 16
  | .prim "u32" => .int 32
  | .prim "u64" => .int 64
  | .prim "bool" => .bool
  | .prim "nat" => .nat
  | .prim _ => .other
  | .slice e => .arr e.value none
  | .array e n => .arr e.value (some n)

/-- The type of an operation on two values: a literal or a `nat` takes the other's width. -/
def Ty.wider : Ty → Ty → Ty
  | .int a, .int b => .int (max a b)
  | .arr a n, .arr b m | .arr a n, .list b m | .list a n, .arr b m => .arr (a.wider b) (if n == m then n else none)
  | .list a n, .list b m => .list (a.wider b) (if n == m then n else none)
  | .int a, _ => .int a
  | .other, b => b
  | a, .other => a
  | a, .lit => a
  | .arr a n, _ => .arr a n
  | .list a n, _ => .list a n
  | _, b => b

def Ty.isArr : Ty → Bool
  | .arr _ _ | .list _ _ => true
  | _ => false

def Ty.elem : Ty → Ty
  | .arr t _ | .list t _ => t
  | t => t

/-- How a value of this type is held, wherever it stands: an array of `u16` or `u64` as its bytes, 2 or 8 for each element; any other as it is. -/
def packWidth : Ty → Option Nat
  | .arr (.int 16) _ => some 2
  | .arr (.int 64) _ => some 8
  | _ => none

/-- Are values of these two types held in the same way, and what is in them? -/
def heldAlike (a b : Ty) : Bool :=
  packWidth a == packWidth b && match a, b with
    | .arr x _, .arr y _ | .arr x _, .list y _ | .list x _, .arr y _ | .list x _, .list y _ => heldAlike x y
    | _, _ => true

/-- What is asked of an element of such an array, where it is an array itself. -/
def element (t : Ty) : Option Ty := if t.isArr && t.elem.isArr then some t.elem else none

abbrev Scope := List (String × Ty)
abbrev Defs := List (String × (List Ty × Ty))

/-- `a.u16(i)`, `a.u32(i)`, `a.u64(i)`: how many bytes each reads. -/
def viewOf : String → Option Nat
  | ".u16" => some 2 | ".u32" => some 4 | ".u64" => some 8 | _ => none

def isTest (op : String) : Bool := ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].contains op

def lengthOf (lo hi : OExpr) : Option Nat :=
  match constOf lo, constOf hi with
  | some a, some b => some (b - a)
  | _, _ => none

mutual
def typeOf (ds : Defs) (sc : Scope) : OExpr → Ty
  | .num _ => .lit
  | .bool _ => .bool
  | .const _ ty => (OType.prim ty).value
  | .ident s => (sc.lookup s).getD .lit
  | .un op e => if op == "!" then .bool else typeOf ds sc e
  | .bin op a b =>
    if isTest op then .bool
    else if op == "<<" || op == ">>" then typeOf ds sc a
    else if op == ">>>" then
      match typeOf ds sc a with
      | .int 64 => .int 64
      | .int 32 | .lit => .int 32
      | _ => .other
    else (typeOf ds sc a).wider (typeOf ds sc b)
  | .field _ f => if f == "len" then .nat else .other
  | .index e _ => match typeOf ds sc e with | .arr t _ | .list t _ => t | _ => .other
  | .slice e lo hi => match typeOf ds sc e with | .arr t _ => .arr t (lengthOf lo hi) | .list t _ => .list t (lengthOf lo hi) | _ => .other
  | .withx e puts => match typeOf ds sc e with      -- (of arrays, what is put there too: all in an array are held alike)
    | .arr t n => .arr (if t.isArr then t.wider (putsOf ds sc puts) else t) n
    | .list t n => .list (if t.isArr then t.wider (putsOf ds sc puts) else t) n
    | t => t
  | .comp body v lo hi => .list (typeOf ds ((v, .nat) :: sc) body) (lengthOf lo hi)
  | .list es => .list (widestOf ds sc es) (some es.length)
  | .ifx _ a b => (typeOf ds sc a).wider (typeOf ds sc b)
  | .letx v ty rhs body =>
    let t := match ty with | some ty => ty.value | none => typeOf ds sc rhs
    typeOf ds ((v, t) :: sc) body
  | .call f args =>
    if f == "old" then
      match args with
      | [a] => typeOf ds sc a
      | _ => .other
    else if let some n := viewOf f then .int (8 * n)
    else if f == "u8" then .int 8 else if f == "u16" then .int 16 else if f == "u32" then .int 32 else if f == "u64" then .int 64
    else match ds.lookup f with
      | some sig => sig.2
      | none =>
        if ["lo", "hi", "word"].contains f then .int 32
        else if f == "counter" then .int 64
        else if f == "words" then .arr (.int 32) none
        else if f == "bytes_of" || f == "le_bytes" then .arr (.int 8) none
        else .other
def widestOf (ds : Defs) (sc : Scope) : List OExpr → Ty
  | [] => .lit
  | e :: es => (typeOf ds sc e).wider (widestOf ds sc es)
def putsOf (ds : Defs) (sc : Scope) : List OExpr → Ty
  | _ :: v :: more => (typeOf ds sc v).wider (putsOf ds sc more)
  | _ => .lit
end

def mkArgs : List SExpr → SExpr
  | [] => .nil
  | e :: es => .cons e (mkArgs es)

def call1 (f : String) (x : SExpr) : SExpr := .call f (.cons x .nil)
def leBytes (n : Nat) (x : SExpr) : SExpr := .call "le_bytes" (.cons (.num n) (.cons x .nil))

/-- A name that no name in scope has. -/
def fresh (sc : Scope) (k : Nat) : String :=
  let names := (sc.map (·.1)).filter fun x => !x.contains '.'
  let rec go : Nat → String → String
    | 0, nm => nm
    | n + 1, nm => if names.contains nm then go n (nm ++ "_") else nm
  go sc.length s!"v_{names.eraseDups.length + k}"

/-- The number that `n` bytes of `x` make, from byte `i` on, the low byte first. -/
def bytesAt (sc : Scope) (x : SExpr) (n : Nat) (i : SExpr) : SExpr :=
  let (base, bound) := match x with | .name _ => (x, none) | _ => (.name (fresh sc 0), some (fresh sc 0))
  let place (j : Nat) : SExpr := match i with
    | .num k => .num (k + j)
    | _ => if j == 0 then i else .bin "+" i (.num j)
  let sum := (List.range (n - 1)).foldl (fun s j => .bin "+" s (.bin "*" (.num (256 ^ (j + 1) : Nat)) (.index base (place (j + 1)))))
    (.index base (place 0))
  match bound with | some v => .letx v x sum | none => sum

/-- Element `i` of an array held as its bytes, `n` for each. -/
def elementOf (sc : Scope) (x : SExpr) (n : Nat) (i : SExpr) : SExpr :=
  bytesAt sc x n (match i with | .num k => .num (n * k) | _ => .bin "*" (.num n) i)

/-- Update elements of a byte-packed array (`n` bytes per element) in place via `with`. -/
def withBytes (sc : Scope) (x : SExpr) (n : Nat) (puts : List (SExpr × SExpr)) : SExpr :=
  let step := fun (acc : List (String × SExpr) × List SExpr) (kv : SExpr × SExpr) =>
    let (lets, out) := acc
    let (k, v) := kv
    let (lets, v) := match v with
      | .num _ | .name _ => (lets, v)
      | _ => let nm := fresh sc lets.length; (lets ++ [(nm, v)], .name nm)
    let new := (List.range n).flatMap fun j =>
      [(match k with | .num m => .num (m * n + j) | _ => .bin "+" (.bin "*" (.num n) k) (.num j)),
       .bin "%" (.bin "/" v (.num (256 ^ j : Nat))) (.num 256)]
    (lets, out ++ new)
  let (lets, out) := puts.foldl step ([], [])
  lets.foldr (fun (nm, v) acc => .letx nm v acc) (.withx x (mkArgs out))

/-! ### Expressions -/

/-- A test that holds, or one that does not. -/
def sure (b : Bool) : SExpr := .bin "==" (.num 0) (.num (if b then 0 else 1))

/-- A truth value is the number 1 or 0 wherever it is a value: given, bound, returned, compared or in an array. -/
def truth (test : SExpr) : SExpr := .ifx test (.num 1) (.num 0)

/-- `x`, which is of type `have_`, held as a `want` is. -/
def adaptArr (want : Option Ty) (have_ : Ty) (x : SExpr) : Except String SExpr :=
  match want with
  | none => .ok x
  | some w =>
    if !(w.isArr && have_.isArr) then .ok x
    else match packWidth w, packWidth have_ with
      | some n, none => if have_.elem.isArr then .error "exec-accord: an array of elements of another width is needed here" else .ok (leBytes n x)
      | _, _ => if heldAlike w have_ then .ok x else .error "exec-accord: an array of elements of another width is needed here"

/-- True when `e` is syntactically bounded below `2^64` (so `u64(e)` is an identity without relying on unchecked annotations). -/
def fitsU64 (ds : Defs) (sc : Scope) : OExpr → Bool
  | .num k | .const k _ => decide (k < 2 ^ 64)
  | .bool _ => true
  | .index e _ => match (typeOf ds sc e).elem with | .int w => decide (w ≤ 64) | .bool => (typeOf ds sc e).isArr | _ => false
  | .field _ f => f == "len"
  | .bin op _ _ => ["+%", "-%", "*%", ">>>"].contains op
  | .call f _ => ["u8", "u16", "u32", "u64", "lo", "hi", "counter", ".u16", ".u32", ".u64"].contains f
  | _ => false

theorem size_pos (e : OExpr) : 0 < sizeOf e := by cases e <;> simp <;> omega

mutual
/-- The condition that `expr`, which is true or false, is true. (`lower` reads an expression as a value.) -/
def lowerTest (ds : Defs) (sc : Scope) (expr : OExpr) : Except String SExpr := do
  match expr with
  | .bool b => return sure b
  | .un "!" e => return .ifx (← lowerTest ds sc e) (sure false) (sure true)
  | .bin op a b => if isTest op then lowerBoth ds sc op a b else return .bin "!=" (← lower ds sc none (.bin op a b)) (.num 0)
  | e => return .bin "!=" (← lower ds sc none e) (.num 0)
termination_by (sizeOf expr, 2)

def lowerBoth (ds : Defs) (sc : Scope) (op : String) (a b : OExpr) : Except String SExpr := do
  have := size_pos a
  have := size_pos b
  if op == "&&" then return .ifx (← lowerTest ds sc a) (← lowerTest ds sc b) (sure false)
  else if op == "||" then return .ifx (← lowerTest ds sc a) (sure true) (← lowerTest ds sc b)
  else return .bin op (← lower ds sc none a) (← lower ds sc none b)
termination_by (sizeOf a + sizeOf b, 0)

def lower (ds : Defs) (sc : Scope) (want : Option Ty) (expr : OExpr) : Except String SExpr :=
  let t := typeOf ds sc expr
  match expr with
  | .num n => .ok (.num n)
  | .bool b => .ok (.num (if b then 1 else 0))
  | .const n _ => .ok (.num n)
  | .ident s => match sc.lookup s with
    | some u => adaptArr want u (.name s)
    | none => .error s!"exec-accord: unknown name `{s}`"
  | .un op e => do
    if op == "!" then return truth (.ifx (← lowerTest ds sc e) (sure false) (sure true))
    else if op == "~" then
      let w := match t with | .int w => w | _ => 64
      return .bin "^" (.num ((2 ^ w : Nat) - 1)) (← lower ds sc none e)
    else .error s!"exec-accord: unknown unary op `{op}`"
  | .bin op a b => do
    if isTest op then return truth (← lowerBoth ds sc op a b)
    let x ← lower ds sc none a
    let y ← lower ds sc none b
    if op == "+%" then
      match t with
      | .int 32 => return .bin "+32" x y
      | .int 64 => return .bin "+64" x y
      | .int w => return .bin "%" (.bin "+" x y) (.num (2 ^ w : Nat))
      | _ => return .bin "+64" x y
    else if op == "-%" then
      match t with
      | .int 32 => return .bin "-32" x y
      | .int 64 => return .bin "-64" x y
      | .int w =>
        let m : Nat := 2 ^ w
        return .bin "%" (.bin "-" (.bin "+" x (.num m)) (.bin "%" y (.num m))) (.num m)
      | _ => return .bin "-64" x y
    else if op == "*%" then
      match t with
      | .int 32 => return .bin "*32" x y
      | .int 64 => return .bin "*%" x y
      | .int w => return .bin "%" (.bin "*" x y) (.num (2 ^ w : Nat))
      | _ => return .bin "*%" x y
    else if op == ">>>" then
      if t == .int 32 then return .bin ">>>32" x y
      else if t == .int 64 then return .bin ">>>" x y
      else .error "exec-accord: >>> turns a u32 or u64"
    else if op == ">>" then
      match constOf b with
      | some k =>
        if t == .int 32 && k < 32 then return .bin ">>32" x (.num k)
        else if k ≤ 64 then return .bin "/" x (.num (2 ^ k : Nat))
        else .error "exec-accord: >> shift exceeds 64 bits"
      | none => .error "exec-accord: >> requires a constant shift"
    else if op == "<<" then
      match constOf b with
      | some k =>
        if k ≤ 64 then return .bin "*" x (.num (2 ^ k : Nat))
        else .error "exec-accord: << shift exceeds 64 bits"
      | none => .error "exec-accord: << requires a constant shift"
    else if ["+", "-", "*", "/", "%", "&", "|", "^"].contains op then
      return .bin op x y
    else
      .error s!"exec-accord: unknown binary op `{op}`"
  | .field e f => do
    if f != "len" then throw s!"exec-accord: there is no `.{f}` of an array"
    match e with
    | .ident s => match sc.find? fun p => p.1 == s || p.1 == s ++ ".len" with
      | some (k, _) => if k != s then return .name (s ++ "_len")
      | none => pure ()
    | _ => pure ()
    let u := typeOf ds sc e
    match u with
    | .arr _ (some n) | .list _ (some n) => return .num n
    | _ => pure ()
    let x ← lower ds sc none e
    match packWidth (typeOf ds sc e) with
    | some n => return .bin "/" (call1 "len" x) (.num n)
    | none => return call1 "len" x
  | .index e i => do
    let x ← lower ds sc none e
    let idx ← lower ds sc none i
    match packWidth (typeOf ds sc e) with
    | some n => return elementOf sc x n idx
    | none => adaptArr want t (.index x idx)
  | .slice e lo hi => do
    let u := typeOf ds sc e
    let x ← lower ds sc none e
    let l ← lower ds sc none lo
    let h ← lower ds sc none hi
    let res := match packWidth u with
      | some n =>
        let at_ := fun (y : SExpr) => match y with | .num k => SExpr.num (k * n) | _ => .bin "*" (.num n) y
        SExpr.slice x (at_ l) (at_ h)
      | none => SExpr.slice x l h
    adaptArr want u res
  | .ifx c a b => do
    let lc ← lowerTest ds sc c
    let armWant := match want with
      | some w => some w
      | none => if t.isArr then some t else none
    let x ← lower ds sc armWant a
    let y ← lower ds sc armWant b
    return .ifx lc x y
  | .comp body v lo hi => do
    let x ← lower ds ((v, .nat) :: sc) (element (want.getD t)) body
    let raw := SExpr.each x v (← lower ds sc none lo) (← lower ds sc none hi)
    match want.bind packWidth with
    | some n => return leBytes n raw
    | none => return raw
  | .list es => do
    let xs ← lowerAll ds sc (element (want.getD t)) es
    let raw := SExpr.list (mkArgs xs)
    match want.bind packWidth with
    | some n => return leBytes n raw
    | none => return raw
  | .withx base puts => do
    let x ← lower ds sc (if (element t).isSome then some t else none) base
    let ps ← lowerPuts ds sc (element t) puts
    adaptArr want t (match packWidth t with
      | some n => withBytes sc x n ps
      | none => .withx x (mkArgs (ps.flatMap fun (k, v) => [k, v])))
  | .letx v ty rhs body => do
    let vt := match ty with | some ty => ty.value | none => typeOf ds sc rhs
    let x ← lower ds sc (some vt) rhs
    let y ← lower ds ((v, vt) :: sc) want body
    return .letx v x y
  | .call f args => do
    if f == "old" then
      match args with
      | [a] => return ← lower ds sc want a
      | _ => .error "exec-accord: `old` expects 1 argument"
    else if f == "u8" || f == "u16" then
      match args with
      | [a] =>
        let w : Nat := if f == "u8" then 8 else 16
        return .bin "%" (← lower ds sc none a) (.num (2 ^ w : Nat))
      | _ => .error s!"exec-accord: `{f}` expects 1 argument"
    else if f == "u32" then
      match args with
      | [a] =>
        match h : a with
        | .bin "<<" x n =>
          if let some k := constOf n then
            if k < 32 then
              have : sizeOf x < sizeOf a := by rw [h]; simp; omega
              return .bin "*32" (← lower ds sc none x) (.num (2 ^ k : Nat))
        | _ => pure ()
        return call1 "word" (← lower ds sc none a)
      | _ => .error "exec-accord: `u32` expects 1 argument"
    else if f == "u64" then
      match args with
      | [a] => do
        let x ← lower ds sc none a
        return if fitsU64 ds sc a then x else call1 "counter" x
      | _ => .error "exec-accord: `u64` expects 1 argument"
    else if f == "lo" || f == "hi" || f == "counter" || f == "words" || f == "bytes_of" then
      match args with
      | [a] => do
        let asked := if f == "words" then some (Ty.arr (.int 8) none) else if f == "bytes_of" then some (.arr (.int 32) none) else none
        adaptArr want t (call1 f (← lower ds sc asked a))
      | _ => .error s!"exec-accord: `{f}` expects 1 argument"
    else if f == "le_bytes" then
      match args with
      | [w, xs] => do
        let pw := packWidth (typeOf ds sc xs)
        let res ← if pw.isSome && pw == constOf w then lower ds sc none xs      -- (it is held so)
          else do return .call "le_bytes" (.cons (← lower ds sc none w) (.cons (← lower ds sc (some (.list .nat none)) xs) .nil))
        adaptArr want (.arr (.int 8) none) res
      | _ => .error "exec-accord: `le_bytes` expects 2 arguments"
    else if let some n := viewOf f then
      match args with
      | [a, i] =>
        if (typeOf ds sc a).isArr && (typeOf ds sc a).elem == .int 8 then return bytesAt sc (← lower ds sc none a) n (← lower ds sc none i)
        else throw s!"exec-accord: `{f}` reads an array of bytes"
      | _ => .error s!"exec-accord: `{f}` expects 1 argument"
    else match ds.lookup f with
      | some (ps, rt) =>
        if ps.length != args.length then .error s!"exec-accord: `{f}` expects {ps.length} arguments"
        else do
          let xs ← lowerArgs ds sc args ps
          adaptArr want rt (.call f (mkArgs xs))
      | none => .error s!"exec-accord: unknown function `{f}`"
termination_by (sizeOf expr, 1)

def lowerAll (ds : Defs) (sc : Scope) (want : Option Ty) (es : List OExpr) : Except String (List SExpr) :=
  match es with
  | [] => .ok []
  | e :: rest => do return (← lower ds sc want e) :: (← lowerAll ds sc want rest)
termination_by (sizeOf es, 0)

def lowerPuts (ds : Defs) (sc : Scope) (want : Option Ty) (es : List OExpr) : Except String (List (SExpr × SExpr)) :=
  match es with
  | k :: v :: rest => do
    let lk ← lower ds sc none k
    let lv ← lower ds sc want v
    return (lk, lv) :: (← lowerPuts ds sc want rest)
  | _ => .ok []
termination_by (sizeOf es, 0)

def lowerArgs (ds : Defs) (sc : Scope) (args : List OExpr) (ps : List Ty) : Except String (List SExpr) :=
  match args, ps with
  | a :: rest, p :: ps' => do
    let w := if p.isArr then some p else none
    return (← lower ds sc w a) :: (← lowerArgs ds sc rest ps')
  | _, _ => .ok []
termination_by (sizeOf args, 0)
end

def lowerSpecFn (ds : Defs) (sf : OSpecFn) : Except String Def := do
  let sc : Scope := sf.params.map fun (nm, t) => (nm, t.value)
  let rt := sf.retTy.value
  let body ← lower ds sc (if rt.isArr then some rt else none) sf.body
  .ok { name := sf.name, params := sf.params.map Prod.fst, body := body }

/-- Build the `Defs` type table from parsed `spec fn` signatures. -/
def defTypes (fns : List OSpecFn) : Defs :=
  fns.map fun sf => (sf.name, (sf.params.map fun p => p.2.value, sf.retTy.value))

/-- Parse canonical Ode 2.0 executable `.acc` UTF-8 text directly into `(List Def × ExecSpec)`. -/
def parseExecText (arm64 : Bool) (text : String) : Except String (List Def × ExecSpec) := do
  let toks ← tokenize text
  let (sfns, ex) ← parseFile toks
  let ds := defTypes sfns
  let defs ← sfns.mapM (lowerSpecFn ds)
  let stdin : Scope := [("stdin", .arr (.int 8) none)]
  let outE ← lower ds stdin (some (.arr (.int 8) none)) ex.outExpr
  if !closedDefs defs outE then throw "exec-accord: contract uses a definition that is not in it"
  .ok (defs, { arm64 := arm64, stack := ex.stack, maxStdin := ex.maxStdin, outExpr := outE, needs := ex.needs })

/-- Parse raw UTF-8 canonical `.acc` bytes directly into `(List Def × ExecSpec)`. -/
def parseExec (arm64 : Bool) (bytes : ByteArray) : Except String (List Def × ExecSpec) :=
  match String.fromUTF8? bytes with
  | none => .error "exec-accord: contract bytes are not valid UTF-8"
  | some text => parseExecText arm64 text

end ExecRead

end Ode
