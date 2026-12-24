import Exec
/-!
# Direct Canonical Accord Reader for Executable Contracts (Grade A)

Parses canonical Ode 2.0 `.acc` UTF-8 bytes directly inside Lean into `(List Def × ExecSpec)` without
relying on any external contract translator.

Grammar covered:
- Zero or more `const NAME: T = E`
- Zero or more `spec fn NAME(p0: T0, ...) -> RT [requires ...] [decreases ...] { let v = E ... E }`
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
      | '<' :: '<' :: '<' :: rest => lexLoop fuel false rest (.sym "<<<" :: acc)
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
  | ref (mode : String) (inner : OType)
  deriving BEq, Repr, Inhabited

def OType.isWordArray : OType → Bool
  | .ref _ inner => inner.isWordArray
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
  | t :: _ => .error s!"exec-accord: expected `{s}`, got `{repr t}`"
  | [] => .error s!"exec-accord: expected `{s}`, got end of file"

def expectKw (s : String) : P Unit
  | .ident t :: rest => if t == s then .ok ((), rest) else .error s!"exec-accord: expected `{s}`, got `{t}`"
  | t :: _ => .error s!"exec-accord: expected `{s}`, got `{repr t}`"
  | [] => .error s!"exec-accord: expected `{s}`, got end of file"

def parseIdent : P String
  | .ident s :: rest => .ok (s, rest)
  | t :: _ => .error s!"exec-accord: expected identifier, got `{repr t}`"
  | [] => .error "exec-accord: expected identifier, got end of file"

def parseNat : P Nat
  | .num n :: rest | .const n _ :: rest => .ok (n, rest)
  | t :: _ => .error s!"exec-accord: expected number, got `{repr t}`"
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
  | "<<" | ">>" | ">>>" | "<<<" => some 7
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
      | .sym "-" :: rest => do let (e, r) ← parseUnary fuel rest; .ok (.un "-" e, r)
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
      | t :: _ => .error s!"exec-accord: unexpected token `{repr t}` in expression"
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

/-- A range after a type of a definition: what it is used with, or gives, lies there. That changes no value: the
definition means what its body says of any number. -/
def skipRange (fuel : Nat) : P Unit
  | .ident "in" :: rest => do let (_, rest) ← parseRange fuel rest; return ((), rest)
  | rest => .ok ((), rest)

def parseParams : Nat → P (List (String × OType))
  | 0, _ => .error "exec-accord: params exceeded fuel"
  | fuel + 1, toks =>
    match toks with
    | .sym ")" :: rest => .ok ([], rest)
    | _ => do
      let (nm, rest) ← parseIdent toks
      let ((), rest) ← expectSym ":" rest
      let (ty, rest) ← parseType fuel rest
      let ((), rest) ← skipRange fuel rest
      match rest with
      | .sym "," :: rest => do
        let (more, rest') ← parseParams fuel rest
        .ok ((nm, ty) :: more, rest')
      | .sym ")" :: rest => .ok ([(nm, ty)], rest)
      | _ => .error "exec-accord: expected `,` or `)` in parameter list"

def skipSpecClauses : Nat → P Unit
  | 0, _ => .error "exec-accord: spec clauses exceeded fuel"
  | fuel + 1, toks =>
    match toks with
    | .ident "requires" :: rest => do
      let (_, rest) ← parseExpr fuel 0 rest
      let rest := match rest with | .sym "," :: r => r | r => r
      skipSpecClauses fuel rest
    | .ident "decreases" :: rest => do
      let (_, rest) ← parseExpr fuel 0 rest
      skipSpecClauses fuel rest
    | _ => .ok ((), toks)

def parseSpecFn (fuel : Nat) (toks : List Tok) : Except String (OSpecFn × List Tok) := do
  let ((), rest) ← expectKw "spec" toks
  let ((), rest) ← expectKw "fn" rest
  let (name, rest) ← parseIdent rest
  let ((), rest) ← expectSym "(" rest
  let (params, rest) ← parseParams fuel rest
  if ¬ (params.map (·.1)).Nodup then throw s!"exec-accord: two parameters of `{name}` have one name"
  let ((), rest) ← expectSym "->" rest
  let (retTy, rest) ← parseType fuel rest
  let ((), rest) ← skipRange fuel rest
  let ((), rest) ← skipSpecClauses fuel rest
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
        if s % 16 != 0 then .error "exec-accord: executable `stack(...)` must be a multiple of 16"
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
    | t :: _ => .error s!"exec-accord: unexpected token `{repr t}` in `executable` block"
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
      if own.contains sf.name || ["len", "old", "bits", "select", "rotl", "rotr", "u8", "u16", "u32", "u64"].contains sf.name then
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
  | t :: _ => throw s!"exec-accord: unexpected top-level token `{repr t}`"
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

def computeWordModeFns (fns : List OSpecFn) : List String :=
  -- Built-in `words(bytes)` produces word values even with no word parameters (matches `ode2_ocl.py`).
  let seed := if fns.any (fun sf => sf.name == "words") then [] else ["words"]
  let init := seed ++ fns.filterMap fun sf =>
    if sf.retTy.isWordArray && sf.params.any (fun p => p.2.isWordArray) then
      some sf.name
    else if sf.retTy == .prim "u32" && sf.params.any (fun p => p.2 == .prim "u32")
        && (nodes sf.body).any (fun | .bin ">>>" _ _ => true | _ => false) then
      some sf.name
    else none
  let rec prop : Nat → List String → List String
    | 0, cur => cur
    | k + 1, cur =>
      let added := fns.filterMap fun sf =>
        if !cur.contains sf.name && sf.retTy.isWordArray && (nodes sf.body).any (fun | .call f _ => cur.contains f | _ => false)
        then some sf.name else none
      if added.isEmpty then cur else prop k (cur ++ added)
  prop fns.length init

/-! ## What an expression is, and the form in which the verifier holds it

A value has a type and a form. The type says what it is. The form says how `Ode.Value` holds it: a number as an
integer, a word (32 bits) or a counter (64 bits); an array as the numbers, the words, the counters or the arrays that
its elements are, or as the bytes of elements wider than one. Whoever uses a value asks for the form it needs, and
`toForm` changes the form and never the value. The width of an operation comes from the types of its operands.
(`Types` and `Terms` in `lang/ode2_ocl.py` say the same; `lang/test_meaning.py` compares them with each other and
with `lang/meaning.py`.) -/

inductive Ty where
  | lit | nat | bool | other
  | int (bits : Nat)
  | arr (elem : Ty) (len : Option Nat)
  deriving BEq, Repr, Inhabited

inductive Form where
  | number | word | counter | any
  | numbers | words | counters | bytes
  | lists (of : Form)
  deriving BEq, Repr, Inhabited

def OType.value : OType → Ty
  | .prim "u8" => .int 8
  | .prim "u16" => .int 16
  | .prim "u32" => .int 32
  | .prim "u64" => .int 64
  | .prim "usize" => .int 64
  | .prim "bool" => .bool
  | .prim "nat" => .nat
  | .prim _ => .other
  | .slice e => .arr e.value none
  | .array e n => .arr e.value (some n)
  | .ref _ t => t.value

/-- The type of an operation on two values: a literal or a `nat` takes the other's width. -/
def Ty.wider : Ty → Ty → Ty
  | .int a, .int b => .int (max a b)
  | .arr a n, .arr b m => .arr (a.wider b) (if n == m then n else none)
  | .int a, _ => .int a
  | .other, b => b
  | a, .other => a
  | a, .lit => a
  | .arr a n, _ => .arr a n
  | _, b => b

def Ty.isArr : Ty → Bool
  | .arr _ _ => true
  | _ => false

def Ty.elem : Ty → Ty
  | .arr t _ => t
  | t => t

/-- Whether the elements, or the number, that a value of this type comes to can be 32-bit words. -/
def Ty.onWords : Ty → Bool
  | .arr t _ => t.onWords
  | .int 32 | .lit | .nat => true
  | _ => false

/-- The form in which a definition on numbers takes a value of this type. -/
def Ty.usual : Ty → Form
  | .arr (.arr t n) _ => .lists (Ty.usual (.arr t n))
  | .arr (.int 32) _ => .words
  | .arr (.int 16) _ | .arr (.int 64) _ => .bytes
  | .arr _ _ => .numbers
  | _ => .number

/-- The form in which it gives one: an array of wider elements as their bytes. -/
def Ty.given : Ty → Form
  | .arr (.int 32) _ => .bytes
  | t => t.usual

/-- A name stands for a value of a type, in a form, and no greater than a number if one is known. -/
abbrev Scope := List (String × (Ty × Form × Option Nat))

/-- The definitions: what each takes, in which form, and gives; and which of them work on words. -/
structure Defs where
  types : List (String × (List (Ty × Form) × Ty))
  onWords : List String

/-- The number that others are added to. -/
def OExpr.first : OExpr → OExpr
  | .bin "+" a _ => a.first
  | e => e

/-- Whether the number `x` is used in `e` only for `lo` and `hi`, with numbers added, and by definitions that do no
more with it (`counters`): then it can be held as a counter, the two words of 64 bits. `own` is its place in the
definition `e`, which may give it on to itself and also needs another use. -/
def onlyCounts (counters : List (String × Nat)) (x : String) (own : String × Nat) (e : OExpr) : Bool :=
  let isX : OExpr → Bool := fun | .ident s => s == x | _ => false
  let given := (nodes e).flatMap fun
    | .call f args => (args.zipIdx.filter fun p => isX p.1.first).map fun p => (f, p.2)
    | _ => []
  let fine := given.filter fun p => p != own && (p.1 == "lo" || p.1 == "hi" || counters.contains p)
  !fine.isEmpty && ((nodes e).filter isX).length == fine.length + (given.filter (· == own)).length

def countersOf (fns : List OSpecFn) : List (String × Nat) :=
  let rec grow : Nat → List (String × Nat) → List (String × Nat)
    | 0, cur => cur
    | n + 1, cur =>
      let more := fns.flatMap fun sf => sf.params.zipIdx.filterMap fun ((x, t), k) =>
        let own := (sf.name, k)
        if (t.value == .int 64 || t.value == .nat) && !cur.contains own && onlyCounts cur x own sf.body then some own else none
      if more.isEmpty then cur else grow n (cur ++ more)
  grow (fns.map (·.params.length)).sum []

/-- What a definition takes, each parameter in one form: a definition on words takes a `u32` as a word. -/
def takes (onWords : List String) (counters : List (String × Nat)) (sf : OSpecFn) : List (Ty × Form) :=
  sf.params.zipIdx.map fun ((_, t), k) =>
    let t := t.value
    (t, if counters.contains (sf.name, k) then .counter
        else if onWords.contains sf.name && t.elem == .int 32 then (if t.isArr then .words else .word)
        else t.usual)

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
  | .ident s => match sc.lookup s with | some v => v.1 | none => .lit
  | .un op e => if op == "!" then .bool else typeOf ds sc e
  | .bin op a b =>
    if isTest op then .bool
    else if op == "<<" || op == ">>" then typeOf ds sc a
    else if op == ">>>" then .int 32
    else (typeOf ds sc a).wider (typeOf ds sc b)
  | .field _ f => if f == "len" then .nat else .other
  | .index e _ => match typeOf ds sc e with | .arr t _ => t | _ => .other
  | .slice e lo hi => match typeOf ds sc e with | .arr t _ => .arr t (lengthOf lo hi) | _ => .other
  | .withx e _ => typeOf ds sc e
  | .comp body v lo hi => .arr (typeOf ds ((v, (.nat, .number, none)) :: sc) body) (lengthOf lo hi)
  | .list es => .arr (widestOf ds sc es) (some es.length)
  | .ifx _ a b => (typeOf ds sc a).wider (typeOf ds sc b)
  | .letx v ty rhs body =>
    let t := match ty with | some ty => ty.value | none => typeOf ds sc rhs
    typeOf ds ((v, (t, .any, none)) :: sc) body
  | .call f args =>
    if f == "old" then
      match args with
      | [a] => typeOf ds sc a
      | _ => .other
    else if f == "u8" then .int 8 else if f == "u16" then .int 16 else if f == "u32" then .int 32 else if f == "u64" then .int 64
    else if f == "select" then
      match args with
      | [_, a, b] => (typeOf ds sc a).wider (typeOf ds sc b)
      | _ => .other
    else match ds.types.lookup f with
      | some sig => sig.2
      | none =>
        if ["lo", "hi", "word", "rotr", "rotl"].contains f then .int 32
        else if f == "counter" then .int 64
        else if f == "bits" then .nat
        else if f == "words" then .arr (.int 32) none
        else if f == "bytes_of" || f == "le_bytes" then .arr (.int 8) none
        else .other
def widestOf (ds : Defs) (sc : Scope) : List OExpr → Ty
  | [] => .lit
  | e :: es => (typeOf ds sc e).wider (widestOf ds sc es)
end

/-- A number that `e` cannot exceed, if one is plain. -/
def mostOf (ds : Defs) (sc : Scope) : OExpr → Option Nat
  | .num n | .const n _ => some n
  | .ident s =>
    match sc.lookup s with
    | some (_, _, some m) => some m
    | some (.int w, _, none) => some (2 ^ w - 1)
    | _ => none
  | .field _ "len" => some (2 ^ 63 - 1)      -- (an array lies in memory)
  | .bin op a b =>
    let x := mostOf ds sc a
    let y := mostOf ds sc b
    let whole := match typeOf ds sc (.bin op a b) with | .int w => some (2 ^ w - 1) | _ => none
    if op == "%" then
      match b with
      | .num m => if m == 0 then x else some (m - 1)
      | _ => x
    else if op == "-" || op == "/" || op == ">>" then x
    else if op == "&" then (match x, y with | some p, some q => some (min p q) | some p, none => some p | none, q => q)
    else if op == "+%" || op == "-%" || op == "*%" || op == ">>>" then whole
    else match x, y with
      | some p, some q =>
        if op == "+" then some (p + q)
        else if op == "*" then some (p * q)
        else if op == "<<" then some (p * 2 ^ min q 64)
        else if op == "|" || op == "^" then some (2 ^ max (if p == 0 then 0 else p.log2 + 1) (if q == 0 then 0 else q.log2 + 1) - 1)
        else none
      | _, _ => none
  | .ifx _ a b => match mostOf ds sc a, mostOf ds sc b with | some p, some q => some (max p q) | _, _ => none
  | e => match typeOf ds sc e with | .int w => some (2 ^ w - 1) | _ => none

/-! ### One value, another form -/

/-- What a value is to the verifier, its type and its form. -/
abbrev Got := SExpr × Ty × Form

def mkArgs : List SExpr → SExpr
  | [] => .nil
  | e :: es => .cons e (mkArgs es)

def call1 (f : String) (x : SExpr) : SExpr := .call f (.cons x .nil)
def leBytes (n : Nat) (x : SExpr) : SExpr := .call "le_bytes" (.cons (.num n) (.cons x .nil))

def Form.one : Form → Form
  | .words => .word
  | .counters => .counter
  | .lists f => f
  | _ => .number

def Form.all : Form → Form
  | .word => .words
  | .counter => .counters
  | .number | .any => .numbers
  | f => .lists f

/-- One number in another form. -/
def oneForm (want have_ : Form) (x : SExpr) : Except String SExpr :=
  let number := match have_ with
    | .word => call1 "number.le" (call1 "bytes_of" (.list (.cons x .nil)))
    | .counter => call1 "number.le" (call1 "bytes_of" (.list (.cons (call1 "lo" x) (.cons (call1 "hi" x) .nil))))
    | _ => x
  if want == have_ || want == .any || have_ == .any then .ok x
  else match want with
    | .word => .ok (call1 "word" number)
    | .counter => .ok (call1 "counter" number)
    | .number => .ok number
    | _ => .error "exec-accord: an array is needed here, not a number"

/-- The items of a list written out, each in another form. -/
def itemsTo (want have_ : Form) : SExpr → Except String SExpr
  | .cons x rest => do .ok (.cons (← oneForm want have_ x) (← itemsTo want have_ rest))
  | s => .ok s

def toForm (want : Form) (g : Got) : Except String Got := do
  let (x, t, have_) := g
  if want == have_ || want == .any || have_ == .any then return g
  match t with
  | .arr e _ =>
    let itemwise : Except String (Option SExpr) := do
      match x with
      | .list items => return some (.list (← itemsTo want.one have_.one items))
      | .each b v lo hi => return some (.each (← oneForm want.one have_.one b) v lo hi)
      | _ => return none
    let bytesOfNumbers : Except String SExpr := match e with
      | .int 8 => .ok x
      | .int w => .ok (leBytes (w / 8) x)
      | _ => .error "exec-accord: how wide are the elements of this array? Say it: `u32(...)`"
    let apart : Except String Got := .error "exec-accord: the elements of an array are needed one by one here, where the contract has them only together"
    match want, have_ with
    | .lists _, _ | _, .lists _ => .error "exec-accord: arrays of arrays of two kinds meet here"
    | .bytes, .words => return (call1 "bytes_of" x, t, want)
    | .bytes, .numbers => return (← bytesOfNumbers, t, want)
    | .bytes, .counters =>
      match ← itemwise with
      | some (.list items) => do
        let xs ← itemsTo .number .counter (match x with | .list i => i | _ => items)
        return (leBytes 8 (.list xs), t, want)
      | some _ =>
        match x with
        | .each b v lo hi => return (leBytes 8 (.each (← oneForm .number .counter b) v lo hi), t, want)
        | _ => apart
      | none => apart
    | .numbers, .bytes => if e == .int 8 then return (x, t, want) else apart
    | .numbers, _ => match ← itemwise with | some y => return (y, t, want) | none => if e == .int 8 then return (x, t, want) else apart
    | .words, .bytes => return (call1 "words" x, t, want)
    | .words, _ => match ← itemwise with | some y => return (y, t, want) | none => return (call1 "words" (leBytes 4 x), t, want)
    | _, _ => .error "exec-accord: a number is needed here, not an array"
  | _ => return (← oneForm want have_ x, t, want)

/-- A name that no name in scope has. -/
def fresh (sc : Scope) (k : Nat) : String :=
  let names := (sc.map (·.1)).filter fun x => !x.contains '.'       -- (`a.len` is no name of its own: `lower`)
  let rec go : Nat → String → String
    | 0, nm => nm
    | n + 1, nm => if names.contains nm then go n (nm ++ "_") else nm
  go sc.length s!"v_{names.eraseDups.length + k}"

/-- An element of an array: of one held as bytes, the number that its bytes are. -/
def elementOf (sc : Scope) (g : Got) (i : SExpr) : Got :=
  let (x, t, form) := g
  match form, t.elem with
  | .bytes, .int w =>
    if w == 8 then (.index x i, .int 8, .number) else
    let n := w / 8
    let (base, bound) := match x with | .name _ => (x, none) | _ => (.name (fresh sc 0), some (fresh sc 0))
    let place (j : Nat) : SExpr := match i with
      | .num k => .num (n * k + j)
      | _ => if j == 0 then .bin "*" (.num n) i else .bin "+" (.bin "*" (.num n) i) (.num j)
    let sum := (List.range (n - 1)).foldl (fun s j => .bin "+" s (.bin "*" (.num (256 ^ (j + 1) : Nat)) (.index base (place (j + 1)))))
      (.index base (place 0))
    ((match bound with | some v => .letx v x sum | none => sum), .int w, .number)
  | _, e => (.index x i, e, form.one)

/-- A value given for an array of type `t`, in the form in which that array is held. An array of wider elements may be
given by its bytes: a value of as many `u8` as that. -/
def heldAs (g : Got) (t : Ty) (form : Form) : Except String SExpr := do
  let (x, u, have_) := g
  match u, t with
  | .arr ue un, .arr te tn =>
    let wide := ue == .int 16 || ue == .int 32 || ue == .int 64
    if te == .int 8 && wide && (have_ != .numbers || (un.isSome && tn.isSome && un != tn)) then return (← toForm .bytes g).1
    let g' ← if te != .int 8 && ue == .int 8 && (un.isNone || un != tn) then pure (x, t, Form.bytes)
      else if have_ == .numbers || ue == te || ue == .lit || ue == .nat then pure (x, t, have_)
      else .error "exec-accord: an array of elements of another width is needed here"
    return (← toForm form g').1
  | _, _ => .error "exec-accord: an array is needed here"

/-- Values of one type, all brought into one form; and that form. -/
def alike (gs : List Got) (t : Ty) (words : Bool) : Except String (List SExpr × Form) := do
  -- An array of elements of another width than those of `t` is first brought to numbers, which keep their values.
  let gs ← gs.mapM fun g => do
    if t.isArr && g.2.1.isArr && g.2.2 != .numbers && g.2.1.elem != t.elem && g.2.1.elem != .lit && g.2.1.elem != .nat then
      return ((← toForm .numbers g).1, t, Form.numbers)
    return g
  let forms := (gs.map (·.2.2)).eraseDups
  match forms with
  | [f] => return (gs.map (·.1), f)
  | _ =>
    let form := match t with
      | .arr (.int 8) _ => Form.numbers
      | .arr (.arr _ _) _ => t.usual
      | .arr e _ => if t.onWords && (forms.contains .words || e == .int 32) then .words else .bytes
      | _ => if t.onWords && (words || forms.contains .word) then .word else .number
    let xs ← gs.mapM fun (x, u, f) => do
      let u := if f == .numbers then t else match u with | .arr .lit _ | .arr .nat _ => t | _ => u
      return (← toForm form (x, u, f)).1
    return (xs, form)

/-- An array held as its bytes, with some of its elements replaced: each by the bytes of the new one. -/
def withBytes (sc : Scope) (x : SExpr) (w : Nat) (puts : List (SExpr × SExpr)) : SExpr :=
  let n := w / 8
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

def isPropSExpr : SExpr → Bool
  | .bin op _ _ => op == "==" || op == "!=" || op == "<" || op == "<=" || op == ">" || op == ">="
  | .ifx _ a b => isPropSExpr a || isPropSExpr b
  | .letx _ _ body => isPropSExpr body
  | _ => false

def asPropSExpr : SExpr → SExpr
  | .num k => .bin "==" (.num 0) (.num (if k == 0 then 1 else 0))
  | e => e

mutual
def lower (ds : Defs) (sc : Scope) (words : Bool) (expr : OExpr) : Except String Got :=
  let t := typeOf ds sc expr
  let on := words && t.onWords
  match expr with
  | .num n => .ok (if words then (call1 "word" (.num n), .lit, .word) else (.num n, .lit, .number))
  | .bool b => .ok (.num (if b then 1 else 0), .bool, .number)
  | .const n _ => .ok (.num n, t, .number)
  | .ident s => match sc.lookup s with
    | some (u, f, _) => .ok (.name s, u, f)
    | none => .error s!"exec-accord: unknown name `{s}`"
  | .un op e => do
    if op == "!" then
      let c := asPropSExpr (← lowerNumber ds sc e)
      return (.ifx c (.bin "==" (.num 0) (.num 1)) (.bin "==" (.num 0) (.num 0)), .bool, .number)
    else if op == "-" then return (.bin "-" (.num 0) (← lowerNumber ds sc e), t, .number)
    else if op == "~" then
      let g ← lower ds sc on e
      let ones := fun (w : Nat) => SExpr.num ((2 ^ w : Nat) - 1)
      match t with
      | .int 32 => return (.bin "^" (if g.2.2 == .word then call1 "word" (ones 32) else ones 32) g.1, t, g.2.2)
      | .int w => return (.bin "^" (ones w) (← toForm .number g).1, t, .number)
      | _ => return (.bin "^" (ones 64) (← toForm .number g).1, t, .number)
    else .error s!"exec-accord: unsupported unary op `{op}`"
  | .bin op a b => do
    if isTest op then
      let la ← lowerNumber ds sc a
      let lb ← lowerNumber ds sc b
      if op == "&&" then return (.ifx (asPropSExpr la) (asPropSExpr lb) (.bin "==" (.num 0) (.num 1)), .bool, .number)
      else if op == "||" then return (.ifx (asPropSExpr la) (.bin "==" (.num 0) (.num 0)) (asPropSExpr lb), .bool, .number)
      else return (.bin op la lb, .bool, .number)
    else if op == "+%" || op == "-%" || op == "&" || op == "|" || op == "^" then
      let l ← lower ds sc on a
      let r ← lower ds sc on b
      if t == .int 32 && (l.2.2 == .word || r.2.2 == .word) then
        let x := (← toForm .word l).1
        let lit : OExpr → Option Nat := fun | .num k | .const k _ => some k | _ => none
        match op, lit b with
        | "-%", some k => return (.bin "+" x (call1 "word" (.num ((-(k : Int)) % 2 ^ 32))), t, .word)      -- (to take a number away is to add another)
        | "-%", none => return (.bin "-" x (← toForm .word r).1, t, .word)
        | _, _ => return (.bin (if op == "+%" then "+" else op) x (← toForm .word r).1, t, .word)
      let x := (← toForm .number l).1
      let y := (← toForm .number r).1
      let m : Nat := match t with | .int w => 2 ^ w | _ => 2 ^ 64
      if op == "+%" then return (.bin "%" (.bin "+" x y) (.num m), t, .number)
      else if op == "-%" then
        let y := match mostOf ds sc b with | some k => if k < m then y else .bin "%" y (.num m) | none => .bin "%" y (.num m)
        return (.bin "%" (.bin "-" (.bin "+" x (.num m)) y) (.num m), t, .number)
      else return (.bin op x y, t, .number)
    else if op == ">>>" then
      let l ← toForm .word (← lower ds sc true a)
      return (.bin ">>>" l.1 (← lowerNumber ds sc b), .int 32, .word)
    else
      let k := constOf b
      if op == ">>" && on then
        let l ← lower ds sc true a
        match k with
        | some k => if l.2.2 == .word && k < 32 then return (.bin ">>" l.1 (.num k), t, .word)
        | none => pure ()
      if op == "*%" && t == .int 32 then
        let lit : OExpr → Option Nat := fun | .num k | .const k _ => some k | _ => none
        if let some k := lit b then
          let l ← lower ds sc on a
          if l.2.2 == .word then return (.bin "*" l.1 (.num k), t, .word)
        if let some k := lit a then
          let r ← lower ds sc on b
          if r.2.2 == .word then return (.bin "*" r.1 (.num k), t, .word)
        let l ← lower ds sc on a
        let r ← lower ds sc on b
        if l.2.2 == .word || r.2.2 == .word then return (.bin "*" (← toForm .word l).1 (← toForm .word r).1, t, .word)
      let x ← lowerNumber ds sc a
      let y ← lowerNumber ds sc b
      if op == "*%" then
        match t with
        | .int 8 | .int 16 | .int 32 =>      -- (of two variables, code has the product modulo 2^64; its low bits are the same)
          let written : OExpr → Bool := fun | .num _ | .const _ _ => true | _ => false
          let times := if written a || written b then "*" else "*%"
          return (.bin "%" (.bin times x y) (.num (match t with | .int w => (2 ^ w : Nat) | _ => 0)), t, .number)
        | _ => return (.bin "*%" x y, t, .number)
      match k with
      | some k =>
        if k ≤ 64 && op == "<<" then return (.bin "*" x (.num (2 ^ k : Nat)), t, .number)
        if k ≤ 64 && op == ">>" then return (.bin "/" x (.num (2 ^ k : Nat)), t, .number)
      | none => pure ()
      return (.bin op x y, t, .number)
  | .field e f => do
    if f != "len" then throw s!"exec-accord: there is no `.{f}` of an array"
    -- The scope of a function's contract has `a.len` before each argument `a` whose length is an argument, `a_len`.
    match e with
    | .ident s => match sc.find? fun p => p.1 == s || p.1 == s ++ ".len" with
      | some (k, _) => if k != s then return (.name (s ++ "_len"), .nat, .number)
      | none => pure ()
    | _ => pure ()
    match typeOf ds sc e with
    | .arr _ (some n) => return (.num n, .nat, .number)
    | _ => pure ()
    let (x, u, form) ← lower ds sc false e
    match form, u.elem with
    | .bytes, .int w => return (if w == 8 then call1 "len" x else .bin "/" (call1 "len" x) (.num (w / 8 : Nat)), .nat, .number)
    | _, _ => return (call1 "len" x, .nat, .number)
  | .index e i => do
    let g ← lower ds sc on e
    return elementOf sc g (← lowerNumber ds sc i)
  | .slice e lo hi => do
    let (x, u, form) ← lower ds sc on e
    let l ← lowerNumber ds sc lo
    let h ← lowerNumber ds sc hi
    match form, u.elem with
    | .bytes, .int w =>
      let at_ := fun (y : SExpr) => match y with | .num k => SExpr.num (k * (w / 8 : Nat)) | _ => .bin "*" (.num (w / 8 : Nat)) y
      return (if w == 8 then .slice x l h else .slice x (at_ l) (at_ h), t, form)
    | _, _ => return (.slice x l h, t, form)
  | .ifx c a b => do
    let lc := asPropSExpr (← lowerNumber ds sc c)
    let la ← lower ds sc on a
    let lb ← lower ds sc on b
    match ← alike [la, lb] t (la.2.2 == .word || lb.2.2 == .word) with
    | ([x, y], f) =>
      let (x, y) := if t == .bool && (isPropSExpr x || isPropSExpr y) then (asPropSExpr x, asPropSExpr y) else (x, y)
      return (.ifx lc x y, t, f)
    | _ => .error "exec-accord: `if` needs two sides"
  | .comp body v lo hi => do
    let most := (mostOf ds sc hi).map (· - 1)
    let (x, u, f) ← lower ds ((v, (.nat, .number, most)) :: sc) on body
    return (.each x v (← lowerNumber ds sc lo) (← lowerNumber ds sc hi), .arr u (lengthOf lo hi), f.all)
  | .list es => do
    let gs ← lowerAll ds sc on es
    let (xs, f) ← alike gs t.elem on
    return (.list (mkArgs xs), t, f.all)
  | .withx base puts => do
    let (x, u, form) ← lower ds sc on base
    let one := if form == .words then Form.word else .number
    let ps ← lowerPuts ds sc one puts
    match form, u.elem with
    | .bytes, .int w => return (if w == 8 then .withx x (mkArgs (ps.flatMap fun (k, v) => [k, v])) else withBytes sc x w ps, t, form)
    | _, _ => return (.withx x (mkArgs (ps.flatMap fun (k, v) => [k, v])), t, form)
  | .letx v ty rhs body => do
    let vt := match ty with | some ty => ty.value | none => typeOf ds sc rhs
    let (x, u, f) ← lower ds sc (words && vt.onWords) rhs
    let vt := match ty with | some _ => vt | none => u
    let (y, bt, bf) ← lower ds ((v, (vt, f, mostOf ds sc rhs)) :: sc) words body
    return (.letx v x y, bt, bf)
  | .call f args => do
    if f == "old" then
      match args with
      | [a] => return ← lower ds sc words a
      | _ => .error "exec-accord: `old` expects 1 argument"
    else if f == "u8" || f == "u16" || f == "u32" || f == "u64" then
      match args with
      | [a] =>
        match h : a with
        | .bin op x n =>
          if let some k := constOf n then
            if f == "u32" && op == "<<" && k < 32 then
              have : sizeOf x < sizeOf a := by rw [h]; simp; omega
              let l ← lower ds sc words x
              if l.2.2 == .word then return (.bin "*" l.1 (.num (2 ^ k : Nat)), .int 32, .word)
        | _ => pure ()
        let g ← lower ds sc false a
        if f == "u32" && g.2.2 == .word then return (g.1, .int 32, .word)
        let x := (← toForm .number g).1
        if f == "u32" && words then return (call1 "word" x, .int 32, .word)
        let w := match t with | .int w => w | _ => 64
        let fits := match mostOf ds sc a with | some k => k < 2 ^ 64 | none => false
        return (if f == "u64" && fits then x else .bin "%" x (.num (2 ^ w : Nat)), t, .number)
      | _ => .error s!"exec-accord: `{f}` expects 1 argument"
    else if f == "select" then
      match args with
      | [c, a, b] =>
        let lc ← lowerNumber ds sc c
        let la ← lower ds sc on a
        let lb ← lower ds sc on b
        match ← alike [la, lb] t (la.2.2 == .word || lb.2.2 == .word) with
        | ([x, y], f) => return (.ifx lc x y, t, f)
        | _ => .error "exec-accord: `select` expects 3 arguments"
      | _ => .error "exec-accord: `select` expects 3 arguments"
    else if f == "lo" || f == "hi" || f == "counter" || f == "words" then
      match args with
      | [a] =>
        if f == "words" then return (call1 f (← heldAs (← lower ds sc false a) (.arr (.int 8) none) .numbers), t, .words)
        let g ← lower64 ds sc a
        if f != "counter" then return (call1 f (← toForm .counter g).1, t, .word)
        let x ← if g.2.2 == .counter then pure g else toForm .number g
        return (call1 f x.1, t, .counter)
      | _ => .error s!"exec-accord: `{f}` expects 1 argument"
    else if f == "bytes_of" then
      match args with
      | [a] => return (call1 f (← toForm .words (← lower ds sc true a)).1, t, .numbers)
      | _ => .error "exec-accord: `bytes_of` expects 1 argument"
    else if f == "le_bytes" then
      match args with
      | [w, xs] =>
        let g ← lower ds sc false xs
        match constOf w with
        | some n => if g.2.2 != .numbers && g.2.1.elem == .int (8 * n) then return ((← toForm .bytes g).1, t, .numbers)
        | none => pure ()
        return (.call f (.cons (← lowerNumber ds sc w) (.cons (← toForm .numbers g).1 .nil)), t, .numbers)
      | _ => .error "exec-accord: `le_bytes` expects 2 arguments"
    else match ds.types.lookup f with
      | some (ps, rt) =>
        if ps.length != args.length then .error s!"exec-accord: `{f}` expects {ps.length} arguments"
        else
          let xs ← lowerArgs ds sc args ps
          let form := if ds.onWords.contains f && rt.elem == .int 32 then (if rt.isArr then Form.words else .word) else rt.given
          return (.call f (mkArgs xs), rt, form)
      | none =>
        let gs ← lowerAll ds sc words args
        return (.call f (mkArgs (gs.map (·.1))), t, .any)
termination_by (sizeOf expr, 1)

def lowerNumber (ds : Defs) (sc : Scope) (e : OExpr) : Except String SExpr := do
  match e with
  | .call "counter" [a] =>                                  -- (as a number, a counter is its 64 bits: `u64(a)`)
    let x ← lowerNumber ds sc a
    let fits := match mostOf ds sc a with | some k => decide (k < 2 ^ 64) | none => false
    return if fits then x else .bin "%" x (.num (2 ^ 64 : Nat))
  | other => return (← toForm .number (← lower ds sc false other)).1
termination_by (sizeOf e, 2)

/-- `e` where its low 64 bits are enough: a counter with numbers added is still a counter. -/
def lower64 (ds : Defs) (sc : Scope) (e : OExpr) : Except String Got := do
  match e with
  | .bin "+" a b =>
    let g ← lower64 ds sc a
    if g.2.2 == .counter then return (.bin "+" g.1 (← lowerNumber ds sc b), g.2.1, .counter)
    lower ds sc false (.bin "+" a b)
  | other => lower ds sc false other
termination_by (sizeOf e, 3)

def lowerAll (ds : Defs) (sc : Scope) (words : Bool) (es : List OExpr) : Except String (List Got) :=
  match es with
  | [] => .ok []
  | e :: rest => do return (← lower ds sc words e) :: (← lowerAll ds sc words rest)
termination_by (sizeOf es, 0)

def lowerPuts (ds : Defs) (sc : Scope) (one : Form) (es : List OExpr) : Except String (List (SExpr × SExpr)) :=
  match es with
  | k :: v :: rest => do
    let lk ← lowerNumber ds sc k
    let lv ← if one == .word then pure (← toForm one (← lower ds sc true v)).1 else lowerNumber ds sc v
    return (lk, lv) :: (← lowerPuts ds sc one rest)
  | _ => .ok []
termination_by (sizeOf es, 0)

def lowerArgs (ds : Defs) (sc : Scope) (args : List OExpr) (ps : List (Ty × Form)) : Except String (List SExpr) :=
  match args, ps with
  | a :: rest, (p, form) :: ps' => do
    if form == .number then return (← lowerNumber ds sc a) :: (← lowerArgs ds sc rest ps')
    let g ← if form == .counter then lower64 ds sc a else lower ds sc (form == .word || form == .words) a
    let wide := g.2.1.elem == .int 16 || g.2.1.elem == .int 32 || g.2.1.elem == .int 64
    let x ← if !p.isArr then pure (← toForm form g).1
      else if p.elem == .int 8 && wide then pure (← toForm .bytes g).1     -- (given where bytes are expected: its bytes)
      else heldAs g p form
    return x :: (← lowerArgs ds sc rest ps')
  | _, _ => .ok []
termination_by (sizeOf args, 0)
end

/-- What a definition gives, brought into another form: under its `let`s, which stay first. -/
def underLets (f : SExpr → Except String SExpr) : SExpr → Except String SExpr
  | .letx v x rest => return .letx v x (← underLets f rest)
  | x => f x

def lowerSpecFn (ds : Defs) (sf : OSpecFn) : Except String Def := do
  let on := ds.onWords.contains sf.name
  let ps := ((ds.types.lookup sf.name).map (·.1)).getD []
  let sc : Scope := (sf.params.zip ps).map fun ((nm, _), (t, form)) => (nm, (t, form, none))
  let g ← lower ds sc on sf.body
  let rt := sf.retTy.value
  let body ← underLets (fun x => if rt.isArr then heldAs (x, g.2) rt (if on then .words else if rt.elem == .int 8 then .numbers else .bytes)
    else return (← toForm (if on then .word else .number) (x, g.2)).1) g.1
  .ok { name := sf.name, params := sf.params.map Prod.fst, body := body }

/-- Parse canonical Ode 2.0 executable `.acc` UTF-8 text directly into `(List Def × ExecSpec)`. -/
def parseExecOclText (arm64 : Bool) (text : String) : Except String (List Def × ExecSpec) := do
  let toks ← tokenize text
  let (sfns, ex) ← parseFile toks
  let onWords := computeWordModeFns sfns
  let counters := countersOf sfns
  let ds : Defs := ⟨sfns.map fun sf => (sf.name, (takes onWords counters sf, sf.retTy.value)), onWords⟩
  let defs ← sfns.mapM (lowerSpecFn ds)
  let stdin : Scope := [("stdin", (.arr (.int 8) none, .numbers, none))]
  let outE ← heldAs (← lower ds stdin false ex.outExpr) (.arr (.int 8) none) .numbers
  .ok (defs, { arm64 := arm64, stack := ex.stack, maxStdin := ex.maxStdin, outExpr := outE, needs := ex.needs })

/-- Parse raw UTF-8 canonical `.acc` bytes directly into `(List Def × ExecSpec)`. -/
def parseExecOcl (arm64 : Bool) (bytes : ByteArray) : Except String (List Def × ExecSpec) :=
  match String.fromUTF8? bytes with
  | none => .error "exec-accord: contract bytes are not valid UTF-8"
  | some text => parseExecOclText arm64 text

end ExecRead

end Ode
