import Exec
/-!
# Direct Canonical Accord Reader for Executable Contracts (Grade A)

Parses canonical Ode 2.0 `.acc` UTF-8 bytes directly inside Lean into `(List Def × ExecSpec)` without
relying on any external contract translator.

Grammar covered:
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
  | lbrackNl
  deriving BEq, Repr, Inhabited

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentCont (c : Char) : Bool := c.isAlphanum || c == '_'

def lexLoop : Nat → Bool → List Char → List Tok → Except String (List Tok)
  | 0, _, _, _ => .error "exec-ocl: input exceeded lexer fuel"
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
        | none => .error "exec-ocl: malformed hex literal"
      else
        let digs := cs.takeWhile Char.isDigit
        let rest := cs.dropWhile Char.isDigit
        match readDigits 10 (c :: digs) 0 with
        | some n => lexLoop fuel false rest (.num n :: acc)
        | none => .error "exec-ocl: malformed decimal literal"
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
      | '.' :: '.' :: rest => lexLoop fuel false rest (.sym ".." :: acc)
      | '&' :: '&' :: rest => lexLoop fuel false rest (.sym "&&" :: acc)
      | '|' :: '|' :: rest => lexLoop fuel false rest (.sym "||" :: acc)
      | '[' :: rest => lexLoop fuel false rest ((if atBol then .lbrackNl else .sym "[") :: acc)
      | ch :: rest =>
        if "(){}[],:;.=+-*/%^&|!~<>".toList.contains ch then
          lexLoop fuel false rest (.sym (String.singleton ch) :: acc)
        else
          .error s!"exec-ocl: unexpected character `{ch}`"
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

def OType.isWordParam : OType → Bool
  | .prim "u32" => true
  | t => t.isWordArray

def OType.elemBytes : OType → Nat
  | .ref _ inner => inner.elemBytes
  | .array (.prim "u16") _ => 2
  | .array (.prim "u32") _ => 4
  | .array (.prim "u64") _ => 8
  | _ => 1

def OType.widthBits : OType → Nat
  | .prim "u8" => 8
  | .prim "u16" => 16
  | .prim "u32" => 32
  | _ => 64

inductive OExpr where
  | num (n : Nat)
  | bool (b : Bool)
  | ident (s : String)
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
  | .sym t :: rest => if t == s then .ok ((), rest) else .error s!"exec-ocl: expected `{s}`, got `{t}`"
  | t :: _ => .error s!"exec-ocl: expected `{s}`, got `{repr t}`"
  | [] => .error s!"exec-ocl: expected `{s}`, got end of file"

def expectKw (s : String) : P Unit
  | .ident t :: rest => if t == s then .ok ((), rest) else .error s!"exec-ocl: expected `{s}`, got `{t}`"
  | t :: _ => .error s!"exec-ocl: expected `{s}`, got `{repr t}`"
  | [] => .error s!"exec-ocl: expected `{s}`, got end of file"

def parseIdent : P String
  | .ident s :: rest => .ok (s, rest)
  | t :: _ => .error s!"exec-ocl: expected identifier, got `{repr t}`"
  | [] => .error "exec-ocl: expected identifier, got end of file"

def parseNat : P Nat
  | .num n :: rest => .ok (n, rest)
  | t :: _ => .error s!"exec-ocl: expected number, got `{repr t}`"
  | [] => .error "exec-ocl: expected number, got end of file"

def parseType : Nat → P OType
  | 0, _ => .error "exec-ocl: type exceeded parser fuel"
  | fuel + 1, toks =>
    match toks with
    | .ident "trace" :: rest => parseType fuel rest
    | .sym "&" :: .ident "out" :: rest => do
      let (inner, rest) ← parseType fuel rest
      .ok (.ref "out" inner, rest)
    | .sym "&" :: .ident "mut" :: rest => do
      let (inner, rest) ← parseType fuel rest
      .ok (.ref "mut" inner, rest)
    | .sym "&" :: rest => do
      let (inner, rest) ← parseType fuel rest
      .ok (.ref "ref" inner, rest)
    | .sym "[" :: rest | .lbrackNl :: rest => do
      let (elem, rest) ← parseType fuel rest
      match rest with
      | .sym ";" :: rest => do
        let (n, rest) ← parseNat rest
        let ((), rest) ← expectSym "]" rest
        .ok (.array elem n, rest)
      | .sym "]" :: rest => .ok (.slice elem, rest)
      | _ => .error "exec-ocl: expected `;` or `]` in array/slice type"
    | .ident nm :: rest => .ok (.prim nm, rest)
    | _ => .error "exec-ocl: expected type"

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
    | 0 => .error "exec-ocl: expression exceeded parser fuel"
    | fuel + 1 => do
      let (lhs, rest) ← parseUnary fuel toks
      parseBinRest fuel minPrec lhs rest

  def parseBinRest (fuel : Nat) (minPrec : Nat) (lhs : OExpr) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-ocl: expression exceeded parser fuel"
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
    | 0 => .error "exec-ocl: expression exceeded parser fuel"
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
    | 0 => .error "exec-ocl: expression exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym "." :: .ident fld :: rest => parsePostfix fuel (.field e fld) rest
      | .sym "[" :: rest => do
        let (first, rest) ← parseExpr fuel 0 rest
        match rest with
        | .sym ".." :: rest => do
          let (hi, rest) ← parseExpr fuel 0 rest
          let ((), rest) ← expectSym "]" rest
          parsePostfix fuel (.slice e first hi) rest
        | .sym "]" :: rest => parsePostfix fuel (.index e first) rest
        | _ => .error "exec-ocl: expected `]` or `..` in index/slice"
      | .ident "with" :: .sym "[" :: rest => do
        let (puts, rest) ← parseWithItems fuel rest
        parsePostfix fuel (.withx e puts) rest
      | _ => .ok (e, toks)

  def parseWithItems (fuel : Nat) (toks : List Tok) : Except String (List OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-ocl: `with` exceeded parser fuel"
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
      | _ => .error "exec-ocl: expected `,` or `]` in `with`"

  def parseArgs (fuel : Nat) (toks : List Tok) : Except String (List OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-ocl: args exceeded parser fuel"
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
        | _ => .error "exec-ocl: expected `,` or `)` in argument list"

  def parseListItems (fuel : Nat) (first : OExpr) (toks : List Tok) : Except String (List OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-ocl: list exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .sym "]" :: rest => .ok ([first], rest)
      | .sym "," :: .sym "]" :: rest => .ok ([first], rest)
      | .sym "," :: rest => do
        let (nxt, rest) ← parseExpr fuel 0 rest
        let (more, rest') ← parseListItems fuel nxt rest
        .ok (first :: more, rest')
      | _ => .error "exec-ocl: expected `,` or `]` in list literal"

  def parseAtom (fuel : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-ocl: atom exceeded parser fuel"
    | fuel + 1 =>
      match toks with
      | .num n :: rest => .ok (.num n, rest)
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
      | .sym "(" :: rest => do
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
      | t :: _ => .error s!"exec-ocl: unexpected token `{repr t}` in expression"
      | [] => .error "exec-ocl: unexpected end of file in expression"

  def parseBlockBody (fuel : Nat) (toks : List Tok) : Except String (OExpr × List Tok) :=
    match fuel with
    | 0 => .error "exec-ocl: block exceeded parser fuel"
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
    | 0 => .error "exec-ocl: block exceeded parser fuel"
    | fuel + 1 => do
      let ((), rest) ← expectSym "{" toks
      let (e, rest) ← parseBlockBody fuel rest
      let ((), rest) ← expectSym "}" rest
      .ok (e, rest)
end

def parseParams : Nat → P (List (String × OType))
  | 0, _ => .error "exec-ocl: params exceeded fuel"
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
      | _ => .error "exec-ocl: expected `,` or `)` in parameter list"

def skipSpecClauses : Nat → P Unit
  | 0, _ => .error "exec-ocl: spec clauses exceeded fuel"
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
  let ((), rest) ← expectSym "->" rest
  let (retTy, rest) ← parseType fuel rest
  let ((), rest) ← skipSpecClauses fuel rest
  let (body, rest) ← parseBlock fuel rest
  .ok (⟨name, params, retTy, body⟩, rest)

def parseIdList : Nat → P (List String)
  | 0, _ => .error "exec-ocl: ident list exceeded fuel"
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
      | _ => .error "exec-ocl: expected `,` or `)` in needs list"

def parseExecClauses : Nat → Option Nat → Option OExpr → Option Nat → List String → P OExecDecl
  | 0, _, _, _, _, _ => .error "exec-ocl: executable clauses exceeded fuel"
  | fuel + 1, maxIn, outE, stk, needs, toks =>
    match toks with
    | .sym "}" :: rest =>
      match outE, stk with
      | some oe, some s =>
        if s % 16 != 0 then .error "exec-ocl: executable `stack(...)` must be a multiple of 16"
        else .ok (⟨maxIn, oe, s, needs⟩, rest)
      | none, _ => .error "exec-ocl: `executable` block missing `ensures stdout == ...`"
      | _, none => .error "exec-ocl: `executable` block missing `stack(...)`"
    | .ident "requires" :: .ident "stdin" :: .sym "." :: .ident "len" :: .sym "<=" :: rest => do
      let (n, rest) ← parseNat rest
      if maxIn.isSome then .error "exec-ocl: duplicate `requires stdin.len` clause"
      else parseExecClauses fuel (some n) outE stk needs rest
    | .ident "requires" :: .ident "stdin" :: .sym "." :: .ident "len" :: .sym "<" :: rest => do
      let (n, rest) ← parseNat rest
      if n == 0 then .error "exec-ocl: `stdin.len < 0` is unsatisfiable"
      else if maxIn.isSome then .error "exec-ocl: duplicate `requires stdin.len` clause"
      else parseExecClauses fuel (some (n - 1)) outE stk needs rest
    | .ident "ensures" :: .ident "stdout" :: .sym "==" :: rest => do
      let (e, rest) ← parseExpr fuel 0 rest
      if outE.isSome then .error "exec-ocl: duplicate `ensures stdout == ...` clause"
      else parseExecClauses fuel maxIn (some e) stk needs rest
    | .ident "stack" :: .sym "(" :: rest => do
      let (n, rest) ← parseNat rest
      let ((), rest) ← expectSym ")" rest
      if stk.isSome then .error "exec-ocl: duplicate `stack(...)` clause"
      else parseExecClauses fuel maxIn outE (some n) needs rest
    | .ident "needs" :: .sym "(" :: rest => do
      let (ws, rest) ← parseIdList fuel rest
      parseExecClauses fuel maxIn outE stk (needs ++ ws) rest
    | t :: _ => .error s!"exec-ocl: unexpected token `{repr t}` in `executable` block"
    | [] => .error "exec-ocl: unterminated `executable` block"

def parseFileLoop : Nat → List Tok → List OSpecFn → Option OExecDecl → Except String (List OSpecFn × OExecDecl)
  | 0, _, _, _ => .error "exec-ocl: file exceeded parser fuel"
  | _ + 1, [], fns, some ex => .ok (fns.reverse, ex)
  | _ + 1, [], _, none => .error "exec-ocl: missing `executable { ... }` block"
  | fuel + 1, toks, fns, exOpt =>
    match toks with
    | .ident "spec" :: _ => do
      let (sf, rest) ← parseSpecFn fuel toks
      parseFileLoop fuel rest (sf :: fns) exOpt
    | .ident "executable" :: rest => do
      if exOpt.isSome then .error "exec-ocl: duplicate `executable` block"
      else
        let ((), rest) ← expectSym "{" rest
        let (ex, rest) ← parseExecClauses fuel none none none [] rest
        parseFileLoop fuel rest fns (some ex)
    | t :: _ => .error s!"exec-ocl: unexpected top-level token `{repr t}`"
    | [] => .error "exec-ocl: unexpected end of file"

/-! ## Lowering Surface AST to `Ode.Def` and `Ode.ExecSpec` -/

mutual
  def exprCallsAny (names : List String) : OExpr → Bool
    | .num _ | .bool _ | .ident _ => false
    | .un _ e | .field e _ => exprCallsAny names e
    | .bin _ a b | .index a b => exprCallsAny names a || exprCallsAny names b
    | .slice e lo hi | .comp e _ lo hi | .ifx e lo hi => exprCallsAny names e || exprCallsAny names lo || exprCallsAny names hi
    | .letx _ _ rhs body => exprCallsAny names rhs || exprCallsAny names body
    | .list es => exprsCallAny names es
    | .withx a puts => exprCallsAny names a || exprsCallAny names puts
    | .call f args => names.contains f || exprsCallAny names args
  def exprsCallAny (names : List String) : List OExpr → Bool
    | [] => false
    | e :: es => exprCallsAny names e || exprsCallAny names es
end

mutual
  def exprHasRotR : OExpr → Bool
    | .bin ">>>" _ _ => true
    | .num _ | .bool _ | .ident _ => false
    | .un _ e | .field e _ => exprHasRotR e
    | .bin _ a b | .index a b => exprHasRotR a || exprHasRotR b
    | .slice e lo hi | .comp e _ lo hi | .ifx e lo hi => exprHasRotR e || exprHasRotR lo || exprHasRotR hi
    | .letx _ _ rhs body => exprHasRotR rhs || exprHasRotR body
    | .list es | .call _ es => exprsHaveRotR es
    | .withx a puts => exprHasRotR a || exprsHaveRotR puts
  def exprsHaveRotR : List OExpr → Bool
    | [] => false
    | e :: es => exprHasRotR e || exprsHaveRotR es
end

def computeWordModeFns (fns : List OSpecFn) : List String :=
  -- Built-in `words(bytes)` produces word values even with no word parameters (matches `ode2_ocl.py`).
  let seed := if fns.any (fun sf => sf.name == "words") then [] else ["words"]
  let init := seed ++ fns.filterMap fun sf =>
    if sf.retTy.isWordArray && sf.params.any (fun p => match p.2 with | .ref _ inner => inner.isWordArray | _ => false) then
      some sf.name
    else if sf.retTy == .prim "u32" && sf.params.any (fun p => p.2 == .prim "u32") && exprHasRotR sf.body then
      some sf.name
    else none
  let rec prop : Nat → List String → List String
    | 0, cur => cur
    | k + 1, cur =>
      let added := fns.filterMap fun sf =>
        if !cur.contains sf.name && sf.retTy.isWordArray && exprCallsAny cur sf.body then some sf.name else none
      if added.isEmpty then cur else prop k (cur ++ added)
  prop fns.length init

def mkArgs : List SExpr → SExpr
  | [] => .nil
  | e :: es => .cons e (mkArgs es)

mutual
def lowerExpr (fnParamTys : List (String × List OType)) (wmFns : List String)
    (envTys : List (String × OType)) (wbits : Nat) (wm : Bool) (expr : OExpr) : Except String SExpr :=
  match expr with
  | .num n => .ok (if wm then .call "word" (.cons (.num n) .nil) else .num n)
  | .bool b => .ok (.num (if b then 1 else 0))
  | .ident s => .ok (.name s)
  | .un op e => do
    let sub ← lowerExpr fnParamTys wmFns envTys wbits wm e
    if op == "-" then .ok (.bin "-" (.num 0) sub)
    else if op == "~" then .ok (.bin "^" (.num ((2 ^ wbits : Nat) - 1)) sub)
    else .error s!"exec-ocl: unsupported unary op `{op}`"
  | .bin op a b =>
    if wm && !(op == "==" || op == "!=" || op == "<" || op == "<=" || op == ">" || op == ">=" || op == "&&" || op == "||" || op == "/" || op == "%") then do
      let la ← lowerExpr fnParamTys wmFns envTys 32 true a
      let rwm := !(op == ">>>" || op == "<<<" || op == "<<" || op == ">>")
      let rb ← lowerExpr fnParamTys wmFns envTys (if rwm then 32 else 64) rwm b
      let wop := if op == "+%" then "+" else if op == "-%" then "-" else op
      .ok (.bin wop la rb)
    else do
      let la ← lowerExpr fnParamTys wmFns envTys wbits false a
      let rb ← lowerExpr fnParamTys wmFns envTys wbits false b
      let m : Int := (2 ^ wbits : Nat)
      if op == "+%" then .ok (.bin "%" (.bin "+" la rb) (.num m))
      else if op == "-%" then .ok (.bin "%" (.bin "-" (.bin "+" la (.num m)) rb) (.num m))
      else if op == "*%" then
        if wbits == 64 then .ok (.bin "*%" la rb) else .ok (.bin "%" (.bin "*" la rb) (.num m))
      else if op == ">>" then
        match b with
        | .num k => if k ≤ 64 then .ok (.bin "/" la (.num (2 ^ k : Nat))) else .ok (.bin ">>" la rb)
        | _ => .ok (.bin ">>" la rb)
      else if op == "<<" then
        match b with
        | .num k => if k ≤ 64 then .ok (.bin "*" la (.num (2 ^ k : Nat))) else .ok (.bin "<<" la rb)
        | _ => .ok (.bin "<<" la rb)
      else if op == "&&" then .ok (.ifx la rb (.bin "==" (.num 0) (.num 1)))
      else if op == "||" then .ok (.ifx la (.bin "==" (.num 0) (.num 0)) rb)
      else .ok (.bin op la rb)
  | .field (.ident nm) fld =>
    if fld == "len" then
      match envTys.lookup nm with
      | some (.array _ n) | some (.ref _ (.array _ n)) => .ok (.num n)
      | _ => .ok (.call "len" (.cons (.name nm) .nil))
    else .ok (.field (.name nm) fld)
  | .field e fld =>
    if fld == "len" then do
      let le ← lowerExpr fnParamTys wmFns envTys wbits false e
      .ok (.call "len" (.cons le .nil))
    else do
      let le ← lowerExpr fnParamTys wmFns envTys wbits wm e
      .ok (.field le fld)
  | .index e i => do
    let le ← lowerExpr fnParamTys wmFns envTys wbits wm e
    let li ← lowerExpr fnParamTys wmFns envTys 64 false i
    .ok (.index le li)
  | .slice e lo hi => do
    let le ← lowerExpr fnParamTys wmFns envTys wbits wm e
    let llo ← lowerExpr fnParamTys wmFns envTys 64 false lo
    let lhi ← lowerExpr fnParamTys wmFns envTys 64 false hi
    .ok (.slice le llo lhi)
  | .call nm args =>
    if nm == "u8" then
      match args with
      | [a0] => do let x ← lowerExpr fnParamTys wmFns envTys wbits false a0; .ok (.bin "%" x (.num 256))
      | _ => .error "exec-ocl: `u8` expects 1 argument"
    else if nm == "u16" then
      match args with
      | [a0] => do let x ← lowerExpr fnParamTys wmFns envTys wbits false a0; .ok (.bin "%" x (.num 65536))
      | _ => .error "exec-ocl: `u16` expects 1 argument"
    else if nm == "u32" then
      match args with
      | [a0] => do
        let x ← lowerExpr fnParamTys wmFns envTys wbits false a0
        if wm then .ok (.call "word" (.cons x .nil))
        else .ok (.bin "%" x (.num (2 ^ 32 : Nat)))
      | _ => .error "exec-ocl: `u32` expects 1 argument"
    else if nm == "u64" then
      match args with
      | [a0] => lowerExpr fnParamTys wmFns envTys wbits false a0
      | _ => .error "exec-ocl: `u64` expects 1 argument"
    else if nm == "select" then
      match args with
      | [c, t, e] => do
        let lc ← lowerExpr fnParamTys wmFns envTys 64 false c
        let lt ← lowerExpr fnParamTys wmFns envTys wbits wm t
        let le ← lowerExpr fnParamTys wmFns envTys wbits wm e
        .ok (.ifx lc lt le)
      | _ => .error "exec-ocl: `select` expects 3 arguments"
    else if nm == "lo" || nm == "hi" || nm == "counter" || nm == "words" then
      match args with
      | [a0] => do let x ← lowerExpr fnParamTys wmFns envTys 64 false a0; .ok (.call nm (.cons x .nil))
      | _ => .error s!"exec-ocl: `{nm}` expects 1 argument"
    else if nm == "bytes_of" then
      match args with
      | [a0] => do let x ← lowerExpr fnParamTys wmFns envTys 32 true a0; .ok (.call "bytes_of" (.cons x .nil))
      | _ => .error "exec-ocl: `bytes_of` expects 1 argument"
    else if nm == "le_bytes" then
      match args with
      | [w, xs] => do
        let lw ← lowerExpr fnParamTys wmFns envTys 64 false w
        let lxs ← lowerExpr fnParamTys wmFns envTys wbits false xs
        .ok (.call "le_bytes" (.cons lw (.cons lxs .nil)))
      | _ => .error "exec-ocl: `le_bytes` expects 2 arguments"
    else do
      let las ← match fnParamTys.lookup nm with
        | some ptys =>
          if ptys.length == args.length then
            lowerArgsTyped fnParamTys wmFns envTys (wmFns.contains nm) args ptys
          else lowerExprList fnParamTys wmFns envTys wbits wm args
        | none => lowerExprList fnParamTys wmFns envTys wbits wm args
      .ok (.call nm (mkArgs las))
  | .list es => do
    let les ← lowerExprList fnParamTys wmFns envTys wbits wm es
    .ok (.list (mkArgs les))
  | .withx base puts => do
    let lb ← lowerExpr fnParamTys wmFns envTys wbits wm base
    let lp ← lowerExprList fnParamTys wmFns envTys 64 false puts
    .ok (.withx lb (mkArgs lp))
  | .comp body v lo hi => do
    let lb ← lowerExpr fnParamTys wmFns ((v, .prim "u64") :: envTys) wbits wm body
    let llo ← lowerExpr fnParamTys wmFns envTys 64 false lo
    let lhi ← lowerExpr fnParamTys wmFns envTys 64 false hi
    .ok (.each lb v llo lhi)
  | .ifx c t e => do
    let lc ← lowerExpr fnParamTys wmFns envTys 64 false c
    let lt ← lowerExpr fnParamTys wmFns envTys wbits wm t
    let le ← lowerExpr fnParamTys wmFns envTys wbits wm e
    .ok (.ifx lc lt le)
  | .letx v tyOpt rhs body => do
    let ew := match tyOpt with | some ty => ty.widthBits | none => wbits
    let rwm := match tyOpt with | some ty => wm && ty.isWordParam | none => wm
    let lr ← lowerExpr fnParamTys wmFns envTys ew rwm rhs
    let env' := match tyOpt with | some ty => (v, ty) :: envTys | none => envTys
    let lb ← lowerExpr fnParamTys wmFns env' wbits wm body
    .ok (.letx v lr lb)
termination_by sizeOf expr

def lowerExprList (fnParamTys : List (String × List OType)) (wmFns : List String)
    (envTys : List (String × OType)) (wbits : Nat) (wm : Bool) (es : List OExpr) : Except String (List SExpr) :=
  match es with
  | [] => .ok []
  | e :: rest => do
    let le ← lowerExpr fnParamTys wmFns envTys wbits wm e
    let les ← lowerExprList fnParamTys wmFns envTys wbits wm rest
    .ok (le :: les)
termination_by sizeOf es

def lowerArgsTyped (fnParamTys : List (String × List OType)) (wmFns : List String)
    (envTys : List (String × OType)) (cwm : Bool) (args : List OExpr) (ptys : List OType) : Except String (List SExpr) :=
  match args, ptys with
  | [], _ => .ok []
  | _, [] => .ok []
  | a :: rest, pty :: ptys' => do
    let awm := cwm && pty.isWordParam
    let la ← lowerExpr fnParamTys wmFns envTys (if awm then 32 else 64) awm a
    let las ← lowerArgsTyped fnParamTys wmFns envTys cwm rest ptys'
    .ok (la :: las)
termination_by sizeOf args
end

def lowerSpecFn (fnParamTys : List (String × List OType)) (wmFns : List String) (sf : OSpecFn) : Except String Def := do
  let wm := wmFns.contains sf.name
  let eb := sf.retTy.elemBytes
  let wbits := match sf.retTy with | .array _ _ => if eb > 1 then eb * 8 else sf.retTy.widthBits | _ => sf.retTy.widthBits
  let body ← lowerExpr fnParamTys wmFns sf.params wbits wm sf.body
  let body := match sf.retTy with
    | .array _ _ =>
      if !wm && eb > 1 then
        match body with
        | .call "le_bytes" _ => body
        | _ => .call "le_bytes" (.cons (.num eb) (.cons body .nil))
      else body
    | _ => body
  .ok { name := sf.name, params := sf.params.map Prod.fst, body := body }

/-- Parse canonical Ode 2.0 executable `.acc` UTF-8 text directly into `(List Def × ExecSpec)`. -/
def parseExecOclText (arm64 : Bool) (text : String) : Except String (List Def × ExecSpec) := do
  let toks ← tokenize text
  let (sfns, ex) ← parseFileLoop (toks.length * 8 + 64) toks [] none
  let fnParamTys := sfns.map fun sf => (sf.name, sf.params.map Prod.snd)
  let wmFns := computeWordModeFns sfns
  let defs ← sfns.mapM (lowerSpecFn fnParamTys wmFns)
  let outE ← lowerExpr fnParamTys wmFns [("stdin", .slice (.prim "u8"))] 64 false ex.outExpr
  .ok (defs, { arm64 := arm64, stack := ex.stack, maxStdin := ex.maxStdin, outExpr := outE, needs := ex.needs })

/-- Parse raw UTF-8 canonical `.acc` bytes directly into `(List Def × ExecSpec)`. -/
def parseExecOcl (arm64 : Bool) (bytes : ByteArray) : Except String (List Def × ExecSpec) :=
  match String.fromUTF8? bytes with
  | none => .error "exec-ocl: contract bytes are not valid UTF-8"
  | some text => parseExecOclText arm64 text

end ExecRead

end Ode
