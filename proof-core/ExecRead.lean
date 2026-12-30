import AccordRead
/-!
# The contract of a program, read from its own text

`parseExec` reads the canonical text of the contract Carol chose, definitions (`AccordRead.lean`) and then one
`executable { [requires stdin.len <= N] ensures stdout == E stack(M) [needs(F, ...)] }`, into the definitions and the `ExecSpec` that
`verifyExec` is asked about.
-/
namespace Ode

namespace ExecRead

open AccordRead

structure OExecDecl where
  maxStdin : Option Nat
  outExpr : OExpr
  stack : Nat
  needs : List String
  deriving Repr, Inhabited

def parseExecClauses : Nat → Option Nat → Option OExpr → Option Nat → List String → P OExecDecl
  | 0, _, _, _, _, _ => .error "contract: executable clauses exceeded fuel"
  | fuel + 1, maxIn, outE, stk, needs, toks =>
    match toks with
    | .sym "}" :: rest =>
      match outE, stk with
      | some oe, some s =>
        if s % 16 != 0 || s ≥ 2 ^ 63 then .error "contract: executable `stack(...)` must be a multiple of 16, below 2^63"
        else .ok (⟨maxIn, oe, s, needs⟩, rest)
      | none, _ => .error "contract: `executable` block missing `ensures stdout == ...`"
      | _, none => .error "contract: `executable` block missing `stack(...)`"
    | .ident "requires" :: .ident "stdin" :: .sym "." :: .ident "len" :: .sym "<=" :: rest => do
      let (n, rest) ← parseNat rest
      if maxIn.isSome then .error "contract: duplicate `requires stdin.len` clause"
      else parseExecClauses fuel (some n) outE stk needs rest
    | .ident "requires" :: .ident "stdin" :: .sym "." :: .ident "len" :: .sym "<" :: rest => do
      let (n, rest) ← parseNat rest
      if n == 0 then .error "contract: `stdin.len < 0` is unsatisfiable"
      else if maxIn.isSome then .error "contract: duplicate `requires stdin.len` clause"
      else parseExecClauses fuel (some (n - 1)) outE stk needs rest
    | .ident "ensures" :: .ident "stdout" :: .sym "==" :: rest => do
      let (e, rest) ← AccordRead.parseExpr fuel 0 rest
      if outE.isSome then .error "contract: duplicate `ensures stdout == ...` clause"
      else parseExecClauses fuel maxIn (some e) stk needs rest
    | .ident "stack" :: .sym "(" :: rest => do
      let (n, rest) ← parseNat rest
      let ((), rest) ← expectSym ")" rest
      if stk.isSome then .error "contract: duplicate `stack(...)` clause"
      else parseExecClauses fuel maxIn outE (some n) needs rest
    | .ident "needs" :: .sym "(" :: rest => do
      let (ws, rest) ← parseIdList fuel rest
      parseExecClauses fuel maxIn outE stk (needs ++ ws) rest
    | t :: _ => .error s!"contract: unexpected token `{t.text}` in `executable` block"
    | [] => .error "contract: unterminated `executable` block"

def parseFile (toks : List Tok) : Except String (List OSpecFn × OExecDecl) := do
  let fuel := toks.length * 8 + 64
  let (fns, rest) ← parseDefs fuel toks []
  match rest with
  | .ident "executable" :: .sym "{" :: rest =>
    let (ex, rest) ← parseExecClauses fuel none none none [] rest
    if !rest.isEmpty then throw "contract: text after the `executable` block"
    return (fns, ex)
  | t :: _ => throw s!"contract: unexpected top-level token `{t.text}`"
  | [] => throw "contract: missing `executable { ... }` block"

/-- Parse canonical Ode 2.0 executable `.acc` UTF-8 text directly into `(List Def × ExecSpec)`. -/
def parseExecText (arm64 : Bool) (text : String) : Except String (List Def × ExecSpec) := do
  let toks ← tokenize text
  let (sfns, ex) ← parseFile toks
  let ds := defTypes sfns
  let defs ← sfns.mapM (lowerSpecFn ds)
  let stdin : Scope := [("stdin", .arr (.int 8) none)]
  let outE ← lower ds stdin (some (.arr (.int 8) none)) ex.outExpr
  if !closedDefs defs outE then throw "contract: it uses a definition that is not in it"
  .ok (defs, { arm64 := arm64, stack := ex.stack, maxStdin := ex.maxStdin, outExpr := outE, needs := ex.needs })

/-- Parse raw UTF-8 canonical `.acc` bytes directly into `(List Def × ExecSpec)`. -/
def parseExec (arm64 : Bool) (bytes : ByteArray) : Except String (List Def × ExecSpec) :=
  match String.fromUTF8? bytes with
  | none => .error "contract: its bytes are not UTF-8"
  | some text => parseExecText arm64 text

end ExecRead

end Ode
