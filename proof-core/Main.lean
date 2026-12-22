import Reader
import ExecReader
import FnReader
/-!
The verifier as a program.

`odeverify --function TABLE CHOSEN.acc NAME STATEMENT PROOF` reads the contract of the function NAME from the text that
was chosen. NAME is the last function of STATEMENT, which gives its instructions and no line of its contract; the lines
of its private helpers' contracts are as below. `shown` then means what `SoundFn.verifyFunctionBytes_sound` says.

`odeverify TABLE STATEMENT PROOF` takes every contract as lines. It is for whoever writes a program and has no chosen
text yet, or asks about a private helper.

TABLE is `../core/x86.tab`. STATEMENT says what is to be shown, and is made by the one who asks
(statement.py makes it from files' bytes and a specification's text). A line a thing:

    piece ALIGN BYTES         the read-only data of an object file: the boundary it lies on, and its bytes
                              (two hexadecimal digits each). The files are numbered in this order, from 0.
    fn NAME                   a function, then its instructions and its contract:
    data K                    the function is of the object file whose read-only data has the number K (where
                              it takes an address there; before its instructions)
    i START END [needs=WORD] ROW…
                              an instruction, as the reader of code writes it (with the encoding way's
                              processor feature word, if any)
    arg NAME number           the contract's arguments, in order
    arg NAME bytes LEN        (the address of LEN bytes to read, LEN another argument)
    arg NAME out N            (the address of N bytes to write, which the function does not read)
    arg NAME fixed N          (the address of N bytes to read)
    arg NAME inout N          (the address of N bytes to read and to write)
    below NAME N              the caller sees to it that the number NAME is below N
    atleast NAME N            the caller sees to it that the number NAME is no less than N
    needs WHAT                what the processor must have
    returns EXPRESSION        the number returned
    result NAME               or: the number returned is called NAME in the `ensures` lines
    ensures NAME LO HI LIST   at the return the bytes LO to HI of the run NAME are the things of LIST
    ensuresw NAME EXPRESSION  at the return the whole run NAME is the bytes the expression gives
    ensuresw NAME FIRST COUNT EXPRESSION      or: COUNT bytes of the run NAME, from byte FIRST on, are those bytes
    stack N
    fndecreases NAME          a numeric argument that must strictly decrease on a direct self-call
    def NAME PARAMETER… = EXPRESSION      a definition of the specification (for every function)

Each function called must stand earlier in the statement, except for a direct self-call with a proved
decrease. The verifier uses the contract of the function called, not its instructions, at a call.

STATEMENT and PROOF use UTF-8, ASCII spaces and LF or CRLF. EOF can end the last record.
PROOF is the maker's, and may be anything: no line of it adds to what is to be shown, and a line of the
statement's kinds in it is refused.

    for NAME                  once per function of the statement, even if no proof items follow
    place PC                  a place, then what holds there
    name NAME REGISTER
    keep REGISTER…
    fact EXPRESSION
    decreases EXPRESSION
    d CONST [COL:COEF …]      define the next 0-based row ID in this function's row dictionary (columns
                              in strictly increasing decimal order < 65536, coefficients nonzero). The sum of
                              the constant and each coefficient times the variable at COL must be at least 0.
    t NAME [N]                a word that a rule of the verifier reads where it has come to (`live`, `lt`,
                              `open 2`, …): the lines stand in the order in which the verifier comes to them
    k ID                      before a call or an `ensures` of a run of words, prove row ID from the facts
                              and then keep it too. `t next` ends the rows of that point.
    t split                   followed by `k ID`: show the return under row ID and under its negation
    q ID… [| I A J B D …]     one atomic arithmetic refutation: one or more premise row IDs, then optional
                              5-tuple decimal steps after `|` (omitting `|` sums the premises with unit
                              weights). Each premise must occur in the context; step indices are local to q.

An EXPRESSION is written with brackets: (num 1) (name x) (bin + A B) (ifx C A B) (index A I) (call f A…)
(list A…).
It answers `shown` (every function of the statement meets its contract), or what it needs or why it
refuses and, on a last line `in NAME`, of which function; it ends with 0 only for `shown`.
Reading this text is not covered by any theorem.

`odeverify --read ACC` prints what the verifier makes of a contract: each definition, and what the program writes, or
what is asked of the function and promised, in lines like those above.
-/
open Ode Ode.Arithmetic

partial def shown : SExpr → String
  | .num n => s!"(num {n})"
  | .name x => s!"(name {x})"
  | .bin op a b => s!"(bin {op} {shown a} {shown b})"
  | .ifx c a b => s!"(ifx {shown c} {shown a} {shown b})"
  | .index a i => s!"(index {shown a} {shown i})"
  | .slice a lo hi => s!"(slice {shown a} {shown lo} {shown hi})"
  | .each e x a b => s!"(each {shown e} {x} {shown a} {shown b})"
  | .letx x e rest => s!"(let {x} {shown e} {shown rest})"
  | .call f args => s!"(call {f}{items args})"
  | .list args => s!"(list{items args})"
  | .withx a puts => s!"(with {shown a}{items puts})"
  | .field e x => s!"(field {shown e} {x})"
  | e => s!"(other {repr e})"
where items : SExpr → String
  | .cons a rest => " " ++ shown a ++ items rest
  | _ => ""

/-- The contract of a function, in the lines that say the same in a statement. -/
def linesOf (c : Contract) : List String :=
  let line (ws : List String) := " ".intercalate ws
  let n := fun (k : Nat) => toString k
  (c.args.map fun (x, k) => line (["arg", x] ++ match k with
    | .number => ["number"] | .bytes len => ["bytes", len] | .bytesConst k => ["bytes", n k]
    | .out k => ["out", n k] | .fixed k => ["fixed", n k] | .inout k => ["inout", n k])) ++
  c.needs.map (fun w => line ["needs", w]) ++
  c.bounds.map (fun (x, k) => line ["below", x, n k]) ++ c.atLeast.map (fun (x, k) => line ["atleast", x, n k]) ++
  c.preLines.map (fun (k, ts) => line (["linpre", toString k] ++ ts.flatMap fun (x, a) => [x, toString a])) ++
  c.decreases.toList.map (fun x => line ["fndecreases", x]) ++
  c.aligns.map (fun (x, k) => line ["align", x, n k]) ++ c.disjoint.map (fun (x, y, k) => line ["disjoint", x, y, n k]) ++
  c.hidden.map (fun x => line ["hidden", x]) ++ c.traceExprs.map (fun e => line ["traceexpr", shown e]) ++
  c.resultHidden.toList.map (fun xs => line ("resultdep" :: xs)) ++ c.result.toList.map (fun x => line ["result", x]) ++
  c.returns.toList.map (fun e => line ["returns", shown e]) ++
  c.retRange.hi.toList.map (fun k => line ["retbelow", n k]) ++ (if c.retRange.lo == 0 then [] else [line ["retfrom", n c.retRange.lo]]) ++
  c.outBounds.map (fun (x, a, b, k) => line ["outbelow", x, n a, n b, n k]) ++
  c.regBounds.map (fun (x, a, b, k) => line ["rbelow", x, n a, n b, n k]) ++
  c.postFacts.map (fun e => line ["postfact", shown e]) ++
  c.ensures.map (fun e => line ["ensures", e.run, shown e.lo, shown e.hi, shown e.value]) ++
  c.ensuresW.map (fun e => line (["ensuresw", e.run] ++ (match e.part with | some (a, m) => [n a, n m] | none => []) ++ [shown e.value])) ++
  [line ["stack", n c.stack]] ++
  c.stackBits.toList.map (fun b => line [if b.linear then "stacklin" else "stackbits", n b.step, b.arg, n b.sub, n b.div])

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--read", acc] =>
    let bytes ← IO.FS.readBinFile acc
    let executable := ("\n" ++ (String.fromUTF8? bytes).getD "").splitOn "\nexecutable {" |>.length
    let read : Except String (List Def × List String) := do
      if executable > 1 then let (defs, spec) ← ExecRead.parseExecOcl false bytes; return (defs, [s!"stdout {shown spec.outExpr}"])
      let (defs, c) ← FnRead.readFunction false bytes; return (defs, linesOf c)
    match read with
    | .error e => IO.println s!"refused: {e}"; return 1
    | .ok (defs, lines) =>
      for l in lines do IO.println l
      for d in defs do IO.println s!"def {String.intercalate " " (d.name :: d.params)} = {shown d.body}"
      return 0
  | [tablePath, statementPath, proofPath] =>
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    match ← Job.readPair table statementPath proofPath with
    | .error e => IO.println e; return 2
    | .ok job =>
      if let .error e := job.checkSections none then IO.println e; return 1
      match verdictAll job.pieces job.defs job.fns with
      | none => IO.println "shown"; return 0
      | some why => IO.println why; return 1
  | ["--function", tablePath, chosen, name, statement, proof] =>
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    match FnReader.verifyFunctionBytes table (← IO.FS.readBinFile chosen) name (← IO.FS.readBinFile statement) (← IO.FS.readBinFile proof) with
    | .ok _ => IO.println "shown"; return 0
    | .error why => IO.println why; return 1
  | mode :: tablePath :: expected :: embedded :: statement :: proof :: imports =>
    unless (mode == "--exec" && imports.isEmpty) || (mode == "--runner" && !imports.isEmpty) do
      IO.println "Only --runner takes a nonempty list of required symbols."
      return 2
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    match ← Ode.ExecReader.verifyExecCli table expected embedded statement proof imports with
    | .ok () =>
      IO.println (if imports.isEmpty then "shown" else "requires " ++ String.intercalate " " imports)
      return 0
    | .error why => IO.println why; return 1
  | _ =>
    IO.println "odeverify --function TABLE CHOSEN_ACC NAME STATEMENT PROOF\nodeverify TABLE STATEMENT PROOF\nodeverify --exec TABLE EXPECTED_ACC EMBEDDED_ACC STATEMENT PROOF\nodeverify --runner TABLE EXPECTED_ACC EMBEDDED_ACC STATEMENT PROOF SYMBOL ...\nodeverify --read ACC"
    return 2
