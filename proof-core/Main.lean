import Reader
import ExecReader
import FnReader
import Assumed
/-!
The verifier as a program.

`odeverify --function TABLE CHOSEN.acc NAME STATEMENT PROOF [ASSUMED.acc …]` reads the contract of the function NAME from
the text that was chosen. NAME is the last function of STATEMENT, which gives its instructions and no line of its
contract; the lines of its private helpers' contracts are as below. `shown` then means what
`SoundFn.verifyFunctionBytes_sound` says.

A function may call others that are not in the statement, and are assumed to keep a contract. Each of those contracts is
read from its text, in the order of the `assume` lines. Then the answer is not `shown` but `requires NAME …`, with the
names of those functions: whatever has to be shown is, in every program in which they keep their contracts
(`SoundFn.verifyAssuming_sound`).

`odeverify TABLE STATEMENT PROOF [ASSUMED.acc …]` takes every other contract as lines. It is for whoever writes a program
and has no chosen text yet, or asks about a private helper.

TABLE is `../core/x86.tab`. STATEMENT says what is to be shown, and is made by the one who asks
(statement.py makes it from files' bytes and a specification's text). A line a thing:

    piece ALIGN BYTES         the read-only data of an object file: the boundary it lies on, and its bytes
                              (two hexadecimal digits each). The files are numbered in this order, from 0.
    assume NAME [OURS …]      the function NAME is not here, and is assumed to keep the contract in the next of the
                              texts, whose definitions have these names here, in their order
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
It answers `shown` (every function of the statement meets its contract), or `requires NAME …` (the same, on that
condition), or what it needs or why it refuses and, on a last line `in NAME`, of which function; it ends with 0 only for
the first two.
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

/-- What is said when every function meets its contract: if these keep theirs, where there are any. -/
def answer (assumed : List String) : String :=
  if assumed.isEmpty then "shown" else "requires " ++ " ".intercalate assumed

def usage : IO Unit :=
  IO.println "odeverify --function TABLE CHOSEN_ACC NAME STATEMENT PROOF [ASSUMED_ACC ...]\nodeverify TABLE STATEMENT PROOF [ASSUMED_ACC ...]\nodeverify --exec TABLE EXPECTED_ACC EMBEDDED_ACC STATEMENT PROOF [ASSUMED_ACC ...]\nodeverify --read ACC"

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
  | "--function" :: tablePath :: chosen :: name :: statement :: proof :: texts =>
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    match FnReader.verifyAssuming table (← IO.FS.readBinFile chosen) name (← IO.FS.readBinFile statement) (← IO.FS.readBinFile proof)
        (← texts.mapM fun (t : String) => IO.FS.readBinFile t) with
    | .ok a => IO.println (answer (a.assumed.map Prod.fst)); return 0
    | .error why => IO.println why; return 1
  | "--exec" :: tablePath :: expected :: embedded :: statement :: proof :: texts =>
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    let chosen ← IO.FS.readBinFile expected
    if chosen != (← IO.FS.readBinFile embedded) then
      IO.println "refused: embedded `.accord` bytes do not match Carol's chosen contract"; return 1
    match ExecReader.verifyProgram table chosen (← IO.FS.readBinFile statement) (← IO.FS.readBinFile proof)
        (← texts.mapM fun (t : String) => IO.FS.readBinFile t) with
    | .ok a => IO.println (answer (a.assumed.map Prod.fst)); return 0
    | .error why => IO.println why; return 1
  | tablePath :: statementPath :: proofPath :: texts =>
    if tablePath.startsWith "-" then usage; return 2
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    match ← Job.readPair table statementPath proofPath with
    | .error e => IO.println e; return 2
    | .ok job =>
      if let .error e := job.checkSections none then IO.println e; return 1
      match Assumed.contracts table job.defs job.assumed (← texts.mapM fun (t : String) => IO.FS.readBinFile t) with
      | .error e => IO.println e; return 1
      | .ok known =>
        match verdictFrom job.pieces job.defs known job.fns with
        | none => IO.println (answer (known.map Prod.fst)); return 0
        | some why => IO.println why; return 1
  | _ => usage; return 2
