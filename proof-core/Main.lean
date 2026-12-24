import Reader
import ExecReader
import FnReader
import Assumed
/-!
The verifier as a program.

`odeverify ID FILE [CONTRACT …]` says whether what was delivered in FILE keeps the contract that was chosen: a function in an object, or a
program. ID is the hash of the contract, 52 letters and digits, and its only name. FILE has the text. FILE may require contracts of functions that are
not in it: their texts follow, in any order, and each is found by its hash. The answer is `shown`; or `requires ID …`, with the contracts that
those functions have to keep: then what was asked is shown of every program in which they do; or `refused: …`. What the first two mean is said by
`SoundObject.verifyObject_sound`, `SoundProgram.verifyFile_sound` and `SoundProgram.program_sound`, which start from the bytes of the files.

What the instructions of a processor do is in a table, `../core/x86.tab` or `../arm64/arm64.tab`. Both are part of this program. `odeverify --table
x86-64` prints the one that it has.

The proof section of FILE has two parts. First, of each function in the order of the code, a line `fn NAME` and the lines of its
contract, but for the last function, whose contract is the one that was chosen; `assume NAME [OURS …]` for each contract that is required, and
the definitions that these use. Then the proof. All of these lines are as below. Whatever they say has to be shown, or is refused.

`odeverify --statement STATEMENT PROOF [CONTRACT …]` is for whoever writes a function, and has no file yet. STATEMENT says what is to be shown, and is made by the one who asks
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
It answers `shown` (every function of the statement meets its contract), or `requires ID …` (the same, on that
condition), or what it needs or why it refuses and, on a last line `in NAME`, of which function; it ends with 0 only for
the first two.
Reading this text is not covered by any theorem.

`odeverify --read FILE` prints what the verifier makes of a contract: each definition, and what the program writes, or
what is asked of the function and promised, in lines like those above. Of an object or a program it prints the functions and the
instructions that it finds there.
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

/-- What is said when every function meets its contract: if functions that keep these contracts are there, where any are required. -/
def answer (required : List ByteArray) : String :=
  if required.isEmpty then "shown" else "requires " ++ " ".intercalate (required.map Blake3.contractId)

def usage : IO Unit :=
  IO.println "odeverify ID FILE [CONTRACT ...]\nodeverify --statement STATEMENT PROOF [CONTRACT ...]\nodeverify --read FILE\nodeverify --table x86-64|arm64"

/-- The text of a contract is one of a program. -/
def ofProgram (text : ByteArray) : Bool := (("\n" ++ (String.fromUTF8? text).getD "").splitOn "\nexecutable {").length > 1

/-- What the instructions of the two processors do. -/
def x86Table : String := include_str "../core/x86.tab"
def arm64Table : String := include_str "../arm64/arm64.tab"
def tableFor (arm : Bool) : Except String MachineTable := readTable (if arm then arm64Table else x86Table)

/-- The verdict on a file. (Both of these refuse a file that exports something else than it seems to.) -/
def verdictOn (id : String) (file : ByteArray) (texts : List ByteArray) : Except String (List String) :=
  Except.mapError (fun why => if why.startsWith "refused: " then why else "refused: " ++ why) do
    let table ← tableFor (Object.glance file).1
    let required ← if Object.exported file == some "_start" then (ExecReader.verifyFile table id file texts).map (·.assumed)
      else (FnReader.verifyObject table id file texts).map (·.assumed)
    return [answer (required.map Prod.snd)]

/-- The verdict on a statement, for the machine that it names. -/
def verdictOnStatement (statement proof : String) (texts : List ByteArray) : ExceptT String IO (List String) := do
  let table ← ofExcept (tableFor (((← IO.FS.readFile statement).splitOn "\n").any fun l => words (l.replace "\r" "") == ["machine", "arm64"]))
  let job ← ExceptT.mk (Job.readPair table statement proof)
  ofExcept (job.checkSections none)
  let known ← ofExcept (Assumed.contracts table job.defs job.assumed texts)
  match verdictFrom job.pieces job.defs known job.fns with
  | none => return [answer texts]
  | some why => throw why

/-- What this program makes of a contract, or of an object or a program, in lines. -/
def reading (bytes : ByteArray) : Except String (List String) := do
  if (Enc.le bytes 0 4).getD 0 == 1179403647 then            -- an ELF file
    let table ← tableFor (Object.glance bytes).1
    let o ← Object.read table bytes
    discard (FnReader.instructions table o)
    let fns ← (o.fns.zip o.text.2).mapM fun ((name, code), start) => return s!"fn {name}" :: (← Decode.lines table o.arm (o.calledAt start) code)
    return fns.flatten
  let (defs, lines) ← if ofProgram bytes then
      let (defs, spec) ← (ExecRead.parseExecOcl false bytes).mapError ("refused: " ++ ·)
      pure (defs, [s!"stdout {shown spec.outExpr}"])
    else
      let (defs, c) ← (FnRead.readFunction false bytes).mapError ("refused: " ++ ·)
      pure (defs, linesOf c)
  return lines ++ defs.map fun d => s!"def {String.intercalate " " (d.name :: d.params)} = {shown d.body}"

def say : Except String (List String) → IO UInt32
  | .ok lines => do lines.forM IO.println; return 0
  | .error why => do IO.println why; return 1

def main (args : List String) : IO UInt32 := do
  let texts (paths : List String) := paths.mapM fun (t : String) => IO.FS.readBinFile t
  match args with
  | ["--table", "x86-64"] => IO.print x86Table; return 0
  | ["--table", "arm64"] => IO.print arm64Table; return 0
  | ["--read", file] => say (reading (← IO.FS.readBinFile file))
  | "--statement" :: statement :: proof :: contracts =>
    say (← verdictOnStatement statement proof (← texts contracts))
  | id :: file :: contracts =>
    if id.startsWith "-" then usage; return 2
    say (verdictOn id (← IO.FS.readBinFile file) (← texts contracts))
  | _ => usage; return 2
