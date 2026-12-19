import Reader
import ExecReader
/-!
The verifier as a program:  `odeverify TABLE STATEMENT PROOF`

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
    lanes NAME COUNT          the run NAME of a fixed number of bytes is a table of addresses, eight bytes each:
                              each is the address of COUNT blocks of 64 bytes to read, COUNT another argument
    below NAME N              the caller sees to it that the number NAME is below N
    atleast NAME N            the caller sees to it that the number NAME is no less than N
    mbelow NAME PLACE N       the eight bytes at PLACE of the run NAME, as one number, are below N
    needs WHAT                what the processor must have (`needsif WHAT NAME N`: if the number NAME is N)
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
-/
open Ode Ode.Arithmetic

def main (args : List String) : IO UInt32 := do
  match args with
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
    IO.println "odeverify TABLE STATEMENT PROOF\nodeverify --exec TABLE EXPECTED_ACC EMBEDDED_ACC STATEMENT PROOF\nodeverify --runner TABLE EXPECTED_ACC EMBEDDED_ACC STATEMENT PROOF SYMBOL ..."
    return 2
