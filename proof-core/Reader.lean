import Std.Data.HashSet
import Core
/-!
The lines of a statement and of a proof, read (Main.lean says what the lines are). No theorem covers this
reading.
-/
open Ode Ode.Arithmetic

partial def toSExpr : Sexp → Option SExpr
  | .list [.atom "num", .atom n] => (readInt n).map .num
  | .list [.atom "name", .atom x] => some (.name x)
  | .list [.atom "bin", .atom op, a, b] => do some (.bin op (← toSExpr a) (← toSExpr b))
  | .list [.atom "ifx", c, a, b] => do some (.ifx (← toSExpr c) (← toSExpr a) (← toSExpr b))
  | .list [.atom "index", a, i] => do some (.index (← toSExpr a) (← toSExpr i))
  | .list (.atom "call" :: .atom f :: args) => do some (.call f ((← args.mapM toSExpr).foldr .cons .nil))
  | .list (.atom "list" :: items) => do some (.list ((← items.mapM toSExpr).foldr .cons .nil))
  | .list [.atom "let", .atom x, e, rest] => do some (.letx x (← toSExpr e) (← toSExpr rest))
  | .list [.atom "each", e, .atom x, a, b] => do some (.each (← toSExpr e) x (← toSExpr a) (← toSExpr b))
  | .list [.atom "slice", a, lo, hi] => do some (.slice (← toSExpr a) (← toSExpr lo) (← toSExpr hi))
  | .list (.atom "with" :: a :: puts) => do some (.withx (← toSExpr a) ((← puts.mapM toSExpr).foldr .cons .nil))
  | .list (.atom "record" :: fields) => do
    -- (record (NAME E) (NAME E) …)
    let pairs ← fields.mapM fun f => match f with
      | .list [.atom n, e] => do some (n, ← toSExpr e)
      | _ => none
    some (.record (pairs.map (·.1)) ((pairs.map (·.2)).foldr .cons .nil))
  | .list [.atom "field", e, .atom x] => do some (.field (← toSExpr e) x)
  | .list [.atom "thenumber", .atom which, .atom x, a, b, cond] =>
    if which == "least" || which == "greatest" then do
      some (.theNumber (which == "greatest") x (← toSExpr a) (← toSExpr b) (← toSExpr cond))
    else none
  | .list [.atom "thepower", .atom which, .atom x, cond] =>
    if which == "least" || which == "greatest" then do some (.thePower (which == "greatest") x (← toSExpr cond)) else none
  | _ => none

def readSExpr (text : String) : Except String SExpr :=
  match parseSexp text with
  | some [e] => match toSExpr e with
    | some e => pure e
    | none => throw s!"cannot read the expression {text}"
  | _ => throw s!"cannot read the expression {text}"

inductive ProofBlock where
  | outside | place | check
  deriving BEq

structure Job where
  fns : List Fn := []               -- the statement's functions, in its order
  pieces : List Piece := []         -- the read-only data of the object files, in the statement's order (numbered from 0)
  defs : List Def := []
  sections : Std.HashSet String := {}  -- `for` headers, including those with no proof items
  cur : Option String := none       -- in the proof: the function the lines are for
  block : ProofBlock := .outside    -- fields belong only to the current declaration
  rowDict : Array Row := #[]        -- per-function sparse row table (`d CONST [COL:COEF ...]`)
  codePcs : Std.HashSet Nat := {}
  hasStack : Bool := false          -- base for the current function, including an explicit zero

/-- After `String.lines` has consumed LF or CRLF, no control or space
other than ASCII space may occur, even within a name or expression. -/
def invalidRecordChar (c : Char) : Bool :=
  let n := c.toNat
  n < 32 || (127 ≤ n && n ≤ 160) || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) ||
    n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

def words (line : String) : List String := (line.splitOn " ").filter (· ≠ "")

/-- In a request/reply stream, reading past LF can wait for the next
request. Read through the first LF only. Decode strictly: `getLine`
can substitute a replacement character for an invalid byte. -/
def nextRecord (input : IO.FS.Stream) : IO (Option String) := do
  let mut bytes := ByteArray.empty
  repeat
    let b ← input.read 1
    if b.isEmpty then break
    bytes := bytes.push b[0]!
    if b[0]! == 10 then break
  let some text := String.fromUTF8? bytes | throw (IO.userError "refused: expected UTF-8 in record")
  return text.lines.first?.map (·.toString)

def rest (line : String) (n : Nat) : String := " ".intercalate ((words line).drop n)

/-- Decimal fields in records contain digits only, with no separators. -/
def recordNat (s : String) : Option Nat :=
  if s.isEmpty then none else readDigits 10 s.toList 0

def MAX_PROOF_ROW_COL : Nat := 65536

/-- Sparse canonical row `CONST [COL:COEF ...]` with strictly increasing columns `< 65536` and nonzero
coefficients; expands to the exact trailing-zero-free dense `Row` representation checked by `among`. -/
def readSparseRow : List String → Except String Row
  | [] => throw "refused: empty proof row"
  | c :: cs => do
    let some k := readInt c | throw "refused: expected integer constant in proof row"
    let rec go (prev : Option Nat) (acc : Array Int) : List String → Except String (Array Int)
      | [] => pure acc
      | tok :: rest =>
        match tok.splitOn ":" with
        | [colS, coefS] =>
          match recordNat colS, readInt coefS with
          | some col, some coef =>
            if coef == 0 then throw "refused: zero coefficient in sparse proof row"
            else if col ≥ MAX_PROOF_ROW_COL then throw "refused: proof row column exceeds limit"
            else if match prev with | some p => decide (col ≤ p) | none => false then
              throw "refused: proof row columns must be strictly increasing"
            else
              let gap := match prev with | some p => col - p - 1 | none => col
              let acc' := (acc.append (Array.replicate gap (0 : Int))).push coef
              go (some col) acc' rest
          | _, _ => throw s!"refused: invalid `col:coeff` entry `{tok}` in proof row"
        | _ => throw s!"refused: expected `col:coeff` in sparse proof row, got `{tok}`"
    let xs ← go none #[] cs
    pure ⟨xs.toList, k⟩

def lookupRow (dict : Array Row) (idS : String) : Except String Row :=
  match recordNat idS with
  | some id =>
    if h : id < dict.size then pure dict[id]
    else throw s!"refused: proof row id {id} out of range"
  | none => throw s!"refused: expected decimal row id, got `{idS}`"

/-- Linear unit-weight combination chain `(0,1,1,1,1), (nr,1,2,1,1), ...` over `nr` premises. -/
def unitSteps (nr : Nat) : List Step :=
  if nr ≤ 1 then []
  else (List.range (nr - 1)).map fun m => ⟨if m == 0 then 0 else nr + m - 1, 1, m + 1, 1, 1⟩

/-- Parse an atomic arithmetic group `ID0 [ID1 ...] [| I A J B D ...]` against `dict`. -/
def parseProofGroup (dict : Array Row) (ws : List String) : Except String (List Row × List Step) := do
  let rec splitAtPipe (acc : List String) : List String → Except String (List String × Option (List String))
    | [] => pure (acc.reverse, none)
    | "|" :: rest =>
      if rest.contains "|" then throw "refused: multiple `|` separators in arithmetic proof"
      else pure (acc.reverse, some rest)
    | x :: rest => splitAtPipe (x :: acc) rest
  let (idToks, stepOpt) ← splitAtPipe [] ws
  if idToks.isEmpty then throw "refused: arithmetic proof has no premise rows"
  let rs ← idToks.mapM (lookupRow dict)
  match stepOpt with
  | none => pure (rs, unitSteps rs.length)
  | some stepToks =>
    if stepToks.isEmpty then throw "refused: empty step list after `|` in arithmetic proof"
    let rec parseSteps (acc : List Step) : List String → Except String (List Step)
      | [] => pure acc.reverse
      | iS :: aS :: jS :: bS :: dS :: rest =>
        match recordNat iS, recordNat aS, recordNat jS, recordNat bS, recordNat dS with
        | some i, some a, some j, some b, some d => parseSteps (⟨i, a, j, b, d⟩ :: acc) rest
        | _, _, _, _, _ => throw "refused: expected five decimal natural numbers in an arithmetic step"
      | _ => throw "refused: arithmetic step list length must be a multiple of 5"
    let ss ← parseSteps [] stepToks
    pure (rs, ss)

def readLinPairs : List String → Option (List (String × Int))
  | [] => some []
  | x :: a :: rest => do
    let ai ← readInt a
    let more ← readLinPairs rest
    some ((x, ai) :: more)
  | _ => none

def regOrFail (name : String) : Except String Nat :=
  match regIndex name with
  | some r => pure r
  | none => throw s!"no register {name}"

/-- A general register of the machine a function is for, by the name it has there. (`x9` is no register
of x86-64 and `r9` none of AArch64, though the two have one number: a proof says a register by one name.) -/
def regOn (arm64 : Bool) (name : String) : Except String Nat :=
  match indexOf name (if arm64 then regNamesArm else regNames) 0 with
  | some r => pure r
  | none => throw s!"refused: no register {name} on {if arm64 then "arm64" else "x86-64"}"

/-- One more name for a register, among the names a place or a check (`what`) has given to registers
(`names`) and to stack slots (`slots`). A name is given once, and a register one name: so a name in a
fact means one thing, and no reader has to choose between two records. -/
def nameOnce (what line name reg : String) (r : Nat) (names : List (String × Nat)) (slots : List (String × Int)) :
    Except String (List (String × Nat)) :=
  if names.any (fun x => x.1 == name) || slots.any (fun x => x.1 == name) then throw s!"refused: a {what} gives the name {name} twice: {line}"
  else if names.any (fun x => x.2 == r) then throw s!"refused: a {what} gives register {reg} two names: {line}"
  else pure (names ++ [(name, r)])

/-- One more name for a stack slot: the same rule (a slot named twice would be two unknowns where a place
lets it change, of which one is the slot). -/
def slotOnce (what line name : String) (o : Int) (names : List (String × Nat)) (slots : List (String × Int)) :
    Except String (List (String × Int)) :=
  if names.any (fun x => x.1 == name) || slots.any (fun x => x.1 == name) then throw s!"refused: a {what} gives the name {name} twice: {line}"
  else if slots.any (fun x => x.2 == o) then throw s!"refused: a {what} gives stack slot {o} two names: {line}"
  else pure (slots ++ [(name, o)])

/-- A vector register by its name: `zmm`, `v`, `xmm` or `ymm` followed by a number below 32. -/
def vecOrFail (name : String) : Except String Nat :=
  let parsed :=
    if name.startsWith "zmm" || name.startsWith "xmm" || name.startsWith "ymm" then recordNat (name.drop 3).toString
    else if name.startsWith "v" then recordNat (name.drop 1).toString
    else none
  match parsed with
  | some r => if r < 32 then pure r else throw s!"no vector register {name}"
  | none => throw s!"no vector register {name}"

def statementKinds : List String := ["fn", "machine", "i", "arg", "returns", "retbelow", "retfrom", "outbelow", "rbelow", "postfact", "result", "ensures", "ensuresw", "needs", "needsif", "below", "mbelow", "lanes", "atleast", "align", "disjoint", "hidden", "traceexpr", "resultdep", "argregs", "retreg", "keeps", "keepsvec", "data", "piece", "stack", "stackbits", "stacklin", "fndecreases", "linpre", "valspec", "def"]

/-- An instruction of a function that takes addresses in its file's read-only data says which file's
(`pieceOf` reads it). (It stands after what the row's placeholders are, which are looked up far more often.) -/
def pieceBind (piece : Option Nat) (bind : Bind) : Bind :=
  match piece with
  | some k => bind ++ [("piece", toString k)]
  | none => bind

/-- Bytes written as two hexadecimal digits each. -/
def readBytes : List Char → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: more =>
    match hexDigit a, hexDigit b, readBytes more with
    | some x, some y, some rest => some ((16 * x + y) :: rest)
    | _, _, _ => none

def Job.line (table : MachineTable) (inProof : Bool) (t : Job) (line : String) : Except String Job := do
  if line.any invalidRecordChar then
    throw "refused: use ASCII spaces in a record and LF or CRLF between records"
  let fields := words line
  let t := match fields with
    | "t" :: _ | "clear" :: _ | "k" :: _ | "d" :: _ | "q" :: _ => { t with block := .outside }
    | _ => t
  -- a line of the statement is of the function last named there; a line of the proof, of the one its `for` names
  let onLastE (f : Fn → Except String Fn) : Except String Job :=
    match t.fns.reverse with
    | last :: before => do
      let last' ← f last
      pure { t with fns := before.reverse ++ [last'] }
    | [] => throw s!"outside a function: {line}"
  let onLast (f : Fn → Fn) : Except String Job := onLastE fun g => pure (f g)
  let onCur (f : Fn → Except String Fn) : Except String Job :=
    match t.cur with
    | none => throw s!"refused: a line of a proof before any `for NAME`: {line}"
    | some name => do
      let fns ← t.fns.mapM fun g => if g.name == name then f g else pure g
      pure { t with fns := fns }
  -- (a line of a place may be refused for what the place says already, or for the function's machine)
  let inPlaceE (f : Fn → Place → Except String Place) : Except String Job :=
    if t.block != .place then throw s!"outside a place: {line}"
    else onCur fun g =>
      -- a line of a place is of the place last begun
      match g.places.reverse with
      | p :: before => do
        let p' ← f g p
        pure { g with places := before.reverse ++ [p'] }
      | [] => throw s!"outside a place: {line}"
  let inPlace (f : Place → Place) : Except String Job := inPlaceE fun _ p => pure (f p)
  let inCheckE (f : Fn → Check → Except String Check) : Except String Job := onCur fun g =>
    match g.checks.reverse with
    | c :: before => do
      let c' ← f g c
      pure { g with checks := before.reverse ++ [c'] }
    | [] => throw s!"outside a check: {line}"
  let inCheckFn (f : Check → Check) : Except String Job := inCheckE fun _ c => pure (f c)
  match fields.head? with
  | some kind =>
    if inProof && statementKinds.contains kind then throw s!"refused: a line of the statement in the proof: {line}"
    if !inProof && !statementKinds.contains kind then throw s!"refused: a line of a proof in the statement: {line}"
  | none => pure ()
  match fields with
  | [] => pure t
  | ["fn", name] =>
    if t.fns.any (fun g => g.name == name) then throw s!"refused: two functions are named {name}"
    else pure { t with fns := t.fns ++ [{ name := name, features := table.features }], codePcs := {}, hasStack := false }
  | ["machine", name] =>
    -- the machine the function is for: before its instructions and the lines of its contract
    match t.fns.reverse with
    | last :: _ =>
      if !last.code.isEmpty || !last.contract.args.isEmpty then throw s!"refused: `machine` after an instruction or an argument of the function: {line}"
      else if name == "arm64" then onLast fun g => { g with contract := { g.contract with arm64 := true } }
      else if name == "x86-64" then pure t
      else throw s!"refused: no machine {name}"
    | [] => throw s!"outside a function: {line}"
  | "i" :: a :: b :: more =>
    let (need, insText) ← match more with
      | tok :: _ =>
        if tok.startsWith "needs=" then
          let w := String.ofList (tok.toList.drop 6)
          if w.isEmpty || (table.features.lookup w).isNone then
            throw s!"refused: unknown processor feature `{w}`"
          else pure (some w, rest line 4)
        else pure (none, rest line 3)
      | [] => throw s!"cannot read {line}"
    let some ins := parseSexp insText | throw s!"cannot read {line}"
    let some (row, bind) := findRow table.rows ins | throw s!"refused: an instruction that is no row of the table: {insText}"
    if !row.wayNeeds.contains need then
      let fdesc := match need with | some w => s!"`{w}`" | none => "none"
      throw s!"refused: instruction `{insText}` has feature {fdesc}, which no encoding of its row carries"
    let (some a, some b) := (recordNat a, recordNat b) | throw s!"cannot read {line}"
    if t.codePcs.contains a then throw s!"refused: duplicate instruction at pc {a}"
    else do
      let t' ← onLast fun g => { g with code := (a, ⟨row.effect, pieceBind g.piece bind, b, need⟩) :: g.code }
      pure { t' with codePcs := t.codePcs.insert a }
  | ["arg", name, "number"] => onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .number)] } }
  | ["arg", name, "bytes", len] =>
    let k := match recordNat len with | some n => .bytesConst n | none => .bytes len
    onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, k)] } }
  | ["arg", name, "out", n] => match recordNat n with
    | some n => onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .out n)] } }
    | none => throw s!"cannot read {line}"
  | ["arg", name, "fixed", n] => match recordNat n with
    | some n => onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .fixed n)] } }
    | none => throw s!"cannot read {line}"
  | ["arg", name, "inout", n] => match recordNat n with
    | some n => onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .inout n)] } }
    | none => throw s!"cannot read {line}"
  | ["arg", name, "valarray", len, ch, el] => match recordNat ch, recordNat el with
    | some ch, some el =>
      if ch == 0 || el == 0 || el % 4 != 0 then throw s!"cannot read {line}"
      else onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .valArray len ch el)] } }
    | _, _ => throw s!"cannot read {line}"
  | "valspec" :: name :: idx :: _ => do
    let e ← readSExpr (rest line 3)
    onLast fun g => { g with contract := { g.contract with valSpecs := g.contract.valSpecs ++ [⟨name, idx, e⟩] } }
  | "ensuresw" :: name :: more => do
    -- (two numbers before the expression: the part of the run spoken of, its first byte and how many bytes)
    match more with
    | a :: m :: _ =>
      match recordNat a, recordNat m with
      | some a, some m => do
        let e ← readSExpr (rest line 4)
        onLast fun g => { g with contract := { g.contract with ensuresW := g.contract.ensuresW ++ [⟨name, e, some (a, m)⟩] } }
      | _, _ => do
        let e ← readSExpr (rest line 2)
        onLast fun g => { g with contract := { g.contract with ensuresW := g.contract.ensuresW ++ [⟨name, e, none⟩] } }
    | _ => do
      let e ← readSExpr (rest line 2)
      onLast fun g => { g with contract := { g.contract with ensuresW := g.contract.ensuresW ++ [⟨name, e, none⟩] } }
  | ["needs", what] =>
    if (table.features.lookup what).isNone then throw s!"refused: unknown processor feature `{what}`"
    else onLast fun g => { g with contract := { g.contract with needs := g.contract.needs ++ [what] } }
  | ["below", name, n] => match recordNat n with
    | some n => onLast fun g => { g with contract := { g.contract with bounds := g.contract.bounds ++ [(name, n)] } }
    | none => throw s!"cannot read {line}"
  | ["retbelow", value] | ["retfrom", value] => onLastE fun g => do
    let some n := recordNat value | throw s!"cannot read {line}"
    let b := g.contract.retRange
    let upper := fields.head? == some "retbelow"
    if !g.contract.givesNumber || n == 0 || n ≥ M64 || value != toString n || b.lo != 0 ||
        (if upper then b.hi.isSome else n ≥ b.hi.getD M64) then
      throw s!"refused: invalid result interval: {line}"
    let bounds := if upper then { b with hi := some n } else { b with lo := n }
    pure { g with contract := { g.contract with retRange := bounds } }
  | ["outbelow", name, off, sz, n] => match recordNat off, recordNat sz, recordNat n with
    | some off, some sz, some n =>
      if (sz == 1 || sz == 2 || sz == 4 || sz == 8) && n > 0 then
        onLast fun g => { g with contract := { g.contract with outBounds := g.contract.outBounds ++ [(name, off, sz, n)] } }
      else throw s!"cannot read {line}"
    | _, _, _ => throw s!"cannot read {line}"
  | ["rbelow", name, off, sz, n] => match recordNat off, recordNat sz, recordNat n with
    | some off, some sz, some n =>
      if (sz == 1 || sz == 2 || sz == 4 || sz == 8) && n > 0 then
        onLast fun g => { g with contract := { g.contract with regBounds := g.contract.regBounds ++ [(name, off, sz, n)] } }
      else throw s!"cannot read {line}"
    | _, _, _ => throw s!"cannot read {line}"
  | ["mbelow", name, off, n] => match recordNat off, recordNat n with
    | some off, some n => onLast fun g => { g with contract := { g.contract with mbounds := g.contract.mbounds ++ [(name, off, n)] } }
    | _, _ => throw s!"cannot read {line}"
  | ["lanes", table, count] => onLast fun g => { g with contract := { g.contract with lanes := g.contract.lanes ++ [(table, count)] } }
  | ["atleast", name, n] => match recordNat n with
    | some n => onLast fun g => { g with contract := { g.contract with atLeast := g.contract.atLeast ++ [(name, n)] } }
    | none => throw s!"cannot read {line}"
  | ["align", name, n] => match recordNat n with
    | some n => if n > 0 then onLast fun g => { g with contract := { g.contract with aligns := g.contract.aligns ++ [(name, n)] } }
                else throw s!"cannot read {line}"
    | none => throw s!"cannot read {line}"
  | ["disjoint", a, b, n] => match recordNat n with
    | some n => if n > 0 then onLast fun g => { g with contract := { g.contract with disjoint := g.contract.disjoint ++ [(a, b, n)] } }
                else throw s!"cannot read {line}"
    | none => throw s!"cannot read {line}"
  | ["hidden", name] => onLast fun g => { g with contract := { g.contract with hidden := g.contract.hidden ++ [name] } }
  | "traceexpr" :: _ => do
    let e ← readSExpr (rest line 1)
    onLast fun g => { g with contract := { g.contract with traceExprs := g.contract.traceExprs ++ [e] } }
  | "resultdep" :: names =>
    onLast fun g => { g with contract := { g.contract with resultHidden := some names } }
  | "argregs" :: regs => onLastE fun g => do
    let rs ← regs.mapM (regOn g.contract.arm64)
    pure { g with contract := { g.contract with customArgs := some rs } }
  | ["retreg", reg] => onLastE fun g => do
    let r ← regOn g.contract.arm64 reg
    pure { g with contract := { g.contract with customRet := some r } }
  | "keeps" :: regs => onLastE fun g => do
    let rs ← regs.mapM (regOn g.contract.arm64)
    pure { g with contract := { g.contract with customKeeps := some rs } }
  | "keepsvec" :: regs => do
    let rs ← regs.mapM vecOrFail
    onLast fun g => { g with contract := { g.contract with customKeepsVec := some rs } }
  | ["piece", align, hex] => match recordNat align, readBytes hex.toList with      -- the read-only data of an object file
    | some align, some bytes => pure { t with pieces := t.pieces ++ [{ bytes := bytes, align := align }] }
    | _, _ => throw "cannot read the bytes of a file's read-only data"
  | ["data", k] => match recordNat k, t.fns.reverse with       -- the function is of the file whose read-only data has that number
    | some k, last :: before =>
      if !last.code.isEmpty then throw s!"refused: `data` after an instruction of the function: {line}"
      else if t.pieces.length ≤ k then throw s!"refused: no read-only data of that number stands before: {line}"
      else pure { t with fns := before.reverse ++ [{ last with piece := some k }] }
    | _, _ => throw s!"cannot read {line}"
  | ["needsif", what, name, n] =>
    if (table.features.lookup what).isNone then throw s!"refused: unknown processor feature `{what}`"
    else match recordNat n with
    | some n => onLast fun g => { g with contract := { g.contract with needsIf := g.contract.needsIf ++ [(what, name, n)] } }
    | none => throw s!"cannot read {line}"
  | "returns" :: _ => do
    let e ← readSExpr (rest line 1)
    onLastE fun g => do
      if g.contract.givesNumber then throw s!"refused: duplicate result: {line}"
      pure { g with contract := { g.contract with returns := some e } }
  | ["result", name] => onLastE fun g => do
    if g.contract.givesNumber then throw s!"refused: duplicate result: {line}"
    pure { g with contract := { g.contract with result := some name } }
  | "ensures" :: run :: _ =>
    match parseSexp (rest line 2) with
    | some [lo, hi, value] =>
      match toSExpr lo, toSExpr hi, toSExpr value with
      | some lo, some hi, some value =>
        onLast fun g => { g with contract := { g.contract with ensures := g.contract.ensures ++ [⟨run, lo, hi, value⟩] } }
      | _, _, _ => throw s!"cannot read {line}"
    | _ => throw s!"cannot read {line}"
  | ["stack", n] => do
    if t.hasStack then throw s!"refused: duplicate stack base: {line}"
    let some n := recordNat n | throw s!"cannot read {line}"
    let t' ← onLast fun g => { g with contract := { g.contract with stack := n } }
    pure { t' with hasStack := true }
  | ["stackbits", step, arg, sub, div] | ["stacklin", step, arg, sub, div] => onLastE fun g => do
    if g.contract.stackBits.isSome then throw s!"refused: duplicate stack term: {line}"
    let (some a, some b, some d) := (recordNat step, recordNat sub, recordNat div) | throw s!"cannot read {line}"
    if d == 0 then throw s!"cannot read {line}"
    let term : StackBits := ⟨a, arg, b, d, fields.head? == some "stacklin"⟩
    pure { g with contract := { g.contract with stackBits := some term } }
  | ["fndecreases", name] => onLastE fun g => do
    if g.contract.decreases.isSome then throw s!"refused: duplicate measure: {line}"
    pure { g with contract := { g.contract with decreases := some name } }
  | "linpre" :: c :: more => match readInt c, readLinPairs more with
    | some ci, some ps => onLast fun g => { g with contract := { g.contract with preLines := g.contract.preLines ++ [(ci, ps)] } }
    | _, _ => throw s!"cannot read {line}"
  | "postfact" :: _ => onLastE fun g => do
    let e ← readSExpr (rest line 1)
    pure { g with contract := { g.contract with postFacts := g.contract.postFacts ++ [e] } }
  | "def" :: name :: more =>
    if t.defs.any (fun d => d.name == name) then throw s!"refused: duplicate definition {name}"
    else
      let params := more.takeWhile (· ≠ "=")
      pure { t with defs := t.defs ++ [⟨name, params, ← readSExpr (rest line (3 + params.length))⟩] }
  | ["for", name] =>
    if t.sections.contains name then throw s!"refused: duplicate `for {name}`"
    if !t.fns.any (fun g => g.name == name) then
      throw s!"refused: the proof speaks of {name}, which is no function of the statement"
    pure { t with cur := some name, sections := t.sections.insert name, block := .outside, rowDict := #[] }
  | ["place", pc] => do
    let t' ← onCur fun g => match recordNat pc with
      | some pc =>
        if g.places.any (fun p => p.pc == pc) then throw s!"refused: two places at {pc}"
        else pure { g with places := g.places ++ [{ pc := pc, names := [], keep := [], facts := [], decreases := .num 0 }] }
      | none => throw s!"cannot read {line}"
    pure { t' with block := .place }
  | ["join", pc] => do
    let t' ← onCur fun g => match recordNat pc with
      | some pc =>
        if g.places.any (fun p => p.pc == pc) then throw s!"refused: two places at {pc}"
        else pure { g with places := g.places ++ [{ pc := pc, names := [], keep := [], facts := [], decreases := .num 0, isJoin := true }] }
      | none => throw s!"cannot read {line}"
    pure { t' with block := .place }
  | ["check", pc] => do
    let t' ← onCur fun g => match recordNat pc with
      | some pc =>
        pure { g with checks := g.checks ++ [{ pc := pc, names := [], facts := [] }] }
      | none => throw s!"cannot read {line}"
    pure { t' with block := .check }
  | ["name", name, reg] =>
    if t.block == .check then inCheckE fun g c => do
      let r ← regOn g.contract.arm64 reg
      let names ← nameOnce "check" line name reg r c.names c.frameVars
      pure { c with names := names }
    else inPlaceE fun g p => do
      let r ← regOn g.contract.arm64 reg
      let names ← nameOnce "place" line name reg r p.names p.frameVars
      pure { p with names := names }
  | ["slot", name, off] => match readInt off with
    | some o =>
      if t.block == .check then inCheckE fun _ c => do
        let slots ← slotOnce "check" line name o c.names c.frameVars
        pure { c with frameVars := slots }
      else inPlaceE fun _ p => do
        let slots ← slotOnce "place" line name o p.names p.frameVars
        pure { p with frameVars := slots }
    | none => throw s!"cannot read {line}"
  | "keep" :: regs => inPlaceE fun g p => do
    let rs ← regs.mapM (regOn g.contract.arm64)
    pure { p with keep := p.keep ++ rs }
  | "keep_slot" :: offs => match offs.mapM readInt with
    | some os => inPlace fun p => { p with frameKeep := p.frameKeep ++ os }
    | none => throw s!"cannot read {line}"
  | "drop_slot" :: offs => match offs.mapM readInt with
    | some os => inPlace fun p => { p with frameDrop := p.frameDrop ++ os }
    | none => throw s!"cannot read {line}"
  | ["drop_wrote"] => inPlace fun p => { p with dropWrote := true }
  | "keep_vec" :: regs => do
    let rs ← regs.mapM vecOrFail
    inPlace fun p => { p with keepVec := p.keepVec ++ rs }
  | "marked" :: regs => inPlaceE fun g p => do
    let rs ← regs.mapM (regOn g.contract.arm64)
    pure { p with marked := p.marked ++ rs }
  | "marked_result" :: regs => inPlaceE fun g p => do
    let rs ← regs.mapM (regOn g.contract.arm64)
    pure { p with markedResult := p.markedResult ++ rs }
  | "marked_frame" :: offs => match offs.mapM readInt with
    | some os => inPlace fun p => { p with markedFrame := p.markedFrame ++ os }
    | none => throw s!"cannot read {line}"
  | "marked_frame_result" :: offs => match offs.mapM readInt with
    | some os => inPlace fun p => { p with markedFrameResult := p.markedFrameResult ++ os }
    | none => throw s!"cannot read {line}"
  | "fact" :: _ => do
    let e ← readSExpr (rest line 1)
    if t.block == .check then inCheckFn fun c => { c with facts := c.facts ++ [e] }
    else inPlace fun p => { p with facts := p.facts ++ [e] }
  | "decreases" :: _ => do let e ← readSExpr (rest line 1); inPlace fun p => { p with decreases := e }
  | "lane" :: x :: more => do
    -- lane X REG … = (call F THING …): in each lane X, the words of the vector registers are what F gives
    let regs := more.takeWhile (· ≠ "=")
    if x == "=" || regs.isEmpty then throw s!"refused: a lane needs a name and at least one vector register: {line}"
    let rs ← regs.mapM vecOrFail
    match ← readSExpr (rest line (3 + regs.length)) with
    | .call f args => inPlace fun p => { p with lanes := p.lanes ++ [⟨rs, x, f, args⟩] }
    | _ => throw s!"refused: a place's lanes are said by the use of a definition: {line}"
  | "cell" :: off :: x :: _ => do
    -- cell OFF X E: of the sixty-four bytes OFF above the stack pointer, word X (0 to 15) is the word E
    match recordNat off with
    | some o => do let e ← readSExpr (rest line 3); inPlace fun p => { p with cells := p.cells ++ [⟨o, x, e⟩] }
    | none => throw s!"refused: a place's cell lies a number of bytes above the stack pointer: {line}"
  | "wrote" :: run :: _ => do
    -- wrote RUN (index (call F THING …) LO): from the place LO on, the run holds the list F gives, place by place
    match ← readSExpr (rest line 2) with
    | .index (.call f args) lo => inPlace fun p => { p with wrote := some (run, lo, f, args, false) }
    | _ => throw s!"refused: what a place says is written is said by the use of a definition, from a place on: {line}"
  | "wrote_pre" :: run :: _ => do
    -- wrote_pre RUN (index (call F THING …) HI): before the place HI (0..HI), the run holds the list F gives, place by place
    match ← readSExpr (rest line 2) with
    | .index (.call f args) hi => inPlace fun p => { p with wrote := some (run, hi, f, args, true) }
    | _ => throw s!"refused: what a place says is written is said by the use of a definition, up to a place: {line}"
  | "mut" :: run :: _ => do
    -- mut RUN EXPR [quiet]: at this place, mutable run RUN holds the byte-list EXPR (optionally all trace-clean)
    let tail := rest line 2
    let (e, quiet) ← match parseSexp tail with
      | some [se] => match toSExpr se with
        | some e => pure (e, false)
        | none => throw s!"cannot read the expression {tail}"
      | some [se, .atom "quiet"] => match toSExpr se with
        | some e => pure (e, true)
        | none => throw s!"cannot read the expression {tail}"
      | _ => throw s!"cannot read the expression {tail}"
    inPlaceE fun _ p =>
      if p.muts.any (fun m => m.1 == run) then
        throw s!"refused: duplicate `mut` clause for `{run}` at place {p.pc}"
      else pure { p with muts := p.muts ++ [(run, e, quiet)] }
  | ["t", name] => onCur fun g => pure { g with proof := .tag name 0 :: g.proof }
  | ["t", name, n] => match recordNat n with
    | some n => onCur fun g => pure { g with proof := .tag name n :: g.proof }
    | none => throw s!"cannot read {line}"
  | "d" :: ws => do
    if t.cur.isNone then throw s!"refused: a line of a proof before any `for NAME`: {line}"
    let row ← readSparseRow ws
    pure { t with rowDict := t.rowDict.push row }
  | ["k", idS] => do
    if t.cur.isNone then throw s!"refused: a line of a proof before any `for NAME`: {line}"
    let row ← lookupRow t.rowDict idS
    onCur fun g => pure { g with proof := .know row :: g.proof }
  | "q" :: ws => do
    if t.cur.isNone then throw s!"refused: a line of a proof before any `for NAME`: {line}"
    let (rs, ss) ← parseProofGroup t.rowDict ws
    onCur fun g => pure { g with proof := Item.proof rs ss :: g.proof }
  | "clear" :: pcStr :: reg :: _ => do
    let pc ← match recordNat pcStr with | some n => pure n | none => throw s!"cannot read {line}"
    let e ← readSExpr (rest line 3)
    onCur fun g => do
      let r ← regOn g.contract.arm64 reg
      pure { g with proof := .clear pc r e :: g.proof }
  | _ => throw s!"cannot read {line}"

/-- Reverse lists accumulated in O(1) prepend order (`code` and `proof`) once parsing finishes. -/
def Job.finish (t : Job) : Job :=
  { t with fns := t.fns.map fun g => { g with code := g.code.reverse, proof := g.proof.reverse } }

def Job.finishChecked (t : Job) : Except String Job := do
  -- Resolve names after all arguments are in scope. Each must denote
  -- one register; a missing name must not drop a length or a term.
  for f in t.fns do
    let c := f.contract
    if c.args.length > c.argRegs.length then throw s!"refused: too many arguments in `{f.name}`"
    if ¬ (c.args.map Prod.fst).Nodup then throw s!"refused: duplicate argument in `{f.name}`"
    for (_, kind) in c.args do
      match kind with
      | .bytes len | .valArray len _ _ =>
        if !(c.args.any fun | (n, .number) => n == len | _ => false) then
          throw s!"refused: length `{len}` is not a number argument in `{f.name}`"
      | _ => pure ()
    for (_, terms) in c.preLines do
      for (name, _) in terms do
        if (c.regOf name).isNone then
          throw s!"refused: a linear entry condition names no such argument `{name}` in `{f.name}`"
    if !c.postFacts.isEmpty then
      let hasRes := c.returns.isSome || c.result.isSome
      let numNames := c.args.filterMap fun | (n, .number) => some n | _ => none
      if hasRes && numNames.contains "result" then
        throw s!"refused: parameter `result` collides with return name in `postfact` of `{f.name}`"
      if let some rn := c.result then
        if c.args.any (fun (n, _) => n == rn) then
          throw s!"refused: parameter `{rn}` collides with return name in `postfact` of `{f.name}`"
      let allowed := fun x =>
        numNames.contains x || (hasRes && (x == "result" || c.result == some x))
      for pf in c.postFacts do
        if !pf.isAssertOk allowed then
          throw s!"refused: invalid scalar `postfact` in `{f.name}` (only scalar parameters, `.len`, and `result` allowed)"
  pure t.finish

/-- Files and counted records use the same physical line convention.
A lone CR, including one at EOF, remains for `Job.line` to refuse. -/
def Job.readFile (table : MachineTable) (proof : Bool) (job : Job) (path : System.FilePath) :
    IO (Except String Job) := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile path)
    | return .error "refused: expected UTF-8 in record file"
  return text.lines.foldM (fun j s => Job.line table proof j s.toString) job

def Job.readPair (table : MachineTable) (statement proof : System.FilePath) : IO (Except String Job) := do
  match ← Job.readFile table false {} statement with
  | .error e => return .error e
  | .ok job => return (← Job.readFile table true job proof).bind Job.finishChecked

/-- A delivery needs a section for each function. During proof discovery
`--only` can ask about just one, given the other contracts. -/
def Job.checkSections (t : Job) (only : Option String) : Except String Unit := do
  if t.fns.isEmpty then throw "refused: the statement has no function"
  for f in t.fns do
    if (only.isNone || only == some f.name) && !t.sections.contains f.name then
      throw s!"refused: no proof section `for {f.name}`"
