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
  | _ => none

def readSExpr (text : String) : Except String SExpr :=
  match parseSexp text with
  | some [e] => match toSExpr e with
    | some e => pure e
    | none => throw s!"cannot read the expression {text}"
  | _ => throw s!"cannot read the expression {text}"

/-- `array ARRAY LO HI WHAT [all] [quiet]`: from byte LO to before byte HI the array holds the bytes of WHAT.
ARRAY: the name of a run given to write, or how many bytes from the stack pointer at entry an array of the frame begins. -/
def readArray (line run text : String) : Except String PlaceArray := do
  let bad := s!"refused: what a place says an array holds is said by two numbers and what it is: {line}"
  let some (lo :: hi :: what :: words) := parseSexp text | throw bad
  let (some lo, some hi, some what) := (toSExpr lo, toSExpr hi, toSExpr what) | throw s!"cannot read the expression {text}"
  let array := match readInt run with | some o => .inr o | none => .inl run
  match words with
  | [] => pure ⟨array, lo, hi, what, false, false⟩
  | [.atom "all"] => pure ⟨array, lo, hi, what, true, false⟩
  | [.atom "quiet"] => pure ⟨array, lo, hi, what, false, true⟩
  | [.atom "all", .atom "quiet"] => pure ⟨array, lo, hi, what, true, true⟩
  | _ => throw bad

inductive ProofBlock where
  | outside | place | check
  deriving BEq

structure Job where
  fns : List Fn := []               -- the statement's functions, in its order
  defs : List Def := []
  assumed : List (String × List String) := []  -- the functions that are not there and are assumed to keep a contract, each
                                    -- with the names that the definitions of its text have here, in their order
  sections : Std.HashSet String := {}  -- `for` headers, including those with no proof items
  cur : Option String := none       -- in the proof: the function the lines are for
  block : ProofBlock := .outside    -- fields belong only to the current declaration
  rowDict : Array Row := #[]        -- per-function sparse row table (`d CONST [COL:COEF ...]`)
  codePcs : Std.HashSet Nat := {}
  arm64 : Bool := false             -- the machine, where an object says it and not the lines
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

/-- How many bytes an array has, as a record says it: a number, or the name of an argument, and after it how many for each element where these are more than one. -/
def extent : List String → Except String Extent
  | [s] => return match recordNat s with | some n => .const n | none => .given s 1
  | [s, w] => match recordNat s, recordNat w with
    | none, some w => if w == 2 || w == 4 || w == 8 then return .given s w else throw "refused: an element of an array has 1, 2, 4 or 8 bytes"
    | _, _ => throw "refused: how many bytes an array has is not read"
  | _ => throw "refused: how many bytes an array has is not read"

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
  | e => s!"(other {repr e})"
where items : SExpr → String
  | .cons a rest => " " ++ shown a ++ items rest
  | _ => ""

def statementKinds : List String := ["assume", "fn", "machine", "i", "arg", "returns", "retbelow", "retfrom", "left", "ask", "postfact", "result", "ensures", "needs", "align", "disjoint", "same_or_disjoint", "may_overlap", "hidden", "traceexpr", "resultdep", "argregs", "retreg", "keeps", "keepsvec", "stack", "stackbits", "stacklin", "fndecreases", "def"]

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
  | "assume" :: name :: ours =>
    if t.assumed.any (fun a => a.1 == name) then throw s!"refused: two functions are named {name}"
    else pure { t with assumed := t.assumed ++ [(name, ours)] }
  | ["fn", name] =>
    if t.fns.any (fun g => g.name == name) then throw s!"refused: two functions are named {name}"
    else pure { t with fns := t.fns ++ [{ name, features := table.features, contract := { args := [], returns := none, stack := 0, arm64 := t.arm64 } }], codePcs := {}, hasStack := false }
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
    if !row.ways.any (·.need == need) then
      let fdesc := match need with | some w => s!"`{w}`" | none => "none"
      throw s!"refused: instruction `{insText}` has feature {fdesc}, which no encoding of its row carries"
    let (some a, some b) := (recordNat a, recordNat b) | throw s!"cannot read {line}"
    if t.codePcs.contains a then throw s!"refused: duplicate instruction at pc {a}"
    else do
      let t' ← onLastE fun g => do
        let mayName := row.effect.any fun | .jump .. | .call .. | .callLink .. => true | _ => false      -- (a function)
        for (letter, name) in bind do
          if isRegisterLetter letter then discard (regOn g.contract.arm64 name)
          else if isNumberLetter letter && !mayName && (readInt name).isNone then throw s!"refused: {name} is no number: {insText}"
        pure { g with code := (a, ⟨row.effect, bind, b, need⟩) :: g.code }
      pure { t' with codePcs := t.codePcs.insert a }
  | ["arg", name, "number"] => onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .number)] } }
  | "arg" :: name :: use :: size =>
    match [("bytes", Mode.read), ("out", .out), ("inout", .inout)].lookup use with
    | some m => do
      let n ← extent size
      onLast fun g => { g with contract := { g.contract with args := g.contract.args ++ [(name, .array m n)] } }
    | none => throw s!"refused: {line}"
  | ["needs", what] =>
    if (table.features.lookup what).isNone then throw s!"refused: unknown processor feature `{what}`"
    else onLast fun g => { g with contract := { g.contract with needs := g.contract.needs ++ [what] } }
  | "ask" :: _ => do
    let e ← readSExpr (rest line 1)
    onLast fun g => { g with contract := { g.contract with asks := g.contract.asks ++ [e] } }
  | ["retbelow", value] | ["retfrom", value] => onLastE fun g => do
    let some n := recordNat value | throw s!"cannot read {line}"
    let b := g.contract.retRange
    let upper := fields.head? == some "retbelow"
    if !g.contract.givesNumber || n == 0 || n ≥ M64 || value != toString n || b.lo != 0 ||
        (if upper then b.hi.isSome else n ≥ b.hi.getD M64) then
      throw s!"refused: invalid result interval: {line}"
    let bounds := if upper then { b with hi := some n } else { b with lo := n }
    pure { g with contract := { g.contract with retRange := bounds } }
  | ["left", name, run, off, sz] => match recordNat off, recordNat sz with
    | some off, some sz => onLast fun g => { g with contract := { g.contract with places := g.contract.places ++ [(name, run, off, sz)] } }
    | _, _ => throw s!"cannot read {line}"
  | ["align", name, n] => match recordNat n with
    | some n => if n > 0 then onLast fun g => { g with contract := { g.contract with aligns := g.contract.aligns ++ [(name, n)] } }
                else throw s!"cannot read {line}"
    | none => throw s!"cannot read {line}"
  | ["disjoint", a, b, n] => match recordNat n with
    | some n => if n > 0 then onLast fun g => { g with contract := { g.contract with disjoint := g.contract.disjoint ++ [(a, b, n)] } }
                else throw s!"cannot read {line}"
    | none => throw s!"cannot read {line}"
  | ["same_or_disjoint", a, b] => onLast fun g => { g with contract := { g.contract with shared := g.contract.shared ++ [(a, b, false)] } }
  | ["may_overlap", a, b] => onLast fun g => { g with contract := { g.contract with shared := g.contract.shared ++ [(a, b, true)] } }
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
  | "postfact" :: _ => onLastE fun g => do
    let e ← readSExpr (rest line 1)
    pure { g with contract := { g.contract with postFacts := g.contract.postFacts ++ [e] } }
  | "def" :: name :: more =>
    let params := more.takeWhile (· ≠ "=")
    if t.defs.any (fun d => d.name == name) then throw s!"refused: duplicate definition {name}"
    else if native name then throw s!"refused: {name} has a meaning already"
    else if ¬ params.Nodup then throw s!"refused: two parameters of {name} have one name"
    else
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
      if p.places.any (·.1 == name) then throw s!"refused: a place gives the name {name} twice: {line}"
      let r ← regOn g.contract.arm64 reg
      let names ← nameOnce "place" line name reg r p.names p.frameVars
      pure { p with names := names }
  | ["slot", name, off] => match readInt off with
    | some o =>
      if t.block == .check then inCheckE fun _ c => do
        let slots ← slotOnce "check" line name o c.names c.frameVars
        pure { c with frameVars := slots }
      else inPlaceE fun _ p => do
        if p.places.any (·.1 == name) then throw s!"refused: a place gives the name {name} twice: {line}"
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
  | "drop_array" :: run :: runs => inPlace fun p => { p with dropArrays := p.dropArrays ++ run :: runs }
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
  | "array" :: run :: _ => inPlaceE fun _ p => do pure { p with arrays := p.arrays ++ [← readArray line run (rest line 2)] }
  | ["at", name, run, off, sz] | ["at", name, run, off, sz, "quiet"] =>
    let quiet := fields.length == 6
    let arr := match readInt run with | some o => .inr o | none => .inl run
    match recordNat off, recordNat sz with
    | some off, some sz =>
      if !(sz == 1 || sz == 2 || sz == 4 || sz == 8) then throw s!"cannot read {line}"
      else inPlaceE fun _ p => do
        if p.names.any (·.1 == name) || p.frameVars.any (·.1 == name) || p.places.any (·.1 == name) then
          throw s!"refused: a place gives the name {name} twice: {line}"
        pure { p with places := p.places ++ [(name, arr, off, sz, quiet)] }
    | _, _ => throw s!"cannot read {line}"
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
  { t with fns := t.fns.map fun g =>
      { g with code := g.code.reverse, proof := g.proof.reverse,
               contract := { g.contract with defs := if g.contract.asks.all (closedSExpr []) then [] else t.defs } } }

def Job.finishChecked (t : Job) : Except String Job := do
  -- Resolve names after all arguments are in scope. Each must denote
  -- one register; a missing name must not drop a length or a term.
  for f in t.fns do
    let c := f.contract
    if c.args.length > c.argRegs.length then throw s!"refused: too many arguments in `{f.name}`"
    if ¬ (c.args.map Prod.fst).Nodup then throw s!"refused: duplicate argument in `{f.name}`"
    for (_, kind) in c.args do
      match kind with
      | .array _ (.given len _) =>
        if !(c.args.any fun | (n, .number) => n == len | _ => false) then
          throw s!"refused: length `{len}` is not a number argument in `{f.name}`"
      | _ => pure ()
    if !c.asks.all (·.isAssertOk fun x => c.args.any fun (n, k) => n == x && (match k with | .array .out _ => false | _ => true)) then
      throw s!"refused: an `ask` of `{f.name}` that is no comparison of what it is given"
    for (name, run, off, sz) in c.places do
      if !(c.outs.any fun o => o.1 == run && o.2.2.const?.any (off + sz ≤ ·)) || !(sz == 1 || sz == 2 || sz == 4 || sz == 8) || c.args.any (·.1 == name) then
        throw s!"refused: no such place in what `{f.name}` writes: `{name}`"
    if !c.postFacts.isEmpty then
      let results := if c.givesNumber then "result" :: c.result.toList else []
      if let some name := results.find? fun r => c.args.any (·.1 == r) then
        throw s!"refused: parameter `{name}` collides with return name in `postfact` of `{f.name}`"
      if !c.postFacts.all (·.isAssertOk fun x => results.contains x || c.places.any (·.1 == x) || c.args.any fun (n, k) => n == x && (match k with | .array .out _ => false | _ => true)) then
        throw s!"refused: a `postfact` of `{f.name}` that is no comparison of what it is given, of its result and of places in what it writes"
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
    if (only.isNone || only == some f.name) && !t.sections.contains f.name && (t.assumed.lookup f.name).isNone then
      throw s!"refused: no proof section `for {f.name}`"
