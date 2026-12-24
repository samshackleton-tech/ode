/-!
# How a table's instructions are written, in words and in bytes

The row of a decoded instruction is a list of words and brackets, `.add 64 (.reg .rax) (.imm 0x1)`.

Under a row of a table stand the ways its instances are written, one a line: `= ENCODING ; OPERANDS`. The heads of
`../core/x86.tab` and `../arm64/arm64.tab` explain the notation. `Way.write` gives the bytes of an instance in one of these
ways. Bytes are taken for an instruction only if they are what `Way.write` gives for it (`Decode.lean`).

The ways that name read-only data are left out: an object has none.
-/
namespace Ode

/-- Nested lists of words: how a decoded instruction, and a row's ROW, are written. -/
inductive Sexp where
  | atom (s : String)
  | list (l : List Sexp)
  deriving Repr, Inhabited

def blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Words and brackets. -/
def sexpTokens (text : String) : List String :=
  let flush (word : List Char) (out : List String) := if word.isEmpty then out else String.ofList word.reverse :: out
  let rec go : List Char → List Char → List String → List String
    | [], word, out => (flush word out).reverse
    | c :: cs, word, out =>
      if c == '(' || c == ')' then go cs [] (String.singleton c :: flush word out)
      else if blank c then go cs [] (flush word out)
      else go cs (c :: word) out
  go text.toList [] []

def parseSexp (text : String) : Option (List Sexp) :=
  let step (st : Option (List (List Sexp))) (t : String) : Option (List (List Sexp)) :=
    match st with
    | none => none
    | some stack =>
      if t == "(" then some ([] :: stack)
      else if t == ")" then
        match stack with
        | done :: top :: rest => some ((Sexp.list done.reverse :: top) :: rest)
        | _ => none
      else match stack with
        | top :: rest => some ((Sexp.atom t :: top) :: rest)
        | [] => none
  match (sexpTokens text).foldl step (some [[]]) with
  | some [top] => some top.reverse
  | _ => none

namespace Enc

/-- What the placeholders of a row are in an instance: a register's number, or a number of 64 bits. -/
abbrev Inst := List (String × Nat)

/-- What a field of an instruction holds: what a placeholder is, or always this number. -/
inductive Val where
  | hole (name : String)
  | num (n : Nat)
  deriving Repr, Inhabited, BEq

/-- What a field of an AArch64 instruction word holds, if its placeholder is `v`. -/
inductive How where
  | is            -- v
  | times (k : Nat)   -- v / k
  | less (k : Nat)    -- k - v
  | target            -- how many instructions v lies ahead, with a sign
  deriving Repr, Inhabited, BEq

structure Field where
  hole : String
  low : Nat
  width : Nat
  how : How := .is
  deriving Repr, Inhabited, BEq

/-- An AArch64 instruction word: its bits outside the fields, and the fields. -/
structure Word where
  value : Nat
  mask : Nat
  fields : List Field
  deriving Repr, Inhabited, BEq

/-- An x86-64 encoding. The lists say what a field of the ModRM byte, of a prefix or of the opcode holds, or a number after it:
all of a list are the same thing, and an empty list is a field that is not there. -/
structure Code where
  prefix_ : String := ""          -- "", "VEX" or "EVEX"
  pp : Nat := 0                   -- the byte 66 or F3 before it; in a VEX or EVEX prefix 1 or 2
  wide : Bool := false            -- W
  map : Nat := 0                  -- after which bytes the opcode stands: none, 0F, 0F 38, 0F 3A
  long : Bool := false            -- a vector of 512 bits
  opcode : Nat := 0
  modrm : Bool := false
  digit : Option Nat := none
  size : Nat := 0                 -- of the number, or the distance of a jump, that comes last
  signed : Bool := false
  below : Nat := 18446744073709551616
  scale : Nat := 1                -- the unit of a one-byte displacement
  reg : List Val := []
  rm : List Val := []
  base : List Val := []
  index : List Val := []
  disp : List Val := []
  vvvv : List Val := []
  added : List Val := []          -- to the opcode
  mask : List Val := []
  number : List Val := []
  target : List Val := []
  reg8 : Bool := false            -- `reg` is a register's low byte
  rm8 : Bool := false
  fixed : List (String × Nat) := []   -- placeholders that are always this
  deriving Repr, Inhabited, BEq

inductive Form where
  | just (bytes : List Nat)
  | word (w : Word)
  | code (c : Code)
  deriving Repr, Inhabited, BEq

structure Way where
  form : Form
  callee : Option String := none      -- the placeholder that stands for the function called
  decimal : List String := []         -- the numbers that the decoded row has in decimal
  need : Option String := none
  deriving Repr, Inhabited, BEq

/-! ## Writing -/

/-- `size` bytes of a number, the lowest first. -/
def bytesOf : Nat → Nat → List Nat
  | 0, _ => []
  | size + 1, n => n % 256 :: bytesOf size (n / 256)

/-- The number in `size` bytes at a place, the lowest first. -/
def le (bytes : ByteArray) (at_ size : Nat) : Option Nat :=
  if at_ + size ≤ bytes.size then some ((List.range size).foldr (fun i n => n * 256 + (bytes.get! (at_ + i)).toNat) 0) else none

/-- What the placeholders and numbers of a field are, if that is one thing. An empty field: none. -/
def fieldOf (inst : Inst) : List Val → Option (Option Nat)
  | [] => some none
  | v :: more => do
    let n ← match v with | .hole h => inst.lookup h | .num n => some n
    if (more.all fun v => (match v with | .hole h => inst.lookup h | .num n => some n) == some n) then some (some n) else none

def isGeneral (h : String) : Bool := h == "D" || h == "S" || h == "B" || h == "P"
def isVector (h : String) : Bool := h == "X" || h == "Y" || h == "Z"

def Field.write (f : Field) (inst : Inst) (at_ : Nat) : Option Nat := do
  let v ← inst.lookup f.hole
  if isGeneral f.hole && (v ≥ 31 || v == 18) then none       -- 31 is no general register, and 18 is the platform's
  let x ← match f.how with
    | .is => some v
    | .times k => if v % k == 0 then some (v / k) else none
    | .less k => if v ≤ k then some (k - v) else none
    | .target =>
      let d : Int := (v : Int) - at_
      if d % 4 == 0 && -(2 ^ (f.width - 1) : Int) ≤ d / 4 && d / 4 < (2 ^ (f.width - 1) : Int) then some ((d / 4) % (2 ^ f.width : Int)).toNat else none
  if x < 2 ^ f.width then some (x * 2 ^ f.low) else none

def Word.write (w : Word) (inst : Inst) (at_ : Nat) : Option (List Nat) := do
  let fields ← w.fields.mapM fun f => f.write inst at_
  return bytesOf 4 (fields.foldl (· + ·) w.value)

/-- The number of a register, if this encoding has a place for it. -/
def Code.register (c : Code) (inst : Inst) (vs : List Val) : Option Nat := do
  let n := (← fieldOf inst vs).getD 0
  let top := match vs with
    | .hole h :: _ => if h == "M" then 8 else if isVector h && c.prefix_ == "EVEX" then 32 else 16
    | _ => 16
  if n < top then some n else none

def signed64 (n : Nat) : Int := if n < 9223372036854775808 then n else (n : Int) - 18446744073709551616

/-- The ModRM byte and what belongs to it: (these bytes, the bits X and B of the prefix). -/
def Code.operand (c : Code) (inst : Inst) (reg : Nat) : Option (List Nat × Nat × Nat) := do
  let low := reg % 8 * 8
  if c.base.isEmpty then
    if !c.modrm then return ([], 0, (← c.register inst c.added) / 8)
    let rm ← c.register inst c.rm
    return ([192 + low + rm % 8], rm / 16, rm / 8 % 2)
  let base ← c.register inst c.base
  let disp := signed64 (← (← fieldOf inst c.disp))
  let index ← if c.index.isEmpty then some none else (c.register inst c.index).map some
  if index == some 4 || disp < -2147483648 || 2147483648 ≤ disp then none        -- 4 there says: no index
  let sib := if index.isNone && base % 8 != 4 then [] else [(index.getD 4) % 8 * 8 + base % 8]
  let rm := if sib.isEmpty then base % 8 else 4
  let units := disp / (c.scale : Int)
  let (mod, tail) :=
    if disp == 0 && base % 8 != 5 then (0, [])
    else if disp % (c.scale : Int) == 0 && -128 ≤ units && units ≤ 127 then (1, bytesOf 1 (units % 256).toNat)
    else (2, bytesOf 4 (disp % 4294967296).toNat)
  return ((mod * 64 + low + rm) :: (sib ++ tail), index.getD 0 / 8, base / 8)

/-- The bytes before the opcode. -/
def Code.head (c : Code) (reg v k x b : Nat) (rex : Bool) : List Nat :=
  let w := if c.wide then 1 else 0
  if c.prefix_ == "VEX" then
    let last := (15 - v % 16) * 8 + c.pp
    if x == 0 && b == 0 && w == 0 && c.map == 1 then [197, (1 - reg / 8 % 2) * 128 + last]
    else [196, (1 - reg / 8 % 2) * 128 + (1 - x) * 64 + (1 - b) * 32 + c.map, w * 128 + last]
  else if c.prefix_ == "EVEX" then
    [98, (1 - reg / 8 % 2) * 128 + (1 - x) * 64 + (1 - b) * 32 + (1 - reg / 16) * 16 + c.map,
     w * 128 + (15 - v % 16) * 8 + 4 + c.pp, (if c.long then 64 else 0) + (1 - v / 16) * 8 + k]
  else
    let bits := w * 8 + reg / 8 % 2 * 4 + x * 2 + b
    (if c.pp == 0 then [] else [c.pp]) ++ (if bits != 0 || rex then [64 + bits] else []) ++
      (match c.map with | 0 => [] | 1 => [15] | 2 => [15, 56] | _ => [15, 58])

def Code.write (c : Code) (inst : Inst) (at_ : Nat) : Option (List Nat) := do
  if !(c.fixed.all fun (h, v) => inst.lookup h == some v) then none
  let reg ← match c.digit with | some d => some d | none => c.register inst c.reg
  let v ← c.register inst c.vvvv
  let k ← c.register inst c.mask
  let added ← c.register inst c.added
  if !c.mask.isEmpty && k == 0 then none                                        -- 0 there says: no mask
  let (tail, x, b) ← c.operand inst reg
  -- the low byte of rsp, rbp, rsi and rdi has its name only after a REX prefix
  let small := fun r => 4 ≤ r && r ≤ 7
  let rex := c.reg8 && small reg || c.rm8 && small ((← fieldOf inst c.rm).getD 0)
  let out := c.head reg v k x b rex ++ [c.opcode + added % 8] ++ tail
  if let some n := ← fieldOf inst c.number then
    let m := 256 ^ c.size
    if n ≥ c.below || n ≥ 18446744073709551616 then none
    if (if c.signed then signed64 n < -(m / 2 : Nat) || (m / 2 : Nat) ≤ signed64 n else n ≥ m) then none
    return out ++ bytesOf c.size n
  if let some to := ← fieldOf inst c.target then
    let d : Int := (to : Int) - (at_ + out.length + c.size : Nat)
    let m := 256 ^ c.size
    if d < -(m / 2 : Nat) || (m / 2 : Nat) ≤ d then none
    return out ++ bytesOf c.size (d % (m : Int)).toNat
  return out ++ List.replicate c.size 0                                         -- a call: a linker says how far

/-- The bytes of an instance of the way's row, written in this way. `at_`: the place of the instruction in its function. -/
def Way.write (w : Way) (inst : Inst) (at_ : Nat) : Option (List Nat) :=
  match w.form with
  | .just bytes => some bytes
  | .word f => f.write inst at_
  | .code c => c.write inst at_

/-- A jump to a function, which a linker sets: the same way, with zeros where the distance is. (A conditional jump of AArch64
has no room for any distance, and a linker would write over its condition.) -/
def Way.toFunction (w : Way) : Option Way :=
  match w.form with
  | .word f => (f.fields.find? fun f => f.how == .target && f.width == 26).map fun t => { w with form := .word { f with fields := f.fields.filter (· != t) }, callee := some t.hole }
  | .code c => match c.target, c.size with
    | [.hole h], 4 => some { w with form := .code { c with target := [] }, callee := some h }
    | _, _ => none
  | .just _ => none

/-! ## The decoded row -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- A word of a row in this instance. -/
def Way.fillAtom (w : Way) (arm : Bool) (inst : Inst) (callee : String) (t : String) : String :=
  let name := String.ofList (t.toList.drop 1)
  if t.startsWith "." && isGeneral name then
    match inst.lookup name with
    | some r => "." ++ (if arm then s!"x{r}" else ("rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".splitOn " ").getD r "")
    | none => t
  else if w.callee == some t then callee
  else match inst.lookup t with
    | some n => if isVector t || t == "M" || w.decimal.contains t then toString n else hex n
    | none => t

mutual
  def Way.fill (w : Way) (arm : Bool) (inst : Inst) (callee : String) : Sexp → Sexp
    | .atom t => .atom (w.fillAtom arm inst callee t)
    | .list l => .list (w.fillAll arm inst callee l)
  def Way.fillAll (w : Way) (arm : Bool) (inst : Inst) (callee : String) : List Sexp → List Sexp
    | [] => []
    | p :: more => w.fill arm inst callee p :: w.fillAll arm inst callee more
end

/-! ## The lines of a table -/

private def hexByte (t : String) : Option Nat :=
  match t.toList with
  | [a, b] => do
    let digit := fun (c : Char) => if c.isDigit then some (c.toNat - 48) else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
    return (← digit a) * 16 + (← digit b)
  | _ => none

private def general : List String := "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".splitOn " "

private def readVals (s : String) : List Val :=
  (s.splitOn ",").map fun x => match general.idxOf? x, x.toNat? with
    | some r, _ => .num r
    | none, some n => .num n
    | none, none => .hole x

/-- `= BITS ; NOTES` of AArch64's table. -/
def readWord (bits : String) (notes : List String) : Except String Way := do
  let cs := bits.toList
  let mut value := 0
  let mut mask := 0
  let mut letters : List (Char × Nat × Nat) := []             -- each with its lowest bit and its width
  for (c, k) in cs.zipIdx do
    let bit := 31 - k
    if c == '0' || c == '1' then
      mask := mask + 2 ^ bit
      if c == '1' then value := value + 2 ^ bit
    else match letters.lookup c with
      | some (low, width) =>
        if low != bit + 1 then throw s!"the table: the places of {c} do not lie together in {bits}"
        letters := letters.map fun (d, p) => if d == c then (d, bit, width + 1) else (d, p)
      | none => letters := letters ++ [(c, bit, 1)]
  let mut fields : List Field := []
  let mut callee : Option String := none
  let mut need : Option String := none
  let place := fun (c : Char) => match letters.lookup c with | some p => .ok p | none => .error s!"the table: no field {c} in {bits}"
  for (c, low, width) in letters do
    if c.isUpper then fields := fields ++ [{ hole := String.singleton c, low, width }]
  let mut told : List Char := []
  for note in notes do
    match note.splitOn "=" with
    | ["needs", w] => need := some w
    | ["call", h] => callee := some h
    | ["pc", h] =>
      let c := h.toList.headD ' ' |>.toLower
      let (low, width) ← place c
      told := c :: told
      fields := fields ++ [{ hole := h, low, width, how := .target }]
    | [h, rule] =>
      let (c, how) ← match rule.toList with
        | [c] => pure (c, How.is)
        | c :: '*' :: k => match (String.ofList k).toNat? with | some k => pure (c, How.times k) | none => throw s!"the table: {note}"
        | _ => match rule.splitOn "-" with
          | [k, c] => match k.toNat?, c.toList with | some k, [c] => pure (c, How.less k) | _, _ => throw s!"the table: {note}"
          | _ => throw s!"the table: {note}"
      let (low, width) ← place c
      told := c :: told
      fields := fields ++ [{ hole := h, low, width, how }]
    | _ => throw s!"the table: the note {note}"
  if letters.any fun (c, _) => c.isLower && !told.contains c then throw s!"the table: a field that no note explains, in {bits}"
  return { form := .word { value, mask, fields := fields.filter fun f => callee != some f.hole }, callee, need }

/-- `= ENCODING ; OPERANDS` of x86-64's table. None: it names read-only data. -/
def readCode (encoding : List String) (operands : List String) : Except String (Option Way) := do
  if operands.isEmpty then
    if let some bytes := encoding.mapM hexByte then return some { form := .just bytes }
  let mut c : Code := {}
  let mut t := encoding
  let bad := fun {α : Type} (x : String) => (.error s!"the table: {x} in {" ".intercalate encoding}" : Except String α)
  match t with
  | first :: more =>
    if first.startsWith "VEX." || first.startsWith "EVEX." then
      for part in first.splitOn "." do
        match part with
        | "VEX" | "EVEX" => c := { c with prefix_ := part }
        | "128" => pure () | "512" => if c.prefix_ == "EVEX" then c := { c with long := true } else discard (bad (α := Unit) part)
        | "66" => c := { c with pp := 1 } | "F3" => c := { c with pp := 2 }
        | "0F" => c := { c with map := 1 } | "0F38" => c := { c with map := 2 } | "0F3A" => c := { c with map := 3 }
        | "W0" => pure () | "W1" => c := { c with wide := true }
        | _ => discard (bad (α := Unit) part)
      t := more
    else
      if first == "66" || first == "F3" then c := { c with pp := (hexByte first).getD 0 }; t := more
      if t.head? == some "REX.W" then c := { c with wide := true }; t := t.drop 1
      if t.head? == some "0F" then
        c := { c with map := 1 }; t := t.drop 1
        let two := (t[1]?.bind fun x => hexByte (String.ofList (x.toList.take 2))).isSome
        if two && (t.head? == some "38" || t.head? == some "3A") then
          c := { c with map := if t.head? == some "38" then 2 else 3 }; t := t.drop 1
  | [] => discard (bad (α := Unit) "nothing")
  match t with
  | op :: more =>
    let some n := hexByte (String.ofList (op.toList.take 2)) | bad op
    c := { c with opcode := n }; t := more
  | [] => discard (bad (α := Unit) "no opcode")
  if let some m := t.head? then
    if m.startsWith "/" then
      c := { c with modrm := true, digit := (String.ofList (m.toList.drop 1)).toNat? }; t := t.drop 1
  let mut decimal : List String := []
  let kind := t.head?.getD ""
  if let some (size, signed) := [("ib", 1, false), ("cb", 1, false), ("sb", 1, true), ("id", 4, false), ("sd", 4, true), ("iq", 8, false), ("rel8", 1, true), ("rel32", 4, true)].lookup kind then
    c := { c with size, signed }; t := t.drop 1
  if let some m := t.head? then
    if m.startsWith "d8*" then c := { c with scale := (String.ofList (m.toList.drop 3)).toNat?.getD 1 }; t := t.drop 1
  if !t.isEmpty then discard (bad (α := Unit) (" ".intercalate t))
  let mut callee : Option String := none
  let mut need : Option String := none
  for o in operands do
    let [l, r] := o.splitOn "=" | bad o
    match l with
    | "reg" => c := { c with reg := readVals r } | "reg8" => c := { c with reg := readVals r, reg8 := true }
    | "rm" => c := { c with rm := readVals r } | "rm8" => c := { c with rm := readVals r, rm8 := true }
    | "vvvv" => c := { c with vvvv := readVals r } | "k" => c := { c with mask := readVals r } | "r" => c := { c with added := readVals r }
    | "imm" =>
      let (r, below) := match r.splitOn "<" with | [r, n] => (r, n.toNat?) | _ => (r, none)
      c := { c with number := readVals r, below := below.getD c.below }
      if kind == "cb" then decimal := decimal ++ r.splitOn ","
    | "rel" => c := { c with target := readVals r }
    | "mem" => match r.splitOn "+" with
      | [b, n] => c := { c with base := readVals b, disp := readVals n }
      | [b, s, n] => c := { c with base := readVals b, index := readVals s, disp := readVals n }
      | _ => discard (bad (α := Unit) o)
    | "needs" => need := some r
    | "call" => callee := some r
    | "data" | "data1" | "data4" | "data16" => return none
    | _ =>
      let [.num n] := readVals r | bad o
      c := { c with fixed := c.fixed ++ [(l, n)] }
      if !isGeneral l then decimal := decimal ++ [l]
  return some { form := .code c, callee, decimal, need }

/-- One line of a table that says how its row's instances are written. -/
def readWay (line : String) : Except String (Option Way) := do
  let split := fun (s : String) => (s.splitOn " ").filter (· != "")
  let (enc, ops) := match line.splitOn ";" with | [e, o] => (e, split o) | _ => (line, [])
  let bits := (split enc).foldl (· ++ ·) ""
  if bits.length == 32 && bits.toList.all (fun c => c == '0' || c == '1' || c.isAlpha) then return some (← readWord bits ops)
  readCode (split enc) ops

end Enc

end Ode
