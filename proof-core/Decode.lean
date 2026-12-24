import Machine
/-!
# Which instructions the bytes of a function are

`guess` looks for a way of the table that may have written the bytes at a place, and for what its placeholders are. Nothing in
it is relied on. A guess is taken only if `Way.write` gives those very bytes for it, and if the row is the first of the table
that the instruction is an instance of (`instrAt`).
-/
namespace Ode.Decode

open Enc

def sext (n bits : Nat) : Nat := if n < 2 ^ (bits - 1) then n else n + 18446744073709551616 - 2 ^ bits

/-! ## A guess -/

/-- Each placeholder with what its fields hold; none if a placeholder would be two things, or a fixed field something else. -/
def bindAll : List (List Val × Nat) → Inst → Option Inst
  | [], inst => some inst
  | ([], _) :: more, inst => bindAll more inst
  | (.num n :: vs, v) :: more, inst => if n == v then bindAll ((vs, v) :: more) inst else none
  | (.hole h :: vs, v) :: more, inst =>
    match inst.lookup h with
    | some old => if old == v then bindAll ((vs, v) :: more) inst else none
    | none => bindAll ((vs, v) :: more) (inst ++ [(h, v)])
termination_by l => l.foldr (fun p n => p.1.length + 1 + n) 0

def guessWord (w : Word) (code : ByteArray) (at_ : Nat) : Option (Inst × Nat) := do
  let n ← le code at_ 4
  if n &&& w.mask != w.value then none
  let inst ← bindAll (w.fields.map fun f =>
    let v := n / 2 ^ f.low % 2 ^ f.width
    ([.hole f.hole], match f.how with
      | .is => v
      | .times k => v * k
      | .less k => k - v
      | .target => ((at_ : Int) + 4 * (if v < 2 ^ (f.width - 1) then (v : Int) else (v : Int) - 2 ^ f.width)).toNat)) []
  return (inst, 4)

/-- The bytes before an opcode: the kind of prefix, pp, the map, the bits W, R, R', X, B and the fields vvvv and k; and where the opcode is. -/
structure Head where
  prefix_ : String := ""
  pp : Nat := 0
  map : Nat := 0
  wide : Bool := false
  r : Nat := 0
  x : Nat := 0
  b : Nat := 0
  v : Nat := 0
  k : Nat := 0
  at_ : Nat

def head (code : ByteArray) (at_ : Nat) : Option Head := do
  let byte := fun i => le code (at_ + i) 1
  let first ← byte 0
  if first == 98 then
    let (p, q, s) := (← byte 1, ← byte 2, ← byte 3)
    return { prefix_ := "EVEX", pp := q % 4, map := p % 8, wide := q ≥ 128, r := (1 - p / 128) * 8 + (1 - p / 16 % 2) * 16, x := 1 - p / 64 % 2, b := 1 - p / 32 % 2,
             v := 15 - q / 8 % 16 + (1 - s / 8 % 2) * 16, k := s % 8, at_ := at_ + 4 }
  if first == 197 then
    let p ← byte 1
    return { prefix_ := "VEX", pp := p % 4, map := 1, r := (1 - p / 128) * 8, v := 15 - p / 8 % 16, at_ := at_ + 2 }
  if first == 196 then
    let (p, q) := (← byte 1, ← byte 2)
    return { prefix_ := "VEX", pp := q % 4, map := p % 32, wide := q ≥ 128, r := (1 - p / 128) * 8, x := 1 - p / 64 % 2, b := 1 - p / 32 % 2, v := 15 - q / 8 % 16, at_ := at_ + 3 }
  let (pp, at_) := if first == 102 || first == 243 then (first, at_ + 1) else (0, at_)
  let next ← le code at_ 1
  let (rex, at_) := if 64 ≤ next && next < 80 then (next - 64, at_ + 1) else (0, at_)
  let (map, at_) := if le code at_ 1 != some 15 then (0, at_)
    else match le code (at_ + 1) 1 with | some 56 => (2, at_ + 2) | some 58 => (3, at_ + 2) | _ => (1, at_ + 1)
  return { pp, map, wide := rex ≥ 8, r := rex / 4 % 2 * 8, x := rex / 2 % 2, b := rex % 2, at_ }

def guessCode (c : Code) (h : Head) (code : ByteArray) (at_ : Nat) : Option (Inst × Nat) := do
  let op ← le code h.at_ 1
  if h.prefix_ != c.prefix_ || h.pp != c.pp || h.map != c.map then none
  let mut p := h.at_ + 1
  let mut found : List (List Val × Nat) := [(c.vvvv, h.v), (c.mask, h.k), (c.added, op % 8 + 8 * h.b)]
  if c.modrm then
    let m ← le code p 1
    p := p + 1
    found := (c.reg, m / 8 % 8 + h.r) :: found
    let (mod, low) := (m / 64, m % 8)
    if mod == 3 then found := (c.rm, low + 8 * h.b + if c.prefix_ == "EVEX" then 16 * h.x else 0) :: found
    else
      let mut base := low
      if low == 4 then
        let s ← le code p 1
        p := p + 1
        base := s % 8
        found := (c.index, s / 8 % 8 + 8 * h.x) :: found
      let size := if mod == 0 then 0 else if mod == 1 then 1 else 4
      let d := sext (← le code p size) (8 * size)
      p := p + size
      found := (c.base, base + 8 * h.b) :: (c.disp, if mod == 1 then d * c.scale % 18446744073709551616 else if mod == 0 then 0 else d) :: found
  let n ← le code p c.size
  p := p + c.size
  found := (c.number, if c.signed then sext n (8 * c.size) else n) :: found
  if !c.target.isEmpty then
    let to : Int := ((p - at_ : Nat) : Int) + at_ + signed64 (sext n (8 * c.size))
    if to < 0 then none
    found := (c.target, to.toNat) :: found
  return (← bindAll found c.fixed, p - at_)

def guess (w : Way) (h : Option Head) (code : ByteArray) (at_ : Nat) : Option (Inst × Nat) :=
  match w.form with
  | .just bytes => some ([], bytes.length)
  | .word f => guessWord f code at_
  | .code c => h.bind fun h => guessCode c h code at_

/-! ## What is taken -/

/-- The function called at a place: the relocations say it. -/
abbrev Calls := Nat → Option String

/-- The way, and the row in its words, if the way `w` of the row `r` wrote what stands at `at_` in the bytes of a function. -/
def written (arm : Bool) (calls : Calls) (code : ByteArray) (at_ : Nat) (r : TRow) (w : Way) (inst : Inst) (n : Nat) : Option (Way × List Sexp) :=
  -- the relocation of a call is where the distance would be
  let callee := calls (at_ + n - 4)
  if n == 0 || code.size < at_ + n then none
  else match (if w.callee.isSome == callee.isSome then some w else if callee.isSome then w.toFunction else none) with
    | none => none
    | some w =>
      if w.write inst at_ != some ((code.extract at_ (at_ + n)).toList.map UInt8.toNat) then none
      else some (w, w.fillAll arm inst (callee.getD "") r.pattern)

/-- What stands at `at_` in the bytes of a function, if the way `w` of the row `r` wrote it for this instance: the
instruction and its size. The first row of the table that an instruction is an instance of is its row. -/
def reading (table : MachineTable) (arm : Bool) (calls : Calls) (code : ByteArray) (at_ : Nat) (r : TRow) (w : Way) (inst : Inst) (n : Nat) :
    Option (Instr × Nat) :=
  match written arm calls code at_ r w inst n with
  | none => none
  | some (w, row) => match findRow table.rows row with
    | none => none
    | some (first, bind) => if first.name == r.name then some (⟨r.effect, bind, at_ + n, w.need⟩, n) else none

/-- What `take` makes of the first guess that it takes, for the ways of the table in their order. -/
def firstOf {α : Type} (table : MachineTable) (arm : Bool) (code : ByteArray) (at_ : Nat) (take : TRow → Way → Inst → Nat → Option α) : Option α :=
  let h := if arm then none else head code at_
  table.rows.toList.findSome? fun r => r.ways.findSome? fun w => do
    let (inst, n) ← guess w h code at_
    take r w inst n

def instrAt (table : MachineTable) (arm : Bool) (calls : Calls) (code : ByteArray) (at_ : Nat) : Option (Instr × Nat) :=
  firstOf table arm code at_ (reading table arm calls code at_)

/-- The instructions of a function, one after another, up to its last byte. -/
def instrs (table : MachineTable) (arm : Bool) (calls : Calls) (code : ByteArray) : Nat → Nat → Except String (List (Nat × Instr))
  | 0, _ => .error "refused: a function without an end"
  | fuel + 1, at_ =>
    if at_ == code.size then .ok []
    else match instrAt table arm calls code at_ with
      | none => .error s!"refused: at +{at_}, an instruction that is not in the table"
      | some (i, n) => (instrs table arm calls code fuel (at_ + n)).map ((at_, i) :: ·)

/-! ## For a reader -/

partial def text : Sexp → String
  | .atom s => s
  | .list l => "(" ++ " ".intercalate (l.map text) ++ ")"

/-- The instructions of a function, in the lines of a statement. -/
partial def lines (table : MachineTable) (arm : Bool) (calls : Calls) (code : ByteArray) (at_ : Nat := 0) : Except String (List String) := do
  if at_ ≥ code.size then return []
  match firstOf table arm code at_ fun r w inst n => do
    let _ ← reading table arm calls code at_ r w inst n
    let (w, row) ← written arm calls code at_ r w inst n
    return (s!"i {at_} {at_ + n} " ++ (w.need.map (s!"needs={·} ")).getD "" ++ " ".intercalate (row.map text), n)
  with
  | none => throw s!"refused: at +{at_}, an instruction that is not in the table"
  | some (line, n) => return line :: (← lines table arm calls code (at_ + n))

end Ode.Decode
