/-!
Independent pure-Lean model of ALL 184 encoding ways / 119 rows of `core/x86.tab`,
live `core/x86.tab` parser (`parseX86Tab`), canonical byte encoder (`encodeWay`),
and computable pure-Lean mirrors of `x86_decode_spec.ode`.
-/

namespace X86Tab

inductive PrefixKind where | lit | leg | vex | evex deriving DecidableEq, Repr
inductive ModKind where | none | rm | mem | memIdx | rip deriving DecidableEq, Repr
inductive RegLim where | none | gpr16 | vec32 | mask8 | fix0 | nonRsp deriving DecidableEq, Repr
inductive Byte8Kind where | none | reg | rm deriving DecidableEq, Repr
inductive SameKind where | none | eqReg | neReg | eqV | neV deriving DecidableEq, Repr
inductive ImmKind where | none | imm1 | imm4 | imm8 | below32 | below64 | fix (k : Nat) deriving DecidableEq, Repr

structure TabWay where
  wayId   : Nat
  rowId   : Nat
  name    : String
  need    : Nat          -- 0=none, 1=sse41, 2=avx, 3=avx2, 4=avx512, 5=sha
  kind    : PrefixKind
  lit     : List Nat     -- exact bytes iff kind = .lit
  pp      : Nat          -- leg: 0 or 0x66; vex/evex: 0,1,2
  map     : Nat          -- 0,1,2,3
  wbit    : Nat          -- 0 or 1
  lbit    : Nat          -- 0 or 2
  op      : Nat          -- opcode byte (base opcode if plus=true)
  plus    : Bool         -- opcode+r
  modKind : ModKind
  digit   : Option Nat   -- /0 .. /7 when ModRM.reg is fixed
  regLim  : RegLim       -- bound on ModRM.reg (or +r if plus=true)
  rmLim   : RegLim       -- bound on ModRM.rm (when modKind=.rm)
  hasV    : Bool         -- vvvv used
  hasK    : Bool         -- EVEX k1..k7 used
  scale8  : Nat          -- 1, 4, or 64 (for modKind=.mem/.memIdx)
  byte8   : Byte8Kind    -- minimal-REX low_byte rule
  same    : SameKind     -- first-row disambiguation
  imm     : ImmKind
  deriving DecidableEq, Repr

/-! ## Canonical byte encoder mirroring `core/encode.py` 1-to-1 -/

structure InstBind where
  reg     : Nat := 0     -- ModRM.reg or +r
  rm      : Nat := 0     -- ModRM.rm (mod=3)
  base    : Nat := 0     -- memory base GPR (0..15)
  idx     : Nat := 0     -- memory index GPR (0..15, != 4)
  disp    : Nat := 0     -- 32-bit two's-complement displacement (0..2^32-1)
  v       : Nat := 0     -- VEX/EVEX vvvv (0..15 or 0..31)
  k       : Nat := 0     -- EVEX mask k1..k7
  ripBytes : List Nat := [] -- 4 bytes for RIP-relative displacement
  immBytes : List Nat := [] -- 0, 1, 4, or 8 immediate / rel bytes
  deriving DecidableEq, Repr

def regLimOk : RegLim → Nat → Bool
  | .none, r => r == 0
  | .gpr16, r => r < 16
  | .vec32, r => r < 32
  | .mask8, r => r < 8
  | .fix0, r => r == 0
  | .nonRsp, r => r < 16 && r != 4

def encodeU32LE (d : Nat) : List Nat :=
  [d % 256, (d / 256) % 256, (d / 65536) % 256, (d / 16777216) % 256]

def rdU32LE (b : List Nat) (off : Nat) : Nat :=
  b.getD off 0 + b.getD (off + 1) 0 * 256 + b.getD (off + 2) 0 * 65536 + b.getD (off + 3) 0 * 16777216

def dispFits8 (d32 scale8 : Nat) : Bool :=
  d32 % scale8 == 0 && (d32 <= 127 * scale8 || d32 >= 4294967296 - 128 * scale8)

def disp8Byte (d32 scale8 : Nat) : Nat :=
  if d32 <= 127 * scale8 then d32 / scale8
  else 256 - (4294967296 - d32) / scale8

def encodeMemTail (reg3 base disp idx : Nat) (hasIdx : Bool) (scale8 : Nat) : Option (Nat × Nat × List Nat) :=
  if base ≥ 16 || disp ≥ 4294967296 then none
  else if hasIdx && (idx ≥ 16 || idx == 4) then none
  else if !hasIdx && idx != 0 then none
  else
    let base7 := base % 8
    let rx := if hasIdx then idx / 8 else 0
    let rb := base / 8
    let (low, sib) :=
      if hasIdx then (4, [(idx % 8) * 8 + base7])
      else if base7 == 4 then (4, [36])
      else (base7, [])
    let (md, dbytes) :=
      if disp == 0 && base7 != 5 then (0, [])
      else if dispFits8 disp scale8 then (1, [disp8Byte disp scale8])
      else (2, encodeU32LE disp)
    some (rx, rb, (md * 64 + reg3 * 8 + low) :: (sib ++ dbytes))

def bytesValid (bs : List Nat) : Bool :=
  bs.all fun x => x < 256

def immOk (ik : ImmKind) (bs : List Nat) : Bool :=
  if !bytesValid bs then false
  else match ik with
  | .none => bs.isEmpty
  | .imm1 => bs.length == 1
  | .imm4 => bs.length == 4
  | .imm8 => bs.length == 8
  | .below32 => match bs with | [x] => x < 32 | _ => false
  | .below64 => match bs with | [x] => x < 64 | _ => false
  | .fix k => match bs with | [x] => x == k | _ => false

def encodeWay (w : TabWay) (bnd : InstBind) : Option (List Nat) :=
  match w.kind with
  | .lit =>
    if bnd == {} then some w.lit else none
  | _ =>
    if !immOk w.imm bnd.immBytes then none
    else if w.hasK && (bnd.k == 0 || bnd.k ≥ 8) then none
    else if !w.hasK && bnd.k != 0 then none
    else if w.hasV && bnd.v ≥ (if w.kind == .evex then 32 else 16) then none
    else if !w.hasV && bnd.v != 0 then none
    else
      let regVal := match w.digit with | some d => d | none => bnd.reg
      let regOk :=
        match w.digit with
        | some _ => bnd.reg == 0
        | none => regLimOk w.regLim bnd.reg
      if !regOk then none
      else if w.plus && (bnd.rm != 0 || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || !bnd.ripBytes.isEmpty) then none
      else
        let rr := if w.plus then 0 else (regVal / 8) % 2
        let r2 := if w.plus then 0 else regVal / 16
        let reg3 := regVal % 8
        let lowByte0 := w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7
        let tailRes : Option (Nat × Nat × Bool × List Nat) :=
          match w.modKind with
          | .none =>
            if bnd.rm != 0 || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || !bnd.ripBytes.isEmpty then none
            else some (0, if w.plus then regVal / 8 else 0, lowByte0, [])
          | .rm =>
            if !regLimOk w.rmLim bnd.rm || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || !bnd.ripBytes.isEmpty then none
            else
              let sameOk :=
                match w.same with
                | .none => true
                | .eqReg => bnd.rm == regVal
                | .neReg => bnd.rm != regVal
                | .eqV => bnd.rm == bnd.v
                | .neV => bnd.rm != bnd.v
              if !sameOk then none
              else
                let lb := lowByte0 || (w.byte8 == .rm && 4 ≤ bnd.rm && bnd.rm ≤ 7)
                some (bnd.rm / 16, (bnd.rm / 8) % 2, lb, [192 + reg3 * 8 + bnd.rm % 8])
          | .rip =>
            if bnd.rm != 0 || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || bnd.ripBytes.length != 4 || !bytesValid bnd.ripBytes then none
            else some (0, 0, lowByte0, (reg3 * 8 + 5) :: bnd.ripBytes)
          | .mem =>
            if bnd.rm != 0 || !bnd.ripBytes.isEmpty then none
            else match encodeMemTail reg3 bnd.base bnd.disp bnd.idx false w.scale8 with
              | none => none
              | some (rx, rb, ts) => some (rx, rb, lowByte0, ts)
          | .memIdx =>
            if bnd.rm != 0 || !bnd.ripBytes.isEmpty then none
            else match encodeMemTail reg3 bnd.base bnd.disp bnd.idx true w.scale8 with
              | none => none
              | some (rx, rb, ts) => some (rx, rb, lowByte0, ts)
        match tailRes with
        | none => none
        | some (rx, rb, lowByte, tail) =>
          let opByte := if w.plus then w.op + reg3 else w.op
          let head : List Nat :=
            match w.kind with
            | .lit => []
            | .leg =>
              let ppB := if w.pp != 0 then [w.pp] else []
              let rexVal := w.wbit * 8 + rr * 4 + rx * 2 + rb
              let rexB := if rexVal != 0 || lowByte then [64 + rexVal] else []
              let mpB :=
                if w.map == 0 then []
                else if w.map == 1 then [15]
                else if w.map == 2 then [15, 56]
                else [15, 58]
              ppB ++ rexB ++ mpB
            | .vex =>
              let last := (15 - bnd.v % 16) * 8 + w.lbit * 4 + w.pp
              if rx == 0 && rb == 0 && w.wbit == 0 && w.map == 1 then
                [197, (1 - rr) * 128 + last]
              else
                [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + w.map, w.wbit * 128 + last]
            | .evex =>
              let p0 := (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - r2) * 16 + w.map
              let p1 := w.wbit * 128 + (15 - bnd.v % 16) * 8 + 4 + w.pp
              let p2 := w.lbit * 32 + (1 - bnd.v / 16) * 8 + bnd.k
              [98, p0, p1, p2]
          some (head ++ [opByte] ++ tail ++ bnd.immBytes)

/-! ## Live `core/x86.tab` parser inside Lean 4 -/

private def stripComment (line : String) : String :=
  match line.splitOn "#" with
  | s :: _ => s.trimAscii.toString
  | [] => ""

private def parseHexByte (s : String) : Option Nat :=
  match s.toList with
  | [c1, c2] =>
    let d (c : Char) : Option Nat :=
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
      else none
    match d c1, d c2 with
    | some a, some b => some (a * 16 + b)
    | _, _ => none
  | _ => none

private def parseNat (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (fun acc c =>
    if '0' ≤ c && c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

private def parseNeed (s : String) : Except String Nat :=
  match s with
  | "sse41" => .ok 1
  | "avx" => .ok 2
  | "avx2" => .ok 3
  | "avx512" => .ok 4
  | "sha" => .ok 5
  | _ => .error s!"x86.tab: unknown feature `{s}`"

private def isVecName (h : String) : Bool := h == "X" || h == "Y" || h == "Z"
private def isMaskName (h : String) : Bool := h == "M"

private def parseWayEntry (wayId rowId : Nat) (rowName : String) (wayText : String) : Except String TabWay := do
  let (encPart, opsPart) := match wayText.splitOn ";" with
    | [e] => (e.trimAscii.toString, "")
    | e :: o :: _ => (e.trimAscii.toString, o.trimAscii.toString)
    | [] => ("", "")
  let encToks := (encPart.splitOn " ").filter (· != "")
  let opToks := (opsPart.splitOn " ").filter (· != "")
  if opToks.isEmpty && !encToks.isEmpty && encToks.all (fun t => (parseHexByte t).isSome) then
    let bs ← encToks.mapM fun t => match parseHexByte t with
      | some b => .ok b
      | none => .error s!"bad hex byte {t}"
    return ⟨wayId, rowId, rowName, 0, .lit, bs, 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩
  let mut kind : PrefixKind := .leg
  let mut pp := 0
  let mut mp := 0
  let mut wbit := 0
  let mut lbit := 0
  let mut idx := 0
  let first := encToks.getD 0 ""
  if first.startsWith "VEX." || first.startsWith "EVEX." then
    kind := if first.startsWith "EVEX." then .evex else .vex
    for part in (first.splitOn ".").drop 1 do
      if part == "128" then lbit := 0
      else if part == "512" then lbit := 2
      else if part == "66" then pp := 1
      else if part == "F3" then pp := 2
      else if part == "0F" then mp := 1
      else if part == "0F38" then mp := 2
      else if part == "0F3A" then mp := 3
      else if part == "W0" then wbit := 0
      else if part == "W1" then wbit := 1
      else throw s!"x86.tab: bad VEX/EVEX token `{part}`"
    idx := 1
  else
    if encToks.getD idx "" == "66" then pp := 102; idx := idx + 1
    else if encToks.getD idx "" == "F3" then pp := 243; idx := idx + 1
    if encToks.getD idx "" == "REX.W" then wbit := 1; idx := idx + 1
    if encToks.getD idx "" == "0F" then
      mp := 1; idx := idx + 1
      let nx := encToks.getD idx ""
      if (nx == "38" || nx == "3A") && idx + 1 < encToks.length then
        mp := if nx == "38" then 2 else 3
        idx := idx + 1
  let opTok := encToks.getD idx ""
  let plus := opTok.endsWith "+r"
  let opHex := if plus then (opTok.take 2).toString else opTok
  let some opByte := parseHexByte opHex | throw s!"x86.tab: bad opcode `{opTok}`"
  idx := idx + 1
  let mut hasModrm := false
  let mut digit : Option Nat := none
  if idx < encToks.length && (encToks.getD idx "").startsWith "/" then
    let dt := encToks.getD idx ""
    hasModrm := true
    if dt == "/r" then digit := none
    else
      let some d := parseNat (dt.drop 1).toString | throw s!"x86.tab: bad /{dt}"
      digit := some d
    idx := idx + 1
  let mut immTag := ""
  if idx < encToks.length && ["ib", "cb", "sb", "id", "sd", "iq", "rel8", "rel32"].contains (encToks.getD idx "") then
    immTag := encToks.getD idx ""
    idx := idx + 1
  let mut scale8 := 1
  if idx < encToks.length && (encToks.getD idx "").startsWith "d8*" then
    let some sc := parseNat ((encToks.getD idx "").drop 3).toString | throw s!"x86.tab: bad scale8"
    scale8 := sc
    idx := idx + 1
  if idx != encToks.length then throw s!"x86.tab: trailing encoding token in `{wayText}`"

  let mut need := 0
  let mut hasReg := false
  let mut regName := ""
  let mut hasRm := false
  let mut rmName := ""
  let mut hasMem := false
  let mut hasIdx := false
  let mut isRip := false
  let mut hasV := false
  let mut hasK := false
  let mut byte8 : Byte8Kind := .none
  let mut below : Option Nat := none
  let mut immFix : Option Nat := none
  let mut rName := ""
  for tok in opToks do
    match tok.splitOn "=" with
    | [lhs, rhs] =>
      if lhs == "needs" then need ← parseNeed rhs
      else if lhs == "mem" then
        hasMem := true
        if (rhs.splitOn "+").length == 3 then hasIdx := true
      else if ["data", "data1", "data4", "data16"].contains lhs then
        isRip := true
      else if lhs == "call" then
        pure ()
      else if lhs == "reg" || lhs == "reg8" then
        hasReg := true
        regName := (rhs.splitOn ",").getD 0 ""
        if lhs == "reg8" then byte8 := .reg
      else if lhs == "rm" || lhs == "rm8" then
        hasRm := true
        rmName := (rhs.splitOn ",").getD 0 ""
        if lhs == "rm8" then byte8 := .rm
      else if lhs == "r" then
        rName := rhs
      else if lhs == "vvvv" then
        hasV := true
      else if lhs == "k" then
        hasK := true
      else if lhs == "imm" then
        match rhs.splitOn "<" with
        | [_, hiS] =>
          let some hi := parseNat hiS | throw s!"x86.tab: bad imm<`{rhs}`"
          below := some hi
        | _ =>
          match parseNat rhs with
          | some k => immFix := some k
          | none => pure ()
      else if lhs == "rel" || lhs.length == 1 then
        pure ()
      else throw s!"x86.tab: bad operand `{tok}`"
    | _ => throw s!"x86.tab: malformed operand `{tok}`"

  let modKind : ModKind :=
    if !hasModrm then .none
    else if isRip then .rip
    else if hasIdx then .memIdx
    else if hasMem then .mem
    else .rm
  let regLim : RegLim :=
    if plus then (if rName == "P" then .nonRsp else .gpr16)
    else if hasReg then
      if isMaskName regName then .mask8
      else if isVecName regName && kind == .evex then .vec32
      else .gpr16
    else .none
  let rmLim : RegLim :=
    if modKind == .rm then
      if rmName == "rax" then .fix0
      else if isVecName rmName && kind == .evex then .vec32
      else .gpr16
    else .none
  let same : SameKind :=
    if ["xor64_same", "test64_same", "xor32_same", "test32_same"].contains rowName then .eqReg
    else if rowName == "xor64_rr" then .neReg
    else if rowName == "pxord512_same" then .eqV
    else if rowName == "pxord512" then .neV
    else .none
  let imm : ImmKind :=
    if immTag.isEmpty then .none
    else match immFix with
      | some k => .fix k
      | none =>
        match below with
        | some 32 => .below32
        | some 64 => .below64
        | _ =>
          if ["ib", "cb", "sb", "rel8"].contains immTag then .imm1
          else if ["id", "sd", "rel32"].contains immTag then .imm4
          else .imm8
  return ⟨wayId, rowId, rowName, need, kind, [], pp, mp, wbit, lbit, opByte, plus,
          modKind, digit, regLim, rmLim, hasV, hasK, scale8, byte8, same, imm⟩

def parseX86Tab (text : String) : Except String (List TabWay) := do
  let mut ways : List TabWay := []
  let mut rowId := 0
  let mut rowName := ""
  let mut wayId := 0
  for rawLine in text.splitOn "\n" do
    let s := stripComment rawLine
    if s.isEmpty || s.startsWith "+" then continue
    if s.startsWith "=" then
      if rowId == 0 then throw "x86.tab: way line before any row"
      wayId := wayId + 1
      let w ← parseWayEntry wayId rowId rowName (s.drop 1).trimAscii.toString
      ways := ways ++ [w]
    else
      match s.splitOn "|" with
      | nm :: _ :: _ :: _ :: _ =>
        rowId := rowId + 1
        rowName := nm.trimAscii.toString
      | _ => throw s!"x86.tab: malformed row line `{s}`"
  return ways

def sw0 : List TabWay := [
  ⟨1, 1, "add64_rr", 0, .leg, [], 0, 0, 1, 0, 1, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨2, 2, "add64_ri", 0, .leg, [], 0, 0, 1, 0, 131, false, .rm, some 0, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨3, 2, "add64_ri", 0, .leg, [], 0, 0, 1, 0, 129, false, .rm, some 0, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨4, 2, "add64_ri", 0, .leg, [], 0, 0, 1, 0, 5, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨5, 3, "add64_rm", 0, .leg, [], 0, 0, 1, 0, 3, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨6, 4, "sub64_rr", 0, .leg, [], 0, 0, 1, 0, 41, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨7, 5, "sub64_ri", 0, .leg, [], 0, 0, 1, 0, 131, false, .rm, some 5, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨8, 5, "sub64_ri", 0, .leg, [], 0, 0, 1, 0, 129, false, .rm, some 5, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨9, 5, "sub64_ri", 0, .leg, [], 0, 0, 1, 0, 45, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨10, 6, "sub64_rm", 0, .leg, [], 0, 0, 1, 0, 43, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨11, 7, "imul64_rr", 0, .leg, [], 0, 1, 1, 0, 175, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨12, 8, "and64_rr", 0, .leg, [], 0, 0, 1, 0, 33, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩
]

def sw1 : List TabWay := [
  ⟨13, 9, "and64_ri", 0, .leg, [], 0, 0, 1, 0, 131, false, .rm, some 4, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨14, 9, "and64_ri", 0, .leg, [], 0, 0, 1, 0, 129, false, .rm, some 4, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨15, 9, "and64_ri", 0, .leg, [], 0, 0, 1, 0, 37, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨16, 10, "and64_rm", 0, .leg, [], 0, 0, 1, 0, 35, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨17, 11, "or64_rr", 0, .leg, [], 0, 0, 1, 0, 9, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨18, 12, "or64_ri", 0, .leg, [], 0, 0, 1, 0, 131, false, .rm, some 1, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨19, 12, "or64_ri", 0, .leg, [], 0, 0, 1, 0, 129, false, .rm, some 1, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨20, 12, "or64_ri", 0, .leg, [], 0, 0, 1, 0, 13, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨21, 13, "or64_rm", 0, .leg, [], 0, 0, 1, 0, 11, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨22, 14, "xor64_same", 0, .leg, [], 0, 0, 1, 0, 49, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .eqReg, .none⟩,
  ⟨23, 15, "xor64_rr", 0, .leg, [], 0, 0, 1, 0, 49, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .neReg, .none⟩,
  ⟨24, 16, "xor64_ri", 0, .leg, [], 0, 0, 1, 0, 131, false, .rm, some 6, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩
]

def sw2 : List TabWay := [
  ⟨25, 16, "xor64_ri", 0, .leg, [], 0, 0, 1, 0, 129, false, .rm, some 6, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨26, 16, "xor64_ri", 0, .leg, [], 0, 0, 1, 0, 53, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨27, 17, "shl64_ri", 0, .leg, [], 0, 0, 1, 0, 193, false, .rm, some 4, .none, .gpr16, false, false, 1, .none, .none, .below64⟩,
  ⟨28, 17, "shl64_ri", 0, .leg, [], 0, 0, 1, 0, 209, false, .rm, some 4, .none, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨29, 18, "shr64_ri", 0, .leg, [], 0, 0, 1, 0, 193, false, .rm, some 5, .none, .gpr16, false, false, 1, .none, .none, .below64⟩,
  ⟨30, 18, "shr64_ri", 0, .leg, [], 0, 0, 1, 0, 209, false, .rm, some 5, .none, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨31, 19, "dec64", 0, .leg, [], 0, 0, 1, 0, 255, false, .rm, some 1, .none, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨32, 20, "cmp64_rr", 0, .leg, [], 0, 0, 1, 0, 57, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨33, 21, "cmp64_ri", 0, .leg, [], 0, 0, 1, 0, 131, false, .rm, some 7, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨34, 21, "cmp64_ri", 0, .leg, [], 0, 0, 1, 0, 129, false, .rm, some 7, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨35, 21, "cmp64_ri", 0, .leg, [], 0, 0, 1, 0, 61, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨36, 22, "cmp64_rm", 0, .leg, [], 0, 0, 1, 0, 59, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩
]

def sw3 : List TabWay := [
  ⟨37, 23, "test64_same", 0, .leg, [], 0, 0, 1, 0, 133, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .eqReg, .none⟩,
  ⟨38, 24, "mov64_rr", 0, .leg, [], 0, 0, 1, 0, 137, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨39, 25, "mov64_ri", 0, .leg, [], 0, 0, 1, 0, 199, false, .rm, some 0, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨40, 25, "mov64_ri", 0, .leg, [], 0, 0, 1, 0, 184, true, .none, none, .gpr16, .none, false, false, 1, .none, .none, .imm8⟩,
  ⟨41, 26, "mov64_rm", 0, .leg, [], 0, 0, 1, 0, 139, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨42, 27, "mov64_mr", 0, .leg, [], 0, 0, 1, 0, 137, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨43, 28, "cmove64_rr", 0, .leg, [], 0, 1, 1, 0, 68, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨44, 29, "cmovne64_rr", 0, .leg, [], 0, 1, 1, 0, 69, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨45, 30, "cmovb64_rr", 0, .leg, [], 0, 1, 1, 0, 66, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨46, 31, "cmovae64_rr", 0, .leg, [], 0, 1, 1, 0, 67, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨47, 32, "cmova64_rr", 0, .leg, [], 0, 1, 1, 0, 71, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨48, 33, "cmovbe64_rr", 0, .leg, [], 0, 1, 1, 0, 70, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩
]

def sw4 : List TabWay := [
  ⟨49, 34, "lea", 0, .leg, [], 0, 0, 1, 0, 141, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨50, 35, "lea_idx", 0, .leg, [], 0, 0, 1, 0, 141, false, .memIdx, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨51, 36, "lea_data", 0, .leg, [], 0, 0, 1, 0, 141, false, .rip, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨52, 37, "mov32_rr", 0, .leg, [], 0, 0, 0, 0, 137, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨53, 38, "mov32_ri", 0, .leg, [], 0, 0, 0, 0, 184, true, .none, none, .gpr16, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨54, 39, "mov32_rm", 0, .leg, [], 0, 0, 0, 0, 139, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨55, 40, "mov32_mr", 0, .leg, [], 0, 0, 0, 0, 137, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨56, 41, "or32_rr", 0, .leg, [], 0, 0, 0, 0, 9, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨57, 42, "and32_ri", 0, .leg, [], 0, 0, 0, 0, 131, false, .rm, some 4, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨58, 42, "and32_ri", 0, .leg, [], 0, 0, 0, 0, 129, false, .rm, some 4, .none, .gpr16, false, false, 1, .none, .none, .imm4⟩,
  ⟨59, 42, "and32_ri", 0, .leg, [], 0, 0, 0, 0, 37, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨60, 43, "xor32_same", 0, .leg, [], 0, 0, 0, 0, 49, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .eqReg, .none⟩
]

def sw5 : List TabWay := [
  ⟨61, 44, "shr32_ri", 0, .leg, [], 0, 0, 0, 0, 193, false, .rm, some 5, .none, .gpr16, false, false, 1, .none, .none, .below32⟩,
  ⟨62, 44, "shr32_ri", 0, .leg, [], 0, 0, 0, 0, 209, false, .rm, some 5, .none, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨63, 45, "dec32", 0, .leg, [], 0, 0, 0, 0, 255, false, .rm, some 1, .none, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨64, 46, "test32_same", 0, .leg, [], 0, 0, 0, 0, 133, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .eqReg, .none⟩,
  ⟨65, 47, "movzx8_rm", 0, .leg, [], 0, 1, 0, 0, 182, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨66, 48, "movzx8_rr", 0, .leg, [], 0, 1, 0, 0, 182, false, .rm, none, .gpr16, .gpr16, false, false, 1, .rm, .none, .none⟩,
  ⟨67, 49, "mov8_al_i", 0, .leg, [], 0, 0, 0, 0, 176, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨68, 50, "mov8_mr", 0, .leg, [], 0, 0, 0, 0, 136, false, .mem, none, .gpr16, .none, false, false, 1, .reg, .none, .none⟩,
  ⟨69, 51, "mov8_mi", 0, .leg, [], 0, 0, 0, 0, 198, false, .mem, some 0, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨70, 52, "dec8_al", 0, .leg, [], 0, 0, 0, 0, 254, false, .rm, some 1, .none, .fix0, false, false, 1, .none, .none, .none⟩,
  ⟨71, 53, "push", 0, .leg, [], 0, 0, 0, 0, 80, true, .none, none, .nonRsp, .none, false, false, 1, .none, .none, .none⟩,
  ⟨72, 54, "pop", 0, .leg, [], 0, 0, 0, 0, 88, true, .none, none, .nonRsp, .none, false, false, 1, .none, .none, .none⟩
]

def sw6 : List TabWay := [
  ⟨73, 55, "call", 0, .leg, [], 0, 0, 0, 0, 232, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨74, 56, "ret", 0, .lit, [195], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨75, 57, "syscall", 0, .lit, [15, 5], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨76, 58, "jmp", 0, .leg, [], 0, 0, 0, 0, 235, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨77, 58, "jmp", 0, .leg, [], 0, 0, 0, 0, 233, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨78, 59, "je", 0, .leg, [], 0, 0, 0, 0, 116, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨79, 59, "je", 0, .leg, [], 0, 1, 0, 0, 132, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨80, 60, "jne", 0, .leg, [], 0, 0, 0, 0, 117, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨81, 60, "jne", 0, .leg, [], 0, 1, 0, 0, 133, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨82, 61, "jae", 0, .leg, [], 0, 0, 0, 0, 115, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨83, 61, "jae", 0, .leg, [], 0, 1, 0, 0, 131, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨84, 62, "jb", 0, .leg, [], 0, 0, 0, 0, 114, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩
]

def sw7 : List TabWay := [
  ⟨85, 62, "jb", 0, .leg, [], 0, 1, 0, 0, 130, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨86, 63, "ja", 0, .leg, [], 0, 0, 0, 0, 119, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨87, 63, "ja", 0, .leg, [], 0, 1, 0, 0, 135, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨88, 64, "jbe", 0, .leg, [], 0, 0, 0, 0, 118, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm1⟩,
  ⟨89, 64, "jbe", 0, .leg, [], 0, 1, 0, 0, 134, false, .none, none, .none, .none, false, false, 1, .none, .none, .imm4⟩,
  ⟨90, 65, "nop", 0, .lit, [144], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨91, 65, "nop", 0, .lit, [102, 144], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨92, 65, "nop", 0, .lit, [15, 31, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨93, 65, "nop", 0, .lit, [15, 31, 64, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨94, 65, "nop", 0, .lit, [15, 31, 68, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨95, 65, "nop", 0, .lit, [102, 15, 31, 68, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨96, 65, "nop", 0, .lit, [15, 31, 128, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩
]

def sw8 : List TabWay := [
  ⟨97, 65, "nop", 0, .lit, [15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨98, 65, "nop", 0, .lit, [102, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨99, 65, "nop", 0, .lit, [102, 46, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨100, 65, "nop", 0, .lit, [102, 102, 46, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨101, 65, "nop", 0, .lit, [102, 102, 102, 46, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨102, 65, "nop", 0, .lit, [102, 102, 102, 102, 46, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨103, 65, "nop", 0, .lit, [102, 102, 102, 102, 102, 46, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨104, 65, "nop", 0, .lit, [102, 102, 102, 102, 102, 102, 46, 15, 31, 132, 0, 0, 0, 0, 0], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨105, 65, "nop", 0, .lit, [243, 15, 30, 250], 0, 0, 0, 0, 0, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨106, 66, "prefetcht0", 0, .leg, [], 0, 1, 0, 0, 24, false, .mem, some 1, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨107, 67, "prefetcht0i", 0, .leg, [], 0, 1, 0, 0, 24, false, .memIdx, some 1, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨108, 68, "prefetchnta", 0, .leg, [], 0, 1, 0, 0, 24, false, .mem, some 0, .none, .none, false, false, 1, .none, .none, .none⟩
]

def sw9 : List TabWay := [
  ⟨109, 69, "loadu128", 0, .leg, [], 0, 1, 0, 0, 16, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨110, 69, "loadu128", 2, .vex, [], 0, 1, 0, 0, 16, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨111, 69, "loadu128", 2, .vex, [], 2, 1, 0, 0, 111, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨112, 70, "storeu128", 0, .leg, [], 0, 1, 0, 0, 17, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨113, 70, "storeu128", 2, .vex, [], 0, 1, 0, 0, 17, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨114, 70, "storeu128", 2, .vex, [], 2, 1, 0, 0, 127, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨115, 71, "store128nt", 0, .leg, [], 102, 1, 0, 0, 231, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨116, 71, "store128nt", 2, .vex, [], 1, 1, 0, 0, 231, false, .mem, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨117, 72, "const128", 0, .leg, [], 0, 1, 0, 0, 40, false, .rip, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨118, 72, "const128", 2, .vex, [], 0, 1, 0, 0, 40, false, .rip, none, .gpr16, .none, false, false, 1, .none, .none, .none⟩,
  ⟨119, 73, "mov128", 0, .leg, [], 0, 1, 0, 0, 40, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨120, 73, "mov128", 0, .leg, [], 102, 1, 0, 0, 111, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩
]

def sw10 : List TabWay := [
  ⟨121, 73, "mov128", 2, .vex, [], 0, 1, 0, 0, 40, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨122, 73, "mov128", 2, .vex, [], 1, 1, 0, 0, 111, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨123, 73, "mov128", 2, .vex, [], 1, 1, 0, 0, 127, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨124, 74, "movq128", 0, .leg, [], 102, 1, 1, 0, 110, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨125, 74, "movq128", 2, .vex, [], 1, 1, 1, 0, 110, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨126, 75, "paddd128", 0, .leg, [], 102, 1, 0, 0, 254, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨127, 75, "paddd128", 2, .vex, [], 1, 1, 0, 0, 254, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨128, 76, "pxor128", 0, .leg, [], 102, 1, 0, 0, 239, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨129, 76, "pxor128", 2, .vex, [], 1, 1, 0, 0, 239, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨130, 76, "pxor128", 4, .evex, [], 1, 1, 0, 0, 239, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .none⟩,
  ⟨131, 77, "prord128", 4, .evex, [], 1, 1, 0, 0, 114, false, .rm, some 0, .none, .vec32, true, false, 1, .none, .none, .imm1⟩,
  ⟨132, 78, "pslld128", 0, .leg, [], 102, 1, 0, 0, 114, false, .rm, some 6, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩
]

def sw11 : List TabWay := [
  ⟨133, 78, "pslld128", 2, .vex, [], 1, 1, 0, 0, 114, false, .rm, some 6, .none, .gpr16, true, false, 1, .none, .none, .imm1⟩,
  ⟨134, 79, "psrld128", 0, .leg, [], 102, 1, 0, 0, 114, false, .rm, some 2, .none, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨135, 79, "psrld128", 2, .vex, [], 1, 1, 0, 0, 114, false, .rm, some 2, .none, .gpr16, true, false, 1, .none, .none, .imm1⟩,
  ⟨136, 80, "pand128", 0, .leg, [], 102, 1, 0, 0, 219, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨137, 80, "pand128", 2, .vex, [], 1, 1, 0, 0, 219, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨138, 81, "por128", 0, .leg, [], 102, 1, 0, 0, 235, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨139, 81, "por128", 2, .vex, [], 1, 1, 0, 0, 235, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨140, 82, "pshufb128", 1, .leg, [], 102, 2, 0, 0, 0, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨141, 82, "pshufb128", 2, .vex, [], 1, 2, 0, 0, 0, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨142, 83, "pshufd128", 0, .leg, [], 102, 1, 0, 0, 112, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨143, 83, "pshufd128", 2, .vex, [], 1, 1, 0, 0, 112, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨144, 84, "shufps128", 0, .leg, [], 0, 1, 0, 0, 198, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .imm1⟩
]

def sw12 : List TabWay := [
  ⟨145, 84, "shufps128", 2, .vex, [], 0, 1, 0, 0, 198, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .imm1⟩,
  ⟨146, 85, "unpckldq", 0, .leg, [], 102, 1, 0, 0, 98, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨147, 85, "unpckldq", 2, .vex, [], 1, 1, 0, 0, 98, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨148, 86, "unpckhdq", 0, .leg, [], 102, 1, 0, 0, 106, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨149, 86, "unpckhdq", 2, .vex, [], 1, 1, 0, 0, 106, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨150, 87, "unpcklqdq", 0, .leg, [], 102, 1, 0, 0, 108, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨151, 87, "unpcklqdq", 2, .vex, [], 1, 1, 0, 0, 108, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .none⟩,
  ⟨152, 88, "pblendd128", 3, .vex, [], 1, 3, 0, 0, 2, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .imm1⟩,
  ⟨153, 89, "pblendw128", 1, .leg, [], 102, 3, 0, 0, 14, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .imm1⟩,
  ⟨154, 90, "palignr4", 2, .vex, [], 1, 3, 0, 0, 15, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .fix 4⟩,
  ⟨155, 91, "palignr8", 2, .vex, [], 1, 3, 0, 0, 15, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .fix 8⟩,
  ⟨156, 92, "palignr12", 2, .vex, [], 1, 3, 0, 0, 15, false, .rm, none, .gpr16, .gpr16, true, false, 1, .none, .none, .fix 12⟩
]

def sw13 : List TabWay := [
  ⟨157, 93, "sha256rnds2", 5, .leg, [], 0, 2, 0, 0, 203, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨158, 94, "sha256msg1", 5, .leg, [], 0, 2, 0, 0, 204, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨159, 95, "sha256msg2", 5, .leg, [], 0, 2, 0, 0, 205, false, .rm, none, .gpr16, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨160, 96, "vzeroupper", 2, .vex, [], 0, 1, 0, 0, 119, false, .none, none, .none, .none, false, false, 1, .none, .none, .none⟩,
  ⟨161, 97, "broadcast_r", 4, .evex, [], 1, 2, 0, 2, 124, false, .rm, none, .vec32, .gpr16, false, false, 1, .none, .none, .none⟩,
  ⟨162, 98, "broadcast_i", 4, .evex, [], 1, 2, 0, 2, 88, false, .rip, none, .vec32, .none, false, false, 1, .none, .none, .none⟩,
  ⟨163, 99, "broadcast_m", 4, .evex, [], 1, 2, 0, 2, 88, false, .mem, none, .vec32, .none, false, false, 4, .none, .none, .none⟩,
  ⟨164, 100, "mov512", 4, .evex, [], 1, 1, 0, 2, 111, false, .rm, none, .vec32, .vec32, false, false, 1, .none, .none, .none⟩,
  ⟨165, 100, "mov512", 4, .evex, [], 2, 1, 0, 2, 111, false, .rm, none, .vec32, .vec32, false, false, 1, .none, .none, .none⟩,
  ⟨166, 101, "load512a", 4, .evex, [], 1, 1, 0, 2, 111, false, .mem, none, .vec32, .none, false, false, 64, .none, .none, .none⟩,
  ⟨167, 102, "load512", 4, .evex, [], 2, 1, 0, 2, 111, false, .mem, none, .vec32, .none, false, false, 64, .none, .none, .none⟩,
  ⟨168, 103, "load512i", 4, .evex, [], 2, 1, 0, 2, 111, false, .memIdx, none, .vec32, .none, false, false, 64, .none, .none, .none⟩
]

def sw14 : List TabWay := [
  ⟨169, 104, "store512a", 4, .evex, [], 1, 1, 0, 2, 127, false, .mem, none, .vec32, .none, false, false, 64, .none, .none, .none⟩,
  ⟨170, 105, "store512", 4, .evex, [], 2, 1, 0, 2, 127, false, .mem, none, .vec32, .none, false, false, 64, .none, .none, .none⟩,
  ⟨171, 106, "store512nt", 4, .evex, [], 1, 1, 0, 2, 231, false, .mem, none, .vec32, .none, false, false, 64, .none, .none, .none⟩,
  ⟨172, 107, "paddd512m", 4, .evex, [], 1, 1, 0, 2, 254, false, .memIdx, none, .vec32, .none, true, false, 64, .none, .none, .none⟩,
  ⟨173, 108, "paddd512c", 4, .evex, [], 1, 1, 0, 2, 254, false, .rip, none, .vec32, .none, true, false, 1, .none, .none, .none⟩,
  ⟨174, 109, "pcmpud512", 4, .evex, [], 1, 3, 0, 2, 30, false, .rm, none, .mask8, .vec32, true, false, 1, .none, .none, .fix 1⟩,
  ⟨175, 110, "paddd512k", 4, .evex, [], 1, 1, 0, 2, 254, false, .rm, none, .vec32, .vec32, true, true, 1, .none, .none, .none⟩,
  ⟨176, 111, "paddd512", 4, .evex, [], 1, 1, 0, 2, 254, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .none⟩,
  ⟨177, 112, "pxord512_same", 4, .evex, [], 1, 1, 0, 2, 239, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .eqV, .none⟩,
  ⟨178, 113, "pxord512", 4, .evex, [], 1, 1, 0, 2, 239, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .neV, .none⟩,
  ⟨179, 114, "prord512", 4, .evex, [], 1, 1, 0, 2, 114, false, .rm, some 0, .none, .vec32, true, false, 1, .none, .none, .imm1⟩,
  ⟨180, 115, "unpckldq512", 4, .evex, [], 1, 1, 0, 2, 98, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .none⟩
]

def sw15 : List TabWay := [
  ⟨181, 116, "unpckhdq512", 4, .evex, [], 1, 1, 0, 2, 106, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .none⟩,
  ⟨182, 117, "unpcklqdq512", 4, .evex, [], 1, 1, 1, 2, 108, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .none⟩,
  ⟨183, 118, "unpckhqdq512", 4, .evex, [], 1, 1, 1, 2, 109, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .none⟩,
  ⟨184, 119, "shufi32x4", 4, .evex, [], 1, 3, 0, 2, 67, false, .rm, none, .vec32, .vec32, true, false, 1, .none, .none, .imm1⟩
]

def specWays : List TabWay :=
  (((sw0 ++ sw1) ++ (sw2 ++ sw3)) ++ ((sw4 ++ sw5) ++ (sw6 ++ sw7))) ++
  (((sw8 ++ sw9) ++ (sw10 ++ sw11)) ++ ((sw12 ++ sw13) ++ (sw14 ++ sw15)))

def wayAt (k : Nat) : TabWay :=
  match k / 12 with
  | 0 => sw0.getD (k % 12) (sw0[0])
  | 1 => sw1.getD (k % 12) (sw0[0])
  | 2 => sw2.getD (k % 12) (sw0[0])
  | 3 => sw3.getD (k % 12) (sw0[0])
  | 4 => sw4.getD (k % 12) (sw0[0])
  | 5 => sw5.getD (k % 12) (sw0[0])
  | 6 => sw6.getD (k % 12) (sw0[0])
  | 7 => sw7.getD (k % 12) (sw0[0])
  | 8 => sw8.getD (k % 12) (sw0[0])
  | 9 => sw9.getD (k % 12) (sw0[0])
  | 10 => sw10.getD (k % 12) (sw0[0])
  | 11 => sw11.getD (k % 12) (sw0[0])
  | 12 => sw12.getD (k % 12) (sw0[0])
  | 13 => sw13.getD (k % 12) (sw0[0])
  | 14 => sw14.getD (k % 12) (sw0[0])
  | _ => sw15.getD (k % 12) (sw0[0])

private theorem getD_mem_of_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem wayAt_mem (k : Nat) (h : k < 184) : wayAt k ∈ specWays := by
  unfold wayAt specWays
  have hq : k / 12 < 16 := by omega
  have hr : k % 12 < 12 := Nat.mod_lt _ (by decide)
  match hdiv : k / 12 with
  | 0 => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw0] using hr)))))
  | 1 => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw1] using hr)))))
  | 2 => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw2] using hr)))))
  | 3 => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw3] using hr)))))
  | 4 => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw4] using hr)))))
  | 5 => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw5] using hr)))))
  | 6 => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw6] using hr)))))
  | 7 => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw7] using hr)))))
  | 8 => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw8] using hr)))))
  | 9 => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw9] using hr)))))
  | 10 => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw10] using hr)))))
  | 11 => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw11] using hr)))))
  | 12 => exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw12] using hr)))))
  | 13 => exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw13] using hr)))))
  | 14 => exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (getD_mem_of_lt (by simpa [sw14] using hr)))))
  | 15 =>
    have h15 : k % 12 < 4 := by omega
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (getD_mem_of_lt (by simpa [sw15] using h15)))))
  | n + 16 => omega

def tabMatchesX86Tab (tabText : String) : Bool :=
  match parseX86Tab tabText with
  | .ok ws => decide (ws = specWays)
  | .error _ => false

theorem tabMatchesX86Tab_sound {tabText : String} (h : tabMatchesX86Tab tabText = true) :
    parseX86Tab tabText = .ok specWays := by
  unfold tabMatchesX86Tab at h
  cases hp : parseX86Tab tabText with
  | error _ => simp [hp] at h
  | ok ws => simp [hp] at h; exact congrArg Except.ok h

end X86Tab
