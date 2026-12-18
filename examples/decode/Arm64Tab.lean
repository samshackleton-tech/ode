/-!
Independent pure-Lean specification of ALL 77 AArch64 instruction forms in
`arm64/arm64.tab`, live `arm64/arm64.tab` parser, computable mirrors of
`arm64_decode_spec.ode`, and universal `2^32` soundness, completeness,
pairwise disjointness, and round-trip encode/decode bijection theorems.
-/

namespace Arm64Tab

/-! ## Data model matching `arm64/arm64.tab` and `arm64/word.py` -/

inductive FieldKind where
  | gpr
  | vec
  | uimm
  | times (k : Nat)
  | fromK (k : Nat)
  | pcRel
  deriving DecidableEq, Repr

structure TabField where
  low   : Nat
  width : Nat
  kind  : FieldKind
  deriving DecidableEq, Repr

structure TabRow where
  id     : Nat
  name   : String
  mask   : Nat
  val    : Nat
  needs  : Nat
  flags  : Nat
  fields : List TabField
  isLsl  : Bool
  deriving DecidableEq, Repr

def specRows : List TabRow := [
  ⟨1, "mov_rr", 0xffe0ffe0, 0xaa0003e0, 0, 0, [⟨0, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨2, "mov32_rr", 0xffe0ffe0, 0x2a0003e0, 0, 0, [⟨0, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨3, "mov_ri", 0xffe00000, 0xd2800000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 16, .uimm⟩], false⟩,
  ⟨4, "mov32_ri", 0xffe00000, 0x52800000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 16, .uimm⟩], false⟩,
  ⟨5, "movk_ri", 0xff800000, 0xf2800000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 16, .uimm⟩, ⟨21, 2, .times 16⟩], false⟩,
  ⟨6, "add_rrr", 0xffe0fc00, 0x8b000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨7, "sub_rrr", 0xffe0fc00, 0xcb000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨8, "mul_rrr", 0xffe0fc00, 0x9b007c00, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨9, "add_rri", 0xffc00000, 0x91000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .uimm⟩], false⟩,
  ⟨10, "sub_rri", 0xffc00000, 0xd1000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .uimm⟩], false⟩,
  ⟨11, "lsl_ri", 0xffc00000, 0xd3400000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 6, .fromK 64⟩], true⟩,
  ⟨12, "lsr_ri", 0xffc0fc00, 0xd340fc00, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 6, .uimm⟩], false⟩,
  ⟨13, "orr_rrr", 0xffe0fc00, 0xaa000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨14, "and_rrr", 0xffe0fc00, 0x8a000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨15, "eor_rrr", 0xffe0fc00, 0xca000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨16, "add_sp", 0xffc003ff, 0x910003ff, 0, 0, [⟨10, 12, .uimm⟩], false⟩,
  ⟨17, "sub_sp", 0xffc003ff, 0xd10003ff, 0, 0, [⟨10, 12, .uimm⟩], false⟩,
  ⟨18, "add_of_sp", 0xffc003e0, 0x910003e0, 0, 0, [⟨0, 5, .gpr⟩, ⟨10, 12, .uimm⟩], false⟩,
  ⟨19, "ldr64", 0xffc00000, 0xf9400000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .times 8⟩], false⟩,
  ⟨20, "str64", 0xffc00000, 0xf9000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .times 8⟩], false⟩,
  ⟨21, "ldr32", 0xffc00000, 0xb9400000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .times 4⟩], false⟩,
  ⟨22, "str32", 0xffc00000, 0xb9000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .times 4⟩], false⟩,
  ⟨23, "ldrb", 0xffc00000, 0x39400000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .uimm⟩], false⟩,
  ⟨24, "strb", 0xffc00000, 0x39000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .uimm⟩], false⟩,
  ⟨25, "prfm_l1", 0xffc0001f, 0xf9800000, 0, 0, [⟨5, 5, .gpr⟩, ⟨10, 12, .times 8⟩], false⟩,
  ⟨26, "prfm_strm", 0xffc0001f, 0xf9800001, 0, 0, [⟨5, 5, .gpr⟩, ⟨10, 12, .times 8⟩], false⟩,
  ⟨27, "stnp64", 0xffe00000, 0xa8000000, 0, 0, [⟨0, 5, .gpr⟩, ⟨10, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨15, 6, .times 8⟩], false⟩,
  ⟨28, "ldr64_sp", 0xffc003e0, 0xf94003e0, 0, 0, [⟨0, 5, .gpr⟩, ⟨10, 12, .times 8⟩], false⟩,
  ⟨29, "str64_sp", 0xffc003e0, 0xf90003e0, 0, 0, [⟨0, 5, .gpr⟩, ⟨10, 12, .times 8⟩], false⟩,
  ⟨30, "cmp_rr", 0xffe0fc1f, 0xeb00001f, 0, 0, [⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨31, "cmp_ri", 0xffc0001f, 0xf100001f, 0, 0, [⟨5, 5, .gpr⟩, ⟨10, 12, .uimm⟩], false⟩,
  ⟨32, "csel_eq", 0xffe0fc00, 0x9a800000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨33, "csel_ne", 0xffe0fc00, 0x9a801000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨34, "csel_hs", 0xffe0fc00, 0x9a802000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨35, "csel_lo", 0xffe0fc00, 0x9a803000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨36, "csel_hi", 0xffe0fc00, 0x9a808000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨37, "csel_ls", 0xffe0fc00, 0x9a809000, 0, 0, [⟨0, 5, .gpr⟩, ⟨5, 5, .gpr⟩, ⟨16, 5, .gpr⟩], false⟩,
  ⟨38, "b", 0xfc000000, 0x14000000, 0, 1, [⟨0, 26, .pcRel⟩], false⟩,
  ⟨39, "b_eq", 0xff00001f, 0x54000000, 0, 1, [⟨5, 19, .pcRel⟩], false⟩,
  ⟨40, "b_ne", 0xff00001f, 0x54000001, 0, 1, [⟨5, 19, .pcRel⟩], false⟩,
  ⟨41, "b_hs", 0xff00001f, 0x54000002, 0, 1, [⟨5, 19, .pcRel⟩], false⟩,
  ⟨42, "b_lo", 0xff00001f, 0x54000003, 0, 1, [⟨5, 19, .pcRel⟩], false⟩,
  ⟨43, "b_hi", 0xff00001f, 0x54000008, 0, 1, [⟨5, 19, .pcRel⟩], false⟩,
  ⟨44, "b_ls", 0xff00001f, 0x54000009, 0, 1, [⟨5, 19, .pcRel⟩], false⟩,
  ⟨45, "bl", 0xfc000000, 0x94000000, 0, 2, [⟨0, 26, .uimm⟩], false⟩,
  ⟨46, "ret", 0xffffffff, 0xd65f03c0, 0, 4, [], false⟩,
  ⟨47, "svc0", 0xffffffff, 0xd4000001, 0, 8, [], false⟩,
  ⟨48, "nop", 0xffffffff, 0xd503201f, 0, 16, [], false⟩,
  ⟨49, "ld1_4s", 0xfffffc00, 0x4c407800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .gpr⟩], false⟩,
  ⟨50, "st1_4s", 0xfffffc00, 0x4c007800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .gpr⟩], false⟩,
  ⟨51, "ldr128", 0xffc00000, 0x3dc00000, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .times 16⟩], false⟩,
  ⟨52, "str128", 0xffc00000, 0x3d800000, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .gpr⟩, ⟨10, 12, .times 16⟩], false⟩,
  ⟨53, "stnp128", 0xffe00000, 0xac000000, 0, 0, [⟨0, 5, .vec⟩, ⟨10, 5, .vec⟩, ⟨5, 5, .gpr⟩, ⟨15, 6, .times 16⟩], false⟩,
  ⟨54, "ldr128_sp", 0xffc003e0, 0x3dc003e0, 0, 0, [⟨0, 5, .vec⟩, ⟨10, 12, .times 16⟩], false⟩,
  ⟨55, "str128_sp", 0xffc003e0, 0x3d8003e0, 0, 0, [⟨0, 5, .vec⟩, ⟨10, 12, .times 16⟩], false⟩,
  ⟨56, "eor_v", 0xffe0fc00, 0x6e201c00, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨57, "orr_v", 0xffe0fc00, 0x4ea01c00, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨58, "and_v", 0xffe0fc00, 0x4e201c00, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨59, "add_4s", 0xffe0fc00, 0x4ea08400, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨60, "rev32_8h", 0xfffffc00, 0x6e600800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩], false⟩,
  ⟨61, "ushr_4s", 0xffe0fc00, 0x6f200400, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .fromK 32⟩], false⟩,
  ⟨62, "shl_4s", 0xffe0fc00, 0x4f205400, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .uimm⟩], false⟩,
  ⟨63, "fmov_d", 0xfffffc00, 0x9e670000, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .gpr⟩], false⟩,
  ⟨64, "uzp1_4s", 0xffe0fc00, 0x4e801800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨65, "uzp2_4s", 0xffe0fc00, 0x4e805800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨66, "zip1_4s", 0xffe0fc00, 0x4e803800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨67, "zip2_4s", 0xffe0fc00, 0x4e807800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨68, "zip1_2d", 0xffe0fc00, 0x4ec03800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨69, "zip2_2d", 0xffe0fc00, 0x4ec07800, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨70, "ext_4", 0xffe0fc00, 0x6e002000, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨71, "ext_8", 0xffe0fc00, 0x6e004000, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨72, "ext_12", 0xffe0fc00, 0x6e006000, 0, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨73, "sha256h", 0xffe0fc00, 0x5e004000, 1, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨74, "sha256h2", 0xffe0fc00, 0x5e005000, 1, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨75, "sha256su0", 0xfffffc00, 0x5e282800, 1, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩], false⟩,
  ⟨76, "sha256su1", 0xffe0fc00, 0x5e006000, 1, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩], false⟩,
  ⟨77, "xar_2d", 0xffe00000, 0xce800000, 2, 0, [⟨0, 5, .vec⟩, ⟨5, 5, .vec⟩, ⟨16, 5, .vec⟩, ⟨10, 6, .uimm⟩], false⟩
]

/-! ## Live `arm64/arm64.tab` parser inside Lean 4 (zero hand-transcription gap) -/

private def stripComment (line : String) : String :=
  match line.splitOn "#" with
  | s :: _ => s.trimAscii.toString
  | [] => ""

private def parseBits (bitsStr : String) : Except String (Nat × Nat × List (Char × Nat × Nat)) := do
  let chars := bitsStr.toList.filter fun c => !c.isWhitespace
  if chars.length != 32 then throw s!"expected 32 bits, got {chars.length}"
  let mut mask := 0
  let mut val := 0
  let mut flds : List (Char × Nat × Nat) := []
  let mut k := 0
  for ch in chars do
    let bit := 31 - k
    if ch == '0' then
      mask := mask ||| (1 <<< bit)
    else if ch == '1' then
      mask := mask ||| (1 <<< bit)
      val := val ||| (1 <<< bit)
    else if ch.isAlpha then
      match flds.find? (fun e => e.1 == ch) with
      | none => flds := flds ++ [(ch, bit, 1)]
      | some (_, lo, wd) =>
        if lo != bit + 1 then throw s!"non-contiguous field {ch}"
        flds := flds.map fun e => if e.1 == ch then (ch, bit, wd + 1) else e
    else
      throw s!"bad bit char {ch}"
    k := k + 1
  return (mask, val, flds)

private def parseNatStr (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (fun acc c =>
    if '0' ≤ c && c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

private def parseWayLine (idx : Nat) (name : String) (rowCol : String) (wayText : String) : Except String TabRow := do
  let (bitsPart, notesPart) := match wayText.splitOn ";" with
    | [b] => (b, "")
    | b :: n :: _ => (b, n)
    | [] => ("", "")
  let (mask, val, flds) ← parseBits bitsPart
  let mut need := 0
  let mut flags :=
    if name == "ret" then 4 else if name == "svc0" then 8 else if name == "nop" then 16 else 0
  let mut rules : List (Char × Char × String × Nat) := []
  for tok in (notesPart.splitOn " ").filter (· != "") do
    if tok.startsWith "needs=" then
      let f := (tok.drop 6).toString
      if f == "sha2" then need := 1
      else if f == "sha3" then need := 2
      else throw s!"unknown needs={f}"
    else if tok.startsWith "pc=" then
      flags := 1
      match (tok.drop 3).toString.toList with
      | [p] => rules := rules ++ [(p, p.toLower, "pc", 4)]
      | _ => throw s!"bad pc note {tok}"
    else if tok.startsWith "call=" then
      flags := 2
    else
      match tok.splitOn "=" with
      | [lhs, rhs] =>
        let p := match lhs.toList with | [c] => c | _ => ' '
        if p == ' ' then throw s!"bad note {tok}"
        match rhs.splitOn "*" with
        | [fs, ks] =>
          let fc := match fs.toList with | [c] => c | _ => ' '
          let some k := parseNatStr ks | throw s!"bad times {tok}"
          rules := rules ++ [(p, fc, "times", k)]
        | _ =>
          match rhs.splitOn "-" with
          | [ks, fs] =>
            let fc := match fs.toList with | [c] => c | _ => ' '
            let some k := parseNatStr ks | throw s!"bad from {tok}"
            rules := rules ++ [(p, fc, "from", k)]
          | _ => throw s!"bad rule {tok}"
      | _ => throw s!"bad note {tok}"
  let rowToks := ((rowCol.splitOn " ").filter (· != "")).drop 1
  let mut outFields : List TabField := []
  for t in rowToks do
    let keyStr := if t.startsWith "." then (t.drop 1).toString else t
    let keyChar := match keyStr.toList with | [c] => c | _ => ' '
    if keyChar == ' ' then throw s!"bad row token {t}"
    match flds.find? (fun e => e.1 == keyChar) with
    | some (_, lo, wd) =>
      let kind :=
        if ['D', 'S', 'P', 'B'].contains keyChar then .gpr
        else if ['X', 'Y', 'Z'].contains keyChar then .vec
        else .uimm
      outFields := outFields ++ [⟨lo, wd, kind⟩]
    | none =>
      match rules.find? (fun r => r.1 == keyChar) with
      | none => throw s!"missing field/rule for {keyChar} in {name}"
      | some (_, fc, how, k) =>
        match flds.find? (fun e => e.1 == fc) with
        | none => throw s!"missing lower field {fc} in {name}"
        | some (_, lo, wd) =>
          let kind :=
            if how == "times" then .times k
            else if how == "from" then .fromK k
            else .pcRel
          outFields := outFields ++ [⟨lo, wd, kind⟩]
  let isLsl := rules.length == 2 && name == "lsl_ri"
  return ⟨idx, name, mask, val, need, flags, outFields, isLsl⟩

def parseArm64Tab (text : String) : Except String (List TabRow) := do
  let mut cur : Option (String × String) := none
  let mut rows : List TabRow := []
  for raw in text.lines.toList do
    let line := stripComment raw.toString
    if line.isEmpty || line.startsWith "+" then continue
    if line.startsWith "=" then
      let some (nm, rcol) := cur | throw "way line without row header"
      let wayText := (line.drop 1).toString.trimAscii.toString
      let r ← parseWayLine (rows.length + 1) nm rcol wayText
      rows := rows ++ [r]
    else
      let parts := line.splitOn "|"
      if parts.length != 4 then throw s!"bad row header: {line}"
      let nm := parts[0]!.trimAscii.toString
      let rcol := parts[2]!.trimAscii.toString
      cur := some (nm, rcol)
  return rows

def checkTabText (text : String) : Bool :=
  match parseArm64Tab text with
  | .ok rows => decide (rows = specRows)
  | .error _ => false

/-! ## Declarative `arm64/word.py` semantics: `rowMatches` and `specEncode` -/

def fieldRaw (f : TabField) (w : Nat) : Nat :=
  (w / 2 ^ f.low) % 2 ^ f.width

def rowMatches (r : TabRow) (w : Nat) : Bool :=
  decide ((w &&& r.mask) = r.val) &&
  r.fields.all (fun f => match f.kind with | .gpr => decide (fieldRaw f w < 31) | _ => true) &&
  (!r.isLsl || decide ((w / 65536) % 64 = (w / 1024) % 64 + 1 ∧ (w / 1024) % 64 < 63))

def decodeFieldVal (f : TabField) (w : Nat) : Nat :=
  let raw := fieldRaw f w
  match f.kind with
  | .gpr | .vec | .uimm => raw
  | .times k => raw * k
  | .fromK k => k - raw
  | .pcRel =>
    let half := 2 ^ (f.width - 1)
    let full := 2 ^ f.width
    if raw ≥ half then 4294967296 - 4 * (full - raw) else 4 * raw

def encodeFieldRaw (f : TabField) (v : Nat) : Option Nat :=
  let full := 2 ^ f.width
  match f.kind with
  | .gpr => if v < 31 then some v else none
  | .vec | .uimm => if v < full then some v else none
  | .times k => if k > 0 ∧ v % k = 0 ∧ v / k < full then some (v / k) else none
  | .fromK k => if v ≤ k ∧ k - v < full then some (k - v) else none
  | .pcRel =>
    let half := 2 ^ (f.width - 1)
    if v < 4 * half ∧ v % 4 = 0 then some (v / 4)
    else if v < 4294967296 ∧ (4294967296 - v) % 4 = 0 ∧
            0 < (4294967296 - v) / 4 ∧ (4294967296 - v) / 4 ≤ half then
      some (full - (4294967296 - v) / 4)
    else none

def specEncodeFields : List TabField → List Nat → Nat → Option Nat
  | [], [], acc => some acc
  | f :: fs, v :: vs, acc =>
    match encodeFieldRaw f v with
    | none => none
    | some raw => specEncodeFields fs vs (acc + raw * 2 ^ f.low)
  | _, _, _ => none

def specEncode (r : TabRow) (ops : List Nat) : Option Nat :=
  match specEncodeFields r.fields ops r.val with
  | none => none
  | some w =>
    if r.isLsl then
      match ops with
      | [_, _, sh] =>
        if 1 ≤ sh ∧ sh ≤ 63 then some (w + (63 - sh) * 1024) else none
      | _ => none
    else some w

/-! ## Computable mirrors of `arm64_decode_spec.ode` -/

def decFixedBranch (w : Nat) : Nat :=
  let hi16 := w / 65536
  let lo16 := w % 65536
  let top6 := w / 67108864
  let top8 := w / 16777216
  let top9 := w / 8388608
  let rd := w % 32
  if hi16 = 54879 ∧ lo16 = 960 then 46
  else if hi16 = 54272 ∧ lo16 = 1 then 47
  else if hi16 = 54531 ∧ lo16 = 8223 then 48
  else if top6 = 5 then 38
  else if top6 = 37 then 45
  else if top8 = 84 then
    if (w / 16) % 2 = 0 then
      let cc := w % 16
      if cc = 0 then 39 else if cc = 1 then 40 else if cc = 2 then 41
      else if cc = 3 then 42 else if cc = 8 then 43 else if cc = 9 then 44 else 0
    else 0
  else if top9 = 485 then if rd < 31 then 5 else 0
  else 0

def decTop10 (w : Nat) : Nat :=
  let top10 := w / 4194304
  let rd := w % 32
  let rn := (w / 32) % 32
  if top10 = 580 then
    if rn < 31 ∧ rd < 31 then 9 else if rn = 31 ∧ rd = 31 then 16 else if rn = 31 ∧ rd < 31 then 18 else 0
  else if top10 = 836 then
    if rn < 31 ∧ rd < 31 then 10 else if rn = 31 ∧ rd = 31 then 17 else 0
  else if top10 = 845 then
    if rn < 31 ∧ rd < 31 then
      let r := (w / 65536) % 64
      let s := (w / 1024) % 64
      if s = 63 then 12 else if r = s + 1 then 11 else 0
    else 0
  else if top10 = 964 then if rd = 31 ∧ rn < 31 then 31 else 0
  else if top10 = 997 then if rd < 31 then (if rn < 31 then 19 else 28) else 0
  else if top10 = 996 then if rd < 31 then (if rn < 31 then 20 else 29) else 0
  else if top10 = 741 then if rd < 31 ∧ rn < 31 then 21 else 0
  else if top10 = 740 then if rd < 31 ∧ rn < 31 then 22 else 0
  else if top10 = 229 then if rd < 31 ∧ rn < 31 then 23 else 0
  else if top10 = 228 then if rd < 31 ∧ rn < 31 then 24 else 0
  else if top10 = 998 then if rn < 31 then (if rd = 0 then 25 else if rd = 1 then 26 else 0) else 0
  else if top10 = 247 then if rn < 31 then 51 else 54
  else if top10 = 246 then if rn < 31 then 52 else 55
  else 0

def decTop11Gpr (w : Nat) : Nat :=
  let top11 := w / 2097152
  let rd := w % 32
  let rn := (w / 32) % 32
  let rm := (w / 65536) % 32
  let ra := (w / 1024) % 32
  let op6 := (w / 1024) % 64
  if top11 = 1684 then if rd < 31 then 3 else 0
  else if top11 = 660 then if rd < 31 then 4 else 0
  else if top11 = 1360 then if op6 = 0 ∧ rd < 31 ∧ rm < 31 then (if rn = 31 then 1 else 13) else 0
  else if top11 = 336 then if op6 = 0 ∧ rn = 31 ∧ rd < 31 ∧ rm < 31 then 2 else 0
  else if top11 = 1112 then if op6 = 0 ∧ rd < 31 ∧ rn < 31 ∧ rm < 31 then 6 else 0
  else if top11 = 1624 then if op6 = 0 ∧ rd < 31 ∧ rn < 31 ∧ rm < 31 then 7 else 0
  else if top11 = 1240 then if op6 = 31 ∧ rd < 31 ∧ rn < 31 ∧ rm < 31 then 8 else 0
  else if top11 = 1104 then if op6 = 0 ∧ rd < 31 ∧ rn < 31 ∧ rm < 31 then 14 else 0
  else if top11 = 1616 then if op6 = 0 ∧ rd < 31 ∧ rn < 31 ∧ rm < 31 then 15 else 0
  else if top11 = 1344 then if rd < 31 ∧ rn < 31 ∧ ra < 31 then 27 else 0
  else if top11 = 1880 then if op6 = 0 ∧ rd = 31 ∧ rn < 31 ∧ rm < 31 then 30 else 0
  else if top11 = 1236 then
    if rd < 31 ∧ rn < 31 ∧ rm < 31 ∧ op6 % 4 = 0 then
      let cc := op6 / 4
      if cc = 0 then 32 else if cc = 1 then 33 else if cc = 2 then 34
      else if cc = 3 then 35 else if cc = 8 then 36 else if cc = 9 then 37 else 0
    else 0
  else 0

def decTop11Vec (w : Nat) : Nat :=
  let top11 := w / 2097152
  let rn := (w / 32) % 32
  let rm := (w / 65536) % 32
  let op6 := (w / 1024) % 64
  if top11 = 610 then if rm = 0 ∧ op6 = 30 ∧ rn < 31 then 49 else 0
  else if top11 = 608 then if rm = 0 ∧ op6 = 30 ∧ rn < 31 then 50 else 0
  else if top11 = 1376 then if rn < 31 then 53 else 0
  else if top11 = 881 then if op6 = 7 then 56 else 0
  else if top11 = 629 then if op6 = 7 then 57 else if op6 = 33 then 59 else 0
  else if top11 = 625 then if op6 = 7 then 58 else 0
  else if top11 = 883 then if rm = 0 ∧ op6 = 2 then 60 else 0
  else if top11 = 889 then if op6 = 1 then 61 else 0
  else if top11 = 633 then if op6 = 21 then 62 else 0
  else if top11 = 1267 then if rm = 7 ∧ op6 = 0 ∧ rn < 31 then 63 else 0
  else if top11 = 628 then
    if op6 = 6 then 64 else if op6 = 22 then 65 else if op6 = 14 then 66 else if op6 = 30 then 67 else 0
  else if top11 = 630 then if op6 = 14 then 68 else if op6 = 30 then 69 else 0
  else if top11 = 880 then if op6 = 8 then 70 else if op6 = 16 then 71 else if op6 = 24 then 72 else 0
  else if top11 = 752 then if op6 = 16 then 73 else if op6 = 20 then 74 else if op6 = 24 then 76 else 0
  else if top11 = 753 then if rm = 8 ∧ op6 = 10 then 75 else 0
  else if top11 = 1652 then 77
  else 0

def decOpcode (w : Nat) : Nat :=
  let a := decFixedBranch w
  if a ≠ 0 then a
  else
    let b := decTop10 w
    if b ≠ 0 then b
    else
      let c := decTop11Gpr w
      if c ≠ 0 then c else decTop11Vec w

def decNeeds (op : Nat) : Nat :=
  if op ≥ 73 ∧ op ≤ 76 then 1 else if op = 77 then 2 else 0

def decFlags (op : Nat) : Nat :=
  if op ≥ 38 ∧ op ≤ 44 then 1 else if op = 45 then 2
  else if op = 46 then 4 else if op = 47 then 8 else if op = 48 then 16 else 0

def decNops (op : Nat) : Nat :=
  if op = 0 ∨ (op ≥ 46 ∧ op ≤ 48) then 0
  else if op = 16 ∨ op = 17 ∨ (op ≥ 38 ∧ op ≤ 45) then 1
  else if op ≤ 4 ∨ op = 18 ∨ op = 25 ∨ op = 26 ∨ op = 28 ∨ op = 29
      ∨ op = 30 ∨ op = 31 ∨ op = 49 ∨ op = 50 ∨ op = 54 ∨ op = 55
      ∨ op = 60 ∨ op = 63 ∨ op = 75 then 2
  else if op = 27 ∨ op = 53 ∨ op = 77 then 4
  else 3

def decOp0 (w op : Nat) : Nat :=
  if op = 0 ∨ (op ≥ 46 ∧ op ≤ 48) then 0
  else if op = 16 ∨ op = 17 then (w / 1024) % 4096
  else if op = 25 ∨ op = 26 ∨ op = 30 ∨ op = 31 then (w / 32) % 32
  else if op = 38 then
    let raw := w % 67108864
    if raw ≥ 33554432 then 4294967296 - 4 * (67108864 - raw) else 4 * raw
  else if op ≥ 39 ∧ op ≤ 44 then
    let raw := (w / 32) % 524288
    if raw ≥ 262144 then 4294967296 - 4 * (524288 - raw) else 4 * raw
  else if op = 45 then w % 67108864
  else w % 32

def decOp1 (w op : Nat) : Nat :=
  if op = 0 ∨ op = 16 ∨ op = 17 ∨ (op ≥ 38 ∧ op ≤ 48) then 0
  else if op = 1 ∨ op = 2 ∨ op = 30 then (w / 65536) % 32
  else if op ≥ 3 ∧ op ≤ 5 then (w / 32) % 65536
  else if op = 18 ∨ op = 31 then (w / 1024) % 4096
  else if op = 25 ∨ op = 26 ∨ op = 28 ∨ op = 29 then 8 * ((w / 1024) % 4096)
  else if op = 27 ∨ op = 53 then (w / 1024) % 32
  else if op = 54 ∨ op = 55 then 16 * ((w / 1024) % 4096)
  else (w / 32) % 32

def decOp2 (w op : Nat) : Nat :=
  if op = 5 then 16 * ((w / 2097152) % 4)
  else if (op ≥ 6 ∧ op ≤ 8) ∨ (op ≥ 13 ∧ op ≤ 15) ∨ (op ≥ 32 ∧ op ≤ 37)
      ∨ (op ≥ 56 ∧ op ≤ 59) ∨ op = 62 ∨ (op ≥ 64 ∧ op ≤ 74) ∨ op = 76 ∨ op = 77 then
    (w / 65536) % 32
  else if op = 9 ∨ op = 10 ∨ op = 23 ∨ op = 24 then (w / 1024) % 4096
  else if op = 11 then 64 - ((w / 65536) % 64)
  else if op = 12 then (w / 65536) % 64
  else if op = 19 ∨ op = 20 then 8 * ((w / 1024) % 4096)
  else if op = 21 ∨ op = 22 then 4 * ((w / 1024) % 4096)
  else if op = 27 ∨ op = 53 then (w / 32) % 32
  else if op = 51 ∨ op = 52 then 16 * ((w / 1024) % 4096)
  else if op = 61 then 32 - ((w / 65536) % 32)
  else 0

def decOp3 (w op : Nat) : Nat :=
  if op = 27 then 8 * ((w / 32768) % 64)
  else if op = 53 then 16 * ((w / 32768) % 64)
  else if op = 77 then (w / 1024) % 64
  else 0

def decOps (w op : Nat) : List Nat :=
  ([decOp0 w op, decOp1 w op, decOp2 w op, decOp3 w op]).take (decNops op)

def decWordField (w j : Nat) : Nat :=
  let op := decOpcode w
  if j = 0 then op
  else if j = 1 then decNeeds op
  else if j = 2 then decFlags op
  else if j = 3 then decNops op
  else if j = 4 then decOp0 w op
  else if j = 5 then decOp1 w op
  else if j = 6 then decOp2 w op
  else decOp3 w op

def u32LE (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

def decWordOut (w : Nat) : List Nat :=
  (List.range 8).flatMap fun j => u32LE (decWordField w j)

/-! ## Universal `2^32` soundness, completeness, disjointness, and round-trip bijection -/

private theorem nat_and_split (a b k : Nat) :
    (a &&& b) = ((a / 2 ^ k) &&& (b / 2 ^ k)) * 2 ^ k + ((a % 2 ^ k) &&& (b % 2 ^ k)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : (a % 2 ^ k) &&& (b % 2 ^ k) < 2 ^ k :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt a (Nat.two_pow_pos k))
  rw [Nat.testBit_and, Nat.mul_comm _ (2 ^ k), Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hi : i < k
  · simp [hi, Nat.testBit_and, Nat.testBit_mod_two_pow]
  · simp [hi, Nat.testBit_and, Nat.testBit_div_two_pow, show i - k + k = i by omega]

private theorem nat_and_eq_split (w m v k : Nat) :
    (w &&& m = v) ↔ ((w / 2 ^ k) &&& (m / 2 ^ k) = v / 2 ^ k ∧ (w % 2 ^ k) &&& (m % 2 ^ k) = v % 2 ^ k) := by
  rw [nat_and_split w m k]
  have hlt : (w % 2 ^ k) &&& (m % 2 ^ k) < 2 ^ k :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt w (Nat.two_pow_pos k))
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  constructor
  · intro h
    have hdiv : (((w / 2 ^ k) &&& (m / 2 ^ k)) * 2 ^ k + ((w % 2 ^ k) &&& (m % 2 ^ k))) / 2 ^ k = v / 2 ^ k :=
      congrArg (· / 2 ^ k) h
    have hmod : (((w / 2 ^ k) &&& (m / 2 ^ k)) * 2 ^ k + ((w % 2 ^ k) &&& (m % 2 ^ k))) % 2 ^ k = v % 2 ^ k :=
      congrArg (· % 2 ^ k) h
    rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero] at hdiv
    rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod
    exact ⟨hdiv, hmod⟩
  · intro ⟨h1, h2⟩
    rw [h1, h2, Nat.mul_comm]
    exact Nat.div_add_mod v (2 ^ k)

private theorem nat_and_hi_bits (x v k j : Nat) (hx : x < 2 ^ k) (hj : j ≤ k) :
    (x &&& (2 ^ k - 2 ^ j) = v) ↔ (x / 2 ^ j = v / 2 ^ j ∧ v % 2 ^ j = 0) := by
  rw [nat_and_eq_split x (2 ^ k - 2 ^ j) v j]
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add, show k - j + j = k by omega]
  have hm_sub : 2 ^ k - 2 ^ j = (2 ^ (k - j) - 1) * 2 ^ j := by
    rw [Nat.sub_mul, Nat.one_mul, ← hpow]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hm_div : (2 ^ k - 2 ^ j) / 2 ^ j = 2 ^ (k - j) - 1 := by
    rw [hm_sub, Nat.mul_div_cancel _ hpos]
  have hm_mod : (2 ^ k - 2 ^ j) % 2 ^ j = 0 := by
    rw [hm_sub, Nat.mul_mod_left]
  rw [hm_div, hm_mod, Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
  have hdiv_lt : x / 2 ^ j < 2 ^ (k - j) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]; exact hx
  rw [Nat.mod_eq_of_lt hdiv_lt]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩

private theorem and32_slices (w m v : Nat) :
    (w &&& m = v) ↔
      ((w / 2097152) &&& (m / 2097152) = v / 2097152 ∧
       ((w / 65536) % 32) &&& ((m / 65536) % 32) = (v / 65536) % 32 ∧
       ((w / 1024) % 64) &&& ((m / 1024) % 64) = (v / 1024) % 64 ∧
       ((w / 32) % 32) &&& ((m / 32) % 32) = (v / 32) % 32 ∧
       (w % 32) &&& (m % 32) = v % 32) := by
  have h21 := nat_and_eq_split w m v 21
  have h16 := nat_and_eq_split (w % 2 ^ 21) (m % 2 ^ 21) (v % 2 ^ 21) 16
  have h10 := nat_and_eq_split (w % 2 ^ 21 % 2 ^ 16) (m % 2 ^ 21 % 2 ^ 16) (v % 2 ^ 21 % 2 ^ 16) 10
  have h5 := nat_and_eq_split (w % 2 ^ 21 % 2 ^ 16 % 2 ^ 10) (m % 2 ^ 21 % 2 ^ 16 % 2 ^ 10) (v % 2 ^ 21 % 2 ^ 16 % 2 ^ 10) 5
  have hs16 (x : Nat) : x % 2 ^ 21 / 2 ^ 16 = (x / 65536) % 32 := by omega
  have hs10 (x : Nat) : x % 2 ^ 21 % 2 ^ 16 / 2 ^ 10 = (x / 1024) % 64 := by omega
  have hs5 (x : Nat) : x % 2 ^ 21 % 2 ^ 16 % 2 ^ 10 / 2 ^ 5 = (x / 32) % 32 := by omega
  have hs0 (x : Nat) : x % 2 ^ 21 % 2 ^ 16 % 2 ^ 10 % 2 ^ 5 = x % 32 := by omega
  rw [h21, h16, h10, h5, hs16, hs16, hs16, hs10, hs10, hs10, hs5, hs5, hs5, hs0, hs0, hs0]

private theorem and_slice_0 (x : Nat) : (x &&& 0 = 0) ↔ True := by simp
private theorem and_slice_31 (x v : Nat) (hx : x < 32) : (x &&& 31 = v) ↔ x = v := by
  simpa [Nat.mod_one] using nat_and_hi_bits x v 5 0 hx (by decide)
private theorem and_slice_63 (x v : Nat) (hx : x < 64) : (x &&& 63 = v) ↔ x = v := by
  simpa [Nat.mod_one] using nat_and_hi_bits x v 6 0 hx (by decide)
private theorem and_slice_2047 (x v : Nat) (hx : x < 2048) : (x &&& 2047 = v) ↔ x = v := by
  simpa [Nat.mod_one] using nat_and_hi_bits x v 11 0 hx (by decide)
private theorem and_slice_2046 (x v : Nat) (hx : x < 2048) :
    (x &&& 2046 = v) ↔ (x / 2 = v / 2 ∧ v % 2 = 0) := by
  simpa using nat_and_hi_bits x v 11 1 hx (by decide)
private theorem and_slice_2044 (x v : Nat) (hx : x < 2048) :
    (x &&& 2044 = v) ↔ (x / 4 = v / 4 ∧ v % 4 = 0) := by
  simpa using nat_and_hi_bits x v 11 2 hx (by decide)
private theorem and_slice_2040 (x v : Nat) (hx : x < 2048) :
    (x &&& 2040 = v) ↔ (x / 8 = v / 8 ∧ v % 8 = 0) := by
  simpa using nat_and_hi_bits x v 11 3 hx (by decide)
private theorem and_slice_2016 (x v : Nat) (hx : x < 2048) :
    (x &&& 2016 = v) ↔ (x / 32 = v / 32 ∧ v % 32 = 0) := by
  simpa using nat_and_hi_bits x v 11 5 hx (by decide)

private theorem and_32_full (w v : Nat) (hw : w < 4294967296) :
    (w &&& 4294967295 = v) ↔ w = v := by
  simpa [Nat.mod_one] using nat_and_hi_bits w v 32 0 hw (by decide)

/-- Fast structural characterization of `rowMatches r w = true` for each of the 77 rows. -/
private def rowCond (id w : Nat) : Prop :=
  let b21 := w / 2097152
  let b16 := (w / 65536) % 32
  let b10 := (w / 1024) % 64
  let b5  := (w / 32) % 32
  let b0  := w % 32
  match id with
  | 1 => b21 = 1360 ∧ b10 = 0 ∧ b5 = 31 ∧ b0 < 31 ∧ b16 < 31
  | 2 => b21 = 336 ∧ b10 = 0 ∧ b5 = 31 ∧ b0 < 31 ∧ b16 < 31
  | 3 => b21 = 1684 ∧ b0 < 31
  | 4 => b21 = 660 ∧ b0 < 31
  | 5 => b21 / 4 = 485 ∧ b0 < 31
  | 6 => b21 = 1112 ∧ b10 = 0 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 7 => b21 = 1624 ∧ b10 = 0 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 8 => b21 = 1240 ∧ b10 = 31 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 9 => b21 / 2 = 580 ∧ b0 < 31 ∧ b5 < 31
  | 10 => b21 / 2 = 836 ∧ b0 < 31 ∧ b5 < 31
  | 11 => b21 / 2 = 845 ∧ b0 < 31 ∧ b5 < 31 ∧ (w / 65536) % 64 = b10 + 1 ∧ b10 < 63
  | 12 => b21 / 2 = 845 ∧ b10 = 63 ∧ b0 < 31 ∧ b5 < 31
  | 13 => b21 = 1360 ∧ b10 = 0 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 14 => b21 = 1104 ∧ b10 = 0 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 15 => b21 = 1616 ∧ b10 = 0 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 16 => b21 / 2 = 580 ∧ b5 = 31 ∧ b0 = 31
  | 17 => b21 / 2 = 836 ∧ b5 = 31 ∧ b0 = 31
  | 18 => b21 / 2 = 580 ∧ b5 = 31 ∧ b0 < 31
  | 19 => b21 / 2 = 997 ∧ b0 < 31 ∧ b5 < 31
  | 20 => b21 / 2 = 996 ∧ b0 < 31 ∧ b5 < 31
  | 21 => b21 / 2 = 741 ∧ b0 < 31 ∧ b5 < 31
  | 22 => b21 / 2 = 740 ∧ b0 < 31 ∧ b5 < 31
  | 23 => b21 / 2 = 229 ∧ b0 < 31 ∧ b5 < 31
  | 24 => b21 / 2 = 228 ∧ b0 < 31 ∧ b5 < 31
  | 25 => b21 / 2 = 998 ∧ b0 = 0 ∧ b5 < 31
  | 26 => b21 / 2 = 998 ∧ b0 = 1 ∧ b5 < 31
  | 27 => b21 = 1344 ∧ b0 < 31 ∧ (w / 1024) % 32 < 31 ∧ b5 < 31
  | 28 => b21 / 2 = 997 ∧ b5 = 31 ∧ b0 < 31
  | 29 => b21 / 2 = 996 ∧ b5 = 31 ∧ b0 < 31
  | 30 => b21 = 1880 ∧ b10 = 0 ∧ b0 = 31 ∧ b5 < 31 ∧ b16 < 31
  | 31 => b21 / 2 = 964 ∧ b0 = 31 ∧ b5 < 31
  | 32 => b21 = 1236 ∧ b10 = 0 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 33 => b21 = 1236 ∧ b10 = 4 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 34 => b21 = 1236 ∧ b10 = 8 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 35 => b21 = 1236 ∧ b10 = 12 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 36 => b21 = 1236 ∧ b10 = 32 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 37 => b21 = 1236 ∧ b10 = 36 ∧ b0 < 31 ∧ b5 < 31 ∧ b16 < 31
  | 38 => b21 / 32 = 5
  | 39 => b21 / 8 = 84 ∧ b0 = 0
  | 40 => b21 / 8 = 84 ∧ b0 = 1
  | 41 => b21 / 8 = 84 ∧ b0 = 2
  | 42 => b21 / 8 = 84 ∧ b0 = 3
  | 43 => b21 / 8 = 84 ∧ b0 = 8
  | 44 => b21 / 8 = 84 ∧ b0 = 9
  | 45 => b21 / 32 = 37
  | 46 => w = 0xd65f03c0
  | 47 => w = 0xd4000001
  | 48 => w = 0xd503201f
  | 49 => b21 = 610 ∧ b16 = 0 ∧ b10 = 30 ∧ b5 < 31
  | 50 => b21 = 608 ∧ b16 = 0 ∧ b10 = 30 ∧ b5 < 31
  | 51 => b21 / 2 = 247 ∧ b5 < 31
  | 52 => b21 / 2 = 246 ∧ b5 < 31
  | 53 => b21 = 1376 ∧ b5 < 31
  | 54 => b21 / 2 = 247 ∧ b5 = 31
  | 55 => b21 / 2 = 246 ∧ b5 = 31
  | 56 => b21 = 881 ∧ b10 = 7
  | 57 => b21 = 629 ∧ b10 = 7
  | 58 => b21 = 625 ∧ b10 = 7
  | 59 => b21 = 629 ∧ b10 = 33
  | 60 => b21 = 883 ∧ b16 = 0 ∧ b10 = 2
  | 61 => b21 = 889 ∧ b10 = 1
  | 62 => b21 = 633 ∧ b10 = 21
  | 63 => b21 = 1267 ∧ b16 = 7 ∧ b10 = 0 ∧ b5 < 31
  | 64 => b21 = 628 ∧ b10 = 6
  | 65 => b21 = 628 ∧ b10 = 22
  | 66 => b21 = 628 ∧ b10 = 14
  | 67 => b21 = 628 ∧ b10 = 30
  | 68 => b21 = 630 ∧ b10 = 14
  | 69 => b21 = 630 ∧ b10 = 30
  | 70 => b21 = 880 ∧ b10 = 8
  | 71 => b21 = 880 ∧ b10 = 16
  | 72 => b21 = 880 ∧ b10 = 24
  | 73 => b21 = 752 ∧ b10 = 16
  | 74 => b21 = 752 ∧ b10 = 20
  | 75 => b21 = 753 ∧ b16 = 8 ∧ b10 = 10
  | 76 => b21 = 752 ∧ b10 = 24
  | 77 => b21 = 1652
  | _ => False

private theorem rowMatches_part1 (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ specRows.take 26, (rowMatches r w = true) ↔ rowCond r.id w := by
  have h21 : w / 2097152 < 2048 := by omega
  have h16 : (w / 65536) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h10 : (w / 1024) % 64 < 64 := Nat.mod_lt _ (by decide)
  have h5 : (w / 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h0 : w % 32 < 32 := Nat.mod_lt _ (by decide)
  intro r hr
  simp only [specRows, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowMatches, rowCond, fieldRaw, List.all_cons, List.all_nil, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq, Nat.pow_zero, Nat.div_one,
      show (2 ^ 5 : Nat) = 32 by decide, show (2 ^ 16 : Nat) = 65536 by decide]
    rw [and32_slices w]
    simp only [Nat.reduceDiv, Nat.reduceMod,
      and_slice_0, and_slice_31 _ _ h5, and_slice_31 _ _ h0,
      and_slice_63 _ _ h10, and_slice_2047 _ _ h21,
      and_slice_2046 _ _ h21, and_slice_2044 _ _ h21,
      true_and, and_true]
    try (constructor <;> (intro h; revert h; try simp only [and_imp]; intros; repeat' apply And.intro) <;> omega)

private theorem rowMatches_part2 (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ (specRows.drop 26).take 26, (rowMatches r w = true) ↔ rowCond r.id w := by
  have h21 : w / 2097152 < 2048 := by omega
  have h16 : (w / 65536) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h10 : (w / 1024) % 64 < 64 := Nat.mod_lt _ (by decide)
  have h5 : (w / 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h0 : w % 32 < 32 := Nat.mod_lt _ (by decide)
  intro r hr
  simp only [specRows, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowMatches, rowCond, fieldRaw, List.all_cons, List.all_nil, Bool.and_true,
      Bool.not_false, Bool.true_or, Bool.and_eq_true, decide_eq_true_eq, Nat.pow_zero,
      Nat.div_one, show (2 ^ 5 : Nat) = 32 by decide, show (2 ^ 10 : Nat) = 1024 by decide,
      show (2 ^ 16 : Nat) = 65536 by decide]
    try (rw [and_32_full w _ hw]; rfl)
    rw [and32_slices w]
    simp only [Nat.reduceDiv, Nat.reduceMod,
      and_slice_0, and_slice_31 _ _ h16, and_slice_31 _ _ h5, and_slice_31 _ _ h0,
      and_slice_63 _ _ h10, and_slice_2047 _ _ h21,
      and_slice_2046 _ _ h21, and_slice_2040 _ _ h21, and_slice_2016 _ _ h21,
      true_and, and_true]
    try (constructor <;> (intro h; revert h; try simp only [and_imp]; intros; repeat' apply And.intro) <;> omega)

private theorem rowMatches_part3 (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ specRows.drop 52, (rowMatches r w = true) ↔ rowCond r.id w := by
  have h21 : w / 2097152 < 2048 := by omega
  have h16 : (w / 65536) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h10 : (w / 1024) % 64 < 64 := Nat.mod_lt _ (by decide)
  have h5 : (w / 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h0 : w % 32 < 32 := Nat.mod_lt _ (by decide)
  intro r hr
  simp only [specRows, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowMatches, rowCond, fieldRaw, List.all_cons, List.all_nil, Bool.and_true,
      Bool.not_false, Bool.true_or, Bool.and_eq_true, decide_eq_true_eq,
      show (2 ^ 5 : Nat) = 32 by decide]
    rw [and32_slices w]
    simp only [Nat.reduceDiv, Nat.reduceMod,
      and_slice_0, and_slice_31 _ _ h16, and_slice_31 _ _ h5,
      and_slice_63 _ _ h10, and_slice_2047 _ _ h21, and_slice_2046 _ _ h21,
      true_and, and_true]
    try (constructor <;> (intro h; revert h; try simp only [and_imp]; intros; repeat' apply And.intro) <;> omega)

theorem rowMatches_one_iff (w : Nat) (hw : w < 4294967296) (r : TabRow)
    (hm : r ∈ specRows) : (rowMatches r w = true) ↔ rowCond r.id w := by
  have hsplit : specRows = specRows.take 26 ++ (specRows.drop 26).take 26 ++ specRows.drop 52 := by decide
  rw [hsplit, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact rowMatches_part1 w hw r hm
  · exact rowMatches_part2 w hw r hm
  · exact rowMatches_part3 w hw r hm

/-! ## Dispatcher soundness, completeness, and pairwise disjointness -/

private def fbIds : List Nat := [5, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
private def t10Ids : List Nat := [9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 51, 52, 54, 55]
private def gprIds : List Nat := [1, 2, 3, 4, 6, 7, 8, 13, 14, 15, 27, 30, 32, 33, 34, 35, 36, 37]
private def vecIds : List Nat := [49, 50, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]

private def inFB11 (t : Nat) : Bool :=
  t == 1714 || t == 1696 || t == 1704 ||
  (160 ≤ t && t ≤ 191) || (1184 ≤ t && t ≤ 1215) ||
  (672 ≤ t && t ≤ 679) || (1940 ≤ t && t ≤ 1943)

private def inT1011 (t : Nat) : Bool :=
  let u := t / 2
  u == 580 || u == 836 || u == 845 || u == 964 || u == 997 || u == 996 ||
  u == 741 || u == 740 || u == 229 || u == 228 || u == 998 || u == 247 || u == 246

private def inGpr11 (t : Nat) : Bool :=
  t == 1684 || t == 660 || t == 1360 || t == 336 || t == 1112 || t == 1624 ||
  t == 1240 || t == 1104 || t == 1616 || t == 1344 || t == 1880 || t == 1236

private def inVec11 (t : Nat) : Bool :=
  t == 610 || t == 608 || t == 1376 || t == 881 || t == 629 || t == 625 ||
  t == 883 || t == 889 || t == 633 || t == 1267 || t == 628 || t == 630 ||
  t == 880 || t == 752 || t == 753 || t == 1652

private def bucketOk (t : Nat) : Bool :=
  !(inFB11 t && inT1011 t) && !(inFB11 t && inGpr11 t) && !(inFB11 t && inVec11 t) &&
  !(inT1011 t && inGpr11 t) && !(inT1011 t && inVec11 t) && !(inGpr11 t && inVec11 t)

private theorem top11_buckets_disjoint :
    (List.range 64).all (fun a => (List.range 32).all (fun b => bucketOk (a * 32 + b))) = true := by
  decide

private theorem iteT {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem iteF {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem ite_elim {α : Type} {p : Prop} [Decidable p] {a b : α} {P : α → Prop}
    (ha : p → P a) (hb : ¬ p → P b) : P (if p then a else b) := by
  by_cases hp : p
  · rw [iteT hp]; exact ha hp
  · rw [iteF hp]; exact hb hp

private theorem decFixedBranch_sound (w : Nat) :
    decFixedBranch w ≠ 0 → decFixedBranch w ∈ fbIds ∧ rowCond (decFixedBranch w) w ∧ inFB11 (w / 2097152) = true := by
  let P : Nat → Prop := fun r => r ≠ 0 → r ∈ fbIds ∧ rowCond r w ∧ inFB11 (w / 2097152) = true
  change P (decFixedBranch w)
  dsimp only [decFixedBranch]
  repeat' (apply ite_elim (P := P) <;> intro _)
  all_goals
    intro hne
    first
      | exact absurd rfl hne
      | (refine ⟨by decide, ?_, ?_⟩ <;>
         simp only [rowCond, inFB11, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] <;>
         omega)

private theorem rowCond_imp_decFixedBranch (w id : Nat) (hid : id ∈ fbIds) (hc : rowCond id w) :
    decFixedBranch w = id := by
  simp only [fbIds, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc; dsimp only [decFixedBranch]
    repeat' (first | rw [iteT (by omega)] | rw [iteF (by omega)])

private theorem decTop10_sound (w : Nat) :
    decTop10 w ≠ 0 → decTop10 w ∈ t10Ids ∧ rowCond (decTop10 w) w ∧ inT1011 (w / 2097152) = true := by
  let P : Nat → Prop := fun r => r ≠ 0 → r ∈ t10Ids ∧ rowCond r w ∧ inT1011 (w / 2097152) = true
  change P (decTop10 w)
  dsimp only [decTop10]
  repeat' (apply ite_elim (P := P) <;> intro _)
  all_goals
    intro hne
    first
      | exact absurd rfl hne
      | (refine ⟨by decide, ?_, ?_⟩ <;>
         simp only [rowCond, inT1011, Bool.or_eq_true, beq_iff_eq] <;>
         omega)

private theorem rowCond_imp_decTop10 (w id : Nat) (hid : id ∈ t10Ids) (hc : rowCond id w) :
    decTop10 w = id := by
  simp only [t10Ids, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc; dsimp only [decTop10]
    repeat' (first | rw [iteT (by omega)] | rw [iteF (by omega)])

private theorem decTop11Gpr_sound (w : Nat) :
    decTop11Gpr w ≠ 0 → decTop11Gpr w ∈ gprIds ∧ rowCond (decTop11Gpr w) w ∧ inGpr11 (w / 2097152) = true := by
  let P : Nat → Prop := fun r => r ≠ 0 → r ∈ gprIds ∧ rowCond r w ∧ inGpr11 (w / 2097152) = true
  change P (decTop11Gpr w)
  dsimp only [decTop11Gpr]
  repeat' (apply ite_elim (P := P) <;> intro _)
  all_goals
    intro hne
    first
      | exact absurd rfl hne
      | (refine ⟨by decide, ?_, ?_⟩ <;>
         simp only [rowCond, inGpr11, Bool.or_eq_true, beq_iff_eq] <;>
         omega)

private theorem rowCond_imp_decTop11Gpr (w id : Nat) (hid : id ∈ gprIds) (hc : rowCond id w) :
    decTop11Gpr w = id := by
  simp only [gprIds, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc; dsimp only [decTop11Gpr]
    repeat' (first | rw [iteT (by omega)] | rw [iteF (by omega)])

private theorem decTop11Vec_sound (w : Nat) :
    decTop11Vec w ≠ 0 → decTop11Vec w ∈ vecIds ∧ rowCond (decTop11Vec w) w ∧ inVec11 (w / 2097152) = true := by
  let P : Nat → Prop := fun r => r ≠ 0 → r ∈ vecIds ∧ rowCond r w ∧ inVec11 (w / 2097152) = true
  change P (decTop11Vec w)
  dsimp only [decTop11Vec]
  repeat' (apply ite_elim (P := P) <;> intro _)
  all_goals
    intro hne
    first
      | exact absurd rfl hne
      | (refine ⟨by decide, ?_, ?_⟩ <;>
         simp only [rowCond, inVec11, Bool.or_eq_true, beq_iff_eq] <;>
         omega)

private theorem rowCond_imp_decTop11Vec_a (w id : Nat) (hid : id ∈ vecIds.take 13) (hc : rowCond id w) :
    decTop11Vec w = id := by
  simp only [vecIds, List.take, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc; dsimp only [decTop11Vec]
    rw [hc.1]
    repeat' (first | rw [iteT rfl] | rw [iteF (by decide)] | rw [iteT (by omega)] | rw [iteF (by omega)])

private theorem rowCond_imp_decTop11Vec_b (w id : Nat) (hid : id ∈ vecIds.drop 13) (hc : rowCond id w) :
    decTop11Vec w = id := by
  simp only [vecIds, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc; dsimp only [decTop11Vec]
    first | rw [hc] | rw [hc.1]
    repeat' (first | rw [iteT rfl] | rw [iteF (by decide)] | rw [iteT (by omega)] | rw [iteF (by omega)])

private theorem rowCond_imp_decTop11Vec (w id : Nat) (hid : id ∈ vecIds) (hc : rowCond id w) :
    decTop11Vec w = id := by
  have hs : vecIds = vecIds.take 13 ++ vecIds.drop 13 := by decide
  rw [hs, List.mem_append] at hid
  rcases hid with h | h
  · exact rowCond_imp_decTop11Vec_a w id h hc
  · exact rowCond_imp_decTop11Vec_b w id h hc

private theorem bucket_excl (t : Nat) (ht : t < 2048) :
    ¬ (inFB11 t = true ∧ inT1011 t = true) ∧
    ¬ (inFB11 t = true ∧ inGpr11 t = true) ∧
    ¬ (inFB11 t = true ∧ inVec11 t = true) ∧
    ¬ (inT1011 t = true ∧ inGpr11 t = true) ∧
    ¬ (inT1011 t = true ∧ inVec11 t = true) ∧
    ¬ (inGpr11 t = true ∧ inVec11 t = true) := by
  have ha : t / 32 < 64 := by omega
  have hb : t % 32 < 32 := by omega
  have hall := List.all_eq_true.mp (List.all_eq_true.mp top11_buckets_disjoint (t / 32) (List.mem_range.mpr ha)) (t % 32) (List.mem_range.mpr hb)
  have heq : t / 32 * 32 + t % 32 = t := by omega
  rw [heq] at hall
  simp only [bucketOk, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hall
  rcases hall with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro ⟨hx, hy⟩ <;> simp_all

private theorem specRow_id_bucket :
    ∀ r ∈ specRows, r.id ∈ fbIds ∨ r.id ∈ t10Ids ∨ r.id ∈ gprIds ∨ r.id ∈ vecIds := by
  have h : specRows.all (fun r => r.id ∈ fbIds || r.id ∈ t10Ids || r.id ∈ gprIds || r.id ∈ vecIds) = true := by decide
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using this

private theorem specRow_by_id :
    ∀ id, (id ∈ fbIds ∨ id ∈ t10Ids ∨ id ∈ gprIds ∨ id ∈ vecIds) → ∃ r ∈ specRows, r.id = id := by
  have h : (fbIds ++ t10Ids ++ gprIds ++ vecIds).all (fun id => specRows.any (fun r => r.id == id)) = true := by decide
  intro id hid
  have hmem : id ∈ fbIds ++ t10Ids ++ gprIds ++ vecIds := by
    simp only [List.mem_append]; rcases hid with h | h | h | h <;> simp [h]
  have := List.all_eq_true.mp h id hmem
  rw [List.any_eq_true] at this
  rcases this with ⟨r, hr, heq⟩
  exact ⟨r, hr, beq_iff_eq.mp heq⟩

private theorem specRow_id_unique :
    ∀ r1 ∈ specRows, ∀ r2 ∈ specRows, r1.id = r2.id → r1 = r2 := by
  have h : specRows.all (fun r1 => specRows.all (fun r2 => !(r1.id == r2.id) || (r1 == r2))) = true := by decide
  intro r1 h1 r2 h2 heq
  have := List.all_eq_true.mp (List.all_eq_true.mp h r1 h1) r2 h2
  simp [heq] at this
  exact this

private theorem specRow_id_ne_zero : ∀ r ∈ specRows, r.id ≠ 0 := by
  have h : specRows.all (fun r => r.id != 0) = true := by decide
  intro r hr; have := List.all_eq_true.mp h r hr; simpa using this

theorem decOpcode_eq_iff_rowCond (w : Nat) (hw : w < 4294967296) (r : TabRow) (hr : r ∈ specRows) :
    decOpcode w = r.id ↔ rowCond r.id w := by
  have ht : w / 2097152 < 2048 := by omega
  have ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩ := bucket_excl (w / 2097152) ht
  have hne0 : r.id ≠ 0 := specRow_id_ne_zero r hr
  constructor
  · intro heq
    dsimp only [decOpcode] at heq
    by_cases ha : decFixedBranch w ≠ 0
    · rw [iteT ha] at heq; rw [← heq]; exact (decFixedBranch_sound w ha).2.1
    · rw [iteF ha] at heq
      by_cases hb : decTop10 w ≠ 0
      · rw [iteT hb] at heq; rw [← heq]; exact (decTop10_sound w hb).2.1
      · rw [iteF hb] at heq
        by_cases hc : decTop11Gpr w ≠ 0
        · rw [iteT hc] at heq; rw [← heq]; exact (decTop11Gpr_sound w hc).2.1
        · rw [iteF hc] at heq
          have hd : decTop11Vec w ≠ 0 := by rw [heq]; exact hne0
          rw [← heq]; exact (decTop11Vec_sound w hd).2.1
  · intro hcond
    dsimp only [decOpcode]
    rcases specRow_id_bucket r hr with hfb | ht10 | hgpr | hvec
    · have ha := rowCond_imp_decFixedBranch w r.id hfb hcond
      have ha0 : decFixedBranch w ≠ 0 := by rw [ha]; exact hne0
      rw [iteT ha0, ha]
    · have hb := rowCond_imp_decTop10 w r.id ht10 hcond
      have hb0 : decTop10 w ≠ 0 := by rw [hb]; exact hne0
      have hbT := (decTop10_sound w hb0).2.2
      have ha0 : ¬ (decFixedBranch w ≠ 0) := fun h => hx12 ⟨(decFixedBranch_sound w h).2.2, hbT⟩
      rw [iteF ha0, iteT hb0, hb]
    · have hc := rowCond_imp_decTop11Gpr w r.id hgpr hcond
      have hc0 : decTop11Gpr w ≠ 0 := by rw [hc]; exact hne0
      have hcG := (decTop11Gpr_sound w hc0).2.2
      have ha0 : ¬ (decFixedBranch w ≠ 0) := fun h => hx13 ⟨(decFixedBranch_sound w h).2.2, hcG⟩
      have hb0 : ¬ (decTop10 w ≠ 0) := fun h => hx23 ⟨(decTop10_sound w h).2.2, hcG⟩
      rw [iteF ha0, iteF hb0, iteT hc0, hc]
    · have hd := rowCond_imp_decTop11Vec w r.id hvec hcond
      have hd0 : decTop11Vec w ≠ 0 := by rw [hd]; exact hne0
      have hdV := (decTop11Vec_sound w hd0).2.2
      have ha0 : ¬ (decFixedBranch w ≠ 0) := fun h => hx14 ⟨(decFixedBranch_sound w h).2.2, hdV⟩
      have hb0 : ¬ (decTop10 w ≠ 0) := fun h => hx24 ⟨(decTop10_sound w h).2.2, hdV⟩
      have hc0 : ¬ (decTop11Gpr w ≠ 0) := fun h => hx34 ⟨(decTop11Gpr_sound w h).2.2, hdV⟩
      rw [iteF ha0, iteF hb0, iteF hc0, hd]

theorem decOpcode_eq_iff_rowMatches (w : Nat) (hw : w < 4294967296) (r : TabRow) (hr : r ∈ specRows) :
    decOpcode w = r.id ↔ rowMatches r w = true :=
  (decOpcode_eq_iff_rowCond w hw r hr).trans (rowMatches_one_iff w hw r hr).symm

theorem rows_pairwise_disjoint (w : Nat) (hw : w < 4294967296)
    (r1 r2 : TabRow) (h1 : r1 ∈ specRows) (h2 : r2 ∈ specRows)
    (m1 : rowMatches r1 w = true) (m2 : rowMatches r2 w = true) : r1 = r2 := by
  have e1 := (decOpcode_eq_iff_rowMatches w hw r1 h1).mpr m1
  have e2 := (decOpcode_eq_iff_rowMatches w hw r2 h2).mpr m2
  exact specRow_id_unique r1 h1 r2 h2 (e1.symm.trans e2)

theorem decOpcode_nonzero_mem (w : Nat) (hw : w < 4294967296) (h : decOpcode w ≠ 0) :
    ∃ r ∈ specRows, r.id = decOpcode w ∧ rowMatches r w = true := by
  have hmem : decOpcode w ∈ fbIds ∨ decOpcode w ∈ t10Ids ∨ decOpcode w ∈ gprIds ∨ decOpcode w ∈ vecIds := by
    dsimp only [decOpcode] at h ⊢
    by_cases ha : decFixedBranch w ≠ 0
    · rw [iteT ha]; exact Or.inl (decFixedBranch_sound w ha).1
    · rw [iteF ha] at h ⊢
      by_cases hb : decTop10 w ≠ 0
      · rw [iteT hb]; exact Or.inr (Or.inl (decTop10_sound w hb).1)
      · rw [iteF hb] at h ⊢
        by_cases hc : decTop11Gpr w ≠ 0
        · rw [iteT hc]; exact Or.inr (Or.inr (Or.inl (decTop11Gpr_sound w hc).1))
        · rw [iteF hc] at h ⊢; exact Or.inr (Or.inr (Or.inr (decTop11Vec_sound w h).1))
  rcases specRow_by_id (decOpcode w) hmem with ⟨r, hr, hid⟩
  exact ⟨r, hr, hid, (decOpcode_eq_iff_rowMatches w hw r hr).mp hid.symm⟩

theorem decOpcode_zero_iff (w : Nat) (hw : w < 4294967296) :
    decOpcode w = 0 ↔ ∀ r ∈ specRows, rowMatches r w = false := by
  constructor
  · intro hz r hr
    cases hm : rowMatches r w
    · rfl
    · have := (decOpcode_eq_iff_rowMatches w hw r hr).mpr hm
      exact absurd (hz.symm.trans this).symm (specRow_id_ne_zero r hr)
  · intro hall
    by_cases hne : decOpcode w = 0
    · exact hne
    · rcases decOpcode_nonzero_mem w hw hne with ⟨r, hr, _, hm⟩
      have := hall r hr
      rw [hm] at this; cases this

theorem checkTabText_sound (text : String) (h : checkTabText text = true) :
    parseArm64Tab text = .ok specRows := by
  unfold checkTabText at h
  cases hp : parseArm64Tab text with
  | error _ => rw [hp] at h; cases h
  | ok rows => rw [hp] at h; rw [of_decide_eq_true h]

/-! ## Universal `2^32` round-trip encode / decode bijection -/

theorem decMeta_exact (r : TabRow) (hr : r ∈ specRows) :
    decNeeds r.id = r.needs ∧ decFlags r.id = r.flags ∧ decNops r.id = r.fields.length := by
  have h : specRows.all (fun r =>
      decNeeds r.id == r.needs && decFlags r.id == r.flags && decNops r.id == r.fields.length) = true := by decide
  have hm := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2⟩

private theorem decode_encode_slice (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ specRows.take 13, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  have hd1 : w / 32 / 32 = w / 1024 := Nat.div_div_eq_div_mul w 32 32
  have hd2 : w / 1024 / 64 = w / 65536 := Nat.div_div_eq_div_mul w 1024 64
  have hd3 : w / 65536 / 64 = w / 4194304 := Nat.div_div_eq_div_mul w 65536 64
  have hd4 : w / 2097152 / 2 = w / 4194304 := Nat.div_div_eq_div_mul w 2097152 2
  intro r hr hc
  simp only [specRows, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc
    revert hc; try simp only [and_imp]; intros
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reducePow]
    repeat' (rw [iteT (by (try repeat' apply And.intro); all_goals first | trivial | omega)]; dsimp only)
    try rw [iteT (show 1 ≤ 64 - w / 65536 % 64 ∧ 64 - w / 65536 % 64 ≤ 63 by omega)]
    congr 1; omega

private theorem decode_encode_slice2 (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ (specRows.drop 13).take 13, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  intro r hr hc
  simp only [specRows, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reducePow]
    repeat' (rw [iteT (by (try repeat' apply And.intro); all_goals first | trivial | omega)]; dsimp only)
    congr 1; omega

private theorem decode_encode_slice3a (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ (specRows.drop 26).take 11, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  have hd0 : w / 32 / 32 = w / 1024 := Nat.div_div_eq_div_mul w 32 32
  have hd1 : w / 1024 / 32 = w / 32768 := Nat.div_div_eq_div_mul w 1024 32
  have hd2 : w / 32768 / 64 = w / 2097152 := Nat.div_div_eq_div_mul w 32768 64
  intro r hr hc
  simp only [specRows, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reducePow]
    repeat' (rw [iteT (by (try repeat' apply And.intro); all_goals first | trivial | omega)]; dsimp only)
    congr 1; omega

private theorem decode_encode_slice3b (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ (specRows.drop 37).take 2, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  intro r hr hc
  simp only [specRows, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reduceSub, Nat.reducePow]
    by_cases hneg : w % 67108864 ≥ 33554432
    · rw [iteT hneg, iteF (by omega), iteT (by (try repeat' apply And.intro); all_goals omega)]; dsimp only; congr 1; omega
    · rw [iteF hneg, iteT (by (try repeat' apply And.intro); all_goals omega)]; dsimp only; congr 1; omega
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reduceSub, Nat.reducePow]
    by_cases hneg : w / 32 % 524288 ≥ 262144
    · rw [iteT hneg, iteF (by omega), iteT (by (try repeat' apply And.intro); all_goals omega)]; dsimp only; congr 1; omega
    · rw [iteF hneg, iteT (by (try repeat' apply And.intro); all_goals omega)]; dsimp only; congr 1; omega

private theorem decode_encode_slice4 (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ (specRows.drop 39).take 13, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  intro r hr hc
  simp only [specRows, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reducePow]
    first
      | (by_cases hneg : w / 32 % 524288 ≥ 262144
         · rw [iteT hneg, iteF (by omega), iteT (by (try repeat' apply And.intro); all_goals omega)]; dsimp only; congr 1; omega
         · rw [iteF hneg, iteT (by (try repeat' apply And.intro); all_goals omega)]; dsimp only; congr 1; omega)
      | (try (repeat' (rw [iteT (by (try repeat' apply And.intro); all_goals first | trivial | omega)]; dsimp only)); congr 1; omega)

private theorem decode_encode_slice5 (w : Nat) (hw : w < 4294967296) :
    ∀ r ∈ (specRows.drop 52).take 13, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  intro r hr hc
  simp only [specRows, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reducePow]
    repeat' (rw [iteT (by (try repeat' apply And.intro); all_goals first | trivial | omega)]; dsimp only)
    congr 1; omega

private theorem decode_encode_slice6 (w : Nat) :
    ∀ r ∈ specRows.drop 65, rowCond r.id w → specEncode r (decOps w r.id) = some w := by
  intro r hr hc
  simp only [specRows, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rowCond] at hc
    simp +decide only [specEncode, specEncodeFields, encodeFieldRaw, decOps, decNops,
      decOp0, decOp1, decOp2, decOp3, List.take, ↓reduceIte, Nat.reducePow]
    repeat' (rw [iteT (by (try repeat' apply And.intro); all_goals first | trivial | omega)]; dsimp only)
    congr 1; omega

theorem decode_encode_roundtrip (w : Nat) (hw : w < 4294967296) (r : TabRow) (hr : r ∈ specRows)
    (hm : rowMatches r w = true) :
    specEncode r (decOps w r.id) = some w ∧
    decNeeds r.id = r.needs ∧
    decFlags r.id = r.flags ∧
    decNops r.id = r.fields.length := by
  have hc := (rowMatches_one_iff w hw r hr).mp hm
  have ⟨hn, hf, ho⟩ := decMeta_exact r hr
  refine ⟨?_, hn, hf, ho⟩
  have hsplit : specRows =
      specRows.take 13 ++ (specRows.drop 13).take 13 ++ (specRows.drop 26).take 11 ++
      (specRows.drop 37).take 2 ++ (specRows.drop 39).take 13 ++
      (specRows.drop 52).take 13 ++ specRows.drop 65 := by decide
  rw [hsplit] at hr
  simp only [List.mem_append] at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | hr
  · exact decode_encode_slice w hw r hr hc
  · exact decode_encode_slice2 w hw r hr hc
  · exact decode_encode_slice3a w hw r hr hc
  · exact decode_encode_slice3b w hw r hr hc
  · exact decode_encode_slice4 w hw r hr hc
  · exact decode_encode_slice5 w hw r hr hc
  · exact decode_encode_slice6 w r hr hc

/-! ## Master theorem tying live `arm64/arm64.tab` bytes to `decWordOut` -/

theorem arm64_decode_word_sound_of_tab (tabText : String) (htab : checkTabText tabText = true)
    (w : Nat) (hw : w < 4294967296) :
    parseArm64Tab tabText = .ok specRows ∧
    (decOpcode w = 0 → ∀ r ∈ specRows, rowMatches r w = false) ∧
    (decOpcode w ≠ 0 →
      ∃ r ∈ specRows,
        r.id = decOpcode w ∧
        rowMatches r w = true ∧
        (∀ r' ∈ specRows, rowMatches r' w = true → r' = r) ∧
        specEncode r (decOps w r.id) = some w ∧
        decNeeds r.id = r.needs ∧
        decFlags r.id = r.flags ∧
        decNops r.id = r.fields.length) := by
  refine ⟨checkTabText_sound tabText htab, (decOpcode_zero_iff w hw).mp, ?_⟩
  intro hne
  rcases decOpcode_nonzero_mem w hw hne with ⟨r, hr, hid, hm⟩
  have ⟨hse, hn, hf, ho⟩ := decode_encode_roundtrip w hw r hr hm
  exact ⟨r, hr, hid, hm, fun r' hr' hm' => rows_pairwise_disjoint w hw r' r hr' hr hm' hm,
    hse, hn, hf, ho⟩

end Arm64Tab
