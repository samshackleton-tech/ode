import X86TabData

/-!
Pure-Lean computable mirror of `examples/decode/x86_decode_spec.ode` (`decOne` and all 22 helpers).
Matches the canonical `.ocl` equations 1-to-1 so `X86DecodeBridge.lean` and `X86Tab.lean` connect
directly with zero impedance mismatch.
-/

namespace X86Tab

def packRes (rid wid need n : Nat) : Nat :=
  rid * 65536 + wid * 256 + need * 16 + n

def parseDisp (b : List Nat) (pos after md base7 mode : Nat) : Nat :=
  let rem := b.length - pos
  if md = 0 then
    if base7 = 5 then 0 else after
  else if md = 1 then
    if rem < after + 1 then 0
    else if b.getD (pos + after) 0 = 0 ∧ base7 ≠ 5 then 0
    else after + 1
  else if md = 2 then
    if rem < after + 4 then 0
    else
      let d32 := rdU32LE b (pos + after)
      if d32 = 0 ∧ base7 ≠ 5 then 0
      else if mode ≤ 1 then
        if d32 ≤ 127 ∨ d32 ≥ 4294967168 then 0 else after + 4
      else if mode = 2 then
        if d32 % 4 = 0 ∧ (d32 ≤ 508 ∨ d32 ≥ 4294966784) then 0 else after + 4
      else
        if d32 % 64 = 0 ∧ (d32 ≤ 8128 ∨ d32 ≥ 4294959104) then 0 else after + 4
  else 0

def parseMem (b : List Nat) (pos mrm rx mode : Nat) : Nat :=
  let rem := b.length - pos
  let md := mrm / 64
  let low := mrm % 8
  let hasIdx := if mode = 1 ∨ mode = 4 then 1 else 0
  if md ≥ 3 ∨ (md = 0 ∧ low = 5) then 0
  else if hasIdx = 1 then
    if low ≠ 4 ∨ rem < 2 then 0
    else
      let sib := b.getD (pos + 1) 0
      let idx := (sib / 8) % 8 + rx * 8
      let base7 := sib % 8
      if sib / 64 ≠ 0 ∨ idx = 4 then 0
      else parseDisp b pos 2 md base7 mode
  else
    if rx ≠ 0 then 0
    else if low = 4 then
      if rem < 2 ∨ b.getD (pos + 1) 0 ≠ 36 then 0
      else parseDisp b pos 2 md 4 mode
    else
      parseDisp b pos 1 md low mode

def isNopTail9 (b : List Nat) (pos : Nat) : Nat :=
  if pos + 9 ≤ b.length
    ∧ b.getD pos 0 = 46 ∧ b.getD (pos + 1) 0 = 15 ∧ b.getD (pos + 2) 0 = 31 ∧ b.getD (pos + 3) 0 = 132
    ∧ b.getD (pos + 4) 0 = 0 ∧ b.getD (pos + 5) 0 = 0 ∧ b.getD (pos + 6) 0 = 0 ∧ b.getD (pos + 7) 0 = 0
    ∧ b.getD (pos + 8) 0 = 0
  then 1 else 0

def decLit66 (b : List Nat) (at_ : Nat) : Nat :=
  let rem := b.length - at_
  if rem < 2 ∨ b.getD at_ 0 ≠ 102 then 0
  else if b.getD (at_ + 1) 0 = 144 then packRes 65 91 0 2
  else if rem ≥ 6 ∧ b.getD (at_ + 1) 0 = 15 ∧ b.getD (at_ + 2) 0 = 31 then
    if b.getD (at_ + 3) 0 = 68 ∧ b.getD (at_ + 4) 0 = 0 ∧ b.getD (at_ + 5) 0 = 0 then packRes 65 95 0 6
    else if rem ≥ 9 ∧ b.getD (at_ + 3) 0 = 132 ∧ b.getD (at_ + 4) 0 = 0 ∧ b.getD (at_ + 5) 0 = 0
      ∧ b.getD (at_ + 6) 0 = 0 ∧ b.getD (at_ + 7) 0 = 0 ∧ b.getD (at_ + 8) 0 = 0 then packRes 65 98 0 9
    else 0
  else if isNopTail9 b (at_ + 1) = 1 then packRes 65 99 0 10
  else if rem ≥ 11 ∧ b.getD (at_ + 1) 0 = 102 ∧ isNopTail9 b (at_ + 2) = 1 then packRes 65 100 0 11
  else if rem ≥ 12 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ isNopTail9 b (at_ + 3) = 1 then packRes 65 101 0 12
  else if rem ≥ 13 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ b.getD (at_ + 3) 0 = 102 ∧ isNopTail9 b (at_ + 4) = 1 then packRes 65 102 0 13
  else if rem ≥ 14 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ b.getD (at_ + 3) 0 = 102 ∧ b.getD (at_ + 4) 0 = 102 ∧ isNopTail9 b (at_ + 5) = 1 then packRes 65 103 0 14
  else if rem ≥ 15 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ b.getD (at_ + 3) 0 = 102 ∧ b.getD (at_ + 4) 0 = 102 ∧ b.getD (at_ + 5) 0 = 102 ∧ isNopTail9 b (at_ + 6) = 1 then packRes 65 104 0 15
  else 0

def decLit (b : List Nat) (at_ : Nat) : Nat :=
  let rem := b.length - at_
  if rem = 0 then 0
  else if b.getD at_ 0 = 195 then packRes 56 74 0 1
  else if b.getD at_ 0 = 144 then packRes 65 90 0 1
  else if b.getD at_ 0 = 15 then
    if rem ≥ 2 ∧ b.getD (at_ + 1) 0 = 5 then packRes 57 75 0 2
    else if rem ≥ 3 ∧ b.getD (at_ + 1) 0 = 31 then
      if b.getD (at_ + 2) 0 = 0 then packRes 65 92 0 3
      else if b.getD (at_ + 2) 0 = 64 ∧ rem ≥ 4 ∧ b.getD (at_ + 3) 0 = 0 then packRes 65 93 0 4
      else if b.getD (at_ + 2) 0 = 68 ∧ rem ≥ 5 ∧ b.getD (at_ + 3) 0 = 0 ∧ b.getD (at_ + 4) 0 = 0 then packRes 65 94 0 5
      else if b.getD (at_ + 2) 0 = 128 ∧ rem ≥ 7 ∧ b.getD (at_ + 3) 0 = 0 ∧ b.getD (at_ + 4) 0 = 0 ∧ b.getD (at_ + 5) 0 = 0 ∧ b.getD (at_ + 6) 0 = 0 then packRes 65 96 0 7
      else if b.getD (at_ + 2) 0 = 132 ∧ rem ≥ 8 ∧ b.getD (at_ + 3) 0 = 0 ∧ b.getD (at_ + 4) 0 = 0 ∧ b.getD (at_ + 5) 0 = 0 ∧ b.getD (at_ + 6) 0 = 0 ∧ b.getD (at_ + 7) 0 = 0 then packRes 65 97 0 8
      else 0
    else 0
  else if b.getD at_ 0 = 243 then
    if rem ≥ 4 ∧ b.getD (at_ + 1) 0 = 15 ∧ b.getD (at_ + 2) 0 = 30 ∧ b.getD (at_ + 3) 0 = 250 then packRes 65 105 0 4
    else 0
  else if b.getD at_ 0 = 102 then
    decLit66 b at_
  else 0

def decEvexMem (b : List Nat) (at_ : Nat) : Nat :=
  let rem := b.length - at_
  let p0 := b.getD (at_ + 1) 0
  let p1 := b.getD (at_ + 2) 0
  let p2 := b.getD (at_ + 3) 0
  let op := b.getD (at_ + 4) 0
  let mrm := b.getD (at_ + 5) 0
  let rx := 1 - (p0 / 64) % 2
  let rb := 1 - (p0 / 32) % 2
  let mp := p0 % 8
  let wbit := p1 / 128
  let v := (15 - (p1 / 8) % 16) + (1 - (p2 / 8) % 2) * 16
  let pp := p1 % 4
  let k := p2 % 8
  let md := mrm / 64
  let low := mrm % 8
  if wbit ≠ 0 ∨ k ≠ 0 ∨ md ≥ 3 then 0
  else if mp = 2 ∧ pp = 1 ∧ op = 88 ∧ v = 0 then
    if md = 0 ∧ low = 5 then
      if rx = 0 ∧ rb = 0 ∧ rem ≥ 10 then packRes 98 162 4 10 else 0
    else
      let tl := parseMem b (at_ + 5) mrm rx 2
      if tl ≠ 0 then packRes 99 163 4 (5 + tl) else 0
  else if mp = 1 ∧ pp = 1 ∧ op = 111 ∧ v = 0 then
    let tl := parseMem b (at_ + 5) mrm rx 3
    if tl ≠ 0 then packRes 101 166 4 (5 + tl) else 0
  else if mp = 1 ∧ pp = 2 ∧ op = 111 ∧ v = 0 then
    let tl0 := parseMem b (at_ + 5) mrm rx 3
    if tl0 ≠ 0 then packRes 102 167 4 (5 + tl0)
    else
      let tl1 := parseMem b (at_ + 5) mrm rx 4
      if tl1 ≠ 0 then packRes 103 168 4 (5 + tl1) else 0
  else if mp = 1 ∧ pp = 1 ∧ op = 127 ∧ v = 0 then
    let tl := parseMem b (at_ + 5) mrm rx 3
    if tl ≠ 0 then packRes 104 169 4 (5 + tl) else 0
  else if mp = 1 ∧ pp = 2 ∧ op = 127 ∧ v = 0 then
    let tl := parseMem b (at_ + 5) mrm rx 3
    if tl ≠ 0 then packRes 105 170 4 (5 + tl) else 0
  else if mp = 1 ∧ pp = 1 ∧ op = 231 ∧ v = 0 then
    let tl := parseMem b (at_ + 5) mrm rx 3
    if tl ≠ 0 then packRes 106 171 4 (5 + tl) else 0
  else if mp = 1 ∧ pp = 1 ∧ op = 254 then
    if md = 0 ∧ low = 5 then
      if rx = 0 ∧ rb = 0 ∧ rem ≥ 10 then packRes 108 173 4 10 else 0
    else
      let tl := parseMem b (at_ + 5) mrm rx 4
      if tl ≠ 0 then packRes 107 172 4 (5 + tl) else 0
  else 0

def decEvexReg (b : List Nat) (at_ : Nat) : Nat :=
  let rem := b.length - at_
  let p0 := b.getD (at_ + 1) 0
  let p1 := b.getD (at_ + 2) 0
  let p2 := b.getD (at_ + 3) 0
  let op := b.getD (at_ + 4) 0
  let mrm := b.getD (at_ + 5) 0
  let rr := 1 - p0 / 128
  let rx := 1 - (p0 / 64) % 2
  let rb := 1 - (p0 / 32) % 2
  let r2 := 1 - (p0 / 16) % 2
  let mp := p0 % 8
  let wbit := p1 / 128
  let v := (15 - (p1 / 8) % 16) + (1 - (p2 / 8) % 2) * 16
  let pp := p1 % 4
  let k := p2 % 8
  let reg3 := (mrm / 8) % 8
  let low := mrm % 8
  if wbit = 1 then
    if mp = 1 ∧ pp = 1 ∧ k = 0 then
      if op = 108 then packRes 117 182 4 6
      else if op = 109 then packRes 118 183 4 6
      else 0
    else 0
  else if mp = 2 ∧ pp = 1 ∧ op = 124 ∧ k = 0 ∧ v = 0 ∧ rx = 0 then
    packRes 97 161 4 6
  else if mp = 3 ∧ pp = 1 ∧ k = 0 then
    if op = 30 ∧ rr = 0 ∧ r2 = 0 ∧ rem ≥ 7 ∧ b.getD (at_ + 6) 0 = 1 then packRes 109 174 4 7
    else if op = 67 ∧ rem ≥ 7 then packRes 119 184 4 7
    else 0
  else if mp = 1 ∧ pp = 2 ∧ op = 111 ∧ k = 0 ∧ v = 0 then
    packRes 100 165 4 6
  else if mp = 1 ∧ pp = 1 then
    if op = 111 ∧ k = 0 ∧ v = 0 then packRes 100 164 4 6
    else if op = 254 then
      if k ≠ 0 then packRes 110 175 4 6 else packRes 111 176 4 6
    else if k ≠ 0 then 0
    else if op = 239 then
      let rm5 := low + rb * 8 + rx * 16
      if rm5 = v then packRes 112 177 4 6 else packRes 113 178 4 6
    else if op = 114 ∧ reg3 = 0 ∧ rr = 0 ∧ r2 = 0 ∧ rem ≥ 7 then packRes 114 179 4 7
    else if op = 98 then packRes 115 180 4 6
    else if op = 106 then packRes 116 181 4 6
    else 0
  else 0

def decEvex (b : List Nat) (at_ : Nat) : Nat :=
  let rem := b.length - at_
  if rem < 6 ∨ b.getD at_ 0 ≠ 98 then 0
  else
    let p0 := b.getD (at_ + 1) 0
    let p1 := b.getD (at_ + 2) 0
    let p2 := b.getD (at_ + 3) 0
    let op := b.getD (at_ + 4) 0
    let mrm := b.getD (at_ + 5) 0
    let lbits := (p2 / 32) % 4
    if (p0 / 8) % 2 ≠ 0 ∨ (p1 / 4) % 2 ≠ 1 ∨ p2 / 128 ≠ 0 ∨ (p2 / 16) % 2 ≠ 0 then 0
    else if lbits = 0 then
      let rr := 1 - p0 / 128
      let r2 := 1 - (p0 / 16) % 2
      if p1 / 128 ≠ 0 ∨ p1 % 4 ≠ 1 ∨ p0 % 8 ≠ 1 ∨ p2 % 8 ≠ 0 ∨ mrm / 64 ≠ 3 then 0
      else if op = 239 then packRes 76 130 4 6
      else if op = 114 ∧ (mrm / 8) % 8 = 0 ∧ rr = 0 ∧ r2 = 0 ∧ rem ≥ 7 then packRes 77 131 4 7
      else 0
    else if lbits ≠ 2 then 0
    else if mrm / 64 < 3 then decEvexMem b at_
    else decEvexReg b at_

def decVexMem (b : List Nat) (at_ pos vinfo : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := vinfo % 256
  let mp := (vinfo / 256) % 4
  let pp := (vinfo / 1024) % 4
  let wbit := (vinfo / 4096) % 2
  let rx := (vinfo / 16384) % 2
  let rb := (vinfo / 32768) % 2
  let v := vinfo / 65536
  let mrm := b.getD pos 0
  let md := mrm / 64
  let low := mrm % 8
  if wbit ≠ 0 ∨ v ≠ 0 ∨ mp ≠ 1 then 0
  else if op = 40 ∧ pp = 0 then
    if md = 0 ∧ low = 5 ∧ rx = 0 ∧ rb = 0 ∧ remAfter ≥ 5 then packRes 72 118 2 (baseLen + 5)
    else 0
  else
    let tl := parseMem b pos mrm rx 0
    if tl = 0 then 0
    else if pp = 0 ∧ op = 16 then packRes 69 110 2 (baseLen + tl)
    else if pp = 2 ∧ op = 111 then packRes 69 111 2 (baseLen + tl)
    else if pp = 0 ∧ op = 17 then packRes 70 113 2 (baseLen + tl)
    else if pp = 2 ∧ op = 127 then packRes 70 114 2 (baseLen + tl)
    else if pp = 1 ∧ op = 231 then packRes 71 116 2 (baseLen + tl)
    else 0

def decVexReg (b : List Nat) (at_ pos vinfo : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := vinfo % 256
  let mp := (vinfo / 256) % 4
  let pp := (vinfo / 1024) % 4
  let wbit := (vinfo / 4096) % 2
  let rr := (vinfo / 8192) % 2
  let rx := (vinfo / 16384) % 2
  let v := vinfo / 65536
  let mrm := b.getD pos 0
  let reg3 := (mrm / 8) % 8
  if rx ≠ 0 then 0
  else if wbit = 1 then
    if mp = 1 ∧ pp = 1 ∧ op = 110 ∧ v = 0 then packRes 74 125 2 (baseLen + 1) else 0
  else if mp = 1 ∧ pp = 0 then
    if op = 40 ∧ v = 0 then packRes 73 121 2 (baseLen + 1)
    else if op = 198 ∧ remAfter ≥ 2 then packRes 84 145 2 (baseLen + 2)
    else 0
  else if mp = 1 ∧ pp = 1 then
    if op = 111 ∧ v = 0 then packRes 73 122 2 (baseLen + 1)
    else if op = 127 ∧ v = 0 then packRes 73 123 2 (baseLen + 1)
    else if op = 112 ∧ v = 0 ∧ remAfter ≥ 2 then packRes 83 143 2 (baseLen + 2)
    else if op = 254 then packRes 75 127 2 (baseLen + 1)
    else if op = 239 then packRes 76 129 2 (baseLen + 1)
    else if op = 219 then packRes 80 137 2 (baseLen + 1)
    else if op = 235 then packRes 81 139 2 (baseLen + 1)
    else if op = 98 then packRes 85 147 2 (baseLen + 1)
    else if op = 106 then packRes 86 149 2 (baseLen + 1)
    else if op = 108 then packRes 87 151 2 (baseLen + 1)
    else if op = 114 ∧ rr = 0 ∧ remAfter ≥ 2 then
      if reg3 = 6 then packRes 78 133 2 (baseLen + 2)
      else if reg3 = 2 then packRes 79 135 2 (baseLen + 2)
      else 0
    else 0
  else if mp = 2 ∧ pp = 1 ∧ op = 0 then packRes 82 141 2 (baseLen + 1)
  else if mp = 3 ∧ pp = 1 ∧ remAfter ≥ 2 then
    if op = 2 then packRes 88 152 3 (baseLen + 2)
    else if op = 15 then
      let imm := b.getD (pos + 1) 0
      if imm = 4 then packRes 90 154 2 (baseLen + 2)
      else if imm = 8 then packRes 91 155 2 (baseLen + 2)
      else if imm = 12 then packRes 92 156 2 (baseLen + 2)
      else 0
    else 0
  else 0

def decVex (b : List Nat) (at_ : Nat) : Nat :=
  let rem := b.length - at_
  if rem < 3 then 0
  else if b.getD at_ 0 = 197 then
    let p1 := b.getD (at_ + 1) 0
    if (p1 / 4) % 2 ≠ 0 then 0
    else
      let rr := 1 - p1 / 128
      let v := 15 - (p1 / 8) % 16
      let pp := p1 % 4
      let op := b.getD (at_ + 2) 0
      if op = 119 then
        if rr = 0 ∧ v = 0 ∧ pp = 0 then packRes 96 160 2 3 else 0
      else if rem < 4 then 0
      else
        let vinfo := op + 256 + pp * 1024 + rr * 8192 + v * 65536
        if b.getD (at_ + 3) 0 / 64 < 3 then decVexMem b at_ (at_ + 3) vinfo
        else decVexReg b at_ (at_ + 3) vinfo
  else if b.getD at_ 0 = 196 then
    if rem < 5 then 0
    else
      let p1 := b.getD (at_ + 1) 0
      let p2 := b.getD (at_ + 2) 0
      let mp := p1 % 32
      let wbit := p2 / 128
      let rr := 1 - p1 / 128
      let rx := 1 - (p1 / 64) % 2
      let rb := 1 - (p1 / 32) % 2
      let v := 15 - (p2 / 8) % 16
      let pp := p2 % 4
      let op := b.getD (at_ + 3) 0
      if (p2 / 4) % 2 ≠ 0 ∨ mp = 0 ∨ mp ≥ 4 ∨ (rx = 0 ∧ rb = 0 ∧ wbit = 0 ∧ mp = 1) then 0
      else
        let vinfo := op + mp * 256 + pp * 1024 + wbit * 4096 + rr * 8192 + rx * 16384 + rb * 32768 + v * 65536
        if b.getD (at_ + 4) 0 / 64 < 3 then decVexMem b at_ (at_ + 4) vinfo
        else decVexReg b at_ (at_ + 4) vinfo
  else 0

def decLegNomod (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let wbit := (info / 8192) % 2
  let hasRex := (info / 16384) % 2
  if wbit = 1 ∧ rr = 0 ∧ rx = 0 ∧ rb = 0 ∧ remAfter ≥ 4 then
    if op = 5 then packRes 2 4 0 (baseLen + 4)
    else if op = 45 then packRes 5 9 0 (baseLen + 4)
    else if op = 37 then packRes 9 15 0 (baseLen + 4)
    else if op = 13 then packRes 12 20 0 (baseLen + 4)
    else if op = 53 then packRes 16 26 0 (baseLen + 4)
    else if op = 61 then packRes 21 35 0 (baseLen + 4)
    else if op ≥ 184 ∧ op ≤ 191 ∧ remAfter ≥ 8 then packRes 25 40 0 (baseLen + 8)
    else 0
  else if wbit = 1 ∧ rr = 0 ∧ rx = 0 ∧ op ≥ 184 ∧ op ≤ 191 ∧ remAfter ≥ 8 then
    packRes 25 40 0 (baseLen + 8)
  else if hasRex = 0 ∧ wbit + rr + rx + rb ≠ 0 then 0
  else if hasRex ≠ 0 ∧ wbit + rr + rx + rb = 0 then 0
  else if wbit = 0 ∧ rr = 0 ∧ rx = 0 then
    if op ≥ 184 ∧ op ≤ 191 ∧ remAfter ≥ 4 then packRes 38 53 0 (baseLen + 4)
    else if op ≥ 80 ∧ op ≤ 87 ∧ (op ≠ 84 ∨ rb ≠ 0) then packRes 53 71 0 baseLen
    else if op ≥ 88 ∧ op ≤ 95 ∧ (op ≠ 92 ∨ rb ≠ 0) then packRes 54 72 0 baseLen
    else if hasRex ≠ 0 then 0
    else if op = 37 ∧ remAfter ≥ 4 then packRes 42 59 0 (baseLen + 4)
    else if op = 176 ∧ remAfter ≥ 1 then packRes 49 67 0 (baseLen + 1)
    else if op = 232 ∧ remAfter ≥ 4 then packRes 55 73 0 (baseLen + 4)
    else if op = 235 ∧ remAfter ≥ 1 then packRes 58 76 0 (baseLen + 1)
    else if op = 233 ∧ remAfter ≥ 4 then packRes 58 77 0 (baseLen + 4)
    else if remAfter ≥ 1 then
      if op = 116 then packRes 59 78 0 (baseLen + 1)
      else if op = 117 then packRes 60 80 0 (baseLen + 1)
      else if op = 115 then packRes 61 82 0 (baseLen + 1)
      else if op = 114 then packRes 62 84 0 (baseLen + 1)
      else if op = 119 then packRes 63 86 0 (baseLen + 1)
      else if op = 118 then packRes 64 88 0 (baseLen + 1)
      else 0
    else 0
  else 0

def decLegW1Reg (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let mrm := b.getD pos 0
  let reg3 := (mrm / 8) % 8
  let low := mrm % 8
  if rx ≠ 0 then 0
  else if op = 1 then packRes 1 1 0 (baseLen + 1)
  else if op = 41 then packRes 4 6 0 (baseLen + 1)
  else if op = 33 then packRes 8 12 0 (baseLen + 1)
  else if op = 9 then packRes 11 17 0 (baseLen + 1)
  else if op = 49 then
    if rr = rb ∧ reg3 = low then packRes 14 22 0 (baseLen + 1)
    else packRes 15 23 0 (baseLen + 1)
  else if op = 57 then packRes 20 32 0 (baseLen + 1)
  else if op = 133 then
    if rr = rb ∧ reg3 = low then packRes 23 37 0 (baseLen + 1) else 0
  else if op = 137 then packRes 24 38 0 (baseLen + 1)
  else if rr ≠ 0 then 0
  else if op = 131 ∧ remAfter ≥ 2 then
    if reg3 = 0 then packRes 2 2 0 (baseLen + 2)
    else if reg3 = 5 then packRes 5 7 0 (baseLen + 2)
    else if reg3 = 4 then packRes 9 13 0 (baseLen + 2)
    else if reg3 = 1 then packRes 12 18 0 (baseLen + 2)
    else if reg3 = 6 then packRes 16 24 0 (baseLen + 2)
    else if reg3 = 7 then packRes 21 33 0 (baseLen + 2)
    else 0
  else if op = 129 ∧ remAfter ≥ 5 then
    if reg3 = 0 then packRes 2 3 0 (baseLen + 5)
    else if reg3 = 5 then packRes 5 8 0 (baseLen + 5)
    else if reg3 = 4 then packRes 9 14 0 (baseLen + 5)
    else if reg3 = 1 then packRes 12 19 0 (baseLen + 5)
    else if reg3 = 6 then packRes 16 25 0 (baseLen + 5)
    else if reg3 = 7 then packRes 21 34 0 (baseLen + 5)
    else 0
  else if op = 193 ∧ remAfter ≥ 2 ∧ b.getD (pos + 1) 0 < 64 then
    if reg3 = 4 then packRes 17 27 0 (baseLen + 2)
    else if reg3 = 5 then packRes 18 29 0 (baseLen + 2)
    else 0
  else if op = 209 then
    if reg3 = 4 then packRes 17 28 0 (baseLen + 1)
    else if reg3 = 5 then packRes 18 30 0 (baseLen + 1)
    else 0
  else if op = 255 ∧ reg3 = 1 then packRes 19 31 0 (baseLen + 1)
  else if op = 199 ∧ reg3 = 0 ∧ remAfter ≥ 5 then packRes 25 39 0 (baseLen + 5)
  else 0

def decLegW1Mem (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let mrm := b.getD pos 0
  let md := mrm / 64
  let low := mrm % 8
  if op = 141 then
    if md = 0 ∧ low = 5 then
      if rx = 0 ∧ rb = 0 ∧ remAfter ≥ 5 then packRes 36 51 0 (baseLen + 5) else 0
    else
      let tl0 := parseMem b pos mrm rx 0
      if tl0 ≠ 0 then packRes 34 49 0 (baseLen + tl0)
      else
        let tl1 := parseMem b pos mrm rx 1
        if tl1 ≠ 0 then packRes 35 50 0 (baseLen + tl1) else 0
  else
    let tl := parseMem b pos mrm rx 0
    if tl = 0 then 0
    else if op = 3 then packRes 3 5 0 (baseLen + tl)
    else if op = 43 then packRes 6 10 0 (baseLen + tl)
    else if op = 35 then packRes 10 16 0 (baseLen + tl)
    else if op = 11 then packRes 13 21 0 (baseLen + tl)
    else if op = 59 then packRes 22 36 0 (baseLen + tl)
    else if op = 139 then packRes 26 41 0 (baseLen + tl)
    else if op = 137 then packRes 27 42 0 (baseLen + tl)
    else 0

def decLegW0M0 (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let hasRex := (info / 16384) % 2
  let mrm := b.getD pos 0
  let md := mrm / 64
  let reg3 := (mrm / 8) % 8
  let low := mrm % 8
  if op = 136 then
    if rr ≠ 0 ∨ rb ≠ 0 ∨ reg3 ≥ 4 then
      if hasRex ≠ 1 then 0
      else
        let tl := parseMem b pos mrm rx 0
        if tl ≠ 0 then packRes 50 68 0 (baseLen + tl) else 0
    else
      if hasRex ≠ 0 then 0
      else
        let tl := parseMem b pos mrm rx 0
        if tl ≠ 0 then packRes 50 68 0 (baseLen + tl) else 0
  else if hasRex = 0 ∧ rr + rx + rb ≠ 0 then 0
  else if hasRex ≠ 0 ∧ rr + rx + rb = 0 then 0
  else if md = 3 then
    if rx ≠ 0 then 0
    else if op = 137 then packRes 37 52 0 (baseLen + 1)
    else if op = 9 then packRes 41 56 0 (baseLen + 1)
    else if op = 49 then
      if rr = rb ∧ reg3 = low then packRes 43 60 0 (baseLen + 1) else 0
    else if op = 133 then
      if rr = rb ∧ reg3 = low then packRes 46 64 0 (baseLen + 1) else 0
    else if rr ≠ 0 then 0
    else if op = 131 ∧ reg3 = 4 ∧ remAfter ≥ 2 then packRes 42 57 0 (baseLen + 2)
    else if op = 129 ∧ reg3 = 4 ∧ remAfter ≥ 5 then packRes 42 58 0 (baseLen + 5)
    else if op = 193 ∧ reg3 = 5 ∧ remAfter ≥ 2 ∧ b.getD (pos + 1) 0 < 32 then packRes 44 61 0 (baseLen + 2)
    else if op = 209 ∧ reg3 = 5 then packRes 44 62 0 (baseLen + 1)
    else if op = 255 ∧ reg3 = 1 then packRes 45 63 0 (baseLen + 1)
    else if op = 254 ∧ reg3 = 1 ∧ rb = 0 ∧ low = 0 then packRes 52 70 0 (baseLen + 1)
    else 0
  else
    let tl := parseMem b pos mrm rx 0
    if tl = 0 then 0
    else if op = 139 then packRes 39 54 0 (baseLen + tl)
    else if op = 137 then packRes 40 55 0 (baseLen + tl)
    else if op = 198 ∧ rr = 0 ∧ reg3 = 0 ∧ remAfter ≥ tl + 1 then packRes 51 69 0 (baseLen + tl + 1)
    else 0

def decLegM1P0 (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let wbit := (info / 8192) % 2
  let hasRex := (info / 16384) % 2
  if hasRex = 0 ∧ remAfter ≥ 4 ∧ op ≥ 130 ∧ op ≤ 135 then
    if op = 132 then packRes 59 79 0 (baseLen + 4)
    else if op = 133 then packRes 60 81 0 (baseLen + 4)
    else if op = 131 then packRes 61 83 0 (baseLen + 4)
    else if op = 130 then packRes 62 85 0 (baseLen + 4)
    else if op = 135 then packRes 63 87 0 (baseLen + 4)
    else packRes 64 89 0 (baseLen + 4)
  else if remAfter < 1 then 0
  else
    let mrm := b.getD pos 0
    let md := mrm / 64
    let reg3 := (mrm / 8) % 8
    let low := mrm % 8
    if op = 182 then
      if wbit ≠ 0 then 0
      else if md = 3 then
        if rx ≠ 0 then 0
        else if rr ≠ 0 ∨ rb ≠ 0 ∨ low ≥ 4 then
          if hasRex = 1 then packRes 48 66 0 (baseLen + 1) else 0
        else
          if hasRex = 0 then packRes 48 66 0 (baseLen + 1) else 0
      else if hasRex = 0 ∧ wbit + rr + rx + rb ≠ 0 then 0
      else if hasRex ≠ 0 ∧ wbit + rr + rx + rb = 0 then 0
      else
        let tl := parseMem b pos mrm rx 0
        if tl ≠ 0 then packRes 47 65 0 (baseLen + tl) else 0
    else if hasRex = 0 ∧ wbit + rr + rx + rb ≠ 0 then 0
    else if hasRex ≠ 0 ∧ wbit + rr + rx + rb = 0 then 0
    else if wbit = 1 then
      if md ≠ 3 ∨ rx ≠ 0 then 0
      else if op = 175 then packRes 7 11 0 (baseLen + 1)
      else if op = 68 then packRes 28 43 0 (baseLen + 1)
      else if op = 69 then packRes 29 44 0 (baseLen + 1)
      else if op = 66 then packRes 30 45 0 (baseLen + 1)
      else if op = 67 then packRes 31 46 0 (baseLen + 1)
      else if op = 71 then packRes 32 47 0 (baseLen + 1)
      else if op = 70 then packRes 33 48 0 (baseLen + 1)
      else 0
    else if op = 24 ∧ rr = 0 then
      if reg3 = 1 then
        let tl0 := parseMem b pos mrm rx 0
        if tl0 ≠ 0 then packRes 66 106 0 (baseLen + tl0)
        else
          let tl1 := parseMem b pos mrm rx 1
          if tl1 ≠ 0 then packRes 67 107 0 (baseLen + tl1) else 0
      else if reg3 = 0 then
        let tl0 := parseMem b pos mrm rx 0
        if tl0 ≠ 0 then packRes 68 108 0 (baseLen + tl0) else 0
      else 0
    else if op = 40 then
      if md = 3 ∧ rx = 0 then packRes 73 119 0 (baseLen + 1)
      else if md = 0 ∧ low = 5 ∧ rx = 0 ∧ rb = 0 ∧ remAfter ≥ 5 then packRes 72 117 0 (baseLen + 5)
      else 0
    else if op = 198 ∧ md = 3 ∧ rx = 0 ∧ remAfter ≥ 2 then packRes 84 144 0 (baseLen + 2)
    else
      let tl := parseMem b pos mrm rx 0
      if tl = 0 then 0
      else if op = 16 then packRes 69 109 0 (baseLen + tl)
      else if op = 17 then packRes 70 112 0 (baseLen + tl)
      else 0

def decLegM1P66 (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let wbit := (info / 8192) % 2
  let hasRex := (info / 16384) % 2
  if remAfter < 1 then 0
  else if hasRex = 0 ∧ wbit + rr + rx + rb ≠ 0 then 0
  else if hasRex ≠ 0 ∧ wbit + rr + rx + rb = 0 then 0
  else
    let mrm := b.getD pos 0
    let md := mrm / 64
    let reg3 := (mrm / 8) % 8
    if wbit = 1 then
      if op = 110 ∧ md = 3 ∧ rx = 0 then packRes 74 124 0 (baseLen + 1) else 0
    else if op = 231 then
      let tl := parseMem b pos mrm rx 0
      if tl ≠ 0 then packRes 71 115 0 (baseLen + tl) else 0
    else if md ≠ 3 ∨ rx ≠ 0 then 0
    else if op = 111 then packRes 73 120 0 (baseLen + 1)
    else if op = 254 then packRes 75 126 0 (baseLen + 1)
    else if op = 239 then packRes 76 128 0 (baseLen + 1)
    else if op = 219 then packRes 80 136 0 (baseLen + 1)
    else if op = 235 then packRes 81 138 0 (baseLen + 1)
    else if op = 112 ∧ remAfter ≥ 2 then packRes 83 142 0 (baseLen + 2)
    else if op = 98 then packRes 85 146 0 (baseLen + 1)
    else if op = 106 then packRes 86 148 0 (baseLen + 1)
    else if op = 108 then packRes 87 150 0 (baseLen + 1)
    else if op = 114 ∧ rr = 0 ∧ remAfter ≥ 2 then
      if reg3 = 6 then packRes 78 132 0 (baseLen + 2)
      else if reg3 = 2 then packRes 79 134 0 (baseLen + 2)
      else 0
    else 0

def decLegM23 (b : List Nat) (at_ pos info : Nat) : Nat :=
  let baseLen := pos - at_
  let remAfter := b.length - pos
  let op := info % 256
  let mp := (info / 256) % 4
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let wbit := (info / 8192) % 2
  let hasRex := (info / 16384) % 2
  let pp66 := info / 32768
  if hasRex = 0 ∧ wbit + rr + rx + rb ≠ 0 then 0
  else if hasRex ≠ 0 ∧ wbit + rr + rx + rb = 0 then 0
  else if wbit ≠ 0 ∨ rx ≠ 0 ∨ remAfter < 1 ∨ b.getD pos 0 / 64 ≠ 3 then 0
  else if mp = 2 then
    if pp66 = 1 ∧ op = 0 then packRes 82 140 1 (baseLen + 1)
    else if pp66 = 0 then
      if op = 203 then packRes 93 157 5 (baseLen + 1)
      else if op = 204 then packRes 94 158 5 (baseLen + 1)
      else if op = 205 then packRes 95 159 5 (baseLen + 1)
      else 0
    else 0
  else if mp = 3 ∧ pp66 = 1 ∧ op = 14 ∧ remAfter ≥ 2 then
    packRes 89 153 1 (baseLen + 2)
  else 0

def decLegacyAfterRex (b : List Nat) (at_ p2 pfx : Nat) : Nat :=
  let pp66 := pfx / 32768
  let wbit := (pfx / 8192) % 2
  if p2 ≥ b.length then 0
  else if b.getD p2 0 ≠ 15 then
    let pos := p2 + 1
    let info := b.getD p2 0 + pfx
    if pp66 ≠ 0 then 0
    else
      let r0 := decLegNomod b at_ pos info
      if r0 ≠ 0 then r0
      else if pos ≥ b.length then 0
      else if wbit = 1 then
        if b.getD pos 0 / 64 = 3 then decLegW1Reg b at_ pos info
        else decLegW1Mem b at_ pos info
      else decLegW0M0 b at_ pos info
  else if p2 + 1 ≥ b.length then 0
  else if b.getD (p2 + 1) 0 = 56 then
    if p2 + 2 ≥ b.length then 0
    else decLegM23 b at_ (p2 + 3) (b.getD (p2 + 2) 0 + 512 + pfx)
  else if b.getD (p2 + 1) 0 = 58 then
    if p2 + 2 ≥ b.length then 0
    else decLegM23 b at_ (p2 + 3) (b.getD (p2 + 2) 0 + 768 + pfx)
  else
    let info := b.getD (p2 + 1) 0 + 256 + pfx
    if pp66 = 0 then decLegM1P0 b at_ (p2 + 2) info
    else decLegM1P66 b at_ (p2 + 2) info

def decLegacyAfterPp (b : List Nat) (at_ p1 pp66 : Nat) : Nat :=
  if p1 ≥ b.length then 0
  else
    let b1 := b.getD p1 0
    if b1 ≥ 64 ∧ b1 ≤ 79 then
      decLegacyAfterRex b at_ (p1 + 1) ((b1 % 16) * 1024 + 16384 + pp66 * 32768)
    else
      decLegacyAfterRex b at_ p1 (pp66 * 32768)

def decLegacy (b : List Nat) (at_ : Nat) : Nat :=
  if at_ ≥ b.length then 0
  else if b.getD at_ 0 = 102 then decLegacyAfterPp b at_ (at_ + 1) 1
  else decLegacyAfterPp b at_ at_ 0

def decOne (b : List Nat) (at_ : Nat) : Nat :=
  let rl := decLit b at_
  if rl ≠ 0 then rl
  else if at_ ≥ b.length then 0
  else if b.getD at_ 0 = 98 then decEvex b at_
  else if b.getD at_ 0 = 196 ∨ b.getD at_ 0 = 197 then decVex b at_
  else decLegacy b at_

end X86Tab
