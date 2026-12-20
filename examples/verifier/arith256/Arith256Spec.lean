/-!
# Pure-Lean mirror of the 64 canonical definitions in `carol_arith256_verify.acc`

Each function corresponds 1-to-1 to a canonical `f0 .. f63` in `Arith256Defs.lean`
and uses `byteAt s i := s.getD i 0` so there are no dependent-index proof obligations.
-/

namespace Arith256Spec

abbrev P128 : Nat := 340282366920938463463374607431768211456 -- 2^128
abbrev P127 : Nat := 170141183460469231731687303715884105728 -- 2^127
abbrev B126 : Nat := 85070591730234615865843651857942052864  -- 2^126 (bias hi)
abbrev B126m1 : Nat := 85070591730234615865843651857942052863
abbrev B125 : Nat := 42535295865117307932921825928971026432  -- 2^125
abbrev B3x126 : Nat := 255211775190703847597530955573826158592 -- 3 * 2^126

def byteAt (s : List Nat) (i : Nat) : Nat := s.getD i 0

theorem byteAt_eq_getElem (s : List Nat) (i : Nat) (h : i < s.length) :
    byteAt s i = s[i]'h := by
  simp [byteAt, List.getD, h]

/-! ## Line & token scanners (`f4, f3, f5, f6, f9, f8, f22, f26, f19, f20`) -/

/-- `f4`: index of next LF (`10`), or `s.length`. -/
def findLf (s : List Nat) (p : Nat) : Nat :=
  if p ≥ s.length then s.length
  else if byteAt s p = 10 then p
  else findLf s (p + 1)
termination_by s.length - p

/-- `f3`: line content end (strips CR before LF). -/
def lineCend (s : List Nat) (p : Nat) : Nat :=
  let lf := findLf s p
  if lf < s.length ∧ lf > p ∧ byteAt s (lf - 1) = 13 then lf - 1 else lf

/-- `f5`: next line start. -/
def lineNext (s : List Nat) (p : Nat) : Nat :=
  let lf := findLf s p
  if lf < s.length then lf + 1 else s.length

/-- `f6`: skip ASCII space (`32`). -/
def skipSp (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then cend
  else if byteAt s p = 32 then skipSp s (p + 1) cend
  else p
termination_by cend - p

/-- `f9`: advance to next space (`32`) or `cend`. -/
def tokEnd (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then cend
  else if byteAt s p = 32 then p
  else tokEnd s (p + 1) cend
termination_by cend - p

/-- `f8`: find standalone `|` token (`124`), or `cend`. -/
def findQPipe (s : List Nat) (p cend : Nat) : Nat :=
  let a := skipSp s p cend
  if a < p ∨ a ≥ cend ∨ a ≥ s.length then cend
  else
    let e := tokEnd s a cend
    if e ≤ a ∨ e > cend then cend
    else if e = a + 1 ∧ byteAt s a = 124 then a
    else findQPipe s e cend
termination_by cend - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f13`: ASCII decimal digit, or `10`. -/
def decDigit (b : Nat) : Nat :=
  if b ≥ 48 ∧ b ≤ 57 then b - 48 else 10

/-- `f12`: bounded small decimal accumulator. -/
def smallDec (s : List Nat) (p ed acc lim : Nat) : Nat :=
  if p ≥ ed ∨ p ≥ s.length then acc
  else
    let d := decDigit (byteAt s p)
    if d ≥ 10 then lim
    else if 10 * acc + d ≥ lim then lim
    else smallDec s (p + 1) ed (10 * acc + d) lim
termination_by ed - p

/-- `f11`: bounded small natural token, or `lim`. -/
def parseSmallNat (s : List Nat) (p ed lim : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then lim else smallDec s p ed 0 lim

/-- `f10`: count `q` premise IDs (`< nDict`, `<= 256`). -/
def countQIds (s : List Nat) (p ed nDict cnt : Nat) : Nat :=
  let a := skipSp s p ed
  if a ≥ ed ∨ a ≥ s.length then cnt
  else if a < p ∨ cnt ≥ 256 then 0
  else
    let e := tokEnd s a ed
    if e ≤ a ∨ e > ed then 0
    else
      let id := parseSmallNat s a e 1024
      if id ≥ nDict then 0
      else countQIds s e ed nDict (cnt + 1)
termination_by ed - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f17`: unsigned 254-bit decimal parser in `(hi, lo)` halves. -/
def dec254Half (s : List Nat) (p ed ah al h : Nat) : Nat :=
  if p ≥ ed ∨ p ≥ s.length then (if h = 1 then ah else al)
  else
    let d := decDigit (byteAt s p)
    if d ≥ 10 then (if h = 1 then B126 else 0)
    else
      let nl := (al * 10 + d) % P128
      let c := (al * 10 + d) / P128
      let nh := ah * 10 + c
      if nh ≥ B126 then (if h = 1 then B126 else 0)
      else dec254Half s (p + 1) ed nh nl h
termination_by ed - p

/-- `f16`: parse unsigned 254-bit decimal token. -/
def parseU254H (s : List Nat) (p ed h : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then (if h = 1 then B126 else 0)
  else dec254Half s p ed 0 0 h

/-- `f15`: check positive unsigned 254-bit decimal (`0 < v < 2^254`). -/
def posU254Ok (s : List Nat) (p ed : Nat) : Nat :=
  let hi := parseU254H s p ed 1
  let lo := parseU254H s p ed 0
  if (hi = 0 ∧ lo = 0) ∨ hi ≥ B126 then 0 else 1

/-- `f14`: count valid 5-tuple steps `(i a j b d)` after `|`. -/
def countQSteps (s : List Nat) (p ed nr cnt : Nat) : Nat :=
  let p0 := skipSp s p ed
  if p0 ≥ ed ∨ p0 ≥ s.length then cnt
  else if p0 < p ∨ nr + cnt ≥ 256 then 0
  else
    let e0 := tokEnd s p0 ed
    if e0 ≤ p0 ∨ e0 > ed then 0
    else
      let p1 := skipSp s e0 ed
      if p1 < e0 ∨ p1 ≥ ed then 0
      else
        let e1 := tokEnd s p1 ed
        if e1 ≤ p1 ∨ e1 > ed then 0
        else
          let p2 := skipSp s e1 ed
          if p2 < e1 ∨ p2 ≥ ed then 0
          else
            let e2 := tokEnd s p2 ed
            if e2 ≤ p2 ∨ e2 > ed then 0
            else
              let p3 := skipSp s e2 ed
              if p3 < e2 ∨ p3 ≥ ed then 0
              else
                let e3 := tokEnd s p3 ed
                if e3 ≤ p3 ∨ e3 > ed then 0
                else
                  let p4 := skipSp s e3 ed
                  if p4 < e3 ∨ p4 ≥ ed then 0
                  else
                    let e4 := tokEnd s p4 ed
                    if e4 ≤ p4 ∨ e4 > ed then 0
                    else
                      let ri := parseSmallNat s p0 e0 256
                      if ri ≥ nr + cnt then 0
                      else if parseSmallNat s p2 e2 256 ≥ nr + cnt then 0
                      else if posU254Ok s p1 e1 = 0 then 0
                      else if posU254Ok s p3 e3 = 0 then 0
                      else if posU254Ok s p4 e4 = 0 then 0
                      else countQSteps s e4 ed nr (cnt + 1)
termination_by ed - p
decreasing_by dsimp only [p0, e0, p1, e1, p2, e2, p3, e3, p4, e4] at *; omega

/-- `f19`: `k`-th premise ID in `q` line. -/
def qIdAt (s : List Nat) (p ed k : Nat) : Nat :=
  let a := skipSp s p ed
  if a < p ∨ a ≥ ed ∨ a ≥ s.length then 1024
  else
    let e := tokEnd s a ed
    if e ≤ a ∨ e > ed then 1024
    else if k = 0 then parseSmallNat s a e 1024
    else qIdAt s e ed (k - 1)
termination_by ed - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f20`: start offset of `k`-th `d ` line in `[p, lim)`. -/
def nthDLine (s : List Nat) (p lim k : Nat) : Nat :=
  if p ≥ lim ∨ p ≥ s.length then lim
  else
    let ce := lineCend s p
    let nx := lineNext s p
    if nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length then lim
    else
      let a := skipSp s p ce
      if a ≥ p ∧ a < ce ∧ byteAt s a = 100 ∧ a + 1 < ce ∧ byteAt s (a + 1) = 32 then
        if k = 0 then p else nthDLine s nx lim (k - 1)
      else nthDLine s nx lim k
termination_by lim - p

/-- `f22`: index of `:` (`58`) in `[p, ed)`, or `ed`. -/
def findColon (s : List Nat) (p ed : Nat) : Nat :=
  if p ≥ ed ∨ p ≥ s.length then ed
  else if byteAt s p = 58 then p
  else findColon s (p + 1) ed
termination_by ed - p

/-- `f26`: start offset of `k`-th whitespace token in `[p, ed)`, or `ed`. -/
def nthTokPos (s : List Nat) (p ed k : Nat) : Nat :=
  let a := skipSp s p ed
  if a < p ∨ a ≥ ed ∨ a ≥ s.length then ed
  else if k = 0 then a
  else
    let e := tokEnd s a ed
    if e ≤ a ∨ e > ed then ed
    else nthTokPos s e ed (k - 1)
termination_by ed - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f25`: row index `i` (`which=0`) or `j` (`which=1`) of step `st`. -/
def qStepIdx (s : List Nat) (ql qend nr st which : Nat) : Nat :=
  let a := skipSp s ql qend
  if a < ql ∨ a ≥ qend ∨ a ≥ s.length then 256
  else
    let pipe := findQPipe s (a + 1) qend
    if pipe ≥ qend then
      if which = 0 then (if st = 0 then 0 else nr + st - 1)
      else st + 1
    else
      let tk := st * 5 + (if which = 0 then 0 else 2)
      let tp := nthTokPos s (pipe + 1) qend tk
      if tp > qend then 256
      else
        let te := tokEnd s tp qend
        if te > qend then 256
        else parseSmallNat s tp te 256

/-- `f27`: unsigned 254-bit step coefficient `a`/`b`/`d` (`slot` = 1, 3, 4). -/
def qStepCoefH (s : List Nat) (ql qend st slot h : Nat) : Nat :=
  let a := skipSp s ql qend
  if a < ql ∨ a ≥ qend ∨ a ≥ s.length then (if h = 1 then B126 else 0)
  else
    let pipe := findQPipe s (a + 1) qend
    if pipe ≥ qend then (if h = 1 then 0 else 1)
    else
      let tp := nthTokPos s (pipe + 1) qend (st * 5 + slot)
      if tp > qend then (if h = 1 then B126 else 0)
      else
        let te := tokEnd s tp qend
        if te > qend then (if h = 1 then B126 else 0)
        else parseU254H s tp te h

/-! ## Signed 254-bit exact biased arithmetic (`f28 .. f47`) -/

/-- `f29`: bias `(neg, mh, ml)` to `val + 2^254`, or `(0, 0)` on overflow. -/
def biasS254H (neg mh ml h : Nat) : Nat :=
  if mh ≥ B126 then 0
  else if neg = 1 then
    if ml = 0 then (if h = 1 then B126 - mh else 0)
    else (if h = 1 then B126m1 - mh else P128 - ml)
  else (if h = 1 then B126 + mh else ml)

/-- `f32`: 254-bit shift-and-add multiplication loop. -/
def mul254Half (ah al bh bl acch accl rem h : Nat) : Nat :=
  if rem = 0 then (if h = 1 then acch else accl)
  else
    let bit := bh / B125
    let nbh := bh % B125 * 2 + bl / P127
    let nbl := bl % P127 * 2
    if acch ≥ B125 then (if h = 1 then B126 else 0)
    else
      let dh := acch * 2 + accl / P127
      let dl := accl % P127 * 2
      if bit = 1 then
        let c := if dl + al ≥ P128 then 1 else 0
        let nl := if dl + al ≥ P128 then dl + al - P128 else dl + al
        if dh + ah + c ≥ B126 then (if h = 1 then B126 else 0)
        else mul254Half ah al nbh nbl (dh + ah + c) nl (rem - 1) h
      else mul254Half ah al nbh nbl dh dl (rem - 1) h
termination_by rem

/-- `f31`: unsigned 254-bit multiply with `1`/`0` fast paths. -/
def mul254H (ah al bh bl h : Nat) : Nat :=
  if bh ≥ B126 then (if h = 1 then B126 else 0)
  else if ah = 0 ∧ al = 1 then (if h = 1 then bh else bl)
  else if bh = 0 ∧ bl = 0 then 0
  else mul254Half ah al bh bl 0 0 254 h

/-- `f30`: negative branch of `s254MulH`. -/
def s254MulNegH (ah al mh ml h : Nat) : Nat :=
  let ph := mul254H ah al mh ml 1
  let pl := mul254H ah al mh ml 0
  biasS254H 1 ph pl h

/-- `f28`: multiply positive `a` by biased signed `x`. -/
def s254MulH (ah al xh xl h : Nat) : Nat :=
  if ah ≥ B126 ∨ xh ≥ P127 ∨ (ah = 0 ∧ al = 0) ∨ (xh = 0 ∧ xl = 0) then 0
  else if xh ≥ B126 then
    let mh := mul254H ah al (xh - B126) xl 1
    let ml := mul254H ah al (xh - B126) xl 0
    biasS254H 0 mh ml h
  else
    let bmagH := biasS254H 1 xh xl 1
    let bmagL := biasS254H 1 xh xl 0
    s254MulNegH ah al bmagH bmagL h

/-- `f34`: re-bias sum `(sh, sl)` from `2 * 2^254` back to `2^254`. -/
def s254AddChkH (sh sl h : Nat) : Nat :=
  if sh < B126 then 0
  else if sh = B126 ∧ sl = 0 then 0
  else if sh ≥ B3x126 then 0
  else if h = 1 then sh - B126 else sl

/-- `f35`: test `(h, l) == (0, 0)`. -/
def isZero256 (h l : Nat) : Nat := if h = 0 ∧ l = 0 then 1 else 0

/-- `f33`: add two biased signed 254-bit numbers. -/
def s254AddH (xh xl yh yl h : Nat) : Nat :=
  if xh ≥ P127 ∨ yh ≥ P127 ∨ isZero256 xh xl = 1 ∨ isZero256 yh yl = 1 then 0
  else
    let c := (xl + yl) / P128
    let sl := (xl + yl) % P128
    s254AddChkH (xh + yh + c) sl h

/-- `f40`: `dstep_qb`. -/
def dstepQb (nrh nrl dh dl : Nat) : Nat :=
  if nrh > dh ∨ (nrh = dh ∧ nrl ≥ dl) then 1 else 0

/-- `f39`: `div_step_qb`. -/
def divStepQb (rh rl bit dh dl : Nat) : Nat :=
  dstepQb (rh * 2 + rl / P127) (rl % P127 * 2 + bit) dh dl

/-- `f42`: `dstep_rh`. -/
def dstepRh (nrh nrl dh dl : Nat) : Nat :=
  if nrh > dh ∨ (nrh = dh ∧ nrl ≥ dl) then
    let bw := if nrl ≥ dl then 0 else 1
    (nrh + B126 - dh - bw) % B126
  else nrh % B126

/-- `f41`: `div_step_rh`. -/
def divStepRh (rh rl bit dh dl : Nat) : Nat :=
  dstepRh (rh * 2 + rl / P127) (rl % P127 * 2 + bit) dh dl

/-- `f44`: `dstep_rl`. -/
def dstepRl (nrh nrl dh dl : Nat) : Nat :=
  if nrh > dh ∨ (nrh = dh ∧ nrl ≥ dl) then
    if nrl ≥ dl then nrl - dl else P128 + nrl - dl
  else nrl

/-- `f43`: `div_step_rl`. -/
def divStepRl (rh rl bit dh dl : Nat) : Nat :=
  dstepRl (rh * 2 + rl / P127) (rl % P127 * 2 + bit) dh dl

/-- `f38`: 254-bit binary long division loop (`want` = 3:qh, 2:ql, 1:rh, 0:rl). -/
def div254Half (xh xl dh dl qh ql rh rl rem want : Nat) : Nat :=
  if rem = 0 then
    if want = 3 then qh
    else if want = 2 then ql
    else if want = 1 then rh
    else rl
  else
    let bit := xh / B125
    let nxh := xh % B125 * 2 + xl / P127
    let nxl := xl % P127 * 2
    let nqh := qh % B125 * 2 + ql / P127
    let nql := ql % P127 * 2 + divStepQb rh rl bit dh dl
    let srh := divStepRh rh rl bit dh dl
    let srl := divStepRl rh rl bit dh dl
    div254Half nxh nxl dh dl nqh nql srh srl (rem - 1) want
termination_by rem

/-- `f45`: bias `-(q + 1)`. -/
def biasNegIncH (qh ql h : Nat) : Nat :=
  let c := (ql + 1) / P128
  let nql := (ql + 1) % P128
  let nqh := qh + c
  biasS254H 1 nqh nql h

/-- `f37`: divide negative magnitude by positive `d` (`floorMode = 0` exact, `1` floor). -/
def s254DivNegH (mh ml dh dl floorMode h : Nat) : Nat :=
  if mh ≥ B126 then 0
  else
    let qh := div254Half mh ml dh dl 0 0 0 0 254 3
    let ql := div254Half mh ml dh dl 0 0 0 0 254 2
    let rh := div254Half mh ml dh dl 0 0 0 0 254 1
    let rl := div254Half mh ml dh dl 0 0 0 0 254 0
    if isZero256 rh rl = 1 then biasS254H 1 qh ql h
    else if floorMode = 0 then 0
    else biasNegIncH qh ql h

/-- `f46`: divide non-negative magnitude by positive `d`. -/
def s254DivPosH (mh ml dh dl floorMode h : Nat) : Nat :=
  if isZero256 mh ml = 1 then (if h = 1 then B126 else 0)
  else
    let qh := div254Half mh ml dh dl 0 0 0 0 254 3
    let ql := div254Half mh ml dh dl 0 0 0 0 254 2
    let rh := div254Half mh ml dh dl 0 0 0 0 254 1
    let rl := div254Half mh ml dh dl 0 0 0 0 254 0
    if floorMode = 0 ∧ isZero256 rh rl = 0 then 0
    else if h = 1 then B126 + qh else ql

/-- `f47`: test `(h, l) == (0, 1)`. -/
def isOne256 (h l : Nat) : Nat := if h = 0 ∧ l = 1 then 1 else 0

/-- `f36`: divide biased signed 254-bit `x` by positive `d`. -/
def s254DivH (xh xl dh dl floorMode h : Nat) : Nat :=
  if dh ≥ B126 ∨ xh ≥ P127 ∨ isZero256 dh dl = 1 ∨ isZero256 xh xl = 1 then 0
  else if isOne256 dh dl = 1 then (if h = 1 then xh else xl)
  else if xh ≥ B126 then s254DivPosH (xh - B126) xl dh dl floorMode h
  else
    let mh := biasS254H 1 xh xl 1
    let ml := biasS254H 1 xh xl 0
    s254DivNegH mh ml dh dl floorMode h

/-! ## Hex/signed row parsers & sparse evaluation (`f53..f48, f24, f54, f23, f21, f18`) -/

/-- `f53`: hex digit `0..15`, or `16`. -/
def hexDigit (b : Nat) : Nat :=
  if b ≥ 48 ∧ b ≤ 57 then b - 48
  else if b ≥ 65 ∧ b ≤ 70 then b - 55
  else if b ≥ 97 ∧ b ≤ 102 then b - 87
  else 16

/-- `f52`: unsigned 254-bit hex accumulator. -/
def hex254Half (s : List Nat) (p ed ah al h : Nat) : Nat :=
  if p ≥ ed ∨ p ≥ s.length then (if h = 1 then ah else al)
  else
    let d := hexDigit (byteAt s p)
    if d ≥ 16 then (if h = 1 then B126 else 0)
    else
      let nl := (al * 16 + d) % P128
      let c := (al * 16 + d) / P128
      let nh := ah * 16 + c
      if nh ≥ B126 then (if h = 1 then B126 else 0)
      else hex254Half s (p + 1) ed nh nl h
termination_by ed - p

/-- `f51`: decimal or `0x`/`0X` hex magnitude `< 2^254`. -/
def parseRmagH (s : List Nat) (p ed h : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then (if h = 1 then B126 else 0)
  else if p + 2 ≤ ed ∧ byteAt s p = 48 ∧ (byteAt s (p + 1) = 120 ∨ byteAt s (p + 1) = 88) then
    if p + 2 ≥ ed then (if h = 1 then B126 else 0)
    else hex254Half s (p + 2) ed 0 0 h
  else dec254Half s p ed 0 0 h

/-- `f50`: signed 254-bit biased token parser. -/
def parseS254H (s : List Nat) (p ed h : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then 0
  else if byteAt s p = 45 then
    biasS254H 1 (parseRmagH s (p + 1) ed 1) (parseRmagH s (p + 1) ed 0) h
  else
    biasS254H 0 (parseRmagH s p ed 1) (parseRmagH s p ed 0) h

/-- `f49`: lookup column `col` in sparse `<col>:<val>` list (`0` biased if absent). -/
def sparseColValH (s : List Nat) (p cend col h : Nat) : Nat :=
  let a := skipSp s p cend
  if a ≥ cend ∨ a ≥ s.length then (if h = 1 then B126 else 0)
  else if a < p then 0
  else
    let e := tokEnd s a cend
    if e ≤ a ∨ e > cend then 0
    else
      let colPos := findColon s a e
      if colPos < a ∨ colPos ≥ e then 0
      else
        let c := parseSmallNat s a colPos 65536
        if c = col then parseS254H s (colPos + 1) e h
        else sparseColValH s e cend col h
termination_by cend - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f48`: lookup constant (`isConst=1`) or column `col` (`isConst=0`) of a sparse row line. -/
def sparseRowValH (s : List Nat) (p cend isConst col h : Nat) : Nat :=
  let a := skipSp s p cend
  if a < p ∨ a ≥ cend ∨ a ≥ s.length then 0
  else
    let c0 := skipSp s (a + 1) cend
    if c0 < a + 1 ∨ c0 > cend then 0
    else
      let c1 := tokEnd s c0 cend
      if c1 < c0 ∨ c1 > cend then 0
      else if isConst = 1 then parseS254H s c0 c1 h
      else sparseColValH s c1 cend col h

/-- `f24`: evaluate row `rowIdx` at constant (`isConst=1`) or column `col` (`isConst=0`). -/
def evalRowH (s : List Nat) (dictStart ql qend nr isConst col rowIdx h : Nat) : Nat :=
  let a := skipSp s ql qend
  if a < ql ∨ a ≥ qend ∨ a ≥ s.length then 0
  else
    let pipe := findQPipe s (a + 1) qend
    if pipe < a + 1 ∨ pipe > qend then 0
    else if rowIdx < nr then
      let id := qIdAt s (a + 1) pipe rowIdx
      let dl := nthDLine s dictStart ql id
      if dl ≥ ql then 0
      else
        let dce := lineCend s dl
        if dce < dl ∨ dce > s.length then 0
        else sparseRowValH s dl dce isConst col h
    else
      let st := rowIdx - nr
      let ri := qStepIdx s ql qend nr st 0
      let rj := qStepIdx s ql qend nr st 1
      if ri ≥ rowIdx ∨ rj ≥ rowIdx then 0
      else
        let ah := qStepCoefH s ql qend st 1 1
        let al := qStepCoefH s ql qend st 1 0
        let bh := qStepCoefH s ql qend st 3 1
        let bl := qStepCoefH s ql qend st 3 0
        let dh := qStepCoefH s ql qend st 4 1
        let dl := qStepCoefH s ql qend st 4 0
        let xh := evalRowH s dictStart ql qend nr isConst col ri 1
        let xl := evalRowH s dictStart ql qend nr isConst col ri 0
        let yh := evalRowH s dictStart ql qend nr isConst col rj 1
        let yl := evalRowH s dictStart ql qend nr isConst col rj 0
        let ph := s254MulH ah al xh xl 1
        let pl := s254MulH ah al xh xl 0
        let qh := s254MulH bh bl yh yl 1
        let qlv := s254MulH bh bl yh yl 0
        let sh := s254AddH ph pl qh qlv 1
        let sl := s254AddH ph pl qh qlv 0
        s254DivH sh sl dh dl isConst h
termination_by rowIdx
decreasing_by all_goals ((first | change ri < rowIdx | change rj < rowIdx); omega)

/-- `f54`: is `target` referenced by any step `k ∈ [fromIdx, total)`? -/
def rowUsedAfter (s : List Nat) (ql qend nr target fromIdx total : Nat) : Nat :=
  if fromIdx ≥ total then 0
  else
    let st := fromIdx - nr
    let ri := qStepIdx s ql qend nr st 0
    if ri = target then 1
    else
      let rj := qStepIdx s ql qend nr st 1
      if rj = target then 1
      else rowUsedAfter s ql qend nr target (fromIdx + 1) total
termination_by total - fromIdx

/-- `f23`: check all rows `[idx, total)` for constant (`isConst=1`) or column `col` (`isConst=0`). -/
def checkQColRows (s : List Nat) (dictStart ql qend nr isConst col idx total : Nat) : Nat :=
  if idx ≥ total then 1
  else if idx + 1 = total then
    let vh := evalRowH s dictStart ql qend nr isConst col idx 1
    let vl := evalRowH s dictStart ql qend nr isConst col idx 0
    if isConst = 1 then
      if (vh > 0 ∨ vl > 0) ∧ vh < B126 then 1 else 0
    else
      if vh = B126 ∧ vl = 0 then 1 else 0
  else if rowUsedAfter s ql qend nr idx (idx + 1) total = 1 then
    checkQColRows s dictStart ql qend nr isConst col (idx + 1) total
  else
    let vh := evalRowH s dictStart ql qend nr isConst col idx 1
    let vl := evalRowH s dictStart ql qend nr isConst col idx 0
    if vh = 0 ∧ vl = 0 then 0
    else checkQColRows s dictStart ql qend nr isConst col (idx + 1) total
termination_by total - idx

/-- `f21`: check every column listed in a single `d` row's pair list `[p, dce)`. -/
def checkQDictRowCols (s : List Nat) (dictStart ql qend nr firstRow total p dce : Nat) : Nat :=
  let a := skipSp s p dce
  if a ≥ dce ∨ a ≥ s.length then 1
  else if a < p then 0
  else
    let e := tokEnd s a dce
    if e ≤ a ∨ e > dce then 0
    else
      let colPos := findColon s a e
      if colPos < a ∨ colPos ≥ e then 0
      else
        let c := parseSmallNat s a colPos 65536
        if c ≥ 65536 then 0
        else if checkQColRows s dictStart ql qend nr 0 c firstRow total = 0 then 0
        else checkQDictRowCols s dictStart ql qend nr firstRow total e dce
termination_by dce - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f18`: check every column appearing in any `dict[ID_k]` for `k ∈ [k, nr)`. -/
def checkQAllCols (s : List Nat) (dictStart ql qend idsStart pipe nr firstRow total k : Nat) : Nat :=
  if k ≥ nr then 1
  else
    let id := qIdAt s idsStart pipe k
    let dl := nthDLine s dictStart ql id
    if dl ≥ ql then 0
    else
      let dce := lineCend s dl
      if dce < dl ∨ dce > s.length then 0
      else
        let a := skipSp s dl dce
        if a < dl ∨ a ≥ dce then 0
        else
          let c0 := skipSp s (a + 1) dce
          if c0 < a + 1 ∨ c0 > dce then 0
          else
            let c1 := tokEnd s c0 dce
            if c1 < c0 ∨ c1 > dce then 0
            else if checkQDictRowCols s dictStart ql qend nr firstRow total c1 dce = 0 then 0
            else checkQAllCols s dictStart ql qend idsStart pipe nr firstRow total (k + 1)
termination_by nr - k

/-! ## Premise matching, `q` check, line validators & stream loop (`f59..f55, f7, f61..f63, f2, f1, f0`) -/

/-- `f59`: numeric equality of two signed 254-bit tokens. -/
def s254TokEq (s : List Nat) (p1 e1 p2 e2 : Nat) : Nat :=
  if parseS254H s p1 e1 1 ≠ parseS254H s p2 e2 1 then 0
  else if parseS254H s p1 e1 0 ≠ parseS254H s p2 e2 0 then 0
  else 1

/-- `f58`: pair-by-pair equality of two sparse row `<col>:<val>` lists. -/
def sparsePairsEq (s : List Nat) (p1 e1 p2 e2 : Nat) : Nat :=
  let a1 := skipSp s p1 e1
  let a2 := skipSp s p2 e2
  if a1 ≥ e1 ∧ a2 ≥ e2 then 1
  else if a1 ≥ e1 ∨ a2 ≥ e2 ∨ a1 < p1 ∨ a2 < p2 then 0
  else
    let t1 := tokEnd s a1 e1
    let t2 := tokEnd s a2 e2
    if t1 ≤ a1 ∨ t1 > e1 ∨ t2 ≤ a2 ∨ t2 > e2 then 0
    else
      let col1 := findColon s a1 t1
      let col2 := findColon s a2 t2
      if col1 < a1 ∨ col1 ≥ t1 ∨ col2 < a2 ∨ col2 ≥ t2 then 0
      else if parseSmallNat s a1 col1 65536 ≠ parseSmallNat s a2 col2 65536 then 0
      else if s254TokEq s (col1 + 1) t1 (col2 + 1) t2 = 0 then 0
      else sparsePairsEq s t1 e1 t2 e2
termination_by e1 - p1
decreasing_by dsimp only [a1, t1] at *; omega

/-- `f57`: full sparse row equality (constant + all `<col>:<val>` pairs). -/
def sparseRowsEq (s : List Nat) (p1 e1 p2 e2 : Nat) : Nat :=
  let a1 := skipSp s p1 e1
  let a2 := skipSp s p2 e2
  if a1 < p1 ∨ a2 < p2 ∨ a1 ≥ e1 ∨ a2 ≥ e2 ∨ a1 ≥ s.length ∨ a2 ≥ s.length then 0
  else
    let c1s := skipSp s (a1 + 1) e1
    let c2s := skipSp s (a2 + 1) e2
    if c1s < a1 + 1 ∨ c1s > e1 ∨ c2s < a2 + 1 ∨ c2s > e2 then 0
    else
      let c1e := tokEnd s c1s e1
      let c2e := tokEnd s c2s e2
      if c1e < c1s ∨ c1e > e1 ∨ c2e < c2s ∨ c2e > e2 then 0
      else if s254TokEq s c1s c1e c2s c2e = 0 then 0
      else sparsePairsEq s c1e e1 c2e e2

/-- `f56`: does `[p, lim)` contain a `g ` line equal to `[rp, rce)`? -/
def rowInGiven (s : List Nat) (p lim rp rce : Nat) : Nat :=
  if p ≥ lim ∨ p ≥ s.length then 0
  else
    let ce := lineCend s p
    let nx := lineNext s p
    if nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length then 0
    else
      let a := skipSp s p ce
      if a ≥ p ∧ a < ce ∧ byteAt s a = 103 ∧ a + 1 < ce ∧ byteAt s (a + 1) = 32 then
        if sparseRowsEq s p ce rp rce = 1 then 1 else rowInGiven s nx lim rp rce
      else rowInGiven s nx lim rp rce
termination_by lim - p

/-- `f55`: every `dict[ID_k]` for `k ∈ [k, nr)` occurs in `[gStart, ql)`. -/
def checkQPremises (s : List Nat) (dictStart gStart ql idsStart pipe nr k : Nat) : Nat :=
  if k ≥ nr then 1
  else
    let id := qIdAt s idsStart pipe k
    let dl := nthDLine s dictStart ql id
    if dl ≥ ql then 0
    else
      let dce := lineCend s dl
      if dce < dl ∨ dce > s.length then 0
      else if rowInGiven s gStart ql dl dce = 0 then 0
      else checkQPremises s dictStart gStart ql idsStart pipe nr (k + 1)
termination_by nr - k

/-- `f7`: verify one `q ` refutation line. -/
def checkQLine (s : List Nat) (dictStart gStart ql qend nDict : Nat) : Nat :=
  let a := skipSp s ql qend
  if a < ql ∨ a ≥ qend ∨ byteAt s a ≠ 113 ∨ a + 1 ≥ qend ∨ byteAt s (a + 1) ≠ 32 then 0
  else
    let pipe := findQPipe s (a + 1) qend
    if pipe < a + 1 ∨ pipe > qend then 0
    else
      let nr := countQIds s (a + 1) pipe nDict 0
      if nr = 0 then 0
      else
        let ns := if pipe ≥ qend then nr - 1 else countQSteps s (pipe + 1) qend nr 0
        let firstRow := if ns = 0 then 0 else nr
        if pipe < qend ∧ ns = 0 then 0
        else if nr + ns > 256 then 0
        else if checkQPremises s dictStart gStart ql (a + 1) pipe nr 0 = 0 then 0
        else if checkQColRows s dictStart ql qend nr 1 0 firstRow (nr + ns) = 0 then 0
        else checkQAllCols s dictStart ql qend (a + 1) pipe nr firstRow (nr + ns) 0

/-- `f61`: validate strictly-ascending nonzero `<col>:<val>` sparse pairs. -/
def sparsePairsOk (s : List Nat) (p cend hasPrev prevCol : Nat) : Nat :=
  let a := skipSp s p cend
  if a ≥ cend ∨ a ≥ s.length then 1
  else if a < p then 0
  else
    let e := tokEnd s a cend
    if e ≤ a ∨ e > cend then 0
    else
      let colPos := findColon s a e
      if colPos < a ∨ colPos + 1 ≥ e then 0
      else
        let col := parseSmallNat s a colPos 65536
        if col ≥ 65536 then 0
        else if hasPrev = 1 ∧ col ≤ prevCol then 0
        else
          let vh := parseS254H s (colPos + 1) e 1
          let vl := parseS254H s (colPos + 1) e 0
          if vh = 0 ∧ vl = 0 then 0
          else if vh = B126 ∧ vl = 0 then 0
          else sparsePairsOk s e cend 1 col
termination_by cend - p
decreasing_by dsimp only [a, e] at *; omega

/-- `f60`: validate a `d ` (`tag=100`) or `g ` (`tag=103`) sparse row line. -/
def sparseRowOk (s : List Nat) (p cend tag : Nat) : Nat :=
  let a := skipSp s p cend
  if a < p ∨ a ≥ cend ∨ a ≥ s.length then 0
  else if byteAt s a ≠ tag then 0
  else if a + 1 ≥ cend ∨ byteAt s (a + 1) ≠ 32 then 0
  else
    let c0 := skipSp s (a + 1) cend
    if c0 < a + 1 ∨ c0 ≥ cend then 0
    else
      let c1 := tokEnd s c0 cend
      if c1 < c0 ∨ c1 > cend then 0
      else
        let ch := parseS254H s c0 c1 1
        let cl := parseS254H s c0 c1 0
        if ch = 0 ∧ cl = 0 then 0
        else sparsePairsOk s c1 cend 0 0

/-- `f62`: check `---` separator line. -/
def isSepLine (s : List Nat) (p cend : Nat) : Nat :=
  let a := skipSp s p cend
  if a ≥ p ∧ a + 3 ≤ cend ∧ byteAt s a = 45 ∧ byteAt s (a + 1) = 45 ∧ byteAt s (a + 2) = 45 then
    if skipSp s (a + 3) cend ≥ cend then 1 else 0
  else 0

/-- `f63`: check printable ASCII `[32, 126]`. -/
def lineAsciiOk (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then 1
  else if byteAt s p < 32 ∨ byteAt s p ≥ 127 then 0
  else lineAsciiOk s (p + 1) cend
termination_by cend - p

/-- `f2`: main stream verifier loop. -/
def streamLoop (s : List Nat) (p dictStart gStart nDict seenQ : Nat) : Nat :=
  if p ≥ s.length then (if seenQ = 1 then 1 else 0)
  else
    let ce := lineCend s p
    let nx := lineNext s p
    if nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length then 0
    else if lineAsciiOk s p ce = 0 then 0
    else
      let a := skipSp s p ce
      if a ≥ ce then streamLoop s nx dictStart gStart nDict seenQ
      else if a < p then 0
      else if isSepLine s p ce = 1 then streamLoop s nx nx nx 0 seenQ
      else if a + 1 ≥ ce ∨ byteAt s (a + 1) ≠ 32 then 0
      else if byteAt s a = 100 then
        if nDict ≥ 1024 then 0
        else if sparseRowOk s p ce 100 = 0 then 0
        else streamLoop s nx dictStart gStart (nDict + 1) seenQ
      else if byteAt s a = 103 then
        if sparseRowOk s p ce 103 = 0 then 0
        else streamLoop s nx dictStart gStart nDict seenQ
      else if byteAt s a = 113 then
        if checkQLine s dictStart gStart p ce nDict = 0 then 0
        else streamLoop s nx dictStart nx nDict 1
      else 0
termination_by s.length - p

/-- `f1`: top-level stream verdict `0` or `1`. -/
def streamOk (s : List Nat) : Nat := streamLoop s 0 0 0 0 0

/-- `f0`: 1-byte executable output `[streamOk s]`. -/
def execOut (s : List Nat) : List Nat := [streamOk s]

end Arith256Spec
