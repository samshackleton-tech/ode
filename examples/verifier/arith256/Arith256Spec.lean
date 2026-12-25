import InLean
/-!
# What the contract of `arith256-verify` says (`carol_arith256_verify.acc`)

First come the definitions that the reader of the input in `Arith256Model.lean` uses, by hand. Then Lean makes the others from the text of the contract, and
compares those by hand with it.
-/

namespace Arith256Spec

macro "P128" : term => `((340282366920938463463374607431768211456 : Nat)) -- 2^128
macro "P127" : term => `((170141183460469231731687303715884105728 : Nat)) -- 2^127
macro "B126" : term => `((85070591730234615865843651857942052864 : Nat))  -- 2^126 (bias hi)
macro "B126m1" : term => `((85070591730234615865843651857942052863 : Nat))
macro "B125" : term => `((42535295865117307932921825928971026432 : Nat))  -- 2^125
macro "B3x126" : term => `((255211775190703847597530955573826158592 : Nat)) -- 3 * 2^126

/-- Byte `i` of the text, or 0 behind its end. -/
macro "byteAt " s:term:max ppSpace i:term:max : term => `(List.getD $s $i 0)

attribute [-simp] List.getD_eq_getElem?_getD

/-! ## Line & token scanners -/

/-- Index of next LF (`10`), or `s.length`. -/
def findLf (s : List Nat) (p : Nat) : Nat :=
  if p ≥ s.length then s.length
  else if byteAt s p = 10 then p
  else findLf s (p + 1)
termination_by s.length - p

/-- Line content end (strips CR before LF). -/
def lineCend (s : List Nat) (p : Nat) : Nat :=
  let lf := findLf s p
  if lf < s.length ∧ lf > p ∧ byteAt s (lf - 1) = 13 then lf - 1 else lf

/-- Next line start. -/
def lineNext (s : List Nat) (p : Nat) : Nat :=
  let lf := findLf s p
  if lf < s.length then lf + 1 else s.length

/-- Skip ASCII space (`32`). -/
def skipSp (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then cend
  else if byteAt s p = 32 then skipSp s (p + 1) cend
  else p
termination_by cend - p

/-- Advance to next space (`32`) or `cend`. -/
def tokEnd (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then cend
  else if byteAt s p = 32 then p
  else tokEnd s (p + 1) cend
termination_by cend - p

/-- Find standalone `|` token (`124`), or `cend`. -/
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

/-- ASCII decimal digit, or `10`. -/
def decDigit (b : Nat) : Nat :=
  if b ≥ 48 ∧ b ≤ 57 then b - 48 else 10

/-- Bounded small decimal accumulator. -/
def smallDec (s : List Nat) (p ed acc lim : Nat) : Nat :=
  if p ≥ ed ∨ p ≥ s.length then acc
  else
    let d := decDigit (byteAt s p)
    if d ≥ 10 then lim
    else if 10 * acc + d ≥ lim then lim
    else smallDec s (p + 1) ed (10 * acc + d) lim
termination_by ed - p

/-- Bounded small natural token, or `lim`. -/
def parseSmallNat (s : List Nat) (p ed lim : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then lim else smallDec s p ed 0 lim

/-- Count `q` premise IDs (`< nDict`, `<= 256`). -/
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

/-- Unsigned 254-bit decimal parser in `(hi, lo)` halves. -/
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

/-- Parse unsigned 254-bit decimal token. -/
def parseU254H (s : List Nat) (p ed h : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then (if h = 1 then B126 else 0)
  else dec254Half s p ed 0 0 h

/-- Check positive unsigned 254-bit decimal (`0 < v < 2^254`). -/
def posU254Ok (s : List Nat) (p ed : Nat) : Nat :=
  let hi := parseU254H s p ed 1
  let lo := parseU254H s p ed 0
  if (hi = 0 ∧ lo = 0) ∨ hi ≥ B126 then 0 else 1

/-- Count valid 5-tuple steps `(i a j b d)` after `|`. -/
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

/-- The `k`-th premise ID in the `q` line. -/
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

/-- Index of `:` (`58`) in `[p, ed)`, or `ed`. -/
def findColon (s : List Nat) (p ed : Nat) : Nat :=
  if p ≥ ed ∨ p ≥ s.length then ed
  else if byteAt s p = 58 then p
  else findColon s (p + 1) ed
termination_by ed - p

/-- Start offset of `k`-th whitespace token in `[p, ed)`, or `ed`. -/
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

/-- Row index `i` (`which=0`) or `j` (`which=1`) of step `st`. -/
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

/-- Unsigned 254-bit step coefficient `a`/`b`/`d` (`slot` = 1, 3, 4). -/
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

/-! ## Signed 254-bit exact biased arithmetic -/

/-- Bias `(neg, mh, ml)` to `val + 2^254`, or `(0, 0)` on overflow. -/
def biasS254H (neg mh ml h : Nat) : Nat :=
  if mh ≥ B126 then 0
  else if neg = 1 then
    if ml = 0 then (if h = 1 then B126 - mh else 0)
    else (if h = 1 then B126m1 - mh else P128 - ml)
  else (if h = 1 then B126 + mh else ml)

/-! ## Hex/signed row parsers & sparse evaluation -/

/-- Hex digit `0..15`, or `16`. -/
def hexDigit (b : Nat) : Nat :=
  if b ≥ 48 ∧ b ≤ 57 then b - 48
  else if b ≥ 65 ∧ b ≤ 70 then b - 55
  else if b ≥ 97 ∧ b ≤ 102 then b - 87
  else 16

/-- Unsigned 254-bit hex accumulator. -/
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

/-- Decimal or `0x`/`0X` hex magnitude `< 2^254`. -/
def parseRmagH (s : List Nat) (p ed h : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then (if h = 1 then B126 else 0)
  else if p + 2 ≤ ed ∧ byteAt s p = 48 ∧ (byteAt s (p + 1) = 120 ∨ byteAt s (p + 1) = 88) then
    if p + 2 ≥ ed then (if h = 1 then B126 else 0)
    else hex254Half s (p + 2) ed 0 0 h
  else dec254Half s p ed 0 0 h

/-- Signed 254-bit biased token parser. -/
def parseS254H (s : List Nat) (p ed h : Nat) : Nat :=
  if p ≥ ed ∨ ed > s.length then 0
  else if byteAt s p = 45 then
    biasS254H 1 (parseRmagH s (p + 1) ed 1) (parseRmagH s (p + 1) ed 0) h
  else
    biasS254H 0 (parseRmagH s p ed 1) (parseRmagH s p ed 0) h

/-! ## Premise matching, `q` check, line validators & stream loop -/

/-- Check `---` separator line. -/
def isSepLine (s : List Nat) (p cend : Nat) : Nat :=
  let a := skipSp s p cend
  if a ≥ p ∧ a + 3 ≤ cend ∧ byteAt s a = 45 ∧ byteAt s (a + 1) = 45 ∧ byteAt s (a + 2) = 45 then
    if skipSp s (a + 3) cend ≥ cend then 1 else 0
  else 0

/-- Check printable ASCII `[32, 126]`. -/
def lineAsciiOk (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then 1
  else if byteAt s p < 32 ∨ byteAt s p ≥ 127 then 0
  else lineAsciiOk s (p + 1) cend
termination_by cend - p

/-! ## What the contract says -/

definitions_of (include_str "carol_arith256_verify.acc")
  "f4 findLf f3 lineCend f5 lineNext f6 skipSp f9 tokEnd f8 findQPipe f13 decDigit f12 smallDec f11 parseSmallNat f10 countQIds f17 dec254Half f16 parseU254H f15 posU254Ok f14 countQSteps f19 qIdAt f20 nthDLine f22 findColon f26 nthTokPos f25 qStepIdx f27 qStepCoefH f29 biasS254H f32 mul254Half f31 mul254H f30 s254MulNegH f28 s254MulH f34 s254AddChkH f35 isZero256 f33 s254AddH f40 dstepQb f39 divStepQb f42 dstepRh f41 divStepRh f44 dstepRl f43 divStepRl f38 div254Half f45 biasNegIncH f37 s254DivNegH f46 s254DivPosH f47 isOne256 f36 s254DivH f53 hexDigit f52 hex254Half f51 parseRmagH f50 parseS254H f49 sparseColValH f48 sparseRowValH f24 evalRowH f54 rowUsedAfter f23 checkQColRows f21 checkQDictRowCols f18 checkQAllCols f59 s254TokEq f58 sparsePairsEq f57 sparseRowsEq f56 rowInGiven f55 checkQPremises f7 checkQLine f61 sparsePairsOk f60 sparseRowOk f62 isSepLine f63 lineAsciiOk f2 streamLoop f1 streamOk f0 execOut"

end Arith256Spec
