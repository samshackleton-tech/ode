import GateEval
import Blake3Model
import ElfModel

/-!
Pure-Lean 4 computable mirrors of the 30 canonical contract definitions
(`f0 .. f29`) of `b3_hdr.ode` (`lu3rprvj77jrq5rbqbaogkm7dwxt4jzejq362urodivbx6nqyvdq`)
and proof that `b3HdrBytes elf hdr` equals `GateBlake3.blake3_256` on the `.ode.acc`
slice `[rdU64 hdr 8 .. rdU64 hdr 8 + rdU64 hdr 16)` whenever that slice is in bounds
and at most `1048576` bytes.
-/

namespace GateB3Hdr
open GateEval GateBlake3

/-! ## Word-level primitives mirroring `b3_hdr.ode` (`f0 .. f29`) -/

def rd32Le (b : List Nat) (o : Nat) : Nat :=
  b.getD o 0 + 256 * b.getD (o + 1) 0 +
  65536 * b.getD (o + 2) 0 + 16777216 * b.getD (o + 3) 0

def rd64Le (b : List Nat) (o : Nat) : Nat :=
  rd32Le b o + 4294967296 * rd32Le b (o + 4)

def gWordP (ab cd mxy k : Nat) : Nat :=
  let a0 := ab % 4294967296
  let b0 := ab / 4294967296
  let c0 := cd % 4294967296
  let d0 := cd / 4294967296
  let mx := mxy % 4294967296
  let my := mxy / 4294967296
  let a1 := add32 (add32 a0 b0) mx
  let d1 := rotr16 (d0 ^^^ a1)
  let c1 := add32 c0 d1
  let b1 := rotr12 (b0 ^^^ c1)
  let a2 := add32 (add32 a1 b1) my
  let d2 := rotr8 (d1 ^^^ a2)
  let c2 := add32 c1 d2
  let b2 := rotr7 (b1 ^^^ c2)
  if k = 0 then a2 % 4294967296
  else if k = 1 then b2 % 4294967296
  else if k = 2 then c2 % 4294967296
  else d2 % 4294967296

def pick4W (a0 a1 a2 a3 i : Nat) : Nat :=
  if i < 2 then if i = 0 then a0 else a1
  else if i = 2 then a2 else a3

def pick8W (c0 c1 c2 c3 c4 c5 c6 c7 i : Nat) : Nat :=
  if i < 4 then pick4W c0 c1 c2 c3 i else pick4W c4 c5 c6 c7 (i - 4)

def pick16W (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 i : Nat) : Nat :=
  if i < 8 then pick8W m0 m1 m2 m3 m4 m5 m6 m7 i
  else pick8W m8 m9 m10 m11 m12 m13 m14 m15 (i - 8)

def msgIdx : Nat → Nat → Nat
  | 0, i => i
  | r + 1, i => msgIdx r (permIdx i)

def mxyRaw (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r p : Nat) : Nat :=
  pick16W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 (msgIdx r (2 * p)) +
  4294967296 * pick16W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 (msgIdx r (2 * p + 1))

def roundRaw (c0 c1 c2 c3 c4 c5 c6 c7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    t blen fl : Nat) : Nat → Nat → Nat
  | 0, i =>
    if i < 8 then
      if i < 4 then
        if i < 2 then if i = 0 then c0 else c1 else if i = 2 then c2 else c3
      else
        if i < 6 then if i = 4 then c4 else c5 else if i = 6 then c6 else c7
    else if i < 12 then
      if i < 10 then if i = 8 then 1779033703 else 3144134277
      else if i = 10 then 1013904242 else 2773480762
    else if i < 14 then
      if i = 12 then t % 4294967296 else t / 4294967296
    else
      if i = 14 then blen else fl
  | r + 1, i =>
    let row := i / 4
    let col := i % 4
    let dg := (col + 4 - row) % 4
    let x0 := dg
    let x1 := (dg + 1) % 4
    let x2 := (dg + 2) % 4
    let x3 := (dg + 3) % 4
    let prev := roundRaw c0 c1 c2 c3 c4 c5 c6 c7
      m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r
    let mxy := mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r
    let a := gWordP (prev x0 + 4294967296 * prev (x0 + 4))
                    (prev (x0 + 8) + 4294967296 * prev (x0 + 12)) (mxy x0) 0
    let b := gWordP (prev x1 + 4294967296 * prev (x1 + 4))
                    (prev (x1 + 8) + 4294967296 * prev (x1 + 12)) (mxy x1) 1
    let c := gWordP (prev x2 + 4294967296 * prev (x2 + 4))
                    (prev (x2 + 8) + 4294967296 * prev (x2 + 12)) (mxy x2) 2
    let d := gWordP (prev x3 + 4294967296 * prev (x3 + 4))
                    (prev (x3 + 8) + 4294967296 * prev (x3 + 12)) (mxy x3) 3
    gWordP (a + 4294967296 * b) (c + 4294967296 * d) (mxy (4 + dg)) row

def compRaw (c0 c1 c2 c3 c4 c5 c6 c7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    t blen fl i : Nat) : Nat :=
  roundRaw c0 c1 c2 c3 c4 c5 c6 c7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl 7 i ^^^
  roundRaw c0 c1 c2 c3 c4 c5 c6 c7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl 7 (i + 8)

def pack4W (p01 p23 p45 p67 i : Nat) : Nat :=
  if i < 4 then
    if i < 2 then if i = 0 then p01 % 4294967296 else p01 / 4294967296
    else if i = 2 then p23 % 4294967296 else p23 / 4294967296
  else
    if i < 6 then if i = 4 then p45 % 4294967296 else p45 / 4294967296
    else if i = 6 then p67 % 4294967296 else p67 / 4294967296

def blkW (buf : List Nat) (off rem i : Nat) : Nat :=
  sliceByte buf off rem (4 * i) +
  256 * sliceByte buf off rem (4 * i + 1) +
  65536 * sliceByte buf off rem (4 * i + 2) +
  16777216 * sliceByte buf off rem (4 * i + 3)

def chunkBlen (rem : Nat) : Nat := if rem ≤ 64 then rem else 64

def chunkFl (st rem isRoot : Nat) : Nat :=
  (if st = 0 then 1 else 0) +
  (if rem ≤ 64 then 2 + (if isRoot = 1 then 8 else 0) else 0)

def chunkStepW (buf : List Nat) (base n t isRoot : Nat) : Nat → Nat → Nat
  | 0, i => ivWord i
  | st + 1, i =>
    let off := st * 64
    let rem := n - off
    let prev := chunkStepW buf base n t isRoot st
    let p01 := prev 0 + 4294967296 * prev 1
    let p23 := prev 2 + 4294967296 * prev 3
    let p45 := prev 4 + 4294967296 * prev 5
    let p67 := prev 6 + 4294967296 * prev 7
    compRaw
      (pack4W p01 p23 p45 p67 0) (pack4W p01 p23 p45 p67 1)
      (pack4W p01 p23 p45 p67 2) (pack4W p01 p23 p45 p67 3)
      (pack4W p01 p23 p45 p67 4) (pack4W p01 p23 p45 p67 5)
      (pack4W p01 p23 p45 p67 6) (pack4W p01 p23 p45 p67 7)
      (blkW buf (base + off) rem 0) (blkW buf (base + off) rem 1)
      (blkW buf (base + off) rem 2) (blkW buf (base + off) rem 3)
      (blkW buf (base + off) rem 4) (blkW buf (base + off) rem 5)
      (blkW buf (base + off) rem 6) (blkW buf (base + off) rem 7)
      (blkW buf (base + off) rem 8) (blkW buf (base + off) rem 9)
      (blkW buf (base + off) rem 10) (blkW buf (base + off) rem 11)
      (blkW buf (base + off) rem 12) (blkW buf (base + off) rem 13)
      (blkW buf (base + off) rem 14) (blkW buf (base + off) rem 15)
      t (chunkBlen rem) (chunkFl st rem isRoot) i

def chunkNBlocks (n : Nat) : Nat :=
  if n = 0 then 1 else (n + 63) / 64

def chunkFinalW (buf : List Nat) (base n t isRoot i : Nat) : Nat :=
  chunkStepW buf base n t isRoot (chunkNBlocks n) i

private theorem splitChunks_le_512 (n : Nat) : splitChunks n ≤ 512 := by
  unfold splitChunks
  repeat (first | split | omega)

def nodeW (buf : List Nat) (off n td i : Nat) : Nat :=
  if h1 : n ≤ 1024 then
    chunkFinalW buf off n (td % 65536) 0 i
  else if _h2 : td < 65536 then
    0
  else
    let sc := splitChunks n
    let ln := 1024 * sc
    let rn := n - ln
    let ltd := td - 65536
    let rtd := td - 65536 + sc
    compRaw
      (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
      (ivWord 4) (ivWord 5) (ivWord 6) (ivWord 7)
      (nodeW buf off ln ltd 0) (nodeW buf off ln ltd 1)
      (nodeW buf off ln ltd 2) (nodeW buf off ln ltd 3)
      (nodeW buf off ln ltd 4) (nodeW buf off ln ltd 5)
      (nodeW buf off ln ltd 6) (nodeW buf off ln ltd 7)
      (nodeW buf (off + ln) rn rtd 0) (nodeW buf (off + ln) rn rtd 1)
      (nodeW buf (off + ln) rn rtd 2) (nodeW buf (off + ln) rn rtd 3)
      (nodeW buf (off + ln) rn rtd 4) (nodeW buf (off + ln) rn rtd 5)
      (nodeW buf (off + ln) rn rtd 6) (nodeW buf (off + ln) rn rtd 7)
      0 64 4 i
termination_by td
decreasing_by
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega
  · have := splitChunks_le_512 n; omega

def rootW (buf : List Nat) (off n i : Nat) : Nat :=
  if n ≤ 1024 then
    chunkFinalW buf off n 0 1 i
  else
    let sc := splitChunks n
    let ln := 1024 * sc
    let rn := n - ln
    compRaw
      (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
      (ivWord 4) (ivWord 5) (ivWord 6) (ivWord 7)
      (nodeW buf off ln 589824 0) (nodeW buf off ln 589824 1)
      (nodeW buf off ln 589824 2) (nodeW buf off ln 589824 3)
      (nodeW buf off ln 589824 4) (nodeW buf off ln 589824 5)
      (nodeW buf off ln 589824 6) (nodeW buf off ln 589824 7)
      (nodeW buf (off + ln) rn (589824 + sc) 0) (nodeW buf (off + ln) rn (589824 + sc) 1)
      (nodeW buf (off + ln) rn (589824 + sc) 2) (nodeW buf (off + ln) rn (589824 + sc) 3)
      (nodeW buf (off + ln) rn (589824 + sc) 4) (nodeW buf (off + ln) rn (589824 + sc) 5)
      (nodeW buf (off + ln) rn (589824 + sc) 6) (nodeW buf (off + ln) rn (589824 + sc) 7)
      0 64 12 i

def b3HdrW (elf hdr : List Nat) (i : Nat) : Nat :=
  let off := rd64Le hdr 8
  let n := rd64Le hdr 16
  if off ≤ elf.length ∧ n ≤ elf.length - off ∧ n ≤ 1048576 then
    rootW elf off n i
  else
    0

def words8Bytes (f : Nat → Nat) : List Nat :=
  ((List.range 8).map f).flatMap u32BytesLE

def b3HdrBytes (elf hdr : List Nat) : List Nat :=
  words8Bytes (b3HdrW elf hdr)

/-! ## Unconditional 32-bit word bounds -/

theorem ivWord_lt (i : Nat) : ivWord i < 4294967296 := by
  unfold ivWord
  repeat (first | split | omega)

theorem gWordP_lt (ab cd mxy k : Nat) : gWordP ab cd mxy k < 4294967296 := by
  unfold gWordP
  dsimp only
  repeat (first | split | omega)

theorem roundRaw_succ_lt (c0 c1 c2 c3 c4 c5 c6 c7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r i : Nat) :
    roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
      t blen fl (r + 1) i < 4294967296 :=
  gWordP_lt _ _ _ _

theorem compRaw_lt (c0 c1 c2 c3 c4 c5 c6 c7
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl i : Nat) :
    compRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
      t blen fl i < 4294967296 :=
  Nat.xor_lt_two_pow (n := 32) (roundRaw_succ_lt ..) (roundRaw_succ_lt ..)

theorem chunkStepW_lt (buf : List Nat) (base n t isRoot st i : Nat) :
    chunkStepW buf base n t isRoot st i < 4294967296 := by
  cases st with
  | zero => exact ivWord_lt i
  | succ _ => exact compRaw_lt ..

theorem chunkFinalW_lt (buf : List Nat) (base n t isRoot i : Nat) :
    chunkFinalW buf base n t isRoot i < 4294967296 :=
  chunkStepW_lt ..

theorem nodeW_lt (buf : List Nat) (off n td i : Nat) :
    nodeW buf off n td i < 4294967296 := by
  unfold nodeW
  split
  · exact chunkFinalW_lt ..
  · split
    · decide
    · exact compRaw_lt ..

theorem rootW_lt (buf : List Nat) (off n i : Nat) :
    rootW buf off n i < 4294967296 := by
  unfold rootW
  split
  · exact chunkFinalW_lt ..
  · exact compRaw_lt ..

theorem b3HdrW_lt (elf hdr : List Nat) (i : Nat) :
    b3HdrW elf hdr i < 4294967296 := by
  unfold b3HdrW
  dsimp only
  split
  · exact rootW_lt ..
  · decide

/-! ## Equivalence of `compRaw` with `GateBlake3.compressW` -/

private def permIter : Nat → W16 → W16
  | 0, m => m
  | r + 1, m => permIter r (permW m)

private theorem permW_word (m : W16) (i : Nat) (hi : i < 16) :
    (permW m).word i = m.word (permIdx i) := by
  rcases m with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hi => omega

private theorem permIdx_lt (i : Nat) : permIdx i < 16 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
  | _ + 15 => simp [permIdx]

private theorem permIter_word (r : Nat) (m : W16) (i : Nat) (hi : i < 16) :
    (permIter r m).word i = m.word (msgIdx r i) := by
  induction r generalizing m i with
  | zero => rfl
  | succ r ih =>
    simp only [permIter, msgIdx]
    rw [ih (permW m) i hi]
    have h2 : ∀ (k : Nat) (m : W16) (j : Nat), j < 16 →
        (permW m).word (msgIdx k j) = m.word (msgIdx k (permIdx j)) := by
      intro k
      induction k with
      | zero => intro m j hj; exact permW_word m j hj
      | succ k ihk =>
        intro m j hj
        simp only [msgIdx]
        exact ihk m (permIdx j) (permIdx_lt j)
    exact h2 r m i hi

private theorem pick16W_eq_word (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 i : Nat)
    (hi : i < 16) :
    pick16W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 i =
      (W16.mk m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15).word i := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hi => omega

private theorem msgIdx_lt (r i : Nat) (hi : i < 16) : msgIdx r i < 16 := by
  induction r generalizing i with
  | zero => exact hi
  | succ r ih => exact ih (permIdx i) (permIdx_lt i)

private theorem mxyRaw_eq (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r p : Nat)
    (hp : p < 8) :
    let m : W16 := ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
    mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r p =
      (permIter r m).word (2 * p) + 4294967296 * (permIter r m).word (2 * p + 1) := by
  dsimp only [mxyRaw]
  rw [pick16W_eq_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (msgIdx_lt r (2 * p) (by omega)),
      pick16W_eq_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (msgIdx_lt r (2 * p + 1) (by omega)),
      permIter_word r _ (2 * p) (by omega),
      permIter_word r _ (2 * p + 1) (by omega)]

private def stateW (s0 m : W16) : Nat → W16
  | 0 => s0
  | r + 1 => roundW (stateW s0 m r) (permIter r m)

private theorem gQuad_lt {a b c d mx my : Nat} (hb : b < 4294967296) (hd : d < 4294967296) :
    let q := gQuad a b c d mx my
    q.1 < 4294967296 ∧ q.2.1 < 4294967296 ∧ q.2.2.1 < 4294967296 ∧ q.2.2.2 < 4294967296 := by
  dsimp only [gQuad]
  have ha1 : add32 (add32 a b) mx < 4294967296 := by unfold add32; omega
  have hda1 : d ^^^ add32 (add32 a b) mx < 4294967296 := Nat.xor_lt_two_pow (n := 32) hd ha1
  have hd1 : rotr16 (d ^^^ add32 (add32 a b) mx) < 4294967296 := by unfold rotr16; omega
  have hc1 : add32 c (rotr16 (d ^^^ add32 (add32 a b) mx)) < 4294967296 := by unfold add32; omega
  have hbc1 : b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx)) < 4294967296 :=
    Nat.xor_lt_two_pow (n := 32) hb hc1
  have hb1 : rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))) < 4294967296 := by
    unfold rotr12; omega
  have ha2 : add32 (add32 (add32 (add32 a b) mx)
      (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))))) my < 4294967296 := by
    unfold add32; omega
  have hd2x : rotr16 (d ^^^ add32 (add32 a b) mx) ^^^
      add32 (add32 (add32 (add32 a b) mx)
        (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))))) my < 4294967296 :=
    Nat.xor_lt_two_pow (n := 32) hd1 ha2
  have hd2 : rotr8 (rotr16 (d ^^^ add32 (add32 a b) mx) ^^^
      add32 (add32 (add32 (add32 a b) mx)
        (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))))) my) < 4294967296 := by
    unfold rotr8; omega
  have hc2 : add32 (add32 c (rotr16 (d ^^^ add32 (add32 a b) mx)))
      (rotr8 (rotr16 (d ^^^ add32 (add32 a b) mx) ^^^
        add32 (add32 (add32 (add32 a b) mx)
          (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))))) my)) < 4294967296 := by
    unfold add32; omega
  have hb2x : rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))) ^^^
      add32 (add32 c (rotr16 (d ^^^ add32 (add32 a b) mx)))
        (rotr8 (rotr16 (d ^^^ add32 (add32 a b) mx) ^^^
          add32 (add32 (add32 (add32 a b) mx)
            (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))))) my)) < 4294967296 :=
    Nat.xor_lt_two_pow (n := 32) hb1 hc2
  have hb2 : rotr7 (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))) ^^^
      add32 (add32 c (rotr16 (d ^^^ add32 (add32 a b) mx)))
        (rotr8 (rotr16 (d ^^^ add32 (add32 a b) mx) ^^^
          add32 (add32 (add32 (add32 a b) mx)
            (rotr12 (b ^^^ add32 c (rotr16 (d ^^^ add32 (add32 a b) mx))))) my))) < 4294967296 := by
    unfold rotr7; omega
  exact ⟨ha2, hb2, hc2, hd2⟩

private theorem roundW_valid' {s m : W16} (hs : s.Valid) : (roundW s m).Valid := by
  have hcol : (colW s m).Valid := by
    rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
    rcases m with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
    rcases hs with ⟨_, _, _, _, h4, h5, h6, h7, _, _, _, _, h12, h13, h14, h15⟩
    have q0 := gQuad_lt (a := v0) (c := v8)  (mx := m0) (my := m1) h4 h12
    have q1 := gQuad_lt (a := v1) (c := v9)  (mx := m2) (my := m3) h5 h13
    have q2 := gQuad_lt (a := v2) (c := v10) (mx := m4) (my := m5) h6 h14
    have q3 := gQuad_lt (a := v3) (c := v11) (mx := m6) (my := m7) h7 h15
    exact ⟨q0.1, q1.1, q2.1, q3.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1,
           q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2⟩
  unfold roundW
  generalize hcs : colW s m = cs at hcol ⊢
  rcases cs with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases m with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  rcases hcol with ⟨_, _, _, _, h4, h5, h6, h7, _, _, _, _, h12, h13, h14, h15⟩
  have q0 := gQuad_lt (a := v0) (c := v10) (mx := m8)  (my := m9)  h5 h15
  have q1 := gQuad_lt (a := v1) (c := v11) (mx := m10) (my := m11) h6 h12
  have q2 := gQuad_lt (a := v2) (c := v8)  (mx := m12) (my := m13) h7 h13
  have q3 := gQuad_lt (a := v3) (c := v9)  (mx := m14) (my := m15) h4 h14
  unfold diagW diagWOf W16.Valid
  exact ⟨q0.1, q1.1, q2.1, q3.1, q3.2.1, q0.2.1, q1.2.1, q2.2.1,
         q2.2.2.1, q3.2.2.1, q0.2.2.1, q1.2.2.1, q1.2.2.2, q2.2.2.2, q3.2.2.2, q0.2.2.2⟩

private theorem permW_valid {m : W16} (hm : m.Valid) : (permW m).Valid := by
  rcases m with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h2, h6, h3, h10, h7, h0, h4, h13, h1, h11, h12, h5, h9, h14, h15, h8⟩

private theorem permIter_valid (r : Nat) {m : W16} (hm : m.Valid) : (permIter r m).Valid := by
  induction r generalizing m with
  | zero => exact hm
  | succ r ih => exact ih (permW_valid hm)

private theorem stateW_valid {s0 m : W16} (hs : s0.Valid) (r : Nat) : (stateW s0 m r).Valid := by
  induction r with
  | zero => exact hs
  | succ r ih => exact roundW_valid' ih

private theorem w16_word_lt {s : W16} (hs : s.Valid) (k : Nat) (hk : k < 16) :
    s.word k < 4294967296 := by
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | _ + 16, hk => omega

private theorem gWordP_pack {a b c d mx my : Nat} (k : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hd : d < 4294967296) (hmx : mx < 4294967296) :
    gWordP (a + 4294967296 * b) (c + 4294967296 * d) (mx + 4294967296 * my) k =
      let q := gQuad a b c d mx my
      if k = 0 then q.1 else if k = 1 then q.2.1 else if k = 2 then q.2.2.1 else q.2.2.2 := by
  have hq := gQuad_lt (a := a) (c := c) (mx := mx) (my := my) hb hd
  unfold gWordP gQuad
  have e1 : (a + 4294967296 * b) % 4294967296 = a := by omega
  have e2 : (a + 4294967296 * b) / 4294967296 = b := by omega
  have e3 : (c + 4294967296 * d) % 4294967296 = c := by omega
  have e4 : (c + 4294967296 * d) / 4294967296 = d := by omega
  have e5 : (mx + 4294967296 * my) % 4294967296 = mx := by omega
  have e6 : (mx + 4294967296 * my) / 4294967296 = my := by omega
  dsimp only [gQuad] at hq
  rw [e1, e2, e3, e4, e5, e6]
  split
  · exact Nat.mod_eq_of_lt hq.1
  · split
    · exact Nat.mod_eq_of_lt hq.2.1
    · split
      · exact Nat.mod_eq_of_lt hq.2.2.1
      · exact Nat.mod_eq_of_lt hq.2.2.2

private def pick4P {α : Type} (a b c d : α) (k : Nat) : α :=
  if k = 0 then a else if k = 1 then b else if k = 2 then c else d

private def proj4P (q : Nat × Nat × Nat × Nat) (k : Nat) : Nat :=
  pick4P q.1 q.2.1 q.2.2.1 q.2.2.2 k

private theorem colWOf_word_eq (q0 q1 q2 q3 : Nat × Nat × Nat × Nat) (c r : Nat) (hc : c < 4) (hr : r < 4) :
    (colWOf q0 q1 q2 q3).word (4 * r + c) = proj4P (pick4P q0 q1 q2 q3 c) r := by
  rcases q0 with ⟨a0, b0, c0, d0⟩
  rcases q1 with ⟨a1, b1, c1, d1⟩
  rcases q2 with ⟨a2, b2, c2, d2⟩
  rcases q3 with ⟨a3, b3, c3, d3⟩
  match r, hr, c, hc with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | _ + 4, hr, _, _ => omega
  | _, _, _ + 4, hc => omega

private theorem diagWOf_word_eq (q0 q1 q2 q3 : Nat × Nat × Nat × Nat) (q : Nat) (hq : q < 16) :
    (diagWOf q0 q1 q2 q3).word q =
      proj4P (pick4P q0 q1 q2 q3 ((q % 4 + 4 - q / 4) % 4)) (q / 4) := by
  rcases q0 with ⟨a0, b0, c0, d0⟩
  rcases q1 with ⟨a1, b1, c1, d1⟩
  rcases q2 with ⟨a2, b2, c2, d2⟩
  rcases q3 with ⟨a3, b3, c3, d3⟩
  have hr : q / 4 < 4 := by omega
  have hc : q % 4 < 4 := by omega
  have hqeq : q = 4 * (q / 4) + q % 4 := by omega
  rw [hqeq]
  generalize q / 4 = r at hr ⊢
  generalize q % 4 = c at hc ⊢
  match r, hr, c, hc with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | _ + 4, hr, _, _ => omega
  | _, _, _ + 4, hc => omega

private theorem colW_word (s mp : W16) (c r : Nat) (hc : c < 4) (hr : r < 4) :
    (colW s mp).word (4 * r + c) =
      let q := gQuad (s.word c) (s.word (c + 4)) (s.word (c + 8)) (s.word (c + 12))
                     (mp.word (2 * c)) (mp.word (2 * c + 1))
      if r = 0 then q.1 else if r = 1 then q.2.1 else if r = 2 then q.2.2.1 else q.2.2.2 := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases mp with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  unfold colW
  rw [colWOf_word_eq _ _ _ _ c r hc hr]
  change proj4P _ r = proj4P _ r
  congr 1
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hc => omega

private theorem diagW_word (s mp : W16) (i : Nat) (hi : i < 16) :
    let row := i / 4
    let col := i % 4
    let dg := (col + 4 - row) % 4
    let q := gQuad (s.word dg) (s.word (4 + (dg + 1) % 4))
                   (s.word (8 + (dg + 2) % 4)) (s.word (12 + (dg + 3) % 4))
                   (mp.word (2 * (4 + dg))) (mp.word (2 * (4 + dg) + 1))
    (if row = 0 then q.1 else if row = 1 then q.2.1 else if row = 2 then q.2.2.1 else q.2.2.2) =
      (diagW s mp).word i := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases mp with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  unfold diagW
  rw [diagWOf_word_eq _ _ _ _ i hi]
  change proj4P _ (i / 4) = proj4P _ (i / 4)
  congr 1
  have hdg : (i % 4 + 4 - i / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize (i % 4 + 4 - i / 4) % 4 = d at hdg ⊢
  match d, hdg with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hdg => omega

private theorem roundW_step_eq (s mp : W16) (hs : s.Valid) (hmp : mp.Valid) (i : Nat) (hi : i < 16) :
    let row := i / 4
    let col := i % 4
    let dg := (col + 4 - row) % 4
    let x0 := dg
    let x1 := (dg + 1) % 4
    let x2 := (dg + 2) % 4
    let x3 := (dg + 3) % 4
    let a := gWordP (s.word x0 + 4294967296 * s.word (x0 + 4))
                    (s.word (x0 + 8) + 4294967296 * s.word (x0 + 12))
                    (mp.word (2 * x0) + 4294967296 * mp.word (2 * x0 + 1)) 0
    let b := gWordP (s.word x1 + 4294967296 * s.word (x1 + 4))
                    (s.word (x1 + 8) + 4294967296 * s.word (x1 + 12))
                    (mp.word (2 * x1) + 4294967296 * mp.word (2 * x1 + 1)) 1
    let c := gWordP (s.word x2 + 4294967296 * s.word (x2 + 4))
                    (s.word (x2 + 8) + 4294967296 * s.word (x2 + 12))
                    (mp.word (2 * x2) + 4294967296 * mp.word (2 * x2 + 1)) 2
    let d := gWordP (s.word x3 + 4294967296 * s.word (x3 + 4))
                    (s.word (x3 + 8) + 4294967296 * s.word (x3 + 12))
                    (mp.word (2 * x3) + 4294967296 * mp.word (2 * x3 + 1)) 3
    gWordP (a + 4294967296 * b) (c + 4294967296 * d)
           (mp.word (2 * (4 + dg)) + 4294967296 * mp.word (2 * (4 + dg) + 1)) row =
      (roundW s mp).word i := by
  dsimp only
  let row := i / 4
  let col := i % 4
  let dg := (col + 4 - row) % 4
  have hdg : dg < 4 := Nat.mod_lt _ (by decide)
  have hx1 : (dg + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hx2 : (dg + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hx3 : (dg + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hc0 : gWordP (s.word dg + 4294967296 * s.word (dg + 4))
      (s.word (dg + 8) + 4294967296 * s.word (dg + 12))
      (mp.word (2 * dg) + 4294967296 * mp.word (2 * dg + 1)) 0 = (colW s mp).word dg := by
    rw [gWordP_pack 0 (w16_word_lt hs dg (by omega)) (w16_word_lt hs (dg + 4) (by omega))
      (w16_word_lt hs (dg + 8) (by omega)) (w16_word_lt hs (dg + 12) (by omega))
      (w16_word_lt hmp (2 * dg) (by omega))]
    simpa using (colW_word s mp dg 0 hdg (by decide)).symm
  have hc1 : gWordP (s.word ((dg + 1) % 4) + 4294967296 * s.word ((dg + 1) % 4 + 4))
      (s.word ((dg + 1) % 4 + 8) + 4294967296 * s.word ((dg + 1) % 4 + 12))
      (mp.word (2 * ((dg + 1) % 4)) + 4294967296 * mp.word (2 * ((dg + 1) % 4) + 1)) 1 =
      (colW s mp).word (4 + (dg + 1) % 4) := by
    rw [gWordP_pack 1 (w16_word_lt hs _ (by omega)) (w16_word_lt hs _ (by omega))
      (w16_word_lt hs _ (by omega)) (w16_word_lt hs _ (by omega)) (w16_word_lt hmp _ (by omega))]
    simpa using (colW_word s mp ((dg + 1) % 4) 1 hx1 (by decide)).symm
  have hc2 : gWordP (s.word ((dg + 2) % 4) + 4294967296 * s.word ((dg + 2) % 4 + 4))
      (s.word ((dg + 2) % 4 + 8) + 4294967296 * s.word ((dg + 2) % 4 + 12))
      (mp.word (2 * ((dg + 2) % 4)) + 4294967296 * mp.word (2 * ((dg + 2) % 4) + 1)) 2 =
      (colW s mp).word (8 + (dg + 2) % 4) := by
    rw [gWordP_pack 2 (w16_word_lt hs _ (by omega)) (w16_word_lt hs _ (by omega))
      (w16_word_lt hs _ (by omega)) (w16_word_lt hs _ (by omega)) (w16_word_lt hmp _ (by omega))]
    simpa using (colW_word s mp ((dg + 2) % 4) 2 hx2 (by decide)).symm
  have hc3 : gWordP (s.word ((dg + 3) % 4) + 4294967296 * s.word ((dg + 3) % 4 + 4))
      (s.word ((dg + 3) % 4 + 8) + 4294967296 * s.word ((dg + 3) % 4 + 12))
      (mp.word (2 * ((dg + 3) % 4)) + 4294967296 * mp.word (2 * ((dg + 3) % 4) + 1)) 3 =
      (colW s mp).word (12 + (dg + 3) % 4) := by
    rw [gWordP_pack 3 (w16_word_lt hs _ (by omega)) (w16_word_lt hs _ (by omega))
      (w16_word_lt hs _ (by omega)) (w16_word_lt hs _ (by omega)) (w16_word_lt hmp _ (by omega))]
    simpa using (colW_word s mp ((dg + 3) % 4) 3 hx3 (by decide)).symm
  have hcolV : (colW s mp).Valid := by
    rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
    rcases mp with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
    rcases hs with ⟨_, _, _, _, h4, h5, h6, h7, _, _, _, _, h12, h13, h14, h15⟩
    have q0 := gQuad_lt (a := v0) (c := v8)  (mx := m0) (my := m1) h4 h12
    have q1 := gQuad_lt (a := v1) (c := v9)  (mx := m2) (my := m3) h5 h13
    have q2 := gQuad_lt (a := v2) (c := v10) (mx := m4) (my := m5) h6 h14
    have q3 := gQuad_lt (a := v3) (c := v11) (mx := m6) (my := m7) h7 h15
    exact ⟨q0.1, q1.1, q2.1, q3.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1,
           q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2⟩
  change gWordP
      (gWordP (s.word dg + 4294967296 * s.word (dg + 4))
              (s.word (dg + 8) + 4294967296 * s.word (dg + 12))
              (mp.word (2 * dg) + 4294967296 * mp.word (2 * dg + 1)) 0 +
       4294967296 *
       gWordP (s.word ((dg + 1) % 4) + 4294967296 * s.word ((dg + 1) % 4 + 4))
              (s.word ((dg + 1) % 4 + 8) + 4294967296 * s.word ((dg + 1) % 4 + 12))
              (mp.word (2 * ((dg + 1) % 4)) + 4294967296 * mp.word (2 * ((dg + 1) % 4) + 1)) 1)
      (gWordP (s.word ((dg + 2) % 4) + 4294967296 * s.word ((dg + 2) % 4 + 4))
              (s.word ((dg + 2) % 4 + 8) + 4294967296 * s.word ((dg + 2) % 4 + 12))
              (mp.word (2 * ((dg + 2) % 4)) + 4294967296 * mp.word (2 * ((dg + 2) % 4) + 1)) 2 +
       4294967296 *
       gWordP (s.word ((dg + 3) % 4) + 4294967296 * s.word ((dg + 3) % 4 + 4))
              (s.word ((dg + 3) % 4 + 8) + 4294967296 * s.word ((dg + 3) % 4 + 12))
              (mp.word (2 * ((dg + 3) % 4)) + 4294967296 * mp.word (2 * ((dg + 3) % 4) + 1)) 3)
      (mp.word (2 * (4 + dg)) + 4294967296 * mp.word (2 * (4 + dg) + 1)) row = (roundW s mp).word i
  rw [hc0, hc1, hc2, hc3,
    gWordP_pack row (w16_word_lt hcolV dg (by omega))
      (w16_word_lt hcolV (4 + (dg + 1) % 4) (by omega))
      (w16_word_lt hcolV (8 + (dg + 2) % 4) (by omega))
      (w16_word_lt hcolV (12 + (dg + 3) % 4) (by omega))
      (w16_word_lt hmp (2 * (4 + dg)) (by omega))]
  exact diagW_word (colW s mp) mp i hi

private theorem roundRaw_eq_stateW
    (c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl : Nat)
    (hc0 : c0 < 4294967296) (hc1 : c1 < 4294967296) (hc2 : c2 < 4294967296) (hc3 : c3 < 4294967296)
    (hc4 : c4 < 4294967296) (hc5 : c5 < 4294967296) (hc6 : c6 < 4294967296) (hc7 : c7 < 4294967296)
    (hm : (W16.mk m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15).Valid)
    (ht : t / 4294967296 < 4294967296) (hblen : blen < 4294967296) (hfl : fl < 4294967296)
    (r : Nat) :
    let s0 : W16 := ⟨c0, c1, c2, c3, c4, c5, c6, c7,
      ivWord 0, ivWord 1, ivWord 2, ivWord 3, t % 4294967296, t / 4294967296, blen, fl⟩
    let m : W16 := ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
    ∀ i, i < 16 →
      roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
        t blen fl r i = (stateW s0 m r).word i := by
  dsimp only
  let s0 : W16 := ⟨c0, c1, c2, c3, c4, c5, c6, c7,
    ivWord 0, ivWord 1, ivWord 2, ivWord 3, t % 4294967296, t / 4294967296, blen, fl⟩
  let m : W16 := ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  have hs0 : s0.Valid := by
    exact ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
      ivWord_lt 0, ivWord_lt 1, ivWord_lt 2, ivWord_lt 3,
      Nat.mod_lt _ (by decide), ht, hblen, hfl⟩
  induction r with
  | zero =>
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | _ + 16, hi => omega
  | succ r ih =>
    intro i hi
    unfold roundRaw stateW
    dsimp only
    let row := i / 4
    let col := i % 4
    let dg := (col + 4 - row) % 4
    have hdg : dg < 4 := Nat.mod_lt _ (by decide)
    have hx1 : (dg + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hx2 : (dg + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hx3 : (dg + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
    change gWordP
        (gWordP (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r dg +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r (dg + 4))
                (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r (dg + 8) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r (dg + 12))
                (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r dg) 0 +
         4294967296 *
         gWordP (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 1) % 4) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 1) % 4 + 4))
                (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 1) % 4 + 8) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 1) % 4 + 12))
                (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r ((dg + 1) % 4)) 1)
        (gWordP (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 2) % 4) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 2) % 4 + 4))
                (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 2) % 4 + 8) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 2) % 4 + 12))
                (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r ((dg + 2) % 4)) 2 +
         4294967296 *
         gWordP (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 3) % 4) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 3) % 4 + 4))
                (roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 3) % 4 + 8) +
                 4294967296 * roundRaw c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r ((dg + 3) % 4 + 12))
                (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r ((dg + 3) % 4)) 3)
        (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r (4 + dg)) row =
      (roundW (stateW s0 m r) (permIter r m)).word i
    simp only [
      ih dg (by omega), ih (dg + 4) (by omega), ih (dg + 8) (by omega), ih (dg + 12) (by omega),
      ih ((dg + 1) % 4) (by omega), ih ((dg + 1) % 4 + 4) (by omega),
      ih ((dg + 1) % 4 + 8) (by omega), ih ((dg + 1) % 4 + 12) (by omega),
      ih ((dg + 2) % 4) (by omega), ih ((dg + 2) % 4 + 4) (by omega),
      ih ((dg + 2) % 4 + 8) (by omega), ih ((dg + 2) % 4 + 12) (by omega),
      ih ((dg + 3) % 4) (by omega), ih ((dg + 3) % 4 + 4) (by omega),
      ih ((dg + 3) % 4 + 8) (by omega), ih ((dg + 3) % 4 + 12) (by omega),
      mxyRaw_eq m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r dg (by omega),
      mxyRaw_eq m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r ((dg + 1) % 4) (by omega),
      mxyRaw_eq m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r ((dg + 2) % 4) (by omega),
      mxyRaw_eq m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r ((dg + 3) % 4) (by omega),
      mxyRaw_eq m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r (4 + dg) (by omega)]
    exact roundW_step_eq (stateW s0 m r) (permIter r m) (stateW_valid hs0 r) (permIter_valid r hm) i hi

private theorem stateW_shift (k : Nat) (s m : W16) :
    stateW (roundW s m) (permW m) k = stateW s m (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold stateW
    rw [ih]
    rfl

private theorem go_eq_stateW : ∀ (k : Nat) (s m : W16),
    rounds7W.go k s m = stateW s m k
  | 0, _, _ => rfl
  | k + 1, s, m => by
    unfold rounds7W.go
    rw [go_eq_stateW k, stateW_shift]

private theorem rounds7W_eq_stateW (s0 m : W16) :
    rounds7W s0 m = stateW s0 m 7 :=
  go_eq_stateW 7 s0 m

private theorem u32BytesLE_eq_u32Bytes (w : Nat) :
    u32BytesLE w = u32Bytes w := by
  simp only [u32BytesLE, u32Bytes, byteOfU32, ↓reduceIte,
    show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
    show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide,
    Nat.mod_mod]

private theorem words8Bytes_eq_append (f : Nat → Nat) :
    words8Bytes f =
      u32Bytes (f 0) ++ u32Bytes (f 1) ++ u32Bytes (f 2) ++ u32Bytes (f 3) ++
      u32Bytes (f 4) ++ u32Bytes (f 5) ++ u32Bytes (f 6) ++ u32Bytes (f 7) := by
  simp only [words8Bytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, u32BytesLE_eq_u32Bytes, List.append_assoc]

private theorem rdU32_lt {b : List Nat} (hb : ∀ x ∈ b, x < 256) (o : Nat) :
    rdU32 b o < 4294967296 := by
  have hget : ∀ k, b.getD k 0 < 256 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases h : b[k]? with
    | none => decide
    | some v => exact hb v (List.mem_of_getElem? h)
  unfold rdU32 rdU16
  have := hget o; have := hget (o + 1); have := hget (o + 2); have := hget (o + 2 + 1)
  omega

private theorem w16OfBytes_valid {b : List Nat} (hb : ∀ x ∈ b, x < 256) :
    (w16OfBytes b).Valid :=
  ⟨rdU32_lt hb 0, rdU32_lt hb 4, rdU32_lt hb 8, rdU32_lt hb 12,
   rdU32_lt hb 16, rdU32_lt hb 20, rdU32_lt hb 24, rdU32_lt hb 28,
   rdU32_lt hb 32, rdU32_lt hb 36, rdU32_lt hb 40, rdU32_lt hb 44,
   rdU32_lt hb 48, rdU32_lt hb 52, rdU32_lt hb 56, rdU32_lt hb 60⟩

private theorem rdU32_words8Bytes (f : Nat → Nat) (hf : ∀ i, i < 8 → f i < 4294967296)
    (k : Nat) (hk : k < 8) :
    rdU32 (words8Bytes f) (4 * k) = f k := by
  have hw := words8Bytes_eq_append f
  have hget : ∀ w,
      (u32Bytes w).getD 0 0 + 256 * (u32Bytes w).getD 1 0 +
      65536 * ((u32Bytes w).getD 2 0 + 256 * (u32Bytes w).getD 3 0) = w % 4294967296 := by
    intro w
    simp only [u32Bytes, byteOfU32, List.getD_eq_getElem?_getD, ↓reduceIte,
      show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
      show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide]
    dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    omega
  rw [hw]
  unfold rdU32 rdU16
  match k, hk with
  | 0, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 0 (by decide))] using hget (f 0)
  | 1, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 1 (by decide))] using hget (f 1)
  | 2, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 2 (by decide))] using hget (f 2)
  | 3, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 3 (by decide))] using hget (f 3)
  | 4, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 4 (by decide))] using hget (f 4)
  | 5, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 5 (by decide))] using hget (f 5)
  | 6, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 6 (by decide))] using hget (f 6)
  | 7, _ => simpa [u32Bytes, byteOfU32, Nat.mod_eq_of_lt (hf 7 (by decide))] using hget (f 7)
  | _ + 8, hk => omega

theorem compRaw_words8Bytes_eq_compressW
    (cv msg : List Nat) (t blen fl : Nat)
    (hcv : ∀ x ∈ cv, x < 256) (hmsg : ∀ x ∈ msg, x < 256)
    (ht : t / 4294967296 < 4294967296) (hblen : blen < 4294967296) (hfl : fl < 4294967296) :
    words8Bytes (compRaw
      (rdU32 cv 0) (rdU32 cv 4) (rdU32 cv 8) (rdU32 cv 12)
      (rdU32 cv 16) (rdU32 cv 20) (rdU32 cv 24) (rdU32 cv 28)
      (rdU32 msg 0) (rdU32 msg 4) (rdU32 msg 8) (rdU32 msg 12)
      (rdU32 msg 16) (rdU32 msg 20) (rdU32 msg 24) (rdU32 msg 28)
      (rdU32 msg 32) (rdU32 msg 36) (rdU32 msg 40) (rdU32 msg 44)
      (rdU32 msg 48) (rdU32 msg 52) (rdU32 msg 56) (rdU32 msg 60)
      t blen fl) = compressW cv msg t blen fl := by
  have hrr := roundRaw_eq_stateW
    (rdU32 cv 0) (rdU32 cv 4) (rdU32 cv 8) (rdU32 cv 12)
    (rdU32 cv 16) (rdU32 cv 20) (rdU32 cv 24) (rdU32 cv 28)
    (rdU32 msg 0) (rdU32 msg 4) (rdU32 msg 8) (rdU32 msg 12)
    (rdU32 msg 16) (rdU32 msg 20) (rdU32 msg 24) (rdU32 msg 28)
    (rdU32 msg 32) (rdU32 msg 36) (rdU32 msg 40) (rdU32 msg 44)
    (rdU32 msg 48) (rdU32 msg 52) (rdU32 msg 56) (rdU32 msg 60)
    t blen fl
    (rdU32_lt hcv 0) (rdU32_lt hcv 4) (rdU32_lt hcv 8) (rdU32_lt hcv 12)
    (rdU32_lt hcv 16) (rdU32_lt hcv 20) (rdU32_lt hcv 24) (rdU32_lt hcv 28)
    (w16OfBytes_valid hmsg) ht hblen hfl 7
  have hinit : W16.mk (rdU32 cv 0) (rdU32 cv 4) (rdU32 cv 8) (rdU32 cv 12)
      (rdU32 cv 16) (rdU32 cv 20) (rdU32 cv 24) (rdU32 cv 28)
      (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
      (t % 4294967296) (t / 4294967296) blen fl = initW cv t blen fl := by
    unfold initW
    simp only [Nat.mod_eq_of_lt (rdU32_lt hcv 0), Nat.mod_eq_of_lt (rdU32_lt hcv 4),
      Nat.mod_eq_of_lt (rdU32_lt hcv 8), Nat.mod_eq_of_lt (rdU32_lt hcv 12),
      Nat.mod_eq_of_lt (rdU32_lt hcv 16), Nat.mod_eq_of_lt (rdU32_lt hcv 20),
      Nat.mod_eq_of_lt (rdU32_lt hcv 24), Nat.mod_eq_of_lt (rdU32_lt hcv 28),
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hblen, Nat.mod_eq_of_lt hfl]
  rw [words8Bytes_eq_append]
  unfold compRaw compressW
  have hm_eq : W16.mk (rdU32 msg 0) (rdU32 msg 4) (rdU32 msg 8) (rdU32 msg 12)
      (rdU32 msg 16) (rdU32 msg 20) (rdU32 msg 24) (rdU32 msg 28)
      (rdU32 msg 32) (rdU32 msg 36) (rdU32 msg 40) (rdU32 msg 44)
      (rdU32 msg 48) (rdU32 msg 52) (rdU32 msg 56) (rdU32 msg 60) = w16OfBytes msg := rfl
  simp only [
    hrr 0 (by decide), hrr 1 (by decide), hrr 2 (by decide), hrr 3 (by decide),
    hrr 4 (by decide), hrr 5 (by decide), hrr 6 (by decide), hrr 7 (by decide),
    hrr 8 (by decide), hrr 9 (by decide), hrr 10 (by decide), hrr 11 (by decide),
    hrr 12 (by decide), hrr 13 (by decide), hrr 14 (by decide), hrr 15 (by decide),
    hinit, hm_eq, ← rounds7W_eq_stateW]
  generalize hrr' : rounds7W (initW cv t blen fl) (w16OfBytes msg) = rr
  rcases rr with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  simp [xorOutW, W16.word, List.append_assoc]

/-! ## Equivalence of `chunkFinalW`, `nodeW`, `rootW`, and `b3HdrBytes` -/

private theorem words8Bytes_lt_256 (f : Nat → Nat) :
    ∀ x ∈ words8Bytes f, x < 256 := by
  intro x hx
  simp only [words8Bytes, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, ⟨_, _, rfl⟩, hx⟩ := hx
  simp only [u32BytesLE, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega

private theorem ivBytes_eq_words8Bytes : ivBytes = words8Bytes ivWord := by
  decide

private theorem blkW_eq_rdU32_block64 (buf : List Nat) (off rem i : Nat) (hi : i < 16) :
    blkW buf off rem i = rdU32 (block64 buf off rem) (4 * i) := by
  unfold blkW rdU32 rdU16
  have hget : ∀ j, j < 64 → (block64 buf off rem).getD j 0 = sliceByte buf off rem j := fun j hj => by
    simp [block64, List.getD_eq_getElem?_getD, hj]
  rw [hget (4 * i) (by omega), hget (4 * i + 1) (by omega),
      hget (4 * i + 2) (by omega), hget (4 * i + 2 + 1) (by omega),
      show 4 * i + 2 + 1 = 4 * i + 3 by omega]
  omega

private theorem block64_lt_256 {buf : List Nat} (hb : ∀ x ∈ buf, x < 256) (off rem : Nat) :
    ∀ x ∈ block64 buf off rem, x < 256 := by
  intro x hx
  simp only [block64, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  unfold sliceByte
  split
  · rw [List.getD_eq_getElem?_getD]
    cases h : buf[off + i]? with
    | none => decide
    | some v => exact hb v (List.mem_of_getElem? h)
  · decide

private theorem pack4W_unpack {a0 a1 a2 a3 a4 a5 a6 a7 : Nat}
    (h0 : a0 < 4294967296) (h2 : a2 < 4294967296) (h4 : a4 < 4294967296) (h6 : a6 < 4294967296) :
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 0 = a0 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 1 = a1 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 2 = a2 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 3 = a3 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 4 = a4 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 5 = a5 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 6 = a6 ∧
    pack4W (a0 + 4294967296 * a1) (a2 + 4294967296 * a3) (a4 + 4294967296 * a5) (a6 + 4294967296 * a7) 7 = a7 := by
  simp only [pack4W, show 0 < 4 by decide, show 0 < 2 by decide, show 1 < 4 by decide,
    show 1 < 2 by decide, show 2 < 4 by decide, show ¬(2 < 2) by decide,
    show 3 < 4 by decide, show ¬(3 < 2) by decide, show ¬(4 < 4) by decide,
    show 4 < 6 by decide, show ¬(5 < 4) by decide, show 5 < 6 by decide,
    show ¬(6 < 4) by decide, show ¬(6 < 6) by decide, show ¬(7 < 4) by decide,
    show ¬(7 < 6) by decide, ↓reduceIte, show ¬(1 = 0) by decide,
    show ¬(3 = 2) by decide, show ¬(5 = 4) by decide, show ¬(7 = 6) by decide]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem chunkStepW_step (buf : List Nat) (hb : ∀ x ∈ buf, x < 256)
    (base n t isRoot st : Nat) (ht : t < 65536) (_his : isRoot ≤ 1) :
    words8Bytes (chunkStepW buf base n t isRoot (st + 1)) =
      compressW (words8Bytes (chunkStepW buf base n t isRoot st))
        (block64 buf (base + st * 64) (n - st * 64))
        t (chunkBlen (n - st * 64)) (chunkFl st (n - st * 64) isRoot) := by
  let prev := chunkStepW buf base n t isRoot st
  have hlt : ∀ k, k < 8 → prev k < 4294967296 := fun k _ => chunkStepW_lt ..
  have hpk := pack4W_unpack (a0 := prev 0) (a1 := prev 1) (a2 := prev 2) (a3 := prev 3)
    (a4 := prev 4) (a5 := prev 5) (a6 := prev 6) (a7 := prev 7)
    (hlt 0 (by decide)) (hlt 2 (by decide)) (hlt 4 (by decide)) (hlt 6 (by decide))
  have hcv : ∀ k, k < 8 → prev k = rdU32 (words8Bytes prev) (4 * k) := fun k hk =>
    (rdU32_words8Bytes prev hlt k hk).symm
  have hfun : chunkStepW buf base n t isRoot (st + 1) =
      compRaw
        (rdU32 (words8Bytes prev) 0) (rdU32 (words8Bytes prev) 4)
        (rdU32 (words8Bytes prev) 8) (rdU32 (words8Bytes prev) 12)
        (rdU32 (words8Bytes prev) 16) (rdU32 (words8Bytes prev) 20)
        (rdU32 (words8Bytes prev) 24) (rdU32 (words8Bytes prev) 28)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 0)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 4)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 8)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 12)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 16)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 20)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 24)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 28)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 32)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 36)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 40)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 44)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 48)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 52)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 56)
        (rdU32 (block64 buf (base + st * 64) (n - st * 64)) 60)
        t (chunkBlen (n - st * 64)) (chunkFl st (n - st * 64) isRoot) := by
    funext i
    unfold chunkStepW
    dsimp only
    rw [hpk.1, hpk.2.1, hpk.2.2.1, hpk.2.2.2.1, hpk.2.2.2.2.1, hpk.2.2.2.2.2.1,
        hpk.2.2.2.2.2.2.1, hpk.2.2.2.2.2.2.2,
        hcv 0 (by decide), hcv 1 (by decide), hcv 2 (by decide), hcv 3 (by decide),
        hcv 4 (by decide), hcv 5 (by decide), hcv 6 (by decide), hcv 7 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 0 (by decide), blkW_eq_rdU32_block64 _ _ _ 1 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 2 (by decide), blkW_eq_rdU32_block64 _ _ _ 3 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 4 (by decide), blkW_eq_rdU32_block64 _ _ _ 5 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 6 (by decide), blkW_eq_rdU32_block64 _ _ _ 7 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 8 (by decide), blkW_eq_rdU32_block64 _ _ _ 9 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 10 (by decide), blkW_eq_rdU32_block64 _ _ _ 11 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 12 (by decide), blkW_eq_rdU32_block64 _ _ _ 13 (by decide),
        blkW_eq_rdU32_block64 _ _ _ 14 (by decide), blkW_eq_rdU32_block64 _ _ _ 15 (by decide)]
  rw [hfun]
  exact compRaw_words8Bytes_eq_compressW _ _ t _ _
    (words8Bytes_lt_256 _) (block64_lt_256 hb _ _) (by omega)
    (by unfold chunkBlen; split <;> omega)
    (by unfold chunkFl; repeat (first | split | omega))

private theorem chunkStepW_tail (buf : List Nat) (hb : ∀ x ∈ buf, x < 256)
    (base n t isRoot : Nat) (ht : t < 65536) (his : isRoot ≤ 1) :
    ∀ k st, st + k + 1 = chunkNBlocks n →
      chunkW (words8Bytes (chunkStepW buf base n t isRoot st))
        buf base (st * 64) (n - st * 64) t isRoot =
      words8Bytes (chunkFinalW buf base n t isRoot)
  | 0, st, hst => by
    have hrem : n - st * 64 ≤ 64 := by
      unfold chunkNBlocks at hst
      split at hst <;> omega
    have hst0 : (st * 64 = 0) ↔ (st = 0) := by omega
    unfold chunkW
    simp only [hrem, ↓reduceDIte]
    have hbl : chunkBlen (n - st * 64) = n - st * 64 := by unfold chunkBlen; simp [hrem]
    have hfl : chunkFl st (n - st * 64) isRoot =
        (if st * 64 = 0 then 1 else 0) + 2 + (if isRoot = 1 then 8 else 0) := by
      unfold chunkFl; simp [hrem, hst0, Nat.add_assoc]
    have hstep := chunkStepW_step buf hb base n t isRoot st ht his
    rw [hbl, hfl] at hstep
    rw [← hstep]
    unfold chunkFinalW
    rw [← hst]
  | k + 1, st, hst => by
    have hrem : ¬(n - st * 64 ≤ 64) := by
      unfold chunkNBlocks at hst
      split at hst <;> omega
    have hst0 : (st * 64 = 0) ↔ (st = 0) := by omega
    unfold chunkW
    simp only [hrem, ↓reduceDIte]
    have hbl : chunkBlen (n - st * 64) = 64 := by unfold chunkBlen; simp [hrem]
    have hfl : chunkFl st (n - st * 64) isRoot = if st * 64 = 0 then 1 else 0 := by
      unfold chunkFl; simp [hrem, hst0]
    have hstep := chunkStepW_step buf hb base n t isRoot st ht his
    rw [hbl, hfl] at hstep
    rw [← hstep]
    have hmul : st * 64 + 64 = (st + 1) * 64 := by omega
    have hsub : n - st * 64 - 64 = n - (st + 1) * 64 := by omega
    rw [hmul, hsub]
    exact chunkStepW_tail buf hb base n t isRoot ht his k (st + 1) (by omega)

theorem chunkFinalW_eq_chunkBytes (buf : List Nat) (hb : ∀ x ∈ buf, x < 256)
    (base n t isRoot : Nat) (ht : t < 65536) (his : isRoot ≤ 1) :
    words8Bytes (chunkFinalW buf base n t isRoot) =
      chunkBytes ivBytes buf base 0 n t isRoot := by
  rw [chunkBytes_eq_chunkW]
  have hnb : 1 ≤ chunkNBlocks n := by unfold chunkNBlocks; split <;> omega
  have h := chunkStepW_tail buf hb base n t isRoot ht his (chunkNBlocks n - 1) 0 (by omega)
  simp only [Nat.zero_mul, Nat.sub_zero] at h
  have h0 : words8Bytes (chunkStepW buf base n t isRoot 0) = ivBytes := by
    rw [ivBytes_eq_words8Bytes]; rfl
  rw [h0] at h
  exact h.symm

private theorem rdU32_cat64Bytes (l r : List Nat) (k : Nat) (hk : k < 16) :
    rdU32 (cat64Bytes l r) (4 * k) = if k < 8 then rdU32 l (4 * k) else rdU32 r (4 * (k - 8)) := by
  have hget : ∀ j, j < 64 → (cat64Bytes l r).getD j 0 = if j < 32 then l.getD j 0 else r.getD (j - 32) 0 := by
    intro j hj
    simp [cat64Bytes, cat64Byte, List.getD_eq_getElem?_getD, hj]
  unfold rdU32 rdU16
  rw [hget (4 * k) (by omega), hget (4 * k + 1) (by omega),
      hget (4 * k + 2) (by omega), hget (4 * k + 2 + 1) (by omega)]
  by_cases h8 : k < 8
  · simp only [h8, ↓reduceIte, show 4 * k < 32 by omega, show 4 * k + 1 < 32 by omega,
      show 4 * k + 2 < 32 by omega, show 4 * k + 2 + 1 < 32 by omega]
  · simp only [h8, ↓reduceIte, show ¬(4 * k < 32) by omega, show ¬(4 * k + 1 < 32) by omega,
      show ¬(4 * k + 2 < 32) by omega, show ¬(4 * k + 2 + 1 < 32) by omega,
      show 4 * k - 32 = 4 * (k - 8) by omega, show 4 * k + 1 - 32 = 4 * (k - 8) + 1 by omega,
      show 4 * k + 2 - 32 = 4 * (k - 8) + 2 by omega,
      show 4 * k + 2 + 1 - 32 = 4 * (k - 8) + 2 + 1 by omega]

private theorem cat64Bytes_lt_256 {l r : List Nat} (hl : ∀ x ∈ l, x < 256) (hr : ∀ x ∈ r, x < 256) :
    ∀ x ∈ cat64Bytes l r, x < 256 := by
  intro x hx
  simp only [cat64Bytes, List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  unfold cat64Byte
  split
  · rw [List.getD_eq_getElem?_getD]
    cases h : l[j]? with
    | none => decide
    | some v => exact hl v (List.mem_of_getElem? h)
  · rw [List.getD_eq_getElem?_getD]
    cases h : r[j - 32]? with
    | none => decide
    | some v => exact hr v (List.mem_of_getElem? h)

private theorem parent_compRaw_eq (l r : Nat → Nat) (fl : Nat)
    (hl : ∀ k, k < 8 → l k < 4294967296) (hr : ∀ k, k < 8 → r k < 4294967296)
    (hfl : fl < 4294967296) :
    words8Bytes (compRaw
      (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
      (ivWord 4) (ivWord 5) (ivWord 6) (ivWord 7)
      (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7)
      (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)
      0 64 fl) =
      compressBytes ivBytes (cat64Bytes (words8Bytes l) (words8Bytes r)) 0 64 fl := by
  rw [compressBytes_eq_compressW]
  have hiv : ∀ k, k < 8 → ivWord k = rdU32 ivBytes (4 * k) := fun k hk => by
    rw [ivBytes_eq_words8Bytes, rdU32_words8Bytes ivWord (fun i _ => ivWord_lt i) k hk]
  have hcatL : ∀ k, k < 8 → l k = rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) (4 * k) := by
    intro k hk
    rw [rdU32_cat64Bytes _ _ k (by omega)]
    simp only [hk, ↓reduceIte]
    rw [rdU32_words8Bytes l hl k hk]
  have hcatR : ∀ k, k < 8 → r k = rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) (4 * (k + 8)) := by
    intro k hk
    rw [rdU32_cat64Bytes _ _ (k + 8) (by omega)]
    simp only [show ¬(k + 8 < 8) by omega, ↓reduceIte, show k + 8 - 8 = k by omega]
    rw [rdU32_words8Bytes r hr k hk]
  have hfun : compRaw
      (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
      (ivWord 4) (ivWord 5) (ivWord 6) (ivWord 7)
      (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7)
      (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) 0 64 fl =
    compRaw
      (rdU32 ivBytes 0) (rdU32 ivBytes 4) (rdU32 ivBytes 8) (rdU32 ivBytes 12)
      (rdU32 ivBytes 16) (rdU32 ivBytes 20) (rdU32 ivBytes 24) (rdU32 ivBytes 28)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 0)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 4)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 8)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 12)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 16)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 20)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 24)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 28)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 32)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 36)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 40)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 44)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 48)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 52)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 56)
      (rdU32 (cat64Bytes (words8Bytes l) (words8Bytes r)) 60) 0 64 fl := by
    rw [hiv 0 (by decide), hiv 1 (by decide), hiv 2 (by decide), hiv 3 (by decide),
        hiv 4 (by decide), hiv 5 (by decide), hiv 6 (by decide), hiv 7 (by decide),
        hcatL 0 (by decide), hcatL 1 (by decide), hcatL 2 (by decide), hcatL 3 (by decide),
        hcatL 4 (by decide), hcatL 5 (by decide), hcatL 6 (by decide), hcatL 7 (by decide),
        hcatR 0 (by decide), hcatR 1 (by decide), hcatR 2 (by decide), hcatR 3 (by decide),
        hcatR 4 (by decide), hcatR 5 (by decide), hcatR 6 (by decide), hcatR 7 (by decide)]
  rw [hfun]
  exact compRaw_words8Bytes_eq_compressW ivBytes _ 0 64 fl
    (by rw [ivBytes_eq_words8Bytes]; exact words8Bytes_lt_256 _)
    (cat64Bytes_lt_256 (words8Bytes_lt_256 l) (words8Bytes_lt_256 r))
    (by decide) (by decide) hfl

theorem nodeW_eq_b3TreeNode (buf : List Nat) (hb : ∀ x ∈ buf, x < 256) (off n td : Nat) :
    words8Bytes (nodeW buf off n td) = b3TreeNode buf off n td := by
  unfold b3TreeNode
  by_cases h1 : n ≤ 1024
  · simp only [h1, ↓reduceDIte]
    have hfun : nodeW buf off n td = chunkFinalW buf off n (td % 65536) 0 := by
      funext i; unfold nodeW; simp [h1]
    rw [hfun]
    exact chunkFinalW_eq_chunkBytes buf hb off n (td % 65536) 0 (Nat.mod_lt _ (by decide)) (by decide)
  · by_cases h2 : td < 65536
    · simp only [h1, h2, ↓reduceDIte]
      have hfun : nodeW buf off n td = fun _ => 0 := by
        funext i; unfold nodeW; simp [h1, h2]
      rw [hfun]; decide
    · simp only [h1, h2, ↓reduceDIte]
      let sc := splitChunks n
      let ln := 1024 * sc
      let rn := n - ln
      let ltd := td - 65536
      let rtd := td - 65536 + sc
      have hfun : nodeW buf off n td = compRaw
          (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
          (ivWord 4) (ivWord 5) (ivWord 6) (ivWord 7)
          (nodeW buf off ln ltd 0) (nodeW buf off ln ltd 1)
          (nodeW buf off ln ltd 2) (nodeW buf off ln ltd 3)
          (nodeW buf off ln ltd 4) (nodeW buf off ln ltd 5)
          (nodeW buf off ln ltd 6) (nodeW buf off ln ltd 7)
          (nodeW buf (off + ln) rn rtd 0) (nodeW buf (off + ln) rn rtd 1)
          (nodeW buf (off + ln) rn rtd 2) (nodeW buf (off + ln) rn rtd 3)
          (nodeW buf (off + ln) rn rtd 4) (nodeW buf (off + ln) rn rtd 5)
          (nodeW buf (off + ln) rn rtd 6) (nodeW buf (off + ln) rn rtd 7) 0 64 4 := by
        funext i; rw [nodeW]; simp only [h1, h2, ↓reduceDIte]; rfl
      rw [hfun,
        parent_compRaw_eq (nodeW buf off ln ltd) (nodeW buf (off + ln) rn rtd) 4
          (fun k _ => nodeW_lt ..) (fun k _ => nodeW_lt ..) (by decide)]
      have hl := nodeW_eq_b3TreeNode buf hb off ln ltd
      have hr := nodeW_eq_b3TreeNode buf hb (off + ln) rn rtd
      rw [hl, hr]
termination_by td
decreasing_by
  · omega
  · have := splitChunks_le_512 n; omega

theorem rootW_eq_b3TreeRoot (buf : List Nat) (hb : ∀ x ∈ buf, x < 256) (off n : Nat) :
    words8Bytes (rootW buf off n) = b3TreeRoot buf off n := by
  unfold b3TreeRoot
  by_cases h1 : n ≤ 1024
  · simp only [h1, ↓reduceIte]
    have hfun : rootW buf off n = chunkFinalW buf off n 0 1 := by
      funext i; unfold rootW; simp [h1]
    rw [hfun]
    exact chunkFinalW_eq_chunkBytes buf hb off n 0 1 (by decide) (by decide)
  · simp only [h1, ↓reduceIte]
    let sc := splitChunks n
    let ln := 1024 * sc
    let rn := n - ln
    have hfun : rootW buf off n = compRaw
        (ivWord 0) (ivWord 1) (ivWord 2) (ivWord 3)
        (ivWord 4) (ivWord 5) (ivWord 6) (ivWord 7)
        (nodeW buf off ln 589824 0) (nodeW buf off ln 589824 1)
        (nodeW buf off ln 589824 2) (nodeW buf off ln 589824 3)
        (nodeW buf off ln 589824 4) (nodeW buf off ln 589824 5)
        (nodeW buf off ln 589824 6) (nodeW buf off ln 589824 7)
        (nodeW buf (off + ln) rn (589824 + sc) 0) (nodeW buf (off + ln) rn (589824 + sc) 1)
        (nodeW buf (off + ln) rn (589824 + sc) 2) (nodeW buf (off + ln) rn (589824 + sc) 3)
        (nodeW buf (off + ln) rn (589824 + sc) 4) (nodeW buf (off + ln) rn (589824 + sc) 5)
        (nodeW buf (off + ln) rn (589824 + sc) 6) (nodeW buf (off + ln) rn (589824 + sc) 7) 0 64 12 := by
      funext i; unfold rootW; simp [h1, sc, ln, rn]
    rw [hfun,
      parent_compRaw_eq (nodeW buf off ln 589824) (nodeW buf (off + ln) rn (589824 + sc)) 12
        (fun k _ => nodeW_lt ..) (fun k _ => nodeW_lt ..) (by decide),
      nodeW_eq_b3TreeNode buf hb off ln 589824,
      nodeW_eq_b3TreeNode buf hb (off + ln) rn (589824 + sc)]

theorem rd64Le_eq_rdU64 (hdr : List Nat) (o : Nat) :
    rd64Le hdr o = GateElf.rdU64 hdr o := by
  unfold rd64Le rd32Le GateElf.rdU64 GateElf.rdU32 GateElf.rdU16
  rw [show o + 2 + 1 = o + 3 by omega,
      show o + 4 + 2 + 1 = o + 4 + 3 by omega]
  omega

/-- Main mathematical soundness theorem for `b3_hdr.ode`:
    for any byte-bounded `elf` and 24-byte `elf_gate` descriptor `hdr` whose
    `.ode.acc` slice `[rdU64 hdr 8 .. rdU64 hdr 8 + rdU64 hdr 16)` lies within `elf`
    and has length at most `1048576` bytes, `b3HdrBytes elf hdr` equals
    `GateBlake3.blake3_256` of that slice. -/
theorem b3HdrBytes_eq_blake3 (elf hdr : List Nat)
    (helf : ∀ x ∈ elf, x < 256)
    (hlen : GateElf.rdU64 hdr 8 + GateElf.rdU64 hdr 16 ≤ elf.length)
    (hmax : GateElf.rdU64 hdr 16 ≤ 1048576) :
    b3HdrBytes elf hdr =
      blake3_256 ((elf.drop (GateElf.rdU64 hdr 8)).take (GateElf.rdU64 hdr 16)) := by
  have hoff : rd64Le hdr 8 = GateElf.rdU64 hdr 8 := rd64Le_eq_rdU64 hdr 8
  have hsz : rd64Le hdr 16 = GateElf.rdU64 hdr 16 := rd64Le_eq_rdU64 hdr 16
  have hfun : b3HdrW elf hdr = rootW elf (GateElf.rdU64 hdr 8) (GateElf.rdU64 hdr 16) := by
    funext i
    unfold b3HdrW
    dsimp only
    rw [hoff, hsz]
    split
    · rfl
    · omega
  unfold b3HdrBytes
  rw [hfun, rootW_eq_b3TreeRoot elf helf, b3TreeRoot_eq_blake3 elf _ _ hlen hmax]

end GateB3Hdr
