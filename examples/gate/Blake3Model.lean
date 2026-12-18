/-!
Independent pure-Lean 4 model of multi-chunk Merkle-tree BLAKE3-256
(`GateBlake3.blake3_256`) and exact computable mirrors of the 40 canonical
contract definitions (`f0 .. f39`) of `b3_slice.ode`
(`4mnmvxteiy2neocnga5tor366bido5x2k4brifgfz566wyscqjkq`).

Key theorems:
- `vector_blake3_empty`, `vector_blake3_abc`, `vector_blake3_seq65`:
  official BLAKE3-256 test vectors checked inside the Lean 4 kernel (`rfl`),
  covering empty input, single-block input, and multi-block chunking.
- `b3SliceDigest_eq_blake3`: for any buffer `buf`, offset `off`, and length `n`
  with `off + n ≤ buf.length` and `n ≤ 1048576` (up to 1 MiB = 1,024 chunks),
  `b3SliceDigest buf off n = blake3_256 ((buf.drop off).take n)`.
-/
namespace GateBlake3

/-! ## Word & byte primitives -/

def rdU16 (b : List Nat) (off : Nat) : Nat :=
  b.getD off 0 + 256 * b.getD (off + 1) 0

def rdU32 (b : List Nat) (off : Nat) : Nat :=
  rdU16 b off + 65536 * rdU16 b (off + 2)

def byteOfU32 (w j : Nat) : Nat :=
  if j = 0 then (w % 256) % 256
  else if j = 1 then ((w / 256) % 256) % 256
  else if j = 2 then ((w / 65536) % 256) % 256
  else ((w / 16777216) % 256) % 256

def add32 (a b : Nat) : Nat := (a + b) % 4294967296
def rotr16 (x : Nat) : Nat := x / 65536 + (x % 65536) * 65536
def rotr12 (x : Nat) : Nat := x / 4096 + (x % 4096) * 1048576
def rotr8 (x : Nat) : Nat := x / 256 + (x % 256) * 16777216
def rotr7 (x : Nat) : Nat := x / 128 + (x % 128) * 33554432

def gWord (a b c d mx my which : Nat) : Nat :=
  let a1 := add32 (add32 a b) mx
  let d1 := rotr16 (d ^^^ a1)
  let c1 := add32 c d1
  let b1 := rotr12 (b ^^^ c1)
  let a2 := add32 (add32 a1 b1) my
  let d2 := rotr8 (d1 ^^^ a2)
  let c2 := add32 c1 d2
  let b2 := rotr7 (b1 ^^^ c2)
  if which = 0 then a2 else if which = 1 then b2 else if which = 2 then c2 else d2

def colWord (st msg : List Nat) (col which : Nat) : Nat :=
  gWord
    (rdU32 st (4 * col))
    (rdU32 st (4 * (col + 4)))
    (rdU32 st (4 * (col + 8)))
    (rdU32 st (4 * (col + 12)))
    (rdU32 msg (8 * col))
    (rdU32 msg (8 * col + 4))
    which

def colByte (st msg : List Nat) (j : Nat) : Nat :=
  byteOfU32 (colWord st msg ((j / 4) % 4) ((j / 4) / 4)) (j % 4)

def colBytes (st msg : List Nat) : List Nat :=
  (List.range 64).map fun j => colByte st msg j

def diagWord (st msg : List Nat) (idx : Nat) : Nat :=
  let row := idx / 4
  let col := idx % 4
  let d := (col + 4 - row) % 4
  gWord
    (rdU32 st (4 * d))
    (rdU32 st (4 * (4 + (d + 1) % 4)))
    (rdU32 st (4 * (8 + (d + 2) % 4)))
    (rdU32 st (4 * (12 + (d + 3) % 4)))
    (rdU32 msg (32 + 8 * d))
    (rdU32 msg (32 + 8 * d + 4))
    row

def diagByte (st msg : List Nat) (j : Nat) : Nat :=
  byteOfU32 (diagWord st msg (j / 4)) (j % 4)

def diagBytes (st msg : List Nat) : List Nat :=
  (List.range 64).map fun j => diagByte st msg j

def roundBytes (st msg : List Nat) : List Nat :=
  diagBytes (colBytes st msg) msg

def permIdx (k : Nat) : Nat :=
  if k = 0 then 2 else if k = 1 then 6 else if k = 2 then 3 else if k = 3 then 10
  else if k = 4 then 7 else if k = 5 then 0 else if k = 6 then 4 else if k = 7 then 13
  else if k = 8 then 1 else if k = 9 then 11 else if k = 10 then 12 else if k = 11 then 5
  else if k = 12 then 9 else if k = 13 then 14 else if k = 14 then 15 else 8

def permByte (msg : List Nat) (j : Nat) : Nat :=
  msg.getD (4 * permIdx (j / 4) + j % 4) 0

def permBytes (msg : List Nat) : List Nat :=
  (List.range 64).map fun j => permByte msg j

def ivWord (k : Nat) : Nat :=
  if k = 0 then 1779033703 else if k = 1 then 3144134277
  else if k = 2 then 1013904242 else if k = 3 then 2773480762
  else if k = 4 then 1359893119 else if k = 5 then 2600822924
  else if k = 6 then 528734635 else 1541459225

def initStWord (cv : List Nat) (t blen fl k : Nat) : Nat :=
  if k < 8 then rdU32 cv (4 * k)
  else if k < 12 then ivWord (k - 8)
  else if k = 12 then t % 4294967296
  else if k = 13 then (t / 4294967296) % 4294967296
  else if k = 14 then blen % 4294967296
  else fl % 4294967296

def initStByte (cv : List Nat) (t blen fl j : Nat) : Nat :=
  byteOfU32 (initStWord cv t blen fl (j / 4)) (j % 4)

def initStBytes (cv : List Nat) (t blen fl : Nat) : List Nat :=
  (List.range 64).map fun j => initStByte cv t blen fl j

def rounds7 (st msg : List Nat) : List Nat :=
  let s1 := roundBytes st msg
  let m1 := permBytes msg
  let s2 := roundBytes s1 m1
  let m2 := permBytes m1
  let s3 := roundBytes s2 m2
  let m3 := permBytes m2
  let s4 := roundBytes s3 m3
  let m4 := permBytes m3
  let s5 := roundBytes s4 m4
  let m5 := permBytes m4
  let s6 := roundBytes s5 m5
  let m6 := permBytes m5
  roundBytes s6 m6

def xorOutByte (st : List Nat) (j : Nat) : Nat :=
  (st.getD j 0 ^^^ st.getD (j + 32) 0) % 256

def xorOutBytes (st : List Nat) : List Nat :=
  (List.range 32).map fun j => xorOutByte st j

def compressBytes (cv msg : List Nat) (t blen fl : Nat) : List Nat :=
  xorOutBytes (rounds7 (initStBytes cv t blen fl) msg)

def ivByte (j : Nat) : Nat :=
  byteOfU32 (ivWord (j / 4)) (j % 4)

def ivBytes : List Nat :=
  (List.range 32).map fun j => ivByte j

def zero32Byte (_j : Nat) : Nat := 0

def zero32Bytes : List Nat :=
  (List.range 32).map fun j => zero32Byte j

def cat64Byte (l r : List Nat) (j : Nat) : Nat :=
  if j < 32 then l.getD j 0 else r.getD (j - 32) 0

def cat64Bytes (l r : List Nat) : List Nat :=
  (List.range 64).map fun j => cat64Byte l r j

def sliceByte (buf : List Nat) (off rem i : Nat) : Nat :=
  if i < rem then buf.getD (off + i) 0 else 0

def block64 (buf : List Nat) (off rem : Nat) : List Nat :=
  (List.range 64).map fun i => sliceByte buf off rem i

def chunkBytes (cv buf : List Nat) (base off rem t isRoot : Nat) : List Nat :=
  if h : rem ≤ 64 then
    let fl := (if off = 0 then 1 else 0) + 2 + (if isRoot = 1 then 8 else 0)
    compressBytes cv (block64 buf (base + off) rem) t rem fl
  else
    let fl := if off = 0 then 1 else 0
    let nxt := compressBytes cv (block64 buf (base + off) rem) t 64 fl
    chunkBytes nxt buf base (off + 64) (rem - 64) t isRoot
termination_by rem

def splitChunks (n : Nat) : Nat :=
  if n > 524288 then 512
  else if n > 262144 then 256
  else if n > 131072 then 128
  else if n > 65536 then 64
  else if n > 32768 then 32
  else if n > 16384 then 16
  else if n > 8192 then 8
  else if n > 4096 then 4
  else if n > 2048 then 2
  else 1

theorem colBytes_length (st msg : List Nat) : (colBytes st msg).length = 64 := by simp [colBytes]
theorem diagBytes_length (st msg : List Nat) : (diagBytes st msg).length = 64 := by simp [diagBytes]
theorem roundBytes_length (st msg : List Nat) : (roundBytes st msg).length = 64 := by simp [roundBytes, diagBytes]
theorem permBytes_length (msg : List Nat) : (permBytes msg).length = 64 := by simp [permBytes]
theorem initStBytes_length (cv : List Nat) (t blen fl : Nat) : (initStBytes cv t blen fl).length = 64 := by simp [initStBytes]
theorem rounds7_length (st msg : List Nat) : (rounds7 st msg).length = 64 := by simp [rounds7, roundBytes_length]
theorem xorOutBytes_length (st : List Nat) : (xorOutBytes st).length = 32 := by simp [xorOutBytes]
theorem compressBytes_length (cv msg : List Nat) (t blen fl : Nat) : (compressBytes cv msg t blen fl).length = 32 := by
  simp [compressBytes, xorOutBytes_length]
theorem ivBytes_length : ivBytes.length = 32 := by simp [ivBytes]
theorem zero32Bytes_length : zero32Bytes.length = 32 := by simp [zero32Bytes]
theorem cat64Bytes_length (l r : List Nat) : (cat64Bytes l r).length = 64 := by simp [cat64Bytes]
theorem block64_length (buf : List Nat) (off rem : Nat) : (block64 buf off rem).length = 64 := by simp [block64]

/-! ## Depth-free official BLAKE3-256 Merkle tree specification -/

/-- Greatest power of two strictly less than `n` (for `n > 1024`, computed by doubling from `1024`). -/
def leftSplitGo (p n : Nat) : Nat :=
  if h : 0 < p ∧ 2 * p < n then leftSplitGo (2 * p) n else p
termination_by n - p
decreasing_by omega

/-- Official BLAKE3 split point: for any message of length `n > 1024`, the greatest
    power-of-two chunk multiple strictly less than `n`. -/
def blake3Split (n : Nat) : Nat := leftSplitGo 1024 n

private theorem leftSplitGo_ge (p n : Nat) : p ≤ leftSplitGo p n := by
  unfold leftSplitGo
  split
  · rename_i hlt
    have ih := leftSplitGo_ge (2 * p) n
    omega
  · exact Nat.le_refl p
termination_by n - p
decreasing_by omega

private theorem leftSplitGo_lt (p n : Nat) (hp : 0 < p) (h : p < n) : leftSplitGo p n < n := by
  unfold leftSplitGo
  split
  · rename_i hlt
    exact leftSplitGo_lt (2 * p) n (by omega) hlt.2
  · exact h
termination_by n - p
decreasing_by omega

private theorem leftSplitGo_le_mul (p n : Nat) (hp : 0 < p) (_h : p < n) :
    n ≤ 2 * leftSplitGo p n := by
  unfold leftSplitGo
  split
  · rename_i hlt
    exact leftSplitGo_le_mul (2 * p) n (by omega) hlt.2
  · rename_i hnot
    omega
termination_by n - p
decreasing_by omega

theorem blake3Split_bounds (n : Nat) (hn : 1024 < n) :
    1024 ≤ blake3Split n ∧ blake3Split n < n ∧ n ≤ 2 * blake3Split n := by
  exact ⟨leftSplitGo_ge 1024 n, leftSplitGo_lt 1024 n (by decide) hn,
    leftSplitGo_le_mul 1024 n (by decide) hn⟩

/-! ## Textbook 16-word BLAKE3 compression (`compressW`) & equivalence to `compressBytes` -/

/-- Textbook 16-word BLAKE3 internal state / message block (32-bit words). -/
structure W16 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
deriving DecidableEq

def W16.Valid (w : W16) : Prop :=
  w.v0 < 4294967296 ∧ w.v1 < 4294967296 ∧ w.v2 < 4294967296 ∧ w.v3 < 4294967296 ∧
  w.v4 < 4294967296 ∧ w.v5 < 4294967296 ∧ w.v6 < 4294967296 ∧ w.v7 < 4294967296 ∧
  w.v8 < 4294967296 ∧ w.v9 < 4294967296 ∧ w.v10 < 4294967296 ∧ w.v11 < 4294967296 ∧
  w.v12 < 4294967296 ∧ w.v13 < 4294967296 ∧ w.v14 < 4294967296 ∧ w.v15 < 4294967296

def gQuad (a b c d mx my : Nat) : Nat × Nat × Nat × Nat :=
  let a1 := add32 (add32 a b) mx
  let d1 := rotr16 (d ^^^ a1)
  let c1 := add32 c d1
  let b1 := rotr12 (b ^^^ c1)
  let a2 := add32 (add32 a1 b1) my
  let d2 := rotr8 (d1 ^^^ a2)
  let c2 := add32 c1 d2
  let b2 := rotr7 (b1 ^^^ c2)
  (a2, b2, c2, d2)

def colWOf : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) →
    (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) → W16
  | (c0, c4, c8, c12), (c1, c5, c9, c13), (c2, c6, c10, c14), (c3, c7, c11, c15) =>
    ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩

def diagWOf : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) →
    (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) → W16
  | (d0, d5, d10, d15), (d1, d6, d11, d12), (d2, d7, d8, d13), (d3, d4, d9, d14) =>
    ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩

def colW : W16 → W16 → W16
  | ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩,
    ⟨m0, m1, m2, m3, m4, m5, m6, m7, _, _, _, _, _, _, _, _⟩ =>
    colWOf (gQuad v0 v4 v8  v12 m0 m1)
           (gQuad v1 v5 v9  v13 m2 m3)
           (gQuad v2 v6 v10 v14 m4 m5)
           (gQuad v3 v7 v11 v15 m6 m7)

def diagW : W16 → W16 → W16
  | ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩,
    ⟨_, _, _, _, _, _, _, _, m8, m9, m10, m11, m12, m13, m14, m15⟩ =>
    diagWOf (gQuad v0 v5 v10 v15 m8  m9)
            (gQuad v1 v6 v11 v12 m10 m11)
            (gQuad v2 v7 v8  v13 m12 m13)
            (gQuad v3 v4 v9  v14 m14 m15)

def roundW (s m : W16) : W16 := diagW (colW s m) m

def permW : W16 → W16
  | ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ =>
    ⟨m2, m6, m3, m10, m7, m0, m4, m13, m1, m11, m12, m5, m9, m14, m15, m8⟩

def rounds7W (s m : W16) : W16 :=
  let rec go : Nat → W16 → W16 → W16
    | 0, s, _ => s
    | k + 1, s, m => go k (roundW s m) (permW m)
  go 7 s m

def w16OfBytes (b : List Nat) : W16 :=
  ⟨rdU32 b 0,  rdU32 b 4,  rdU32 b 8,  rdU32 b 12,
   rdU32 b 16, rdU32 b 20, rdU32 b 24, rdU32 b 28,
   rdU32 b 32, rdU32 b 36, rdU32 b 40, rdU32 b 44,
   rdU32 b 48, rdU32 b 52, rdU32 b 56, rdU32 b 60⟩

def initW (cv : List Nat) (t blen fl : Nat) : W16 :=
  ⟨rdU32 cv 0 % 4294967296,  rdU32 cv 4 % 4294967296,
   rdU32 cv 8 % 4294967296,  rdU32 cv 12 % 4294967296,
   rdU32 cv 16 % 4294967296, rdU32 cv 20 % 4294967296,
   rdU32 cv 24 % 4294967296, rdU32 cv 28 % 4294967296,
   ivWord 0, ivWord 1, ivWord 2, ivWord 3,
   t % 4294967296, (t / 4294967296) % 4294967296,
   blen % 4294967296, fl % 4294967296⟩

def u32Bytes (w : Nat) : List Nat :=
  [byteOfU32 w 0, byteOfU32 w 1, byteOfU32 w 2, byteOfU32 w 3]

def W16.word (s : W16) : Nat → Nat
  | 0 => s.v0  | 1 => s.v1  | 2 => s.v2  | 3 => s.v3
  | 4 => s.v4  | 5 => s.v5  | 6 => s.v6  | 7 => s.v7
  | 8 => s.v8  | 9 => s.v9  | 10 => s.v10 | 11 => s.v11
  | 12 => s.v12 | 13 => s.v13 | 14 => s.v14 | _ => s.v15

def bytesOfW16 (s : W16) : List Nat :=
  (List.range 64).map fun j => byteOfU32 (s.word (j / 4)) (j % 4)

def xorOutW : W16 → List Nat
  | ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ =>
    u32Bytes (v0 ^^^ v8) ++ u32Bytes (v1 ^^^ v9) ++
    u32Bytes (v2 ^^^ v10) ++ u32Bytes (v3 ^^^ v11) ++
    u32Bytes (v4 ^^^ v12) ++ u32Bytes (v5 ^^^ v13) ++
    u32Bytes (v6 ^^^ v14) ++ u32Bytes (v7 ^^^ v15)

/-- Textbook 16-word BLAKE3 compression returning 32 chaining-value bytes. -/
def compressW (cv msg : List Nat) (t blen fl : Nat) : List Nat :=
  xorOutW (rounds7W (initW cv t blen fl) (w16OfBytes msg))

private theorem byteOfU32_mod (w j : Nat) :
    byteOfU32 (w % 4294967296) j = byteOfU32 w j := by
  unfold byteOfU32
  split
  · omega
  split
  · omega
  split
  · omega
  · omega

private theorem rdU32_u32Bytes (w : Nat) (hw : w < 4294967296) :
    (byteOfU32 w 0 + 256 * byteOfU32 w 1) + 65536 * (byteOfU32 w 2 + 256 * byteOfU32 w 3) = w := by
  simp only [byteOfU32, ↓reduceIte, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide,
    show ¬(2 = 1) by decide, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide,
    show ¬(3 = 2) by decide]
  omega

private theorem gQuad_valid {a b c d mx my : Nat}
    (hb : b < 4294967296) (hd : d < 4294967296) :
    let q := gQuad a b c d mx my
    q.1 < 4294967296 ∧ q.2.1 < 4294967296 ∧ q.2.2.1 < 4294967296 ∧ q.2.2.2 < 4294967296 := by
  dsimp only [gQuad]
  have ha1 : add32 (add32 a b) mx < 4294967296 := by unfold add32; omega
  have hda1 : d ^^^ add32 (add32 a b) mx < 4294967296 :=
    Nat.xor_lt_two_pow (n := 32) hd ha1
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

private theorem colW_valid {s m : W16} (hs : s.Valid) : (colW s m).Valid := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases m with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  rcases hs with ⟨_, _, _, _, h4, h5, h6, h7, _, _, _, _, h12, h13, h14, h15⟩
  have q0 := gQuad_valid (a := v0) (c := v8)  (mx := m0) (my := m1) h4 h12
  have q1 := gQuad_valid (a := v1) (c := v9)  (mx := m2) (my := m3) h5 h13
  have q2 := gQuad_valid (a := v2) (c := v10) (mx := m4) (my := m5) h6 h14
  have q3 := gQuad_valid (a := v3) (c := v11) (mx := m6) (my := m7) h7 h15
  unfold colW colWOf W16.Valid
  exact ⟨q0.1, q1.1, q2.1, q3.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1,
         q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2⟩

private theorem diagW_valid {s m : W16} (hs : s.Valid) : (diagW s m).Valid := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases m with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
  rcases hs with ⟨_, _, _, _, h4, h5, h6, h7, _, _, _, _, h12, h13, h14, h15⟩
  have q0 := gQuad_valid (a := v0) (c := v10) (mx := m8)  (my := m9)  h5 h15
  have q1 := gQuad_valid (a := v1) (c := v11) (mx := m10) (my := m11) h6 h12
  have q2 := gQuad_valid (a := v2) (c := v8)  (mx := m12) (my := m13) h7 h13
  have q3 := gQuad_valid (a := v3) (c := v9)  (mx := m14) (my := m15) h4 h14
  unfold diagW diagWOf W16.Valid
  exact ⟨q0.1, q1.1, q2.1, q3.1, q3.2.1, q0.2.1, q1.2.1, q2.2.1,
         q2.2.2.1, q3.2.2.1, q0.2.2.1, q1.2.2.1, q1.2.2.2, q2.2.2.2, q3.2.2.2, q0.2.2.2⟩

private theorem roundW_valid {s m : W16} (hs : s.Valid) : (roundW s m).Valid :=
  diagW_valid (colW_valid hs)

private theorem initW_valid (cv : List Nat) (t blen fl : Nat) : (initW cv t blen fl).Valid := by
  simp only [initW, W16.Valid, ivWord, ↓reduceIte,
    show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
    show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem bytesOfW16_length (s : W16) : (bytesOfW16 s).length = 64 := by
  simp [bytesOfW16]

private theorem xorOutW_length (s : W16) : (xorOutW s).length = 32 := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  simp [xorOutW, u32Bytes]

private theorem getD_bytesOfW16 (s : W16) (j : Nat) (hj : j < 64) :
    (bytesOfW16 s).getD j 0 = byteOfU32 (s.word (j / 4)) (j % 4) := by
  simp [bytesOfW16, List.getD_eq_getElem?_getD, hj]

private theorem getElem_bytesOfW16 (s : W16) (j : Nat) (hj : j < (bytesOfW16 s).length) :
    (bytesOfW16 s)[j] = byteOfU32 (s.word (j / 4)) (j % 4) := by
  simp [bytesOfW16]

private theorem word_valid (s : W16) (hs : s.Valid) : ∀ k, k < 16 → s.word k < 4294967296 := by
  intro k hk
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | _ + 16, hk => omega

private theorem rdU32_bytesOfW16 (s : W16) (hs : s.Valid) (k : Nat) (hk : k < 16) :
    rdU32 (bytesOfW16 s) (4 * k) = s.word k := by
  unfold rdU32 rdU16
  rw [getD_bytesOfW16 s (4 * k) (by omega),
      getD_bytesOfW16 s (4 * k + 1) (by omega),
      getD_bytesOfW16 s (4 * k + 2) (by omega),
      getD_bytesOfW16 s (4 * k + 2 + 1) (by omega)]
  have h0 : 4 * k / 4 = k := by omega
  have h1 : (4 * k + 1) / 4 = k := by omega
  have h2 : (4 * k + 2) / 4 = k := by omega
  have h3 : (4 * k + 2 + 1) / 4 = k := by omega
  have m0 : 4 * k % 4 = 0 := by omega
  have m1 : (4 * k + 1) % 4 = 1 := by omega
  have m2 : (4 * k + 2) % 4 = 2 := by omega
  have m3 : (4 * k + 2 + 1) % 4 = 3 := by omega
  rw [h0, h1, h2, h3, m0, m1, m2, m3]
  exact rdU32_u32Bytes (s.word k) (word_valid s hs k hk)

private theorem initStBytes_eq_bytesOfW16 (cv : List Nat) (t blen fl : Nat) :
    initStBytes cv t blen fl = bytesOfW16 (initW cv t blen fl) := by
  apply List.ext_getElem
  · rw [initStBytes_length, bytesOfW16_length]
  · intro j hj1 _
    rw [getElem_bytesOfW16]
    simp only [initStBytes, List.getElem_map, List.getElem_range, initStByte]
    have hq : j / 4 < 16 := by rw [initStBytes_length] at hj1; omega
    match j / 4, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp only [initStWord, initW, W16.word, byteOfU32_mod]; rfl
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | _ + 16, hq => omega

private theorem getD_permBytes (msg : List Nat) (j : Nat) (hj : j < 64) :
    (permBytes msg).getD j 0 = msg.getD (4 * permIdx (j / 4) + j % 4) 0 := by
  simp [permBytes, permByte, List.getD_eq_getElem?_getD, hj]

private theorem rdU32_permBytes (msg : List Nat) (k : Nat) (hk : k < 16) :
    rdU32 (permBytes msg) (4 * k) = rdU32 msg (4 * permIdx k) := by
  unfold rdU32 rdU16
  rw [getD_permBytes msg (4 * k) (by omega),
      getD_permBytes msg (4 * k + 1) (by omega),
      getD_permBytes msg (4 * k + 2) (by omega),
      getD_permBytes msg (4 * k + 2 + 1) (by omega)]
  have h0 : 4 * k / 4 = k := by omega
  have h1 : (4 * k + 1) / 4 = k := by omega
  have h2 : (4 * k + 2) / 4 = k := by omega
  have h3 : (4 * k + 2 + 1) / 4 = k := by omega
  have m0 : 4 * k % 4 = 0 := by omega
  have m1 : (4 * k + 1) % 4 = 1 := by omega
  have m2 : (4 * k + 2) % 4 = 2 := by omega
  have m3 : (4 * k + 2 + 1) % 4 = 3 := by omega
  rw [h0, h1, h2, h3, m0, m1, m2, m3]
  simp [Nat.add_assoc]

private theorem w16OfBytes_permBytes (msg : List Nat) :
    w16OfBytes (permBytes msg) = permW (w16OfBytes msg) := by
  unfold w16OfBytes permW
  simp only [
    show rdU32 (permBytes msg) 0  = rdU32 msg 8  by simpa [permIdx] using rdU32_permBytes msg 0  (by decide),
    show rdU32 (permBytes msg) 4  = rdU32 msg 24 by simpa [permIdx] using rdU32_permBytes msg 1  (by decide),
    show rdU32 (permBytes msg) 8  = rdU32 msg 12 by simpa [permIdx] using rdU32_permBytes msg 2  (by decide),
    show rdU32 (permBytes msg) 12 = rdU32 msg 40 by simpa [permIdx] using rdU32_permBytes msg 3  (by decide),
    show rdU32 (permBytes msg) 16 = rdU32 msg 28 by simpa [permIdx] using rdU32_permBytes msg 4  (by decide),
    show rdU32 (permBytes msg) 20 = rdU32 msg 0  by simpa [permIdx] using rdU32_permBytes msg 5  (by decide),
    show rdU32 (permBytes msg) 24 = rdU32 msg 16 by simpa [permIdx] using rdU32_permBytes msg 6  (by decide),
    show rdU32 (permBytes msg) 28 = rdU32 msg 52 by simpa [permIdx] using rdU32_permBytes msg 7  (by decide),
    show rdU32 (permBytes msg) 32 = rdU32 msg 4  by simpa [permIdx] using rdU32_permBytes msg 8  (by decide),
    show rdU32 (permBytes msg) 36 = rdU32 msg 44 by simpa [permIdx] using rdU32_permBytes msg 9  (by decide),
    show rdU32 (permBytes msg) 40 = rdU32 msg 48 by simpa [permIdx] using rdU32_permBytes msg 10 (by decide),
    show rdU32 (permBytes msg) 44 = rdU32 msg 20 by simpa [permIdx] using rdU32_permBytes msg 11 (by decide),
    show rdU32 (permBytes msg) 48 = rdU32 msg 36 by simpa [permIdx] using rdU32_permBytes msg 12 (by decide),
    show rdU32 (permBytes msg) 52 = rdU32 msg 56 by simpa [permIdx] using rdU32_permBytes msg 13 (by decide),
    show rdU32 (permBytes msg) 56 = rdU32 msg 60 by simpa [permIdx] using rdU32_permBytes msg 14 (by decide),
    show rdU32 (permBytes msg) 60 = rdU32 msg 32 by simpa [permIdx] using rdU32_permBytes msg 15 (by decide)]

private def pick4 {α : Type} (a b c d : α) (k : Nat) : α :=
  if k = 0 then a else if k = 1 then b else if k = 2 then c else d

private def proj4 (q : Nat × Nat × Nat × Nat) (k : Nat) : Nat :=
  pick4 q.1 q.2.1 q.2.2.1 q.2.2.2 k

private theorem gWord_eq_proj4 (a b c d mx my row : Nat) :
    gWord a b c d mx my row = proj4 (gQuad a b c d mx my) row := rfl

private theorem colWOf_word_eq (q0 q1 q2 q3 : Nat × Nat × Nat × Nat) (q : Nat) (hq : q < 16) :
    (colWOf q0 q1 q2 q3).word q = proj4 (pick4 q0 q1 q2 q3 (q % 4)) (q / 4) := by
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

private theorem diagWOf_word_eq (q0 q1 q2 q3 : Nat × Nat × Nat × Nat) (q : Nat) (hq : q < 16) :
    (diagWOf q0 q1 q2 q3).word q =
      proj4 (pick4 q0 q1 q2 q3 ((q % 4 + 4 - q / 4) % 4)) (q / 4) := by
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

private theorem colBytes_eq_bytesOfW16 (s : W16) (hs : s.Valid) (msg : List Nat) :
    colBytes (bytesOfW16 s) msg = bytesOfW16 (colW s (w16OfBytes msg)) := by
  apply List.ext_getElem
  · rw [colBytes_length, bytesOfW16_length]
  · intro j hj1 _
    rw [getElem_bytesOfW16]
    simp only [colBytes, List.getElem_map, List.getElem_range, colByte, colWord]
    have hq : j / 4 < 16 := by rw [colBytes_length] at hj1; omega
    generalize j / 4 = q at hq ⊢
    have hc : q % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [rdU32_bytesOfW16 s hs (q % 4) (by omega),
        rdU32_bytesOfW16 s hs (q % 4 + 4) (by omega),
        rdU32_bytesOfW16 s hs (q % 4 + 8) (by omega),
        rdU32_bytesOfW16 s hs (q % 4 + 12) (by omega)]
    congr 1
    rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
    unfold colW w16OfBytes
    rw [colWOf_word_eq _ _ _ _ q hq, gWord_eq_proj4]
    congr 1
    generalize q % 4 = c at hc ⊢
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, hc => omega

private theorem diagBytes_eq_bytesOfW16 (s : W16) (hs : s.Valid) (msg : List Nat) :
    diagBytes (bytesOfW16 s) msg = bytesOfW16 (diagW s (w16OfBytes msg)) := by
  apply List.ext_getElem
  · rw [diagBytes_length, bytesOfW16_length]
  · intro j hj1 _
    rw [getElem_bytesOfW16]
    simp only [diagBytes, List.getElem_map, List.getElem_range, diagByte, diagWord]
    have hq : j / 4 < 16 := by rw [diagBytes_length] at hj1; omega
    generalize j / 4 = q at hq ⊢
    have hd : (q % 4 + 4 - q / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [rdU32_bytesOfW16 s hs ((q % 4 + 4 - q / 4) % 4) (by omega),
        rdU32_bytesOfW16 s hs (4 + ((q % 4 + 4 - q / 4) % 4 + 1) % 4) (by omega),
        rdU32_bytesOfW16 s hs (8 + ((q % 4 + 4 - q / 4) % 4 + 2) % 4) (by omega),
        rdU32_bytesOfW16 s hs (12 + ((q % 4 + 4 - q / 4) % 4 + 3) % 4) (by omega)]
    congr 1
    rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
    unfold diagW w16OfBytes
    rw [diagWOf_word_eq _ _ _ _ q hq, gWord_eq_proj4]
    congr 1
    generalize (q % 4 + 4 - q / 4) % 4 = d at hd ⊢
    match d, hd with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, hd => omega

private theorem roundBytes_eq_bytesOfW16 (s : W16) (hs : s.Valid) (msg : List Nat) :
    roundBytes (bytesOfW16 s) msg = bytesOfW16 (roundW s (w16OfBytes msg)) := by
  unfold roundBytes roundW
  rw [colBytes_eq_bytesOfW16 s hs msg, diagBytes_eq_bytesOfW16 _ (colW_valid hs) msg]

private theorem byte_xor_eq (x y k : Nat) :
    (((x / 2 ^ k % 256) % 256) ^^^ ((y / 2 ^ k % 256) % 256)) % 256 =
    (((x ^^^ y) / 2 ^ k) % 256) % 256 := by
  simp only [Nat.mod_mod]
  change ((x / 2 ^ k % 2 ^ 8) ^^^ (y / 2 ^ k % 2 ^ 8)) % 2 ^ 8 = ((x ^^^ y) / 2 ^ k) % 2 ^ 8
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_div_two_pow]
  cases decide (i < 8) <;> simp

private theorem byteOfU32_xor (x y j : Nat) :
    (byteOfU32 x j ^^^ byteOfU32 y j) % 256 = byteOfU32 (x ^^^ y) j := by
  unfold byteOfU32
  split
  · simpa using byte_xor_eq x y 0
  split
  · simpa using byte_xor_eq x y 8
  split
  · simpa using byte_xor_eq x y 16
  · simpa using byte_xor_eq x y 24

private theorem getElem_u32Bytes (w j : Nat) (hj : j < (u32Bytes w).length) :
    (u32Bytes w)[j] = byteOfU32 w j := by
  have hj4 : j < 4 := by simpa [u32Bytes] using hj
  match j, hj4 with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hj4 => omega

private theorem getElem_xorOutW (s : W16) (j : Nat) (hj : j < (xorOutW s).length) :
    (xorOutW s)[j] = byteOfU32 (s.word (j / 4) ^^^ s.word (j / 4 + 8)) (j % 4) := by
  have hj32 : j < 32 := by rw [xorOutW_length] at hj; exact hj
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  dsimp only [xorOutW] at hj ⊢
  have hlen4 : ∀ w : Nat, (u32Bytes w).length = 4 := fun _ => rfl
  by_cases h0 : j < 4
  · rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [List.getElem_append_left (by simp [hlen4]; omega)]
    rw [getElem_u32Bytes, show j / 4 = 0 by omega, show j % 4 = j by omega]; rfl
  · by_cases h1 : j < 8
    · rw [List.getElem_append_left (by simp [hlen4]; omega)]
      rw [List.getElem_append_left (by simp [hlen4]; omega)]
      rw [List.getElem_append_left (by simp [hlen4]; omega)]
      rw [List.getElem_append_left (by simp [hlen4]; omega)]
      rw [List.getElem_append_left (by simp [hlen4]; omega)]
      rw [List.getElem_append_left (by simp [hlen4]; omega)]
      rw [List.getElem_append_right (by simp [hlen4]; omega)]
      simp only [hlen4]
      rw [getElem_u32Bytes, show j / 4 = 1 by omega, show j % 4 = j - 4 by omega]; rfl
    · by_cases h2 : j < 12
      · rw [List.getElem_append_left (by simp [hlen4]; omega)]
        rw [List.getElem_append_left (by simp [hlen4]; omega)]
        rw [List.getElem_append_left (by simp [hlen4]; omega)]
        rw [List.getElem_append_left (by simp [hlen4]; omega)]
        rw [List.getElem_append_left (by simp [hlen4]; omega)]
        rw [List.getElem_append_right (by simp [hlen4]; omega)]
        simp only [List.length_append, hlen4]
        rw [getElem_u32Bytes, show j / 4 = 2 by omega, show j % 4 = j - (4 + 4) by omega]; rfl
      · by_cases h3 : j < 16
        · rw [List.getElem_append_left (by simp [hlen4]; omega)]
          rw [List.getElem_append_left (by simp [hlen4]; omega)]
          rw [List.getElem_append_left (by simp [hlen4]; omega)]
          rw [List.getElem_append_left (by simp [hlen4]; omega)]
          rw [List.getElem_append_right (by simp [hlen4]; omega)]
          simp only [List.length_append, hlen4]
          rw [getElem_u32Bytes, show j / 4 = 3 by omega, show j % 4 = j - (4 + 4 + 4) by omega]; rfl
        · by_cases h4 : j < 20
          · rw [List.getElem_append_left (by simp [hlen4]; omega)]
            rw [List.getElem_append_left (by simp [hlen4]; omega)]
            rw [List.getElem_append_left (by simp [hlen4]; omega)]
            rw [List.getElem_append_right (by simp [hlen4]; omega)]
            simp only [List.length_append, hlen4]
            rw [getElem_u32Bytes, show j / 4 = 4 by omega, show j % 4 = j - (4 + 4 + 4 + 4) by omega]; rfl
          · by_cases h5 : j < 24
            · rw [List.getElem_append_left (by simp [hlen4]; omega)]
              rw [List.getElem_append_left (by simp [hlen4]; omega)]
              rw [List.getElem_append_right (by simp [hlen4]; omega)]
              simp only [List.length_append, hlen4]
              rw [getElem_u32Bytes, show j / 4 = 5 by omega, show j % 4 = j - (4 + 4 + 4 + 4 + 4) by omega]; rfl
            · by_cases h6 : j < 28
              · rw [List.getElem_append_left (by simp [hlen4]; omega)]
                rw [List.getElem_append_right (by simp [hlen4]; omega)]
                simp only [List.length_append, hlen4]
                rw [getElem_u32Bytes, show j / 4 = 6 by omega, show j % 4 = j - (4 + 4 + 4 + 4 + 4 + 4) by omega]; rfl
              · rw [List.getElem_append_right (by simp [hlen4]; omega)]
                simp only [List.length_append, hlen4]
                rw [getElem_u32Bytes, show j / 4 = 7 by omega, show j % 4 = j - (4 + 4 + 4 + 4 + 4 + 4 + 4) by omega]; rfl

private theorem xorOutBytes_eq_xorOutW (s : W16) :
    xorOutBytes (bytesOfW16 s) = xorOutW s := by
  apply List.ext_getElem
  · rw [xorOutBytes_length, xorOutW_length]
  · intro j hj1 _
    rw [getElem_xorOutW]
    simp only [xorOutBytes, List.getElem_map, List.getElem_range, xorOutByte]
    have hj32 : j < 32 := by rw [xorOutBytes_length] at hj1; exact hj1
    rw [getD_bytesOfW16 s j (by omega), getD_bytesOfW16 s (j + 32) (by omega),
        show (j + 32) / 4 = j / 4 + 8 by omega, show (j + 32) % 4 = j % 4 by omega,
        byteOfU32_xor]

/-- Byte-level `compressBytes` (the exact canonical contract definition `f4`) equals
    textbook 16-word BLAKE3 compression `compressW` for all inputs. -/
theorem compressBytes_eq_compressW (cv msg : List Nat) (t blen fl : Nat) :
    compressBytes cv msg t blen fl = compressW cv msg t blen fl := by
  unfold compressBytes compressW rounds7 rounds7W rounds7W.go
  dsimp only
  rw [initStBytes_eq_bytesOfW16]
  have h0 := initW_valid cv t blen fl
  have h1 := roundW_valid (m := w16OfBytes msg) h0
  have h2 := roundW_valid (m := permW (w16OfBytes msg)) h1
  have h3 := roundW_valid (m := permW (permW (w16OfBytes msg))) h2
  have h4 := roundW_valid (m := permW (permW (permW (w16OfBytes msg)))) h3
  have h5 := roundW_valid (m := permW (permW (permW (permW (w16OfBytes msg))))) h4
  have h6 := roundW_valid (m := permW (permW (permW (permW (permW (w16OfBytes msg)))))) h5
  rw [roundBytes_eq_bytesOfW16 _ h0,
      roundBytes_eq_bytesOfW16 _ h1, w16OfBytes_permBytes,
      roundBytes_eq_bytesOfW16 _ h2, w16OfBytes_permBytes, w16OfBytes_permBytes,
      roundBytes_eq_bytesOfW16 _ h3, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes,
      roundBytes_eq_bytesOfW16 _ h4, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes,
      roundBytes_eq_bytesOfW16 _ h5, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes,
      roundBytes_eq_bytesOfW16 _ h6, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes, w16OfBytes_permBytes,
      xorOutBytes_eq_xorOutW]
  rfl

/-- Textbook 16-word chunk hashing (identical to `chunkBytes`, reducing in kernel time). -/
def chunkW (cv buf : List Nat) (base off rem t isRoot : Nat) : List Nat :=
  if h : rem ≤ 64 then
    let fl := (if off = 0 then 1 else 0) + 2 + (if isRoot = 1 then 8 else 0)
    compressW cv (block64 buf (base + off) rem) t rem fl
  else
    let fl := if off = 0 then 1 else 0
    let nxt := compressW cv (block64 buf (base + off) rem) t 64 fl
    chunkW nxt buf base (off + 64) (rem - 64) t isRoot
termination_by rem

theorem chunkBytes_eq_chunkW (cv buf : List Nat) (base off rem t isRoot : Nat) :
    chunkBytes cv buf base off rem t isRoot = chunkW cv buf base off rem t isRoot := by
  unfold chunkBytes chunkW
  split
  · exact compressBytes_eq_compressW _ _ _ _ _
  · dsimp only
    rw [compressBytes_eq_compressW]
    exact chunkBytes_eq_chunkW _ _ _ _ _ _ _
termination_by rem

/-- Official BLAKE3-256 binary Merkle tree over a standalone byte list `msg`,
    with chunk counter `t` and root flag `isRoot ∈ {0, 1}`. -/
def blake3Tree (msg : List Nat) (t isRoot : Nat) : List Nat :=
  if h : msg.length ≤ 1024 then
    chunkW ivBytes msg 0 0 msg.length t isRoot
  else
    let half := blake3Split msg.length
    have hb := blake3Split_bounds msg.length (by omega)
    let left := blake3Tree (msg.take half) t 0
    let right := blake3Tree (msg.drop half) (t + half / 1024) 0
    compressW ivBytes (cat64Bytes left right) 0 64 (if isRoot = 1 then 12 else 4)
termination_by msg.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- Official BLAKE3-256 digest (32 bytes) of an arbitrary byte list `msg`. -/
def blake3_256 (msg : List Nat) : List Nat :=
  blake3Tree msg 0 1

/-! ## Computable mirrors of `b3_slice.ode`'s bounded-depth tree (`f35`, `f3`, `f0`) -/

private theorem splitChunks_le_512 (n : Nat) : splitChunks n ≤ 512 := by
  unfold splitChunks
  repeat (first | split | omega)

def b3TreeNode (buf : List Nat) (off n td : Nat) : List Nat :=
  if h1 : n ≤ 1024 then
    chunkBytes ivBytes buf off 0 n (td % 65536) 0
  else if h2 : td < 65536 then
    zero32Bytes
  else
    let c := splitChunks n
    let half := 1024 * c
    let left := b3TreeNode buf off half (td - 65536)
    let right := b3TreeNode buf (off + half) (n - half) (td - 65536 + c)
    compressBytes ivBytes (cat64Bytes left right) 0 64 4
termination_by td
decreasing_by
  · omega
  · have hc := splitChunks_le_512 n
    omega

def b3TreeRoot (buf : List Nat) (off n : Nat) : List Nat :=
  if n ≤ 1024 then
    chunkBytes ivBytes buf off 0 n 0 1
  else
    let c := splitChunks n
    let half := 1024 * c
    let left := b3TreeNode buf off half 589824
    let right := b3TreeNode buf (off + half) (n - half) (589824 + c)
    compressBytes ivBytes (cat64Bytes left right) 0 64 12

def b3SliceDigest (buf : List Nat) (off n : Nat) : List Nat :=
  if off ≤ buf.length ∧ n ≤ buf.length - off ∧ n ≤ 1048576 then
    b3TreeRoot buf off n
  else
    zero32Bytes

/-! ## Length & equivalence proofs (`b3SliceDigest` = `blake3_256`) -/

theorem chunkBytes_length (cv buf : List Nat) (base off rem t isRoot : Nat) :
    (chunkBytes cv buf base off rem t isRoot).length = 32 := by
  unfold chunkBytes
  split
  · exact compressBytes_length _ _ _ _ _
  · exact chunkBytes_length _ _ _ _ _ _ _
termination_by rem

theorem b3TreeNode_length (buf : List Nat) (off n td : Nat) :
    (b3TreeNode buf off n td).length = 32 := by
  unfold b3TreeNode
  split
  · exact chunkBytes_length _ _ _ _ _ _ _
  · split
    · exact zero32Bytes_length
    · exact compressBytes_length _ _ _ _ _

theorem b3TreeRoot_length (buf : List Nat) (off n : Nat) :
    (b3TreeRoot buf off n).length = 32 := by
  unfold b3TreeRoot
  split
  · exact chunkBytes_length _ _ _ _ _ _ _
  · exact compressBytes_length _ _ _ _ _

theorem b3SliceDigest_length (buf : List Nat) (off n : Nat) :
    (b3SliceDigest buf off n).length = 32 := by
  unfold b3SliceDigest
  split
  · exact b3TreeRoot_length _ _ _
  · exact zero32Bytes_length

private theorem getD_drop_take (buf : List Nat) (off n k : Nat) (hk : k < n) :
    ((buf.drop off).take n).getD k 0 = buf.getD (off + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop]

private theorem block64_slice_eq (buf : List Nat) (off n pos rem : Nat)
    (hpr : pos + rem ≤ n) :
    block64 buf (off + pos) rem = block64 ((buf.drop off).take n) pos rem := by
  unfold block64
  apply List.map_congr_left
  intro i _
  unfold sliceByte
  split
  · rename_i hi
    rw [getD_drop_take buf off n (pos + i) (by omega), Nat.add_assoc]
  · rfl

private theorem chunkBytes_slice_eq (cv buf : List Nat) (off n pos rem t isRoot : Nat)
    (hpr : pos + rem ≤ n) :
    chunkBytes cv buf off pos rem t isRoot =
      chunkBytes cv ((buf.drop off).take n) 0 pos rem t isRoot := by
  unfold chunkBytes
  split
  · rw [block64_slice_eq buf off n pos rem hpr, Nat.zero_add]
  · rw [block64_slice_eq buf off n pos rem hpr, Nat.zero_add]
    exact chunkBytes_slice_eq _ buf off n (pos + 64) (rem - 64) t isRoot (by omega)
termination_by rem

private theorem leftSplitGo_eq_of_interval (p n : Nat) (_h1 : p < n) (h2 : n ≤ 2 * p) :
    leftSplitGo p n = p := by
  rw [leftSplitGo]
  have hlt : ¬(0 < p ∧ 2 * p < n) := by omega
  simp [hlt]

private theorem leftSplitGo_step (p n : Nat) (hp : 0 < p) (h : 2 * p < n) :
    leftSplitGo p n = leftSplitGo (2 * p) n := by
  rw [leftSplitGo]
  have hc : 0 < p ∧ 2 * p < n := ⟨hp, h⟩
  simp [hc]

theorem splitChunks_eq_blake3Split (n : Nat) (hlo : 1024 < n) (hhi : n ≤ 1048576) :
    1024 * splitChunks n = blake3Split n := by
  unfold blake3Split splitChunks
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_step 8192 n (by decide) (by omega),
        leftSplitGo_step 16384 n (by decide) (by omega),
        leftSplitGo_step 32768 n (by decide) (by omega),
        leftSplitGo_step 65536 n (by decide) (by omega),
        leftSplitGo_step 131072 n (by decide) (by omega),
        leftSplitGo_step 262144 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 524288 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_step 8192 n (by decide) (by omega),
        leftSplitGo_step 16384 n (by decide) (by omega),
        leftSplitGo_step 32768 n (by decide) (by omega),
        leftSplitGo_step 65536 n (by decide) (by omega),
        leftSplitGo_step 131072 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 262144 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_step 8192 n (by decide) (by omega),
        leftSplitGo_step 16384 n (by decide) (by omega),
        leftSplitGo_step 32768 n (by decide) (by omega),
        leftSplitGo_step 65536 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 131072 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_step 8192 n (by decide) (by omega),
        leftSplitGo_step 16384 n (by decide) (by omega),
        leftSplitGo_step 32768 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 65536 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_step 8192 n (by decide) (by omega),
        leftSplitGo_step 16384 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 32768 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_step 8192 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 16384 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_step 4096 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 8192 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_step 2048 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 4096 n (by omega) (by omega)]
  split
  · rw [leftSplitGo_step 1024 n (by decide) (by omega),
        leftSplitGo_eq_of_interval 2048 n (by omega) (by omega)]
  · rw [leftSplitGo_eq_of_interval 1024 n (by omega) (by omega)]

private theorem pow2_le_of_lt_two_mul (m d : Nat) (h : 2 ^ m < 2 * 2 ^ d) : 2 ^ m ≤ 2 ^ d := by
  have hlt : 2 ^ m < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  have hmd : m < d + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem splitChunks_is_pow2 (n : Nat) :
    ∃ m, splitChunks n = 2 ^ m ∧ splitChunks n ≤ 512 := by
  unfold splitChunks
  split; · exact ⟨9, by decide, by decide⟩
  split; · exact ⟨8, by decide, by decide⟩
  split; · exact ⟨7, by decide, by decide⟩
  split; · exact ⟨6, by decide, by decide⟩
  split; · exact ⟨5, by decide, by decide⟩
  split; · exact ⟨4, by decide, by decide⟩
  split; · exact ⟨3, by decide, by decide⟩
  split; · exact ⟨2, by decide, by decide⟩
  split; · exact ⟨1, by decide, by decide⟩
  exact ⟨0, by decide, by decide⟩

private theorem splitChunks_bounds (n : Nat) (hlo : 1024 < n) (hhi : n ≤ 1048576) :
    1024 * splitChunks n < n ∧ n ≤ 2 * (1024 * splitChunks n) := by
  unfold splitChunks
  repeat (first | split | omega)

private theorem splitChunks_halve_pow2 (d n : Nat) (hlo : 1024 < n) (hmax : n ≤ 1048576)
    (hhi : n ≤ 1024 * 2 ^ (d + 1)) :
    1024 * splitChunks n ≤ 1024 * 2 ^ d ∧ n - 1024 * splitChunks n ≤ 1024 * 2 ^ d ∧
    1024 * splitChunks n < n ∧ splitChunks n ≤ 512 := by
  have hd_pow : 1024 * 2 ^ (d + 1) = 2 * (1024 * 2 ^ d) := by
    rw [Nat.pow_succ]; omega
  obtain ⟨m, hm, hle512⟩ := splitChunks_is_pow2 n
  have ⟨hlt, h2⟩ := splitChunks_bounds n hlo hmax
  have hmlt : 2 ^ m < 2 * 2 ^ d := by omega
  have hmle : 2 ^ m ≤ 2 ^ d := pow2_le_of_lt_two_mul m d hmlt
  omega

private theorem take_drop_take (buf : List Nat) (off n half : Nat) (hle : half ≤ n) :
    ((buf.drop off).take n).take half = (buf.drop off).take half := by
  rw [List.take_take, Nat.min_eq_left hle]

private theorem drop_drop_take (buf : List Nat) (off n half : Nat) :
    ((buf.drop off).take n).drop half = (buf.drop (off + half)).take (n - half) := by
  rw [List.drop_take, List.drop_drop]

private theorem b3TreeNode_eq_blake3Tree :
    ∀ (d : Nat) (buf : List Nat) (off n t : Nat),
      off + n ≤ buf.length → n ≤ 1024 * 2 ^ d → n ≤ 1048576 →
      t + 2 ^ d ≤ 65536 →
      b3TreeNode buf off n (d * 65536 + t) = blake3Tree ((buf.drop off).take n) t 0
  | 0, buf, off, n, t, hlen, hn, _, ht => by
    have hn1024 : n ≤ 1024 := by simpa using hn
    have hslen : ((buf.drop off).take n).length = n := by
      simp [List.length_take, List.length_drop]; omega
    unfold b3TreeNode blake3Tree
    simp only [hn1024, hslen, ↓reduceDIte, Nat.zero_mul, Nat.zero_add]
    have htmod : t % 65536 = t := Nat.mod_eq_of_lt (by omega)
    rw [htmod, chunkBytes_slice_eq ivBytes buf off n 0 n t 0 (by omega), chunkBytes_eq_chunkW]
  | d + 1, buf, off, n, t, hlen, hn, hmax, ht => by
    have hslen : ((buf.drop off).take n).length = n := by
      simp [List.length_take, List.length_drop]; omega
    unfold b3TreeNode blake3Tree
    by_cases h1024 : n ≤ 1024
    · simp only [h1024, hslen, ↓reduceDIte]
      have ht_lt : t < 65536 := by
        have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
        omega
      have hmod : ((d + 1) * 65536 + t) % 65536 = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]
      rw [hmod, chunkBytes_slice_eq ivBytes buf off n 0 n t 0 (by omega), chunkBytes_eq_chunkW]
    · have hnot : ¬(d + 1) * 65536 + t < 65536 := by omega
      simp only [h1024, hslen, hnot, ↓reduceDIte]
      have hsp := splitChunks_eq_blake3Split n (by omega) hmax
      have hhb := splitChunks_halve_pow2 d n (by omega) hmax hn
      have hsub1 : (d + 1) * 65536 + t - 65536 = d * 65536 + t := by omega
      have hsub2 : (d + 1) * 65536 + t - 65536 + splitChunks n = d * 65536 + (t + splitChunks n) := by omega
      have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hc_le : splitChunks n ≤ 2 ^ d := by omega
      have hleft := b3TreeNode_eq_blake3Tree d buf off (1024 * splitChunks n) t
        (by omega) hhb.1 (by omega) (by omega)
      have hright := b3TreeNode_eq_blake3Tree d buf (off + 1024 * splitChunks n)
        (n - 1024 * splitChunks n) (t + splitChunks n)
        (by omega) hhb.2.1 (by omega) (by omega)
      rw [hsub2, hsub1, hleft, hright, ← hsp,
        take_drop_take buf off n (1024 * splitChunks n) (by omega),
        drop_drop_take buf off n (1024 * splitChunks n),
        show 1024 * splitChunks n / 1024 = splitChunks n by omega,
        compressBytes_eq_compressW]
      simp

theorem b3TreeRoot_eq_blake3 (buf : List Nat) (off n : Nat)
    (hlen : off + n ≤ buf.length) (hmax : n ≤ 1048576) :
    b3TreeRoot buf off n = blake3_256 ((buf.drop off).take n) := by
  have hslen : ((buf.drop off).take n).length = n := by
    simp [List.length_take, List.length_drop]; omega
  unfold b3TreeRoot blake3_256 blake3Tree
  by_cases h1024 : n ≤ 1024
  · simp only [h1024, hslen, ↓reduceIte, ↓reduceDIte]
    rw [chunkBytes_slice_eq ivBytes buf off n 0 n 0 1 (by omega), chunkBytes_eq_chunkW]
  · simp only [h1024, hslen, ↓reduceIte, ↓reduceDIte]
    have hsp := splitChunks_eq_blake3Split n (by omega) hmax
    have hhb := splitChunks_halve_pow2 9 n (by omega) hmax (by simpa using hmax)
    have hleft := b3TreeNode_eq_blake3Tree 9 buf off (1024 * splitChunks n) 0
      (by omega) hhb.1 (by omega) (by decide)
    have hright := b3TreeNode_eq_blake3Tree 9 buf (off + 1024 * splitChunks n)
      (n - 1024 * splitChunks n) (splitChunks n)
      (by omega) hhb.2.1 (by omega) (by omega)
    have h589 : (9 * 65536 + 0 : Nat) = 589824 := by decide
    have h589c : 9 * 65536 + splitChunks n = 589824 + splitChunks n := by omega
    rw [h589] at hleft
    rw [h589c] at hright
    rw [hleft, hright, ← hsp,
      take_drop_take buf off n (1024 * splitChunks n) (by omega),
      drop_drop_take buf off n (1024 * splitChunks n),
      show 1024 * splitChunks n / 1024 = splitChunks n by omega,
      compressBytes_eq_compressW]
    simp

/-- Main mathematical soundness theorem for `b3_slice.ode`:
    for any in-bounds slice `[off .. off + n)` of at most 1 MiB (1,024 chunks),
    `b3SliceDigest buf off n` equals the official BLAKE3-256 digest of that slice. -/
theorem b3SliceDigest_eq_blake3 (buf : List Nat) (off n : Nat)
    (hlen : off + n ≤ buf.length) (hmax : n ≤ 1048576) :
    b3SliceDigest buf off n = blake3_256 ((buf.drop off).take n) := by
  unfold b3SliceDigest
  have hc : off ≤ buf.length ∧ n ≤ buf.length - off ∧ n ≤ 1048576 := by omega
  simp only [hc, and_self, ↓reduceIte]
  exact b3TreeRoot_eq_blake3 buf off n hlen hmax

/-! ## Official BLAKE3-256 test vectors checked inside the Lean 4 kernel -/

/-- Official BLAKE3("") test vector (0 bytes, single empty root block, flags = 11). -/
theorem vector_blake3_empty :
    blake3_256 [] =
    [175, 19, 73, 185, 245, 249, 161, 166, 160, 64, 77, 234, 54, 220, 201, 73,
     155, 203, 37, 201, 173, 193, 18, 183, 204, 154, 147, 202, 228, 31, 50, 98] := by
  unfold blake3_256
  rw [blake3Tree]
  simp only [List.length_nil, Nat.zero_le, ↓reduceDIte]
  rw [chunkW]
  simp only [Nat.zero_le, ↓reduceDIte]
  decide

/-- Official BLAKE3("abc") test vector (3 bytes, single root block, flags = 11). -/
theorem vector_blake3_abc :
    blake3_256 [97, 98, 99] =
    [100, 55, 179, 172, 56, 70, 81, 51, 255, 182, 59, 117, 39, 58, 141, 181,
     72, 197, 88, 70, 93, 121, 219, 3, 253, 53, 156, 108, 213, 189, 157, 133] := by
  unfold blake3_256
  rw [blake3Tree]
  simp only [List.length_cons, List.length_nil, show 3 ≤ 1024 by decide, ↓reduceDIte]
  rw [chunkW]
  simp only [show 3 ≤ 64 by decide, ↓reduceDIte]
  decide

/-- Official BLAKE3(0..65) test vector (65 bytes, 2-block root chunk: CHUNK_START=1 then CHUNK_END|ROOT=10). -/
theorem vector_blake3_seq65 :
    blake3_256 (List.range 65) =
    [222, 30, 95, 160, 190, 112, 223, 109, 43, 232, 255, 253, 14, 153, 206, 170,
     142, 182, 232, 201, 58, 99, 242, 216, 209, 195, 14, 203, 107, 38, 61, 238] := by
  unfold blake3_256
  rw [blake3Tree]
  simp only [List.length_range, show 65 ≤ 1024 by decide, ↓reduceDIte]
  rw [chunkW]
  simp only [show ¬(65 ≤ 64) by decide, ↓reduceDIte, ↓reduceIte]
  have hb0 : compressW ivBytes (block64 (List.range 65) (0 + 0) 65) 0 64 1 =
      [255, 41, 55, 157, 219, 28, 242, 87, 125, 15, 90, 171, 78, 115, 143, 78,
       159, 246, 108, 177, 92, 204, 140, 136, 172, 132, 29, 45, 7, 38, 111, 32] := by decide
  rw [hb0, chunkW]
  simp only [show 65 - 64 ≤ 64 by decide, ↓reduceDIte]
  decide

private theorem block64_replicate_zero (m off rem : Nat) :
    block64 (List.replicate m 0) off rem = List.replicate 64 0 := by
  apply List.ext_getElem
  · simp [block64]
  · intro i _ _
    simp only [block64, List.getElem_map, List.getElem_range, List.getElem_replicate,
      sliceByte, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split
    · split <;> rfl
    · rfl

private def zeroW : W16 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem w16OfBytes_replicate_zero :
    w16OfBytes (List.replicate 64 0) = zeroW := by
  decide

private theorem compressW_zero64 (cv : List Nat) (t blen fl : Nat) :
    compressW cv (List.replicate 64 0) t blen fl =
      xorOutW (rounds7W (initW cv t blen fl) zeroW) := by
  unfold compressW
  rw [w16OfBytes_replicate_zero]

private def z0b0  : List Nat := [146, 49, 165, 153, 243, 91, 151, 213, 100, 235, 95, 223, 168, 255, 80, 183, 56, 125, 243, 187, 167, 49, 208, 121, 162, 189, 252, 6, 44, 57, 23, 70]
private def z0b1  : List Nat := [81, 223, 151, 235, 215, 63, 202, 12, 189, 181, 68, 100, 117, 18, 80, 38, 46, 16, 224, 136, 33, 89, 74, 149, 167, 51, 216, 80, 71, 43, 229, 56]
private def z0b2  : List Nat := [201, 106, 215, 210, 89, 245, 29, 181, 160, 165, 136, 170, 13, 204, 177, 174, 252, 150, 237, 43, 226, 147, 73, 46, 229, 124, 185, 175, 61, 206, 63, 203]
private def z0b3  : List Nat := [220, 49, 137, 88, 25, 235, 0, 239, 243, 206, 47, 229, 41, 236, 107, 98, 232, 34, 53, 175, 41, 163, 7, 156, 77, 105, 115, 232, 89, 212, 127, 41]
private def z0b4  : List Nat := [211, 58, 116, 32, 3, 137, 44, 172, 225, 57, 87, 226, 170, 110, 98, 103, 142, 33, 125, 2, 209, 207, 171, 144, 61, 247, 73, 127, 21, 71, 163, 57]
private def z0b5  : List Nat := [203, 142, 122, 209, 10, 177, 39, 138, 163, 37, 198, 15, 220, 128, 203, 8, 221, 104, 23, 252, 235, 175, 109, 141, 83, 13, 172, 244, 101, 211, 145, 175]
private def z0b6  : List Nat := [85, 244, 3, 143, 190, 42, 138, 105, 200, 43, 200, 89, 33, 235, 19, 56, 62, 206, 58, 0, 239, 187, 85, 224, 148, 199, 222, 16, 154, 50, 160, 107]
private def z0b7  : List Nat := [205, 204, 206, 216, 124, 113, 190, 29, 220, 231, 10, 81, 109, 78, 127, 233, 153, 219, 40, 163, 5, 221, 36, 236, 0, 13, 243, 185, 129, 79, 6, 190]
private def z0b8  : List Nat := [31, 212, 98, 236, 235, 15, 130, 64, 96, 102, 173, 229, 11, 149, 27, 30, 100, 68, 224, 210, 155, 205, 82, 235, 234, 29, 175, 205, 113, 135, 230, 65]
private def z0b9  : List Nat := [196, 46, 17, 182, 11, 73, 144, 183, 169, 141, 81, 65, 62, 69, 194, 176, 151, 95, 177, 105, 116, 74, 30, 20, 10, 226, 105, 229, 95, 155, 71, 98]
private def z0b10 : List Nat := [124, 39, 221, 228, 100, 134, 233, 126, 216, 107, 128, 253, 13, 192, 6, 208, 105, 174, 239, 159, 194, 229, 159, 231, 222, 203, 242, 141, 33, 161, 94, 200]
private def z0b11 : List Nat := [115, 251, 201, 59, 131, 142, 213, 3, 255, 129, 119, 38, 132, 245, 0, 110, 61, 221, 60, 229, 50, 132, 4, 206, 157, 208, 145, 196, 17, 138, 189, 120]
private def z0b12 : List Nat := [51, 209, 63, 48, 21, 67, 5, 55, 99, 103, 78, 172, 118, 151, 17, 251, 190, 42, 42, 222, 90, 180, 12, 230, 184, 255, 30, 92, 208, 134, 23, 94]
private def z0b13 : List Nat := [192, 240, 40, 109, 32, 99, 22, 237, 131, 144, 35, 46, 170, 0, 34, 101, 112, 55, 57, 216, 150, 182, 246, 186, 104, 235, 139, 68, 1, 37, 53, 41]
private def z0b14 : List Nat := [77, 64, 188, 176, 234, 85, 193, 64, 70, 204, 178, 150, 106, 188, 44, 232, 63, 111, 244, 29, 49, 155, 53, 13, 160, 221, 30, 33, 40, 237, 158, 85]

private theorem z0_h0  : xorOutW (rounds7W (initW ivBytes 0 64 1) zeroW) = z0b0  := by decide
private theorem z0_h1  : xorOutW (rounds7W (initW z0b0    0 64 0) zeroW) = z0b1  := by decide
private theorem z0_h2  : xorOutW (rounds7W (initW z0b1    0 64 0) zeroW) = z0b2  := by decide
private theorem z0_h3  : xorOutW (rounds7W (initW z0b2    0 64 0) zeroW) = z0b3  := by decide
private theorem z0_h4  : xorOutW (rounds7W (initW z0b3    0 64 0) zeroW) = z0b4  := by decide
private theorem z0_h5  : xorOutW (rounds7W (initW z0b4    0 64 0) zeroW) = z0b5  := by decide
private theorem z0_h6  : xorOutW (rounds7W (initW z0b5    0 64 0) zeroW) = z0b6  := by decide
private theorem z0_h7  : xorOutW (rounds7W (initW z0b6    0 64 0) zeroW) = z0b7  := by decide
private theorem z0_h8  : xorOutW (rounds7W (initW z0b7    0 64 0) zeroW) = z0b8  := by decide
private theorem z0_h9  : xorOutW (rounds7W (initW z0b8    0 64 0) zeroW) = z0b9  := by decide
private theorem z0_h10 : xorOutW (rounds7W (initW z0b9    0 64 0) zeroW) = z0b10 := by decide
private theorem z0_h11 : xorOutW (rounds7W (initW z0b10   0 64 0) zeroW) = z0b11 := by decide
private theorem z0_h12 : xorOutW (rounds7W (initW z0b11   0 64 0) zeroW) = z0b12 := by decide
private theorem z0_h13 : xorOutW (rounds7W (initW z0b12   0 64 0) zeroW) = z0b13 := by decide
private theorem z0_h14 : xorOutW (rounds7W (initW z0b13   0 64 0) zeroW) = z0b14 := by decide

/-- Official BLAKE3(0^1025) test vector (1,025 zero bytes, 2-chunk Merkle tree:
    16-block chunk 0 with t=0, 1-block chunk 1 with t=1, root parent merge flags = 12). -/
theorem vector_blake3_zeros1025 :
    blake3_256 (List.replicate 1025 0) =
    [210, 190, 180, 157, 135, 229, 157, 177, 116, 203, 63, 241, 68, 15, 24, 153,
     66, 41, 104, 223, 103, 13, 6, 15, 215, 206, 117, 158, 140, 193, 96, 231] := by
  unfold blake3_256
  rw [blake3Tree]
  simp only [List.length_replicate, show ¬(1025 ≤ 1024) by decide, ↓reduceDIte]
  have hsp : blake3Split 1025 = 1024 := by
    rw [← splitChunks_eq_blake3Split 1025 (by decide) (by decide)]; decide
  rw [hsp, List.take_replicate, List.drop_replicate]
  have hleft : blake3Tree (List.replicate (min 1024 1025) 0) 0 0 =
      [145, 113, 90, 214, 49, 200, 88, 35, 45, 82, 44, 194, 255, 103, 128, 82,
       40, 140, 140, 84, 15, 198, 171, 108, 95, 165, 16, 76, 182, 62, 13, 57] := by
    rw [blake3Tree]
    simp only [List.length_replicate, show min 1024 1025 = 1024 by decide, show 1024 ≤ 1024 by decide, ↓reduceDIte]
    have step : ∀ (cv cv' : List Nat) (off rem fl : Nat),
        ¬(rem ≤ 64) →
        (if off = 0 then 1 else 0) = fl →
        xorOutW (rounds7W (initW cv 0 64 fl) zeroW) = cv' →
        chunkW cv (List.replicate 1024 0) 0 off rem 0 0 =
          chunkW cv' (List.replicate 1024 0) 0 (off + 64) (rem - 64) 0 0 := by
      intro cv cv' off rem fl hgt hfl hc
      rw [chunkW]; simp only [hgt, ↓reduceDIte]
      rw [block64_replicate_zero, compressW_zero64, hfl, hc]
    rw [step ivBytes z0b0  0   1024 1 (by decide) rfl z0_h0,
        step z0b0    z0b1  64  960  0 (by decide) rfl z0_h1,
        step z0b1    z0b2  128 896  0 (by decide) rfl z0_h2,
        step z0b2    z0b3  192 832  0 (by decide) rfl z0_h3,
        step z0b3    z0b4  256 768  0 (by decide) rfl z0_h4,
        step z0b4    z0b5  320 704  0 (by decide) rfl z0_h5,
        step z0b5    z0b6  384 640  0 (by decide) rfl z0_h6,
        step z0b6    z0b7  448 576  0 (by decide) rfl z0_h7,
        step z0b7    z0b8  512 512  0 (by decide) rfl z0_h8,
        step z0b8    z0b9  576 448  0 (by decide) rfl z0_h9,
        step z0b9    z0b10 640 384  0 (by decide) rfl z0_h10,
        step z0b10   z0b11 704 320  0 (by decide) rfl z0_h11,
        step z0b11   z0b12 768 256  0 (by decide) rfl z0_h12,
        step z0b12   z0b13 832 192  0 (by decide) rfl z0_h13,
        step z0b13   z0b14 896 128  0 (by decide) rfl z0_h14]
    rw [chunkW]; simp only [show 64 ≤ 64 by decide, ↓reduceDIte]
    rw [block64_replicate_zero, compressW_zero64]
    decide
  have hright : blake3Tree (List.replicate (1025 - 1024) 0) (0 + 1024 / 1024) 0 =
      [187, 102, 169, 180, 37, 154, 36, 239, 250, 103, 251, 68, 131, 61, 204, 65,
       239, 178, 162, 25, 69, 59, 48, 174, 82, 0, 18, 249, 169, 191, 103, 246] := by
    rw [blake3Tree]
    simp only [List.length_replicate, show 1025 - 1024 ≤ 1024 by decide, ↓reduceDIte]
    rw [chunkW]
    simp only [show 1025 - 1024 ≤ 64 by decide, ↓reduceDIte]
    rw [block64_replicate_zero, compressW_zero64]
    decide
  rw [hleft, hright]
  decide

end GateBlake3
