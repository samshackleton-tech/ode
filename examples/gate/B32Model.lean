/-!
Independent pure-Lean model of 52-character lowercase RFC 4648 base-32 encoding
for 32-byte digests (52 ASCII bytes in `[a-z2-7]`) and the verdict line
produced by `b32_verdict.ode`.

Every character `i < 52` reads the 5-bit window starting at MSB bit offset
`5 * i` across the 256-bit digest (zero-padded to 260 bits), mapping `0..25`
to `'a'..'z'` (`97..122`) and `26..31` to `'2'..'7'` (`50..55`).
-/
namespace GateB32

/-- Lowercase RFC 4648 base-32 alphabet (ASCII byte value for 5-bit value `idx < 32`). -/
def rfc4648Digit (idx : Nat) : Nat :=
  if idx < 26 then 97 + idx else 24 + idx

/-- Extract the `i`-th 5-bit MSB-first base-32 index from a 32-byte digest `d`. -/
def bitWindow5 (d : List Nat) (i : Nat) : Nat :=
  let bp := 5 * i
  let bi := bp / 8
  let bo := bp % 8
  let b0 := d.getD bi 0
  let b1 := if bi + 1 < 32 then d.getD (bi + 1) 0 else 0
  let pair := b0 * 256 + b1
  (pair / 2 ^ (11 - bo)) % 32

/-- Exact 52-byte lowercase RFC 4648 base-32 encoding of a 32-byte digest. -/
def rfc4648Lower32 (d : List Nat) : List Nat :=
  (List.range 52).map fun i => rfc4648Digit (bitWindow5 d i)

/-- Every emitted character is in the lowercase RFC 4648 alphabet `[a-z2-7]`. -/
def IsB32Byte (c : Nat) : Prop :=
  (97 ≤ c ∧ c ≤ 122) ∨ (50 ≤ c ∧ c ≤ 55)

theorem rfc4648Digit_valid (idx : Nat) (h : idx < 32) : IsB32Byte (rfc4648Digit idx) := by
  unfold rfc4648Digit IsB32Byte
  split
  · left; omega
  · right; omega

theorem rfc4648Digit_lt_256 (idx : Nat) (h : idx < 32) : rfc4648Digit idx < 256 := by
  unfold rfc4648Digit; split <;> omega

theorem rfc4648Lower32_length (d : List Nat) : (rfc4648Lower32 d).length = 52 := by
  simp [rfc4648Lower32]

theorem rfc4648Lower32_bytes_valid (d : List Nat) (c : Nat) (hc : c ∈ rfc4648Lower32 d) :
    IsB32Byte c := by
  simp only [rfc4648Lower32, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨i, _, rfl⟩
  exact rfc4648Digit_valid _ (Nat.mod_lt _ (by decide))

/-! ## Reference test vectors checked inside the Lean kernel -/

/-- BLAKE3("") -> `v4jutopv7gq2nicajxvdnxgjjgn4wjojvxarfn6mtkj4vza7gjra`. -/
theorem vector_blake3_empty :
    rfc4648Lower32
      [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
       0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
       0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
       0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] =
    [118, 52, 106, 117, 116, 111, 112, 118, 55, 103, 113, 50, 110, 105, 99, 97,
     106, 120, 118, 100, 110, 120, 103, 106, 106, 103, 110, 52, 119, 106, 111, 106,
     118, 120, 97, 114, 102, 110, 54, 109, 116, 107, 106, 52, 118, 122, 97, 55,
     103, 106, 114, 97] := rfl

/-- BLAKE3("abc") -> `mq33hlbyizith75whn2soounwvemkwcglv45wa75gwogzvn5twcq`. -/
theorem vector_blake3_abc :
    rfc4648Lower32
      [0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
       0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
       0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
       0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85] =
    [109, 113, 51, 51, 104, 108, 98, 121, 105, 122, 105, 116, 104, 55, 53, 119,
     104, 110, 50, 115, 111, 111, 117, 110, 119, 118, 101, 109, 107, 119, 99, 103,
     108, 118, 52, 53, 119, 97, 55, 53, 103, 119, 111, 103, 122, 118, 110, 53,
     116, 119, 99, 113] := rfl

/-! ## Computable mirrors of the canonical `.ode.ocl` definitions `f0..f6` -/

def b32Idx (pair bo : Nat) : Nat :=
  if bo = 0 then (pair / 2048) % 32
  else if bo = 1 then (pair / 1024) % 32
  else if bo = 2 then (pair / 512) % 32
  else if bo = 3 then (pair / 256) % 32
  else if bo = 4 then (pair / 128) % 32
  else if bo = 5 then (pair / 64) % 32
  else if bo = 6 then (pair / 32) % 32
  else (pair / 16) % 32

def b32Char (d : List Nat) (i : Nat) : Nat :=
  let bp := 5 * i
  let bi := bp / 8
  let bo := bp % 8
  let b0 := d.getD bi 0
  let b1 := if bi + 1 < 32 then d.getD (bi + 1) 0 else 0
  let idx := b32Idx (b0 * 256 + b1) bo
  if idx < 26 then (97 + idx) % 256 else (24 + idx) % 256

def b32CharEq (d want : List Nat) (i : Nat) : Nat :=
  if b32Char d i = want.getD i 0 then 1 else 0

def b32Chunk4 (d want : List Nat) (off : Nat) : Nat :=
  if b32CharEq d want off = 1 ∧ b32CharEq d want (off + 1) = 1 ∧
     b32CharEq d want (off + 2) = 1 ∧ b32CharEq d want (off + 3) = 1
  then 1 else 0

def b32ChunksOk (d want : List Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if b32Chunk4 d want (4 * k) = 1 then b32ChunksOk d want k else 0

def verdictByte (elfHdr d want : List Nat) (j : Nat) : Nat :=
  if j = 1 then 10
  else if elfHdr.getD 0 0 = 1 ∧ b32ChunksOk d want 13 = 1 then 49
  else 48

def verdictLine (elfHdr d want : List Nat) : List Nat :=
  [verdictByte elfHdr d want 0, verdictByte elfHdr d want 1]

/-! ## Equivalence with `rfc4648Lower32` and soundness of `verdictLine` -/

theorem b32Idx_eq_bitWindow (pair bo : Nat) (h : bo < 8) :
    b32Idx pair bo = (pair / 2 ^ (11 - bo)) % 32 := by
  have : bo = 0 ∨ bo = 1 ∨ bo = 2 ∨ bo = 3 ∨ bo = 4 ∨ bo = 5 ∨ bo = 6 ∨ bo = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem b32Char_eq_rfc4648 (d : List Nat) (i : Nat) :
    b32Char d i = rfc4648Digit (bitWindow5 d i) := by
  unfold b32Char bitWindow5 rfc4648Digit
  dsimp only
  have hbo : (5 * i) % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [b32Idx_eq_bitWindow _ _ hbo]
  have hlt : ((d.getD (5 * i / 8) 0 * 256 +
      if 5 * i / 8 + 1 < 32 then d.getD (5 * i / 8 + 1) 0 else 0) /
      2 ^ (11 - 5 * i % 8)) % 32 < 32 := Nat.mod_lt _ (by decide)
  have hmod : ∀ x : Nat, x < 32 →
      (if x < 26 then (97 + x) % 256 else (24 + x) % 256) =
      (if x < 26 then 97 + x else 24 + x) := fun x hx => by
    split <;> exact Nat.mod_eq_of_lt (by omega)
  exact hmod _ hlt

theorem b32ChunksOk_eq_one_imp (d want : List Nat) :
    ∀ k, b32ChunksOk d want k = 1 → ∀ i < 4 * k, b32Char d i = want.getD i 0
  | 0, _, i, hi => by omega
  | k + 1, h, i, hi => by
    unfold b32ChunksOk at h
    split at h
    · rename_i hc4
      by_cases hlt : i < 4 * k
      · exact b32ChunksOk_eq_one_imp d want k h i hlt
      · unfold b32Chunk4 at hc4
        split at hc4
        · rename_i hand
          rcases hand with ⟨h0, h1, h2, h3⟩
          have hcase : i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := by omega
          rcases hcase with rfl | rfl | rfl | rfl
          · unfold b32CharEq at h0; split at h0 <;> simp_all
          · unfold b32CharEq at h1; split at h1 <;> simp_all
          · unfold b32CharEq at h2; split at h2 <;> simp_all
          · unfold b32CharEq at h3; split at h3 <;> simp_all
        · simp at hc4
    · simp at h

theorem b32ChunksOk_sound (d want : List Nat) (hw : want.length = 52)
    (hok : b32ChunksOk d want 13 = 1) :
    want = rfc4648Lower32 d := by
  have hall := b32ChunksOk_eq_one_imp d want 13 hok
  apply List.ext_getElem
  · rw [hw, rfc4648Lower32_length]
  · intro i hi1 hi2
    have hi52 : i < 52 := by omega
    have hch := hall i (by omega)
    rw [b32Char_eq_rfc4648] at hch
    have hget : want.getD i 0 = want[i] := by
      simp [List.getD, hi1]
    rw [hget] at hch
    simp only [rfc4648Lower32, List.getElem_map, List.getElem_range]
    exact hch.symm

/-- Soundness of `b32_verdict`: outputting `"1\n"` (`[49, 10]`) guarantees both
`elfHdr[0] = 1` and exact equality `want = rfc4648Lower32 d`. -/
theorem verdictLine_sound (elfHdr d want : List Nat) (hw : want.length = 52)
    (h : verdictLine elfHdr d want = [49, 10]) :
    elfHdr.getD 0 0 = 1 ∧ want = rfc4648Lower32 d := by
  unfold verdictLine verdictByte at h
  simp only [List.cons.injEq, and_true] at h
  split at h
  · omega
  · split at h
    · rename_i hand
      exact ⟨hand.1, b32ChunksOk_sound d want hw hand.2⟩
    · omega

end GateB32
