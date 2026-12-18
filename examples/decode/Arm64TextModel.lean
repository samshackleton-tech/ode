import Arm64Tab

/-!
# Pure-Lean specification mirror and declarative soundness for `arm64_text_gate`

Connects the computable verdict `arm64DecodeVerdict inp = [49, 10]` ("1\n") to the
declarative predicate `ValidArm64TextElf inp`:
- valid ASCII feature policy byte `inp[0] ∈ {'0', '1', '2', '3'}`,
- valid little-endian ELF64 `EM_AARCH64` (`ET_REL` or `ET_EXEC`) header & `.shstrtab`,
- zero extra `SHF_EXECINSTR` sections outside `.text` and a unique `.text` section
  (`SHT_PROGBITS`, `SHF_EXECINSTR`, nonzero 4-byte-aligned in-bounds body),
- every 4-byte instruction word `w` in `.text` matches a **unique** row
  `r ∈ Arm64Tab.specRows` (all 77 rows of `arm64/arm64.tab`), satisfies the
  round-trip encoding identity `Arm64Tab.specEncode r (Arm64Tab.decOps w r.id) = some w`,
  has `r.needs` permitted by `inp[0]`, and (for `b` / `b.cc`) targets an in-bounds
  instruction index in `.text`.
-/

namespace Arm64TextModel
open Arm64Tab

def rdU16 (b : List Nat) (off : Nat) : Nat :=
  b.getD off 0 + 256 * b.getD (off + 1) 0

def rdU32 (b : List Nat) (off : Nat) : Nat :=
  rdU16 b off + 65536 * rdU16 b (off + 2)

def rdU64 (b : List Nat) (off : Nat) : Nat :=
  rdU32 b off + 4294967296 * rdU32 b (off + 4)

theorem rdU16_lt (b : List Nat) (off : Nat) (hb : ∀ x ∈ b, x < 256) : rdU16 b off < 65536 := by
  have h0 : b.getD off 0 < 256 := by
    by_cases h : off < b.length
    · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hb _ (List.getElem_mem h)
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  have h1 : b.getD (off + 1) 0 < 256 := by
    by_cases h : off + 1 < b.length
    · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hb _ (List.getElem_mem h)
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  unfold rdU16; omega

theorem rdU32_lt (b : List Nat) (off : Nat) (hb : ∀ x ∈ b, x < 256) : rdU32 b off < 4294967296 := by
  have h0 := rdU16_lt b off hb
  have h1 := rdU16_lt b (off + 2) hb
  unfold rdU32; omega

def cstrEnd (b : List Nat) (pos lim : Nat) : Nat :=
  if pos ≥ lim then lim
  else if b.getD pos 0 = 0 then pos
  else cstrEnd b (pos + 1) lim
termination_by lim - pos

def isTextName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 5 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 116 ∧
     b.getD (p + 2) 0 = 101 ∧ b.getD (p + 3) 0 = 120 ∧ b.getD (p + 4) 0 = 116
  then 1 else 0

def secIsText (inp : List Nat) (base shoff shstrOff shstrEnd i : Nat) : Nat :=
  let h := base + shoff + 64 * i
  let shName := rdU32 inp h
  if shName ≥ shstrEnd - shstrOff then 0
  else
    let np := base + shstrOff + shName
    let ne := cstrEnd inp np (base + shstrEnd)
    if ne < np ∨ ne ≥ base + shstrEnd then 0 else isTextName inp np ne

def secExecOkOne (inp : List Nat) (base shoff shstrOff shstrEnd i : Nat) : Nat :=
  let h := base + shoff + 64 * i
  let shFlags := rdU64 inp (h + 8)
  if (shFlags / 4) % 2 = 1 then secIsText inp base shoff shstrOff shstrEnd i else 1

def allSecExecOk (inp : List Nat) (base shoff shnum shstrOff shstrEnd i : Nat) : Nat :=
  if i ≥ shnum then 1
  else if secExecOkOne inp base shoff shstrOff shstrEnd i = 1 then
    allSecExecOk inp base shoff shnum shstrOff shstrEnd (i + 1)
  else 0
termination_by shnum - i

def countTextSecs (inp : List Nat) (base shoff shnum shstrOff shstrEnd i : Nat) : Nat :=
  if i ≥ shnum then 0
  else secIsText inp base shoff shstrOff shstrEnd i +
       countTextSecs inp base shoff shnum shstrOff shstrEnd (i + 1)
termination_by shnum - i

def findTextSec (inp : List Nat) (base shoff shnum shstrOff shstrEnd i : Nat) : Nat :=
  if i ≥ shnum then shnum
  else if secIsText inp base shoff shstrOff shstrEnd i = 1 then i
  else findTextSec inp base shoff shnum shstrOff shstrEnd (i + 1)
termination_by shnum - i

def needsAllowed (nd allow : Nat) : Nat :=
  if nd = 0 then 1
  else if nd = 1 then if allow % 2 = 1 then 1 else 0
  else if nd = 2 then if (allow / 2) % 2 = 1 then 1 else 0
  else 0

def branchTargetOk (w op k nInsns : Nat) : Nat :=
  if op = 38 then
    let raw := w % 67108864
    if raw ≥ 33554432 then if k ≥ 67108864 - raw then 1 else 0
    else if raw < nInsns - k then 1 else 0
  else if op ≥ 39 ∧ op ≤ 44 then
    let raw := (w / 32) % 524288
    if raw ≥ 262144 then if k ≥ 524288 - raw then 1 else 0
    else if raw < nInsns - k then 1 else 0
  else 1

def insnOkAt (inp : List Nat) (textBase nInsns allow k : Nat) : Nat :=
  let w := rdU32 inp (textBase + 4 * k)
  let op := decOpcode w
  if op = 0 then 0
  else if needsAllowed (decNeeds op) allow = 0 then 0
  else branchTargetOk w op k nInsns

def allInsnsOk (inp : List Nat) (textBase nInsns allow k : Nat) : Nat :=
  if k ≥ nInsns then 1
  else if insnOkAt inp textBase nInsns allow k = 1 then
    allInsnsOk inp textBase nInsns allow (k + 1)
  else 0
termination_by nInsns - k

def scanTextStage (inp : List Nat) (elfLen allow shoff shnum shstrOff shstrEnd : Nat) : Nat :=
  if allSecExecOk inp 1 shoff shnum shstrOff shstrEnd 1 = 0 then 0
  else if countTextSecs inp 1 shoff shnum shstrOff shstrEnd 1 ≠ 1 then 0
  else
    let tidx := findTextSec inp 1 shoff shnum shstrOff shstrEnd 1
    if tidx = 0 ∨ tidx ≥ shnum then 0
    else
      let th := 1 + shoff + 64 * tidx
      let ty := rdU32 inp (th + 4)
      let fl := rdU64 inp (th + 8)
      let toff := rdU64 inp (th + 24)
      let tsz := rdU64 inp (th + 32)
      if ty ≠ 1 ∨ (fl / 4) % 2 ≠ 1 ∨ tsz = 0 ∨ tsz % 4 ≠ 0 ∨
         toff > elfLen ∨ tsz > elfLen - toff then 0
      else allInsnsOk inp (1 + toff) (tsz / 4) allow 0

def hdrStage (inp : List Nat) (elfLen allow shoff shnum shstr : Nat) : Nat :=
  if shnum < 2 ∨ shnum > 64 ∨ shoff < 64 ∨ shoff > elfLen ∨
     64 * shnum > elfLen - shoff ∨ shstr = 0 ∨ shstr ≥ shnum then 0
  else
    let s0Ty := rdU32 inp (1 + shoff + 4)
    let s0Fl := rdU64 inp (1 + shoff + 8)
    let s0Sz := rdU64 inp (1 + shoff + 32)
    let stH := 1 + shoff + 64 * shstr
    let stTy := rdU32 inp (stH + 4)
    let stOff := rdU64 inp (stH + 24)
    let stSz := rdU64 inp (stH + 32)
    if s0Ty ≠ 0 ∨ s0Fl ≠ 0 ∨ s0Sz ≠ 0 then 0
    else if stTy ≠ 3 ∨ stSz = 0 ∨ stOff > elfLen ∨ stSz > elfLen - stOff then 0
    else scanTextStage inp elfLen allow shoff shnum stOff (stOff + stSz)

def arm64DecodeOk (inp : List Nat) : Nat :=
  if inp.length < 65 ∨ inp.getD 0 0 < 48 ∨ inp.getD 0 0 > 51 then 0
  else if inp.getD 1 0 ≠ 127 ∨ inp.getD 2 0 ≠ 69 ∨ inp.getD 3 0 ≠ 76 ∨ inp.getD 4 0 ≠ 70 then 0
  else if inp.getD 5 0 ≠ 2 ∨ inp.getD 6 0 ≠ 1 ∨ inp.getD 7 0 ≠ 1 then 0
  else
    let eType := rdU16 inp 17
    let eMach := rdU16 inp 19
    let eVer := rdU32 inp 21
    let eEhsz := rdU16 inp 53
    let eShent := rdU16 inp 59
    if (eType ≠ 1 ∧ eType ≠ 2) ∨ eMach ≠ 183 ∨ eVer ≠ 1 ∨ eEhsz ≠ 64 ∨ eShent ≠ 64 then 0
    else hdrStage inp (inp.length - 1) (inp.getD 0 0 - 48)
           (rdU64 inp 41) (rdU16 inp 61) (rdU16 inp 63)

def arm64DecodeByte (inp : List Nat) (j : Nat) : Nat :=
  if j = 1 then 10
  else if arm64DecodeOk inp = 1 then 49
  else 48

def arm64DecodeVerdict (inp : List Nat) : List Nat :=
  (List.range 2).map (arm64DecodeByte inp)

/-! ## Declarative soundness predicate & theorem -/

def NeedPermitted (nd allow : Nat) : Prop :=
  nd = 0 ∨ (nd = 1 ∧ allow % 2 = 1) ∨ (nd = 2 ∧ (allow / 2) % 2 = 1)

def BranchInBounds (w op k nInsns : Nat) : Prop :=
  (op = 38 →
    let raw := w % 67108864
    if raw ≥ 33554432 then k ≥ 67108864 - raw else raw < nInsns - k) ∧
  (39 ≤ op ∧ op ≤ 44 →
    let raw := (w / 32) % 524288
    if raw ≥ 262144 then k ≥ 524288 - raw else raw < nInsns - k)

structure ValidArm64TextElf (inp : List Nat) : Prop where
  len_ge : 65 ≤ inp.length
  policy_ascii : 48 ≤ inp.getD 0 0 ∧ inp.getD 0 0 ≤ 51
  elf_magic :
    inp.getD 1 0 = 127 ∧ inp.getD 2 0 = 69 ∧ inp.getD 3 0 = 76 ∧ inp.getD 4 0 = 70 ∧
    inp.getD 5 0 = 2 ∧ inp.getD 6 0 = 1 ∧ inp.getD 7 0 = 1
  elf_hdr :
    (rdU16 inp 17 = 1 ∨ rdU16 inp 17 = 2) ∧
    rdU16 inp 19 = 183 ∧ rdU32 inp 21 = 1 ∧ rdU16 inp 53 = 64 ∧ rdU16 inp 59 = 64
  shdr_bounds :
    let elfLen := inp.length - 1
    let shoff := rdU64 inp 41
    let shnum := rdU16 inp 61
    let shstr := rdU16 inp 63
    2 ≤ shnum ∧ shnum ≤ 64 ∧ 64 ≤ shoff ∧ shoff + 64 * shnum ≤ elfLen ∧
    1 ≤ shstr ∧ shstr < shnum
  shstr_valid :
    let elfLen := inp.length - 1
    let shoff := rdU64 inp 41
    let shstr := rdU16 inp 63
    let stH := 1 + shoff + 64 * shstr
    rdU32 inp (1 + shoff + 4) = 0 ∧ rdU64 inp (1 + shoff + 8) = 0 ∧ rdU64 inp (1 + shoff + 32) = 0 ∧
    rdU32 inp (stH + 4) = 3 ∧ 0 < rdU64 inp (stH + 32) ∧
    rdU64 inp (stH + 24) + rdU64 inp (stH + 32) ≤ elfLen
  no_extra_exec :
    let shoff := rdU64 inp 41
    let shnum := rdU16 inp 61
    let stH := 1 + shoff + 64 * rdU16 inp 63
    let stOff := rdU64 inp (stH + 24)
    let stEnd := stOff + rdU64 inp (stH + 32)
    ∀ i, 1 ≤ i → i < shnum →
      (rdU64 inp (1 + shoff + 64 * i + 8) / 4) % 2 = 1 →
      secIsText inp 1 shoff stOff stEnd i = 1
  text_unique_and_decoded :
    let elfLen := inp.length - 1
    let allow := inp.getD 0 0 - 48
    let shoff := rdU64 inp 41
    let shnum := rdU16 inp 61
    let stH := 1 + shoff + 64 * rdU16 inp 63
    let stOff := rdU64 inp (stH + 24)
    let stEnd := stOff + rdU64 inp (stH + 32)
    ∃ tidx toff tsz,
      1 ≤ tidx ∧ tidx < shnum ∧
      secIsText inp 1 shoff stOff stEnd tidx = 1 ∧
      (∀ j, 1 ≤ j → j < shnum → secIsText inp 1 shoff stOff stEnd j = 1 → j = tidx) ∧
      rdU32 inp (1 + shoff + 64 * tidx + 4) = 1 ∧
      (rdU64 inp (1 + shoff + 64 * tidx + 8) / 4) % 2 = 1 ∧
      rdU64 inp (1 + shoff + 64 * tidx + 24) = toff ∧
      rdU64 inp (1 + shoff + 64 * tidx + 32) = tsz ∧
      0 < tsz ∧ tsz % 4 = 0 ∧ toff + tsz ≤ elfLen ∧
      ∀ k, k < tsz / 4 →
        let w := rdU32 inp (1 + toff + 4 * k)
        w < 4294967296 ∧
        ∃ r ∈ specRows,
          r.id = decOpcode w ∧
          rowMatches r w = true ∧
          (∀ r' ∈ specRows, rowMatches r' w = true → r' = r) ∧
          specEncode r (decOps w r.id) = some w ∧
          NeedPermitted r.needs allow ∧
          BranchInBounds w r.id k (tsz / 4)

private theorem allSecExecOk_le_one (inp : List Nat) (base shoff shnum stOff stEnd i : Nat) :
    allSecExecOk inp base shoff shnum stOff stEnd i ≤ 1 := by
  unfold allSecExecOk
  split
  · omega
  · split
    · exact allSecExecOk_le_one inp base shoff shnum stOff stEnd (i + 1)
    · omega
termination_by shnum - i

private theorem allSecExecOk_sound (inp : List Nat) (base shoff shnum stOff stEnd i : Nat)
    (h : allSecExecOk inp base shoff shnum stOff stEnd i = 1) :
    ∀ j, i ≤ j → j < shnum → secExecOkOne inp base shoff stOff stEnd j = 1 := by
  intro j hij hj
  unfold allSecExecOk at h
  by_cases hge : i ≥ shnum
  · omega
  · simp only [hge, ↓reduceIte] at h
    by_cases h1 : secExecOkOne inp base shoff stOff stEnd i = 1
    · simp only [h1, ↓reduceIte] at h
      by_cases heq : j = i
      · subst heq; exact h1
      · exact allSecExecOk_sound inp base shoff shnum stOff stEnd (i + 1) h j (by omega) hj
    · simp only [h1, ↓reduceIte] at h; cases h
termination_by shnum - i

private theorem secIsText_le_one (inp : List Nat) (base shoff stOff stEnd i : Nat) :
    secIsText inp base shoff stOff stEnd i ≤ 1 := by
  dsimp only [secIsText, isTextName]
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem countTextSecs_zero_imp (inp : List Nat) (base shoff shnum stOff stEnd i : Nat)
    (h : countTextSecs inp base shoff shnum stOff stEnd i = 0) :
    ∀ j, i ≤ j → j < shnum → secIsText inp base shoff stOff stEnd j = 0 := by
  intro j hij hj
  unfold countTextSecs at h
  by_cases hge : i ≥ shnum
  · omega
  · simp only [hge, ↓reduceIte] at h
    have hi0 : secIsText inp base shoff stOff stEnd i = 0 := by omega
    have hr0 : countTextSecs inp base shoff shnum stOff stEnd (i + 1) = 0 := by omega
    by_cases heq : j = i
    · subst heq; exact hi0
    · exact countTextSecs_zero_imp inp base shoff shnum stOff stEnd (i + 1) hr0 j (by omega) hj
termination_by shnum - i

private theorem findTextSec_unique (inp : List Nat) (base shoff shnum stOff stEnd i : Nat)
    (hc : countTextSecs inp base shoff shnum stOff stEnd i = 1) :
    i ≤ findTextSec inp base shoff shnum stOff stEnd i ∧
    findTextSec inp base shoff shnum stOff stEnd i < shnum ∧
    secIsText inp base shoff stOff stEnd (findTextSec inp base shoff shnum stOff stEnd i) = 1 ∧
    ∀ j, i ≤ j → j < shnum → secIsText inp base shoff stOff stEnd j = 1 →
      j = findTextSec inp base shoff shnum stOff stEnd i := by
  unfold countTextSecs at hc
  by_cases hge : i ≥ shnum
  · simp only [hge, ↓reduceIte] at hc; cases hc
  · simp only [hge, ↓reduceIte] at hc
    have hle := secIsText_le_one inp base shoff stOff stEnd i
    by_cases h1 : secIsText inp base shoff stOff stEnd i = 1
    · have hfind : findTextSec inp base shoff shnum stOff stEnd i = i := by
        unfold findTextSec; simp only [hge, h1, ↓reduceIte]
      rw [hfind]
      have hrest : countTextSecs inp base shoff shnum stOff stEnd (i + 1) = 0 := by omega
      refine ⟨Nat.le_refl i, by omega, h1, fun j hij hj htj => ?_⟩
      by_cases heq : j = i
      · exact heq
      · have hz := countTextSecs_zero_imp inp base shoff shnum stOff stEnd (i + 1) hrest j (by omega) hj
        omega
    · have hfind : findTextSec inp base shoff shnum stOff stEnd i =
          findTextSec inp base shoff shnum stOff stEnd (i + 1) := by
        conv => lhs; unfold findTextSec
        simp only [hge, h1, ↓reduceIte]
      rw [hfind]
      have hi0 : secIsText inp base shoff stOff stEnd i = 0 := by omega
      have hrest : countTextSecs inp base shoff shnum stOff stEnd (i + 1) = 1 := by omega
      have ⟨h1', h2', h3', h4'⟩ := findTextSec_unique inp base shoff shnum stOff stEnd (i + 1) hrest
      refine ⟨by omega, h2', h3', fun j hij hj htj => ?_⟩
      by_cases heq : j = i
      · subst heq; omega
      · exact h4' j (by omega) hj htj
termination_by shnum - i

private theorem allInsnsOk_sound (inp : List Nat) (textBase nInsns allow k : Nat)
    (h : allInsnsOk inp textBase nInsns allow k = 1) :
    ∀ j, k ≤ j → j < nInsns → insnOkAt inp textBase nInsns allow j = 1 := by
  intro j hkj hj
  unfold allInsnsOk at h
  by_cases hge : k ≥ nInsns
  · omega
  · simp only [hge, ↓reduceIte] at h
    by_cases h1 : insnOkAt inp textBase nInsns allow k = 1
    · simp only [h1, ↓reduceIte] at h
      by_cases heq : j = k
      · subst heq; exact h1
      · exact allInsnsOk_sound inp textBase nInsns allow (k + 1) h j (by omega) hj
    · simp only [h1, ↓reduceIte] at h; cases h
termination_by nInsns - k

private theorem needsAllowed_sound (nd allow : Nat) (h : needsAllowed nd allow ≠ 0) :
    NeedPermitted nd allow := by
  unfold needsAllowed at h
  by_cases h0 : nd = 0
  · exact Or.inl h0
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : nd = 1
    · simp only [h1, ↓reduceIte] at h
      by_cases ha : allow % 2 = 1
      · exact Or.inr (Or.inl ⟨h1, ha⟩)
      · simp only [ha, ↓reduceIte] at h; exact absurd rfl h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : nd = 2
      · simp only [h2, ↓reduceIte] at h
        by_cases ha : (allow / 2) % 2 = 1
        · exact Or.inr (Or.inr ⟨h2, ha⟩)
        · simp only [ha, ↓reduceIte] at h; exact absurd rfl h
      · simp only [h2, ↓reduceIte] at h; exact absurd rfl h

private theorem branchTargetOk_sound (w op k nInsns : Nat) (h : branchTargetOk w op k nInsns = 1) :
    BranchInBounds w op k nInsns := by
  unfold branchTargetOk at h
  constructor
  · intro h38
    simp only [h38, ↓reduceIte] at h
    by_cases hneg : w % 67108864 ≥ 33554432
    · simp only [hneg, ↓reduceIte] at h ⊢
      by_cases hk : k ≥ 67108864 - w % 67108864
      · exact hk
      · simp only [hk, ↓reduceIte] at h; cases h
    · simp only [hneg, ↓reduceIte] at h ⊢
      by_cases hk : w % 67108864 < nInsns - k
      · exact hk
      · simp only [hk, ↓reduceIte] at h; cases h
  · intro hcc
    have hne : op ≠ 38 := by omega
    simp only [hne, ↓reduceIte, hcc.1, hcc.2, and_self] at h
    by_cases hneg : w / 32 % 524288 ≥ 262144
    · simp only [hneg, ↓reduceIte] at h ⊢
      by_cases hk : k ≥ 524288 - w / 32 % 524288
      · exact hk
      · simp only [hk, ↓reduceIte] at h; cases h
    · simp only [hneg, ↓reduceIte] at h ⊢
      by_cases hk : w / 32 % 524288 < nInsns - k
      · exact hk
      · simp only [hk, ↓reduceIte] at h; cases h

theorem arm64DecodeOk_sound (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (hok : arm64DecodeOk inp = 1) : ValidArm64TextElf inp := by
  unfold arm64DecodeOk at hok
  split at hok; · cases hok
  rename_i h1
  split at hok; · cases hok
  rename_i h2
  split at hok; · cases hok
  rename_i h3
  dsimp only at hok
  split at hok; · cases hok
  rename_i h4
  dsimp only [hdrStage] at hok
  split at hok; · cases hok
  rename_i h5
  split at hok; · cases hok
  rename_i h6
  split at hok; · cases hok
  rename_i h7
  dsimp only [scanTextStage] at hok
  split at hok; · cases hok
  rename_i h8
  split at hok; · cases hok
  rename_i h9
  split at hok; · cases hok
  rename_i h10
  split at hok; · cases hok
  rename_i h11
  have hallExec : allSecExecOk inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = 1 := by
    have := allSecExecOk_le_one inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1
    omega
  have hcnt : countTextSecs inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = 1 := by
    omega
  refine {
    len_ge := by omega
    policy_ascii := by omega
    elf_magic := by omega
    elf_hdr := by omega
    shdr_bounds := by omega
    shstr_valid := by omega
    no_extra_exec := fun i hi1 hi2 hfl => by
      have hex := allSecExecOk_sound _ _ _ _ _ _ 1 hallExec i hi1 hi2
      unfold secExecOkOne at hex
      simp only [hfl, ↓reduceIte] at hex
      exact hex
    text_unique_and_decoded := ?_
  }
  let tidx := findTextSec inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1
  have ⟨ht1, ht2, ht3, ht4⟩ := findTextSec_unique _ _ _ _ _ _ 1 hcnt
  refine ⟨tidx, rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24),
          rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 32),
          ht1, ht2, ht3, ht4, by dsimp only [tidx]; omega, by dsimp only [tidx]; omega,
          rfl, rfl, by dsimp only [tidx]; omega, by dsimp only [tidx]; omega, by dsimp only [tidx]; omega, ?_⟩
  intro k hk
  have hw := rdU32_lt inp (1 + rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24) + 4 * k) hbytes
  have hio := allInsnsOk_sound inp (1 + rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24))
    (rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 32) / 4) (inp.getD 0 0 - 48) 0 hok k (Nat.zero_le k) hk
  dsimp only [insnOkAt] at hio
  split at hio; · cases hio
  rename_i hop0
  split at hio; · cases hio
  rename_i hnd0
  rcases decOpcode_nonzero_mem _ hw hop0 with ⟨r, hr, hid, hm⟩
  have ⟨hse, hndEq, _, _⟩ := decode_encode_roundtrip _ hw r hr hm
  have hperm := needsAllowed_sound (decNeeds (decOpcode _)) (inp.getD 0 0 - 48) hnd0
  rw [← hid, hndEq] at hperm
  have hbr := branchTargetOk_sound _ (decOpcode _) k _ hio
  rw [← hid] at hbr
  exact ⟨hw, r, hr, hid, hm, fun r' hr' hm' => rows_pairwise_disjoint _ hw r' r hr' hr hm' hm,
    hse, hperm, hbr⟩

theorem arm64DecodeVerdict_sound (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (h49 : arm64DecodeVerdict inp = [49, 10]) : ValidArm64TextElf inp := by
  unfold arm64DecodeVerdict arm64DecodeByte at h49
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, and_true] at h49
  split at h49
  · omega
  · split at h49
    · rename_i hok; exact arm64DecodeOk_sound inp hbytes hok
    · omega

theorem arm64DecodeVerdict_sound_of_tab (tabText : String) (htab : checkTabText tabText = true)
    (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (h49 : arm64DecodeVerdict inp = [49, 10]) :
    parseArm64Tab tabText = .ok specRows ∧ ValidArm64TextElf inp :=
  ⟨checkTabText_sound tabText htab, arm64DecodeVerdict_sound inp hbytes h49⟩

end Arm64TextModel
