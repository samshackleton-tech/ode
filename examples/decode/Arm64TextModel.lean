import Arm64Tab

/-!
# What the contract of `arm64-decode-check` means (`carol_arm64_decode.acc`)

If the program writes `1` and a new line (`arm64DecodeVerdict inp = [49, 10]`), its input is
`ValidArm64TextElf inp`:
- valid ASCII feature policy byte `inp[0] ∈ {'0', '1', '2', '3'}`,
- valid little-endian ELF64 `EM_AARCH64` (`ET_REL` or `ET_EXEC`) header & `.shstrtab`,
- zero extra `SHF_EXECINSTR` sections outside `.text` and a unique `.text` section
  (`SHT_PROGBITS`, `SHF_EXECINSTR`, nonzero 4-byte-aligned in-bounds body),
- every 4-byte instruction word `w` in `.text` matches a **unique** row
  `r ∈ Arm64Tab.specRows` (all 77 rows of `arm64.tab`), satisfies the
  round-trip encoding identity `Arm64Tab.specEncode r (Arm64Tab.decOps w r.id) = some w`,
  has `r.needs` permitted by `inp[0]`, and (for `b` / `b.cc`) targets an in-bounds
  instruction index in `.text`.
-/

namespace Arm64TextModel
open Arm64Tab

/-! ## Reading an ELF64 file

These are the definitions that `ValidArm64TextElf` uses. The contract has the same: `definitions_of` below compares them. -/

/-- The number of 16 bits at `off`, its lowest byte first. -/
def rdU16 (b : List Nat) (off : Nat) : Nat :=
  InLean.readLE b 2 off

/-- The number of 32 bits at `off`. -/
def rdU32 (b : List Nat) (off : Nat) : Nat :=
  InLean.readLE b 4 off

/-- The number of 64 bits at `off`. -/
def rdU64 (b : List Nat) (off : Nat) : Nat :=
  InLean.readLE b 8 off

/-- Where the name that begins at `pos` ends: at the first byte that is 0, or at `lim` if there is none before. -/
def cstrEnd (b : List Nat) (pos lim : Nat) : Nat :=
  if pos ≥ lim then lim
  else if b.getD pos 0 = 0 then pos
  else cstrEnd b (pos + 1) lim
termination_by lim - pos

/-- From `p` to `e` stands `.text`. -/
def isTextName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 5 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 116 ∧
     b.getD (p + 2) 0 = 101 ∧ b.getD (p + 3) 0 = 120 ∧ b.getD (p + 4) 0 = 116
  then 1 else 0

/-- Section `i` of the file that begins at byte `base` has the name `.text`. -/
def secIsText (inp : List Nat) (base shoff shstrOff shstrEnd i : Nat) : Nat :=
  let h := base + shoff + 64 * i
  let shName := rdU32 inp h
  if shName ≥ shstrEnd - shstrOff then 0
  else
    let np := base + shstrOff + shName
    let ne := cstrEnd inp np (base + shstrEnd)
    if ne < np ∨ ne ≥ base + shstrEnd then 0 else isTextName inp np ne

/-! ## What the contract of the program says -/

definitions_of (include_str "carol_arm64_decode.acc") "f18 rdU16 f1 rdU32 f15 rdU64 f3 cstrEnd f4 isTextName f12 secIsText f13 findTextSec f2 branchTargetOk f7 needsAllowed f11 insnOkAt f19 allInsnsOk f14 countTextSecs f16 secExecOkOne f17 allSecExecOk f20 scanTextStage f21 hdrStage f22 arm64DecodeOk f23 arm64DecodeByte f24 arm64DecodeVerdict"

theorem rdU16_lt (b : List Nat) (off : Nat) (hb : ∀ x ∈ b, x < 256) : rdU16 b off < 65536 := by
  have h0 : b.getD off 0 < 256 := by
    by_cases h : off < b.length
    · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hb _ (List.getElem_mem h)
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  have h1 : b.getD (off + 1) 0 < 256 := by
    by_cases h : off + 1 < b.length
    · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hb _ (List.getElem_mem h)
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  rw [rdU16, InLean.readLE_2]; omega

theorem rdU32_lt (b : List Nat) (off : Nat) (hb : ∀ x ∈ b, x < 256) : rdU32 b off < 4294967296 := by
  have h0 : InLean.readLE b 2 off < 65536 := rdU16_lt b off hb
  have h1 : InLean.readLE b 2 (off + 2) < 65536 := rdU16_lt b (off + 2) hb
  rw [rdU32, InLean.readLE_4]; omega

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

end Arm64TextModel
