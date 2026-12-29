import X86Tab

/-!
# What the contract of `x86-decode-check` means (`carol_x86_decode.acc`)

If the program writes `1` and a new line (`x86DecodeVerdict inp = [49, 10]`), its input is
`ValidX86TextElf inp`, by the rows in the text of `x86.tab` (`X86Tab.tabMatchesX86Tab`):
- valid ASCII feature policy byte `inp[0] ∈ {'0'..'9'}`,
- valid little-endian ELF64 `EM_X86_64` (`ET_REL` or `ET_EXEC`) header & `.shstrtab`,
- zero extra `SHF_EXECINSTR` sections outside `.text` and a unique `.text` section
  (`SHT_PROGBITS`, `SHF_EXECINSTR`, nonzero in-bounds body),
- the entire `.text` byte stream partitions cleanly into variable-length `1..15`-byte
  instructions (`TextDecoded`), each matching a **unique** way `w ∈ X86Tab.specWays`
  of `x86.tab` with `encodeWay w bnd = some enc`, `w.need` permitted by `inp[0]`,
  and every relative jump/branch/call targeting an in-bounds byte offset in `.text`.
-/

namespace X86TextModel
open X86Tab

/-! ## Reading an ELF64 file

These are the definitions that `ValidX86TextElf` uses. The contract has the same: `definitions_of` below compares them. -/

/-- The number of 16 bits at `off`, its lowest byte first. -/
def rdU16 (b : List Nat) (off : Nat) : Nat :=
  b.getD off 0 + 256 * b.getD (off + 1) 0

/-- The number of 32 bits at `off`. -/
def rdU32 (b : List Nat) (off : Nat) : Nat :=
  rdU16 b off + 65536 * rdU16 b (off + 2)

/-- The number of 64 bits at `off`. -/
def rdU64 (b : List Nat) (off : Nat) : Nat :=
  rdU32 b off + 4294967296 * rdU32 b (off + 4)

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

definitions_of (include_str "carol_x86_decode.acc") "f1 rdU16 f29 rdU32 f36 rdU64 f2 cstrEnd f3 isTextName f30 secIsText f31 findTextSec f8 rel32TargetOk f32 rel8TargetOk f33 branchOk f7 needsAllowed f34 allInsnsOk f35 countTextSecs f37 secExecOkOne f38 allSecExecOk f39 scanTextStage f40 hdrStage f41 x86DecodeOk f42 x86DecodeByte f43 x86DecodeVerdict"

/-! ## Declarative soundness predicate & live-table theorem -/

def NeedPermitted (nd allow : Nat) : Prop :=
  (nd = 5 ∧ 5 ≤ allow) ∨ (nd ≠ 5 ∧ 5 ≤ allow ∧ nd ≤ allow - 5) ∨ (nd ≠ 5 ∧ allow < 5 ∧ nd ≤ allow)

def Rel8InBounds (d8 nxt textBase textEnd : Nat) : Prop :=
  if d8 ≥ 128 then nxt - textBase ≥ 256 - d8 else d8 < textEnd - nxt

def Rel32InBounds (d32 nxt textBase textEnd : Nat) : Prop :=
  if d32 ≥ 2147483648 then nxt - textBase ≥ 4294967296 - d32 else d32 < textEnd - nxt

def BranchInBounds (inp : List Nat) (pos n wid textBase textEnd isExec : Nat) : Prop :=
  let nxt := pos + n
  ((wid = 76 ∨ wid = 78 ∨ wid = 80 ∨ wid = 82 ∨ wid = 84 ∨ wid = 86 ∨ wid = 88) →
    1 ≤ n ∧ Rel8InBounds (inp.getD (nxt - 1) 0) nxt textBase textEnd) ∧
  ((wid = 79 ∨ wid = 81 ∨ wid = 83 ∨ wid = 85 ∨ wid = 87 ∨ wid = 89) →
    4 ≤ n ∧ Rel32InBounds (rdU32 inp (nxt - 4)) nxt textBase textEnd) ∧
  ((isExec = 1 ∧ (wid = 73 ∨ wid = 77)) →
    4 ≤ n ∧ Rel32InBounds (rdU32 inp (nxt - 4)) nxt textBase textEnd)

inductive TextDecoded (inp : List Nat) (textBase textEnd allow isExec : Nat) : Nat → Prop where
  | done : TextDecoded inp textBase textEnd allow isExec textEnd
  | step {pos : Nat} {w : TabWay} {bnd : InstBind} {enc : List Nat}
      (hw : w ∈ specWays)
      (he : encodeWay w bnd = some enc)
      (hlo : textBase ≤ pos)
      (hlen1 : 1 ≤ enc.length)
      (hlen15 : enc.length ≤ 15)
      (hhi : pos + enc.length ≤ textEnd)
      (hslice : (inp.drop pos).take enc.length = enc)
      (huniq : ∀ w' ∈ specWays, ∀ bnd' enc',
        encodeWay w' bnd' = some enc' → pos + enc'.length ≤ inp.length →
        (inp.drop pos).take enc'.length = enc' → w' = w ∧ enc' = enc)
      (hneed : NeedPermitted w.need allow)
      (hbr : BranchInBounds inp pos enc.length w.wayId textBase textEnd isExec)
      (hrest : TextDecoded inp textBase textEnd allow isExec (pos + enc.length)) :
      TextDecoded inp textBase textEnd allow isExec pos

structure ValidX86TextElf (inp : List Nat) : Prop where
  len_ge : 65 ≤ inp.length
  policy_ascii : 48 ≤ inp.getD 0 0 ∧ inp.getD 0 0 ≤ 57
  elf_magic :
    inp.getD 1 0 = 127 ∧ inp.getD 2 0 = 69 ∧ inp.getD 3 0 = 76 ∧ inp.getD 4 0 = 70 ∧
    inp.getD 5 0 = 2 ∧ inp.getD 6 0 = 1 ∧ inp.getD 7 0 = 1
  elf_hdr :
    (rdU16 inp 17 = 1 ∨ rdU16 inp 17 = 2) ∧
    rdU16 inp 19 = 62 ∧ rdU32 inp 21 = 1 ∧ rdU16 inp 53 = 64 ∧ rdU16 inp 59 = 64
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
    let isExec := if rdU16 inp 17 = 2 then 1 else 0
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
      0 < tsz ∧ toff + tsz ≤ elfLen ∧
      TextDecoded inp (1 + toff) (1 + toff + tsz) allow isExec (1 + toff)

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

private theorem needsAllowed_sound (nd allow : Nat) (h : needsAllowed nd allow ≠ 0) :
    NeedPermitted nd allow := by
  unfold needsAllowed at h
  by_cases h5 : nd = 5
  · simp only [h5, ↓reduceIte] at h
    by_cases ha : allow ≥ 5
    · exact Or.inl ⟨h5, ha⟩
    · simp only [ha, ↓reduceIte] at h; exact absurd rfl h
  · simp only [h5, ↓reduceIte] at h
    by_cases ha : allow ≥ 5
    · simp only [ha, ↓reduceIte] at h
      by_cases hle : nd ≤ allow - 5
      · exact Or.inr (Or.inl ⟨h5, ha, hle⟩)
      · simp only [hle, ↓reduceIte] at h; exact absurd rfl h
    · simp only [ha, ↓reduceIte] at h
      by_cases hle : nd ≤ allow
      · exact Or.inr (Or.inr ⟨h5, by omega, hle⟩)
      · simp only [hle, ↓reduceIte] at h; exact absurd rfl h

private theorem rel8TargetOk_sound {d8 nxt textBase textEnd : Nat}
    (h : rel8TargetOk d8 nxt textBase textEnd ≠ 0) : Rel8InBounds d8 nxt textBase textEnd := by
  unfold rel8TargetOk at h; unfold Rel8InBounds
  by_cases hneg : d8 ≥ 128
  · simp only [hneg, ↓reduceIte] at h ⊢
    by_cases hc : nxt - textBase ≥ 256 - d8
    · exact hc
    · simp only [hc, ↓reduceIte] at h; exact absurd rfl h
  · simp only [hneg, ↓reduceIte] at h ⊢
    by_cases hc : d8 < textEnd - nxt
    · exact hc
    · simp only [hc, ↓reduceIte] at h; exact absurd rfl h

private theorem rel32TargetOk_sound {d32 nxt textBase textEnd : Nat}
    (h : rel32TargetOk d32 nxt textBase textEnd ≠ 0) : Rel32InBounds d32 nxt textBase textEnd := by
  unfold rel32TargetOk at h; unfold Rel32InBounds
  by_cases hneg : d32 ≥ 2147483648
  · simp only [hneg, ↓reduceIte] at h ⊢
    by_cases hc : nxt - textBase ≥ 4294967296 - d32
    · exact hc
    · simp only [hc, ↓reduceIte] at h; exact absurd rfl h
  · simp only [hneg, ↓reduceIte] at h ⊢
    by_cases hc : d32 < textEnd - nxt
    · exact hc
    · simp only [hc, ↓reduceIte] at h; exact absurd rfl h

private theorem branchOk_sound {inp : List Nat} {pos n wid textBase textEnd isExec : Nat}
    (h : branchOk inp pos n wid textBase textEnd isExec ≠ 0) :
    BranchInBounds inp pos n wid textBase textEnd isExec := by
  unfold branchOk at h; unfold BranchInBounds; dsimp only at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro hw1
    simp only [hw1, ↓reduceIte] at h
    by_cases hn : n ≥ 1
    · simp only [hn, ↓reduceIte] at h; exact ⟨hn, rel8TargetOk_sound h⟩
    · simp only [hn, ↓reduceIte] at h; exact absurd rfl h
  · intro hw2
    have hnot1 : ¬(wid = 76 ∨ wid = 78 ∨ wid = 80 ∨ wid = 82 ∨ wid = 84 ∨ wid = 86 ∨ wid = 88) := by omega
    simp only [hnot1, hw2, ↓reduceIte] at h
    by_cases hn : n ≥ 4
    · simp only [hn, ↓reduceIte] at h; exact ⟨hn, rel32TargetOk_sound h⟩
    · simp only [hn, ↓reduceIte] at h; exact absurd rfl h
  · intro hw3
    have hnot1 : ¬(wid = 76 ∨ wid = 78 ∨ wid = 80 ∨ wid = 82 ∨ wid = 84 ∨ wid = 86 ∨ wid = 88) := by omega
    have hnot2 : ¬(wid = 79 ∨ wid = 81 ∨ wid = 83 ∨ wid = 85 ∨ wid = 87 ∨ wid = 89) := by omega
    simp only [hnot1, hnot2, hw3, ↓reduceIte] at h
    by_cases hn : n ≥ 4
    · simp only [hn, ↓reduceIte] at h; exact ⟨hn, rel32TargetOk_sound h⟩
    · simp only [hn, ↓reduceIte] at h; exact absurd rfl h

private theorem allInsnsOk_sound (tabText : String) (htab : tabMatchesX86Tab tabText = true)
    {inp : List Nat} (hb : ∀ x ∈ inp, x < 256)
    (pos textBase textEnd allow isExec : Nat)
    (hlo : textBase ≤ pos) (hhi : pos ≤ textEnd) (hend : textEnd ≤ inp.length)
    (h : allInsnsOk inp pos textBase textEnd allow isExec = 1) :
    TextDecoded inp textBase textEnd allow isExec pos := by
  by_cases hdone : pos = textEnd
  · subst hdone; exact .done
  · have hlt : pos < textEnd := by omega
    unfold allInsnsOk at h
    have hnge : ¬(pos ≥ textEnd) := by omega
    simp only [hnge, ↓reduceIte] at h
    by_cases hbad : decOne inp pos = 0 ∨ decOne inp pos % 16 = 0 ∨ pos + decOne inp pos % 16 > textEnd
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, ↓reduceIte] at h
      have hnz : decOne inp pos ≠ 0 := by intro hz; exact hbad (Or.inl hz)
      by_cases hnd : needsAllowed ((decOne inp pos / 16) % 16) allow = 0
      · simp only [hnd, ↓reduceIte] at h; cases h
      · simp only [hnd, ↓reduceIte] at h
        by_cases hbr : branchOk inp pos (decOne inp pos % 16) ((decOne inp pos / 256) % 256) textBase textEnd isExec = 0
        · simp only [hbr, ↓reduceIte] at h; cases h
        · simp only [hbr, ↓reduceIte] at h
          rcases (x86_decode_sound_of_tab tabText htab hb hnz).2 with
            ⟨w, hw, bnd, enc, hr, hl1, hl15, _, he, hslice, huniq⟩
          have ⟨hwid_lt, _, hneed_lt⟩ := specWays_bounds hw
          have hf := packRes_fields (r := w.rowId) (w := w.wayId) (n := w.need) (l := enc.length)
            (by omega) hneed_lt hwid_lt
          dsimp only at hf
          rw [hr] at hbad hnd hbr h
          rw [hf.1] at hbad hbr h
          rw [hf.2.1] at hnd
          rw [hf.2.2.1] at hbr
          have hpos_next : pos + enc.length ≤ textEnd := by omega
          have hrest := allInsnsOk_sound tabText htab hb (pos + enc.length) textBase textEnd allow isExec
            (by omega) hpos_next hend h
          exact .step hw he hlo hl1 hl15 hpos_next hslice huniq
            (needsAllowed_sound w.need allow hnd) (branchOk_sound hbr) hrest
termination_by textEnd - pos

theorem x86DecodeOk_sound_of_tab (tabText : String) (htab : tabMatchesX86Tab tabText = true)
    {inp : List Nat} (hb : ∀ x ∈ inp, x < 256) (h : x86DecodeOk inp = 1) :
    parseX86Tab tabText = .ok specWays ∧ ValidX86TextElf inp := by
  refine ⟨tabMatchesX86Tab_sound htab, ?_⟩
  unfold x86DecodeOk at h
  by_cases h1 : inp.length < 65 ∨ inp.getD 0 0 < 48 ∨ inp.getD 0 0 > 57
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : inp.getD 1 0 ≠ 127 ∨ inp.getD 2 0 ≠ 69 ∨ inp.getD 3 0 ≠ 76 ∨ inp.getD 4 0 ≠ 70
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : inp.getD 5 0 ≠ 2 ∨ inp.getD 6 0 ≠ 1 ∨ inp.getD 7 0 ≠ 1
  · simp only [h3, ↓reduceIte] at h; cases h
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : (rdU16 inp 17 ≠ 1 ∧ rdU16 inp 17 ≠ 2) ∨ rdU16 inp 19 ≠ 62 ∨
      rdU32 inp 21 ≠ 1 ∨ rdU16 inp 53 ≠ 64 ∨ rdU16 inp 59 ≠ 64
  · simp only [h4, ↓reduceIte] at h; cases h
  simp only [h4, ↓reduceIte] at h
  unfold hdrStage at h
  by_cases h5 : rdU16 inp 61 < 2 ∨ rdU16 inp 61 > 64 ∨ rdU64 inp 41 < 64 ∨
      rdU64 inp 41 > inp.length - 1 ∨ 64 * rdU16 inp 61 > inp.length - 1 - rdU64 inp 41 ∨
      rdU16 inp 63 = 0 ∨ rdU16 inp 63 ≥ rdU16 inp 61
  · simp only [h5, ↓reduceIte] at h; cases h
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : rdU32 inp (1 + rdU64 inp 41 + 4) ≠ 0 ∨
      rdU64 inp (1 + rdU64 inp 41 + 8) ≠ 0 ∨ rdU64 inp (1 + rdU64 inp 41 + 32) ≠ 0
  · simp only [h6, ↓reduceIte] at h; cases h
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : rdU32 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 4) ≠ 3 ∨
      rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32) = 0 ∨
      rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) > inp.length - 1 ∨
      rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32) >
        inp.length - 1 - rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24)
  · simp only [h7, ↓reduceIte] at h; cases h
  simp only [h7, ↓reduceIte] at h
  unfold scanTextStage at h
  by_cases h8 : allSecExecOk inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = 0
  · simp only [h8, ↓reduceIte] at h; cases h
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : countTextSecs inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 ≠ 1
  · rw [iteT h9] at h; cases h
  rw [iteF h9] at h
  have hcnt : countTextSecs inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = 1 := by omega
  have ⟨ht1, ht2, ht3, ht4⟩ := findTextSec_unique inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 hcnt
  have ht_ok : ¬(findTextSec inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = 0 ∨
      findTextSec inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 ≥ rdU16 inp 61) := by omega
  simp only [ht_ok, ↓reduceIte] at h
  generalize htidx_eq : findTextSec inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = tidx at ht1 ht2 ht3 ht4 h
  by_cases h10 : rdU32 inp (1 + rdU64 inp 41 + 64 * tidx + 4) ≠ 1 ∨
      (rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 8) / 4) % 2 ≠ 1 ∨
      rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 32) = 0 ∨
      rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24) > inp.length - 1 ∨
      rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 32) >
        inp.length - 1 - rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24)
  · simp only [h10, ↓reduceIte] at h; cases h
  simp only [h10, ↓reduceIte] at h
  have hase : allSecExecOk inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 = 1 := by
    have := allSecExecOk_le_one inp 1 (rdU64 inp 41) (rdU16 inp 61)
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
      (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
       rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1
    omega
  refine
    { len_ge := by omega
      policy_ascii := by omega
      elf_magic := by omega
      elf_hdr := by omega
      shdr_bounds := by dsimp only; omega
      shstr_valid := by dsimp only; omega
      no_extra_exec := fun i hi1 hi2 hex => by
        have h1 := allSecExecOk_sound inp 1 (rdU64 inp 41) (rdU16 inp 61)
          (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24))
          (rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 24) +
           rdU64 inp (1 + rdU64 inp 41 + 64 * rdU16 inp 63 + 32)) 1 hase i hi1 hi2
        unfold secExecOkOne at h1; simp only [hex, ↓reduceIte] at h1; exact h1
      text_unique_and_decoded := by
        refine ⟨tidx, rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24),
          rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 32), ht1, ht2, ht3, ht4,
          by omega, by omega, rfl, rfl, by omega, by omega, ?_⟩
        exact allInsnsOk_sound tabText htab hb
          (1 + rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24))
          (1 + rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24))
          (1 + rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 24) +
           rdU64 inp (1 + rdU64 inp 41 + 64 * tidx + 32))
          (inp.getD 0 0 - 48) (if rdU16 inp 17 = 2 then 1 else 0)
          (Nat.le_refl _) (by omega) (by omega) h }

theorem x86DecodeVerdict_sound_of_tab (tabText : String) (htab : tabMatchesX86Tab tabText = true)
    {inp : List Nat} (hb : ∀ x ∈ inp, x < 256) (h : x86DecodeVerdict inp = [49, 10]) :
    parseX86Tab tabText = .ok specWays ∧ ValidX86TextElf inp := by
  have h0 : x86DecodeByte inp 0 = 49 := by
    have : x86DecodeVerdict inp = [x86DecodeByte inp 0, x86DecodeByte inp 1] := rfl
    rw [this] at h; injection h
  unfold x86DecodeByte at h0
  simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at h0
  by_cases hok : x86DecodeOk inp = 1
  · exact x86DecodeOk_sound_of_tab tabText htab hb hok
  · simp only [hok, ↓reduceIte] at h0; cases h0

end X86TextModel
