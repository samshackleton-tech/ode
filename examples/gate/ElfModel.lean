/-!
Independent pure-Lean model of little-endian ELF64 relocatable object (`ET_REL`)
structural validation for Carol's delivery gate (`examples/gate/elf_gate.ode`).

1. Defines the declarative specification `ValidElf64ETRel elf want oclOff oclSz`
   capturing every structural, hook, executable-section, symbol-table,
   export-name (`"accord_" ++ want`), relocation, and `.accord` bound invariant.
2. Defines computable mirrors of the 39 canonical definitions `f0 .. f38`
   of contract `2cozvwl4kcg7dbadukz2ag3z2ldhyocmihxzxs2mkycyrb2pafpa`.
3. Proves `elfGateOut_sound`: whenever `elfGateOut elf want` has byte 0 equal
   to `1`, `ValidElf64ETRel elf want (rdU64 out 8) (rdU64 out 16)` holds.
-/

namespace GateElf

/-! ## Little-endian unsigned integer readers -/

def rdU16 (b : List Nat) (off : Nat) : Nat :=
  b.getD off 0 + 256 * b.getD (off + 1) 0

def rdU32 (b : List Nat) (off : Nat) : Nat :=
  rdU16 b off + 65536 * rdU16 b (off + 2)

def rdU64 (b : List Nat) (off : Nat) : Nat :=
  rdU32 b off + 4294967296 * rdU32 b (off + 4)

/-- Slice of bytes `[lo .. hi)` extracted from `b`. -/
def byteRange (b : List Nat) (lo hi : Nat) : List Nat :=
  (List.range (hi - lo)).map fun k => b.getD (lo + k) 0

/-- NUL-terminated string scanner in `[pos .. lim)` (returns `lim` if no NUL byte). -/
def cstrEnd (b : List Nat) (pos lim : Nat) : Nat :=
  if h : pos < lim then
    if b.getD pos 0 = 0 then pos
    else cstrEnd b (pos + 1) lim
  else lim
termination_by lim - pos

theorem cstrEnd_ge (b : List Nat) (pos lim : Nat) (hle : pos ≤ lim) :
    pos ≤ cstrEnd b pos lim := by
  unfold cstrEnd
  split
  · rename_i hlt
    split
    · omega
    · have ih := cstrEnd_ge b (pos + 1) lim (by omega)
      omega
  · omega
termination_by lim - pos

theorem cstrEnd_le (b : List Nat) (pos lim : Nat) (hle : pos ≤ lim) :
    cstrEnd b pos lim ≤ lim := by
  unfold cstrEnd
  split
  · rename_i hlt
    split
    · omega
    · exact cstrEnd_le b (pos + 1) lim (by omega)
  · omega
termination_by lim - pos

theorem cstrEnd_is_nul (b : List Nat) (pos lim : Nat) (hle : pos ≤ lim)
    (hlt : cstrEnd b pos lim < lim) :
    b.getD (cstrEnd b pos lim) 0 = 0 ∧
    ∀ k, pos ≤ k → k < cstrEnd b pos lim → b.getD k 0 ≠ 0 := by
  by_cases hpl : pos < lim
  · rw [cstrEnd, dite_eq_left_iff.mpr (fun h => absurd hpl h)] at hlt ⊢
    by_cases hz : b.getD pos 0 = 0
    · simp only [hz, ↓reduceIte] at hlt ⊢
      exact ⟨trivial, fun k hk1 hk2 => by omega⟩
    · simp only [hz, ↓reduceIte] at hlt ⊢
      have ⟨hz', hno'⟩ := cstrEnd_is_nul b (pos + 1) lim (by omega) hlt
      refine ⟨hz', fun k hk1 hk2 => ?_⟩
      by_cases hk : k = pos
      · subst hk; exact hz
      · exact hno' k (by omega) hk2
  · rw [cstrEnd, dite_eq_right_iff.mpr (fun h => absurd h hpl)] at hlt; omega
termination_by lim - pos

/-! ## ASCII byte constants and name predicates -/

def asciiBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

def textBytes : List Nat := [46, 116, 101, 120, 116]                                    -- ".text"
def rodataBytes : List Nat := [46, 114, 111, 100, 97, 116, 97]                          -- ".rodata"
def oclBytes : List Nat := [46, 97, 99, 99, 111, 114, 100]                              -- ".accord"
def proofBytes : List Nat := [46, 97, 99, 99, 111, 114, 100, 46, 112, 114, 111, 111, 102] -- ".accord.proof"
def odePrefix : List Nat := [97, 99, 99, 111, 114, 100, 95]                             -- "accord_"

def forbiddenHookExact : List (List Nat) :=
  [ [46, 105, 110, 105, 116],                                                           -- ".init"
    [46, 102, 105, 110, 105],                                                           -- ".fini"
    [46, 99, 116, 111, 114, 115],                                                       -- ".ctors"
    [46, 100, 116, 111, 114, 115],                                                      -- ".dtors"
    [46, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121],                                -- ".init_array"
    [46, 102, 105, 110, 105, 95, 97, 114, 114, 97, 121],                                -- ".fini_array"
    [46, 112, 114, 101, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121] ]                -- ".preinit_array"

def forbiddenHookPrefixes : List (List Nat) :=
  [ [46, 99, 116, 111, 114, 115, 46],                                                   -- ".ctors."
    [46, 100, 116, 111, 114, 115, 46],                                                  -- ".dtors."
    [46, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121, 46],                            -- ".init_array."
    [46, 102, 105, 110, 105, 95, 97, 114, 114, 97, 121, 46],                            -- ".fini_array."
    [46, 112, 114, 101, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121, 46] ]            -- ".preinit_array."

def IsHookSectionName (nm : List Nat) : Prop :=
  nm ∈ forbiddenHookExact ∨ ∃ pfx ∈ forbiddenHookPrefixes, pfx <+: nm

def AllowedRelaType (mach rType : Nat) : Prop :=
  if mach = 62 then rType = 4 ∨ rType = 2
  else rType = 283 ∨ rType = 282 ∨ rType = 275 ∨ rType = 277

/-! ## Computable mirrors of the canonical `.accord` functions `f0 .. f38` -/

def isTextName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 5 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 116 ∧ b.getD (p + 2) 0 = 101 ∧
     b.getD (p + 3) 0 = 120 ∧ b.getD (p + 4) 0 = 116
  then 1 else 0

def isRodataName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 7 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 114 ∧ b.getD (p + 2) 0 = 111 ∧
     b.getD (p + 3) 0 = 100 ∧ b.getD (p + 4) 0 = 97 ∧ b.getD (p + 5) 0 = 116 ∧ b.getD (p + 6) 0 = 97
  then 1 else 0

def isOclName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 7 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 97 ∧ b.getD (p + 2) 0 = 99 ∧
     b.getD (p + 3) 0 = 99 ∧ b.getD (p + 4) 0 = 111 ∧ b.getD (p + 5) 0 = 114 ∧
     b.getD (p + 6) 0 = 100
  then 1 else 0

def isProofName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 13 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 97 ∧ b.getD (p + 2) 0 = 99 ∧
     b.getD (p + 3) 0 = 99 ∧ b.getD (p + 4) 0 = 111 ∧ b.getD (p + 5) 0 = 114 ∧
     b.getD (p + 6) 0 = 100 ∧ b.getD (p + 7) 0 = 46 ∧ b.getD (p + 8) 0 = 112 ∧
     b.getD (p + 9) 0 = 114 ∧ b.getD (p + 10) 0 = 111 ∧ b.getD (p + 11) 0 = 111 ∧
     b.getD (p + 12) 0 = 102
  then 1 else 0

def isHookShort (b : List Nat) (p e : Nat) : Nat :=
  let n := e - p
  if n = 5 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 105 ∧ b.getD (p + 2) 0 = 110 ∧
     b.getD (p + 3) 0 = 105 ∧ b.getD (p + 4) 0 = 116 then 1
  else if n = 5 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 102 ∧ b.getD (p + 2) 0 = 105 ∧
          b.getD (p + 3) 0 = 110 ∧ b.getD (p + 4) 0 = 105 then 1
  else if n ≥ 6 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 99 ∧ b.getD (p + 2) 0 = 116 ∧
          b.getD (p + 3) 0 = 111 ∧ b.getD (p + 4) 0 = 114 ∧ b.getD (p + 5) 0 = 115 then
    if n = 6 then 1 else if b.getD (p + 6) 0 = 46 then 1 else 0
  else if n ≥ 6 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 100 ∧ b.getD (p + 2) 0 = 116 ∧
          b.getD (p + 3) 0 = 111 ∧ b.getD (p + 4) 0 = 114 ∧ b.getD (p + 5) 0 = 115 then
    if n = 6 then 1 else if b.getD (p + 6) 0 = 46 then 1 else 0
  else 0

def isArrayTail (b : List Nat) (p e : Nat) : Nat :=
  let n := e - p
  if n ≥ 6 ∧ b.getD p 0 = 95 ∧ b.getD (p + 1) 0 = 97 ∧ b.getD (p + 2) 0 = 114 ∧
     b.getD (p + 3) 0 = 114 ∧ b.getD (p + 4) 0 = 97 ∧ b.getD (p + 5) 0 = 121 then
    if n = 6 then 1 else if b.getD (p + 6) 0 = 46 then 1 else 0
  else 0

def isHookArray (b : List Nat) (p e : Nat) : Nat :=
  let n := e - p
  if n ≥ 11 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 105 ∧ b.getD (p + 2) 0 = 110 ∧
     b.getD (p + 3) 0 = 105 ∧ b.getD (p + 4) 0 = 116 then
    isArrayTail b (p + 5) e
  else if n ≥ 11 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 102 ∧ b.getD (p + 2) 0 = 105 ∧
          b.getD (p + 3) 0 = 110 ∧ b.getD (p + 4) 0 = 105 then
    isArrayTail b (p + 5) e
  else if n ≥ 14 ∧ b.getD p 0 = 46 ∧ b.getD (p + 1) 0 = 112 ∧ b.getD (p + 2) 0 = 114 ∧
          b.getD (p + 3) 0 = 101 ∧ b.getD (p + 4) 0 = 105 ∧ b.getD (p + 5) 0 = 110 ∧
          b.getD (p + 6) 0 = 105 ∧ b.getD (p + 7) 0 = 116 then
    isArrayTail b (p + 8) e
  else 0

def isHookName (b : List Nat) (p e : Nat) : Nat :=
  if isHookShort b p e = 1 ∨ isHookArray b p e = 1 then 1 else 0

def eqCidAt (b : List Nat) (p : Nat) (want : List Nat) (i : Nat) : Nat :=
  if h : i < 52 then
    if b.getD (p + i) 0 = want.getD i 0 then eqCidAt b p want (i + 1) else 0
  else 1
termination_by 52 - i

def isOdeCidName (b : List Nat) (p e : Nat) (want : List Nat) : Nat :=
  if e - p = 59 ∧ b.getD p 0 = 97 ∧ b.getD (p + 1) 0 = 99 ∧
     b.getD (p + 2) 0 = 99 ∧ b.getD (p + 3) 0 = 111 ∧
     b.getD (p + 4) 0 = 114 ∧ b.getD (p + 5) 0 = 100 ∧ b.getD (p + 6) 0 = 95 then
    eqCidAt b (p + 7) want 0
  else 0

def hdrCheckTbl (elf : List Nat) (e_shoff e_shnum e_shstr : Nat) : Nat :=
  if e_shnum < 2 ∨ e_shnum > 64 then 0
  else if e_shoff < 64 ∨ e_shoff > elf.length ∨ 64 * e_shnum > elf.length - e_shoff then 0
  else if e_shstr = 0 ∨ e_shstr ≥ e_shnum then 0
  else
    let s0_ty := rdU32 elf (e_shoff + 4)
    let s0_fl := rdU64 elf (e_shoff + 8)
    let s0_sz := rdU64 elf (e_shoff + 32)
    let st_hdr := e_shoff + 64 * e_shstr
    let st_ty := rdU32 elf (st_hdr + 4)
    let st_off := rdU64 elf (st_hdr + 24)
    let st_sz := rdU64 elf (st_hdr + 32)
    if s0_ty ≠ 0 ∨ s0_fl ≠ 0 ∨ s0_sz ≠ 0 then 0
    else if st_ty ≠ 3 ∨ st_sz = 0 ∨ st_off > elf.length ∨ st_sz > elf.length - st_off then 0
    else 1

def hdrOk (elf : List Nat) : Nat :=
  if elf.length < 64 then 0
  else if elf.getD 0 0 ≠ 127 ∨ elf.getD 1 0 ≠ 69 ∨ elf.getD 2 0 ≠ 76 ∨ elf.getD 3 0 ≠ 70 then 0
  else if elf.getD 4 0 ≠ 2 ∨ elf.getD 5 0 ≠ 1 ∨ elf.getD 6 0 ≠ 1 then 0
  else
    let e_type := rdU16 elf 16
    let e_mach := rdU16 elf 18
    let e_ver := rdU32 elf 20
    let e_ehsz := rdU16 elf 52
    let e_shent := rdU16 elf 58
    if e_type ≠ 1 ∨ (e_mach ≠ 62 ∧ e_mach ≠ 183) ∨ e_ver ≠ 1 ∨ e_ehsz ≠ 64 ∨ e_shent ≠ 64 then 0
    else hdrCheckTbl elf (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62)

def secCheckBody (elf : List Nat) (shoff shnum h sh_type sh_flags sh_size np ne : Nat) : Nat :=
  if sh_type = 14 ∨ sh_type = 15 ∨ sh_type = 16 ∨ isHookName elf np ne = 1 then 0
  else if (sh_flags / 4) % 2 = 1 ∧ isTextName elf np ne = 0 then 0
  else if isTextName elf np ne = 1 then
    if sh_type = 1 ∧ sh_size > 0 ∧ sh_flags % 2 = 0 ∧ (sh_flags / 4) % 2 = 1 then 1 else 0
  else if isOclName elf np ne = 1 then
    if sh_type = 1 ∧ sh_flags = 0 ∧ sh_size > 0 ∧ sh_size ≤ 1048576 then 1 else 0
  else if isProofName elf np ne = 1 then
    if sh_type = 1 ∧ sh_flags = 0 ∧ sh_size > 0 then 1 else 0
  else if isRodataName elf np ne = 1 then
    if sh_type = 1 ∧ sh_flags % 2 = 0 ∧ (sh_flags / 4) % 2 = 0 then 1 else 0
  else if sh_type = 2 then
    let sh_link := rdU32 elf (h + 40)
    let sh_ent := rdU64 elf (h + 56)
    if sh_ent = 24 ∧ sh_size ≥ 24 ∧ sh_size % 24 = 0 ∧ sh_link > 0 ∧ sh_link < shnum then
      let lh := shoff + 64 * sh_link
      let lty := rdU32 elf (lh + 4)
      let loff := rdU64 elf (lh + 24)
      let lsz := rdU64 elf (lh + 32)
      if lty = 3 ∧ lsz > 0 ∧ loff ≤ elf.length ∧ lsz ≤ elf.length - loff then 1 else 0
    else 0
  else 1

def secOkOne (elf : List Nat) (shoff shnum shstr_off shstr_end i : Nat) : Nat :=
  let h := shoff + 64 * i
  let sh_name := rdU32 elf h
  let sh_type := rdU32 elf (h + 4)
  let sh_flags := rdU64 elf (h + 8)
  let sh_off := rdU64 elf (h + 24)
  let sh_size := rdU64 elf (h + 32)
  let body_ok := if sh_type = 8 then 1 else if sh_off ≤ elf.length ∧ sh_size ≤ elf.length - sh_off then 1 else 0
  if body_ok = 0 then 0
  else if sh_name ≥ shstr_end - shstr_off then 0
  else
    let np := shstr_off + sh_name
    let ne := cstrEnd elf np shstr_end
    if ne < np ∨ ne ≥ shstr_end then 0
    else secCheckBody elf shoff shnum h sh_type sh_flags sh_size np ne

def allSecsOk (elf : List Nat) (shoff shnum shstr_off shstr_end i : Nat) : Nat :=
  if _h : i < shnum then
    if secOkOne elf shoff shnum shstr_off shstr_end i = 1 then
      allSecsOk elf shoff shnum shstr_off shstr_end (i + 1)
    else 0
  else 1
termination_by shnum - i

def secIsKind (elf : List Nat) (shoff shstr_off shstr_end i kind : Nat) : Nat :=
  let h := shoff + 64 * i
  let sh_name := rdU32 elf h
  let sh_type := rdU32 elf (h + 4)
  if kind = 3 then if sh_type = 2 then 1 else 0
  else if sh_name ≥ shstr_end - shstr_off then 0
  else
    let np := shstr_off + sh_name
    let ne := cstrEnd elf np shstr_end
    if ne < np ∨ ne ≥ shstr_end then 0
    else if kind = 0 then isTextName elf np ne
    else if kind = 1 then isOclName elf np ne
    else if kind = 2 then isProofName elf np ne
    else isRodataName elf np ne

def countSecKind (elf : List Nat) (shoff shnum shstr_off shstr_end kind i : Nat) : Nat :=
  if _h : i < shnum then
    secIsKind elf shoff shstr_off shstr_end i kind +
      countSecKind elf shoff shnum shstr_off shstr_end kind (i + 1)
  else 0
termination_by shnum - i

def findSecKind (elf : List Nat) (shoff shnum shstr_off shstr_end kind i : Nat) : Nat :=
  if h : i < shnum then
    if secIsKind elf shoff shstr_off shstr_end i kind = 1 then i
    else findSecKind elf shoff shnum shstr_off shstr_end kind (i + 1)
  else shnum
termination_by shnum - i

def sym0Ok (elf : List Nat) (sym_off : Nat) : Nat :=
  if rdU32 elf sym_off = 0 ∧ elf.getD (sym_off + 4) 0 = 0 ∧
     rdU16 elf (sym_off + 6) = 0 ∧ rdU64 elf (sym_off + 8) = 0 ∧ rdU64 elf (sym_off + 16) = 0
  then 1 else 0

def symOkOne (elf : List Nat) (sym_off str_off str_end text_idx text_sz : Nat)
    (want : List Nat) (k : Nat) : Nat :=
  let e := sym_off + 24 * k
  let st_name := rdU32 elf e
  let st_info := elf.getD (e + 4) 0
  let st_bind := st_info / 16
  let st_type := st_info % 16
  let st_shndx := rdU16 elf (e + 6)
  let st_val := rdU64 elf (e + 8)
  let st_sz := rdU64 elf (e + 16)
  if st_name ≥ str_end - str_off then 0
  else
    let np := str_off + st_name
    let ne := cstrEnd elf np str_end
    if ne < np ∨ ne ≥ str_end then 0
    else if st_bind > 2 ∨ st_shndx = 0 then 0
    else if st_bind > 0 then
      if st_bind = 1 ∧ st_type = 2 ∧ st_shndx = text_idx ∧
         st_sz > 0 ∧ st_val ≤ text_sz ∧ st_sz ≤ text_sz - st_val ∧
         isOdeCidName elf np ne want = 1
      then 1 else 0
    else if st_shndx = text_idx then
      if st_type = 3 then 1
      else if st_type = 2 ∧ ne > np ∧ st_val ≤ text_sz ∧ st_sz ≤ text_sz - st_val then 1
      else 0
    else 1

def allSymsOk (elf : List Nat) (sym_off nsyms str_off str_end text_idx text_sz : Nat)
    (want : List Nat) (k : Nat) : Nat :=
  if h : k < nsyms then
    if symOkOne elf sym_off str_off str_end text_idx text_sz want k = 1 then
      allSymsOk elf sym_off nsyms str_off str_end text_idx text_sz want (k + 1)
    else 0
  else 1
termination_by nsyms - k

def countNonlocalSyms (elf : List Nat) (sym_off nsyms k : Nat) : Nat :=
  if h : k < nsyms then
    (if elf.getD (sym_off + 24 * k + 4) 0 / 16 > 0 then 1 else 0) +
      countNonlocalSyms elf sym_off nsyms (k + 1)
  else 0
termination_by nsyms - k

def relaTypeOk (machine r_type : Nat) : Nat :=
  if machine = 62 then if r_type = 4 ∨ r_type = 2 then 1 else 0
  else if r_type = 283 ∨ r_type = 282 ∨ r_type = 275 ∨ r_type = 277 then 1 else 0

def relaEntryOk (elf : List Nat) (machine rela_off text_sz nsyms r : Nat) : Nat :=
  let e := rela_off + 24 * r
  let r_off := rdU64 elf e
  let r_type := rdU32 elf (e + 8)
  let r_sym := rdU32 elf (e + 12)
  if text_sz ≥ 4 ∧ r_off ≤ text_sz - 4 ∧ r_sym > 0 ∧ r_sym < nsyms ∧ relaTypeOk machine r_type = 1
  then 1 else 0

def allRelaEntriesOk (elf : List Nat) (machine rela_off nrel text_sz nsyms r : Nat) : Nat :=
  if h : r < nrel then
    if relaEntryOk elf machine rela_off text_sz nsyms r = 1 then
      allRelaEntriesOk elf machine rela_off nrel text_sz nsyms (r + 1)
    else 0
  else 1
termination_by nrel - r

def relaSecOkOne (elf : List Nat) (machine shoff shnum shstr_off shstr_end
    text_idx text_sz sym_idx nsyms i : Nat) : Nat :=
  let h := shoff + 64 * i
  let sh_type := rdU32 elf (h + 4)
  let sh_off := rdU64 elf (h + 24)
  let sh_size := rdU64 elf (h + 32)
  let sh_link := rdU32 elf (h + 40)
  let sh_info := rdU32 elf (h + 44)
  let sh_ent := rdU64 elf (h + 56)
  let tgt_ro := if sh_info > 0 ∧ sh_info < shnum then secIsKind elf shoff shstr_off shstr_end sh_info 4 else 0
  if sh_type = 9 then
    if sh_info = text_idx ∨ tgt_ro = 1 then 0 else 1
  else if sh_type = 4 then
    if tgt_ro = 1 then 0
    else if sh_info = text_idx then
      if sh_link = sym_idx ∧ sh_ent = 24 ∧ sh_off ≤ elf.length ∧
         sh_size ≤ elf.length - sh_off ∧ sh_size % 24 = 0 then
        allRelaEntriesOk elf machine sh_off (sh_size / 24) text_sz nsyms 0
      else 0
    else 1
  else 1

def allRelasOk (elf : List Nat) (machine shoff shnum shstr_off shstr_end
    text_idx text_sz sym_idx nsyms i : Nat) : Nat :=
  if h : i < shnum then
    if relaSecOkOne elf machine shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms i = 1 then
      allRelasOk elf machine shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms (i + 1)
    else 0
  else 1
termination_by shnum - i

def elfSymsRelasStage (elf want : List Nat) (e_mach e_shoff e_shnum shstr_off shstr_end
    text_idx ocl_idx sym_idx : Nat) : Nat :=
  if text_idx = 0 ∨ text_idx ≥ e_shnum ∨ ocl_idx = 0 ∨ ocl_idx ≥ e_shnum ∨
     sym_idx = 0 ∨ sym_idx ≥ e_shnum then 0
  else
    let text_sz := rdU64 elf (e_shoff + 64 * text_idx + 32)
    let ocl_off := rdU64 elf (e_shoff + 64 * ocl_idx + 24)
    let ocl_sz := rdU64 elf (e_shoff + 64 * ocl_idx + 32)
    let sym_hdr := e_shoff + 64 * sym_idx
    let sym_off := rdU64 elf (sym_hdr + 24)
    let sym_sz := rdU64 elf (sym_hdr + 32)
    let str_idx := rdU32 elf (sym_hdr + 40)
    if ocl_off > elf.length ∨ ocl_sz = 0 ∨ ocl_sz > 1048576 ∨ ocl_sz > elf.length - ocl_off then 0
    else if sym_off > elf.length ∨ sym_sz < 24 ∨ sym_sz > elf.length - sym_off ∨ sym_sz % 24 ≠ 0 then 0
    else if str_idx = 0 ∨ str_idx ≥ e_shnum then 0
    else
      let nsyms := sym_sz / 24
      let str_hdr := e_shoff + 64 * str_idx
      let str_off := rdU64 elf (str_hdr + 24)
      let str_sz := rdU64 elf (str_hdr + 32)
      if str_off > elf.length ∨ str_sz = 0 ∨ str_sz > elf.length - str_off then 0
      else
        let str_end := str_off + str_sz
        if sym0Ok elf sym_off = 0 then 0
        else if allSymsOk elf sym_off nsyms str_off str_end text_idx text_sz want 1 = 0 then 0
        else if countNonlocalSyms elf sym_off nsyms 1 ≠ 1 then 0
        else if allRelasOk elf e_mach e_shoff e_shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms 1 = 0 then 0
        else 1

def elfSecsStage (elf want : List Nat) (e_mach e_shoff e_shnum shstr_off shstr_end : Nat) : Nat :=
  if allSecsOk elf e_shoff e_shnum shstr_off shstr_end 1 = 0 then 0
  else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 0 1 ≠ 1 then 0
  else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 1 1 ≠ 1 then 0
  else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 2 1 ≠ 1 then 0
  else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 3 1 ≠ 1 then 0
  else
    elfSymsRelasStage elf want e_mach e_shoff e_shnum shstr_off shstr_end
      (findSecKind elf e_shoff e_shnum shstr_off shstr_end 0 1)
      (findSecKind elf e_shoff e_shnum shstr_off shstr_end 1 1)
      (findSecKind elf e_shoff e_shnum shstr_off shstr_end 3 1)

def elfHdrStage (elf want : List Nat) (e_mach e_shoff e_shnum e_shstr : Nat) : Nat :=
  if e_shnum < 2 ∨ e_shnum > 64 ∨ e_shoff < 64 ∨ e_shoff > elf.length ∨
     64 * e_shnum > elf.length - e_shoff ∨ e_shstr = 0 ∨ e_shstr ≥ e_shnum then 0
  else
    let st_hdr := e_shoff + 64 * e_shstr
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_sz := rdU64 elf (st_hdr + 32)
    if shstr_off > elf.length ∨ shstr_sz = 0 ∨ shstr_sz > elf.length - shstr_off then 0
    else elfSecsStage elf want e_mach e_shoff e_shnum shstr_off (shstr_off + shstr_sz)

def elfGateOk (elf want : List Nat) : Nat :=
  if hdrOk elf = 0 ∨ elf.length < 64 then 0
  else elfHdrStage elf want (rdU16 elf 18) (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62)

def elfOclHdrStage (elf : List Nat) (e_shoff e_shnum e_shstr : Nat) : Nat :=
  if e_shnum < 2 ∨ e_shnum > 64 ∨ e_shoff < 64 ∨ e_shoff > elf.length ∨
     64 * e_shnum > elf.length - e_shoff ∨ e_shstr = 0 ∨ e_shstr ≥ e_shnum then 0
  else
    let st_hdr := e_shoff + 64 * e_shstr
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_sz := rdU64 elf (st_hdr + 32)
    if shstr_off > elf.length ∨ shstr_sz = 0 ∨ shstr_sz > elf.length - shstr_off then 0
    else
      let ocl_idx := findSecKind elf e_shoff e_shnum shstr_off (shstr_off + shstr_sz) 1 1
      if ocl_idx = 0 ∨ ocl_idx ≥ e_shnum then 0 else e_shoff + 64 * ocl_idx

def elfOclHdrOff (elf : List Nat) : Nat :=
  if hdrOk elf = 0 ∨ elf.length < 64 then 0
  else elfOclHdrStage elf (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62)

def elfGateByte (elf want : List Nat) (j : Nat) : Nat :=
  let h := elfOclHdrOff elf
  if elfGateOk elf want = 0 ∨ h = 0 ∨ h + 40 > elf.length then 0
  else if j = 0 then 1
  else if j < 8 then 0
  else elf.getD (h + 16 + j) 0

def elfGateOut (elf want : List Nat) : List Nat :=
  (List.range 24).map fun j => elfGateByte elf want j

/-! ## Declarative ELF64 ET_REL validity specification & soundness proof -/

/-- Declarative specification of a valid little-endian ELF64 relocatable object
    accepted by Carol's delivery gate for contract ID `want` (52 bytes),
    locating its unique `.accord` section at `[oclOff .. oclOff + oclSz)`. -/
structure ValidElf64ETRel (elf want : List Nat) (oclOff oclSz : Nat) : Prop where
  len_ge_64 : 64 ≤ elf.length
  magic : elf.getD 0 0 = 127 ∧ elf.getD 1 0 = 69 ∧ elf.getD 2 0 = 76 ∧ elf.getD 3 0 = 70
  class_data_ver : elf.getD 4 0 = 2 ∧ elf.getD 5 0 = 1 ∧ elf.getD 6 0 = 1
  et_rel : rdU16 elf 16 = 1
  machine : rdU16 elf 18 = 62 ∨ rdU16 elf 18 = 183
  elf_ver : rdU32 elf 20 = 1
  ehsize_64 : rdU16 elf 52 = 64
  shentsize_64 : rdU16 elf 58 = 64
  shnum_bounds : 2 ≤ rdU16 elf 60 ∧ rdU16 elf 60 ≤ 64
  shoff_bounds : 64 ≤ rdU64 elf 40 ∧ rdU64 elf 40 + 64 * rdU16 elf 60 ≤ elf.length
  shstrndx_bounds : 0 < rdU16 elf 62 ∧ rdU16 elf 62 < rdU16 elf 60
  sec0_null :
    rdU32 elf (rdU64 elf 40 + 4) = 0 ∧
    rdU64 elf (rdU64 elf 40 + 8) = 0 ∧
    rdU64 elf (rdU64 elf 40 + 32) = 0
  shstrtab_valid :
    let st_hdr := rdU64 elf 40 + 64 * rdU16 elf 62
    rdU32 elf (st_hdr + 4) = 3 ∧
    0 < rdU64 elf (st_hdr + 32) ∧
    rdU64 elf (st_hdr + 24) + rdU64 elf (st_hdr + 32) ≤ elf.length
  all_sections_valid :
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    ∀ i, 1 ≤ i → i < shnum →
      let h := shoff + 64 * i
      let sh_name := rdU32 elf h
      let sh_type := rdU32 elf (h + 4)
      let sh_flags := rdU64 elf (h + 8)
      let sh_off := rdU64 elf (h + 24)
      let sh_size := rdU64 elf (h + 32)
      (sh_type = 8 ∨ sh_off + sh_size ≤ elf.length) ∧
      sh_name < shstr_end - shstr_off ∧
      let np := shstr_off + sh_name
      let ne := cstrEnd elf np shstr_end
      ne < shstr_end ∧
      sh_type ≠ 14 ∧ sh_type ≠ 15 ∧ sh_type ≠ 16 ∧
      ¬ IsHookSectionName (byteRange elf np ne) ∧
      ((sh_flags / 4) % 2 = 1 → byteRange elf np ne = textBytes)
  unique_required_sections :
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    countSecKind elf shoff shnum shstr_off shstr_end 0 1 = 1 ∧
    countSecKind elf shoff shnum shstr_off shstr_end 1 1 = 1 ∧
    countSecKind elf shoff shnum shstr_off shstr_end 2 1 = 1 ∧
    countSecKind elf shoff shnum shstr_off shstr_end 3 1 = 1
  ocl_section_bounds :
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let ocl_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
    0 < ocl_idx ∧ ocl_idx < shnum ∧
    rdU64 elf (shoff + 64 * ocl_idx + 24) = oclOff ∧
    rdU64 elf (shoff + 64 * ocl_idx + 32) = oclSz ∧
    0 < oclSz ∧ oclSz ≤ 1048576 ∧ oclOff + oclSz ≤ elf.length
  symtab_and_exports_valid :
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
    let sym_idx := findSecKind elf shoff shnum shstr_off shstr_end 3 1
    let text_sz := rdU64 elf (shoff + 64 * text_idx + 32)
    let sym_hdr := shoff + 64 * sym_idx
    let sym_off := rdU64 elf (sym_hdr + 24)
    let sym_sz := rdU64 elf (sym_hdr + 32)
    let str_idx := rdU32 elf (sym_hdr + 40)
    let str_hdr := shoff + 64 * str_idx
    let str_off := rdU64 elf (str_hdr + 24)
    let str_end := str_off + rdU64 elf (str_hdr + 32)
    let nsyms := sym_sz / 24
    0 < text_idx ∧ text_idx < shnum ∧ 0 < sym_idx ∧ sym_idx < shnum ∧
    sym_sz ≥ 24 ∧ sym_sz % 24 = 0 ∧ sym_off + sym_sz ≤ elf.length ∧
    0 < str_idx ∧ str_idx < shnum ∧ str_off < str_end ∧ str_end ≤ elf.length ∧
    sym0Ok elf sym_off = 1 ∧
    countNonlocalSyms elf sym_off nsyms 1 = 1 ∧
    ∀ k, 1 ≤ k → k < nsyms →
      let e := sym_off + 24 * k
      let st_name := rdU32 elf e
      let st_info := elf.getD (e + 4) 0
      let st_bind := st_info / 16
      let st_type := st_info % 16
      let st_shndx := rdU16 elf (e + 6)
      let st_val := rdU64 elf (e + 8)
      let st_sz := rdU64 elf (e + 16)
      st_name < str_end - str_off ∧
      let np := str_off + st_name
      let ne := cstrEnd elf np str_end
      ne < str_end ∧
      st_bind ≤ 2 ∧ st_shndx ≠ 0 ∧
      (st_bind > 0 →
        st_bind = 1 ∧ st_type = 2 ∧ st_shndx = text_idx ∧
        0 < st_sz ∧ st_val + st_sz ≤ text_sz ∧
        byteRange elf np ne = odePrefix ++ want) ∧
      (st_bind = 0 → st_shndx = text_idx →
        st_type = 3 ∨ (st_type = 2 ∧ np < ne ∧ st_val + st_sz ≤ text_sz))
  relocations_valid :
    let e_mach := rdU16 elf 18
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
    let sym_idx := findSecKind elf shoff shnum shstr_off shstr_end 3 1
    let text_sz := rdU64 elf (shoff + 64 * text_idx + 32)
    let sym_sz := rdU64 elf (shoff + 64 * sym_idx + 32)
    let nsyms := sym_sz / 24
    ∀ i, 1 ≤ i → i < shnum →
      let h := shoff + 64 * i
      let sh_type := rdU32 elf (h + 4)
      let sh_off := rdU64 elf (h + 24)
      let sh_size := rdU64 elf (h + 32)
      let sh_link := rdU32 elf (h + 40)
      let sh_info := rdU32 elf (h + 44)
      let sh_ent := rdU64 elf (h + 56)
      (sh_type = 9 → sh_info ≠ text_idx) ∧
      (sh_type = 4 → sh_info = text_idx →
        sh_link = sym_idx ∧ sh_ent = 24 ∧ sh_size % 24 = 0 ∧ sh_off + sh_size ≤ elf.length ∧
        ∀ r, r < sh_size / 24 →
          let e := sh_off + 24 * r
          let r_off := rdU64 elf e
          let r_type := rdU32 elf (e + 8)
          let r_sym := rdU32 elf (e + 12)
          r_off + 4 ≤ text_sz ∧ 0 < r_sym ∧ r_sym < nsyms ∧ AllowedRelaType e_mach r_type)

/-! ## Helper lemmas bridging computable scanners to declarative properties -/

theorem byteRange_len (b : List Nat) (lo hi : Nat) :
    (byteRange b lo hi).length = hi - lo := by
  simp [byteRange]

theorem isTextName_eq (b : List Nat) (p e : Nat) (h : isTextName b p e = 1) :
    byteRange b p e = textBytes := by
  unfold isTextName at h
  split at h
  · rename_i hc
    rcases hc with ⟨hl, h0, h1, h2, h3, h4⟩
    apply List.ext_getElem
    · simp [byteRange, textBytes, hl]
    · intro k hk1 hk2
      rw [byteRange_len] at hk1
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · simpa [byteRange, textBytes] using h0
      · simpa [byteRange, textBytes] using h1
      · simpa [byteRange, textBytes] using h2
      · simpa [byteRange, textBytes] using h3
      · simpa [byteRange, textBytes] using h4
  · simp at h

private theorem eqCidAt_imp (b want : List Nat) (p : Nat) :
    ∀ i, i ≤ 52 → eqCidAt b p want i = 1 → ∀ k, i ≤ k → k < 52 → b.getD (p + k) 0 = want.getD k 0 := by
  intro i hi h
  unfold eqCidAt at h
  split at h
  · rename_i hlt
    split at h
    · rename_i heq
      intro k hk1 hk2
      by_cases hki : k = i
      · subst hki; exact heq
      · exact eqCidAt_imp b want p (i + 1) (by omega) h k (by omega) hk2
    · simp at h
  · intro k hk1 hk2; omega
termination_by i _ _ => 52 - i

private theorem isOdeCidName_eq (b want : List Nat) (p e : Nat) (hw : want.length = 52)
    (h : isOdeCidName b p e want = 1) :
    byteRange b p e = odePrefix ++ want := by
  unfold isOdeCidName at h
  split at h
  · rename_i hc
    rcases hc with ⟨hl, h0, h1, h2, h3, h4, h5, h6⟩
    have hcid := eqCidAt_imp b want (p + 7) 0 (by decide) h
    apply List.ext_getElem
    · simp [byteRange, odePrefix, hw, hl]
    · intro k hk1 hk2
      rw [byteRange_len] at hk1
      by_cases hk7 : k < 7
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [byteRange, odePrefix] using h0
        · simpa [byteRange, odePrefix] using h1
        · simpa [byteRange, odePrefix] using h2
        · simpa [byteRange, odePrefix] using h3
        · simpa [byteRange, odePrefix] using h4
        · simpa [byteRange, odePrefix] using h5
        · simpa [byteRange, odePrefix] using h6
      · have hk52 : k - 7 < 52 := by omega
        have heq := hcid (k - 7) (by omega) hk52
        have hadd : p + 7 + (k - 7) = p + k := by omega
        rw [hadd] at heq
        have hgetw : want.getD (k - 7) 0 = want[k - 7]'(by omega) := by
          simp [List.getD, show k - 7 < want.length by omega]
        rw [hgetw] at heq
        simp only [byteRange, List.getElem_map, List.getElem_range]
        rw [List.getElem_append_right (by simp [odePrefix]; omega)]
        simpa [odePrefix] using heq
  · simp at h

private theorem byteRange_getD (b : List Nat) (p e k : Nat) (hk : k < e - p) :
    (byteRange b p e)[k]'(by rw [byteRange_len]; exact hk) = b.getD (p + k) 0 := by
  simp [byteRange]

private theorem isArrayTail_of_eq (b : List Nat) (p e : Nat)
    (h : byteRange b p e = [95, 97, 114, 114, 97, 121] ∨
         [95, 97, 114, 114, 97, 121, 46] <+: byteRange b p e) :
    isArrayTail b p e = 1 := by
  rcases h with heq | hpfx
  · have hl : e - p = 6 := by have := congrArg List.length heq; simpa [byteRange] using this
    have hg (k : Nat) (hk : k < 6) : b.getD (p + k) 0 = ([95, 97, 114, 114, 97, 121] : List Nat)[k]'hk := by
      have h1 := byteRange_getD b p e k (by omega)
      rw [← h1]; simp [heq]
    have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
    unfold isArrayTail; dsimp only
    rw [hl, h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide)]
    simp
  · obtain ⟨rest, hrest⟩ := hpfx
    have hl : e - p ≥ 7 := by have := congrArg List.length hrest; simp [byteRange] at this; omega
    have hg (k : Nat) (hk : k < 7) : b.getD (p + k) 0 = ([95, 97, 114, 114, 97, 121, 46] : List Nat)[k]'hk := by
      have h1 := byteRange_getD b p e k (by omega)
      rw [← h1]
      have h2 : ([95, 97, 114, 114, 97, 121, 46] ++ rest)[k]'(by simp; omega) =
          ([95, 97, 114, 114, 97, 121, 46] : List Nat)[k]'hk := List.getElem_append_left hk
      simpa [← hrest] using h2
    have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
    unfold isArrayTail; dsimp only
    rw [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide), hg 6 (by decide)]
    simp [show e - p ≥ 6 by omega, show e - p ≠ 6 by omega]

private theorem byteRange_drop (b : List Nat) (p e k : Nat) (_hk : p + k ≤ e) :
    (byteRange b p e).drop k = byteRange b (p + k) e := by
  apply List.ext_getElem
  · simp [byteRange]; omega
  · intro i hi1 hi2
    simp only [List.getElem_drop, byteRange, List.getElem_map, List.getElem_range]
    congr 1; omega

theorem not_hook_of_isHookName_zero (b : List Nat) (p e : Nat) (hle : p ≤ e)
    (h0 : isHookName b p e = 0) : ¬ IsHookSectionName (byteRange b p e) := by
  have hs0 : isHookShort b p e ≠ 1 := fun hs => by unfold isHookName at h0; simp [hs] at h0
  have ha0 : isHookArray b p e ≠ 1 := fun ha => by unfold isHookName at h0; simp [ha] at h0
  intro hhook
  have check_exact (L : List Nat) (heq : byteRange b p e = L) :
      e - p = L.length ∧ ∀ k (hk : k < L.length), b.getD (p + k) 0 = L[k]'hk := by
    have hl : e - p = L.length := by have := congrArg List.length heq; simpa [byteRange] using this
    refine ⟨hl, fun k hk => ?_⟩
    rw [← byteRange_getD b p e k (by omega)]; simp [heq]
  have check_pfx (L : List Nat) (hpfx : L <+: byteRange b p e) :
      e - p ≥ L.length ∧ ∀ k (hk : k < L.length), b.getD (p + k) 0 = L[k]'hk := by
    obtain ⟨t, ht⟩ := hpfx
    have hl : e - p ≥ L.length := by have := congrArg List.length ht; simp [byteRange] at this; omega
    refine ⟨hl, fun k hk => ?_⟩
    rw [← byteRange_getD b p e k (by omega)]
    have h2 : (L ++ t)[k]'(by simp; omega) = L[k]'hk := List.getElem_append_left hk
    simpa [← ht] using h2
  rcases hhook with hex | ⟨pfx, hp_mem, hp_pfx⟩
  · simp only [forbiddenHookExact, List.mem_cons, List.not_mem_nil, or_false] at hex
    rcases hex with heq | heq | heq | heq | heq | heq | heq
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      apply hs0; unfold isHookShort; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]; simp
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      apply hs0; unfold isHookShort; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]; simp
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      apply hs0; unfold isHookShort; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide)]; simp
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      apply hs0; unfold isHookShort; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide)]; simp
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      have htail : byteRange b (p + 5) e = [95, 97, 114, 114, 97, 121] := by
        rw [← byteRange_drop b p e 5 (by omega), heq]; rfl
      apply ha0; unfold isHookArray; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
      simpa using isArrayTail_of_eq b (p + 5) e (Or.inl htail)
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      have htail : byteRange b (p + 5) e = [95, 97, 114, 114, 97, 121] := by
        rw [← byteRange_drop b p e 5 (by omega), heq]; rfl
      apply ha0; unfold isHookArray; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
      simpa using isArrayTail_of_eq b (p + 5) e (Or.inl htail)
    · obtain ⟨hl, hg⟩ := check_exact _ heq; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      have htail : byteRange b (p + 8) e = [95, 97, 114, 114, 97, 121] := by
        rw [← byteRange_drop b p e 8 (by omega), heq]; rfl
      apply ha0; unfold isHookArray; dsimp only
      rw [hl, h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide),
          hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
      simpa using isArrayTail_of_eq b (p + 8) e (Or.inl htail)
  · simp only [forbiddenHookPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨hl, hg⟩ := check_pfx _ hp_pfx; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      apply hs0; unfold isHookShort; dsimp only
      rw [h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide), hg 6 (by decide)]
      simp [show e - p ≥ 6 by omega, show e - p ≠ 5 by omega, show e - p ≠ 6 by omega]
    · obtain ⟨hl, hg⟩ := check_pfx _ hp_pfx; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      apply hs0; unfold isHookShort; dsimp only
      rw [h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide), hg 6 (by decide)]
      simp [show e - p ≥ 6 by omega, show e - p ≠ 5 by omega, show e - p ≠ 6 by omega]
    · obtain ⟨hl, hg⟩ := check_pfx _ hp_pfx; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      have htail : [95, 97, 114, 114, 97, 121, 46] <+: byteRange b (p + 5) e := by
        obtain ⟨t, ht⟩ := hp_pfx; refine ⟨t, ?_⟩
        rw [← byteRange_drop b p e 5 (by omega), ← ht]; rfl
      apply ha0; unfold isHookArray; dsimp only
      rw [h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
      simp [show e - p ≥ 11 by omega, isArrayTail_of_eq b (p + 5) e (Or.inr htail)]
    · obtain ⟨hl, hg⟩ := check_pfx _ hp_pfx; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      have htail : [95, 97, 114, 114, 97, 121, 46] <+: byteRange b (p + 5) e := by
        obtain ⟨t, ht⟩ := hp_pfx; refine ⟨t, ?_⟩
        rw [← byteRange_drop b p e 5 (by omega), ← ht]; rfl
      apply ha0; unfold isHookArray; dsimp only
      rw [h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
      simp [show e - p ≥ 11 by omega, isArrayTail_of_eq b (p + 5) e (Or.inr htail)]
    · obtain ⟨hl, hg⟩ := check_pfx _ hp_pfx; dsimp [List.length] at hl
      have h0' := hg 0 (by decide); simp only [Nat.add_zero] at h0'
      have htail : [95, 97, 114, 114, 97, 121, 46] <+: byteRange b (p + 8) e := by
        obtain ⟨t, ht⟩ := hp_pfx; refine ⟨t, ?_⟩
        rw [← byteRange_drop b p e 8 (by omega), ← ht]; rfl
      apply ha0; unfold isHookArray; dsimp only
      rw [h0', hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide),
          hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
      simp [show e - p ≥ 14 by omega, isArrayTail_of_eq b (p + 8) e (Or.inr htail)]

private theorem allSecsOk_imp (elf : List Nat) (shoff shnum shstr_off shstr_end : Nat) :
    ∀ i, allSecsOk elf shoff shnum shstr_off shstr_end i = 1 →
      ∀ j, i ≤ j → j < shnum → secOkOne elf shoff shnum shstr_off shstr_end j = 1 := by
  intro i h
  unfold allSecsOk at h
  split at h
  · rename_i hlt
    split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hji : j = i
      · subst hji; exact h1
      · exact allSecsOk_imp elf shoff shnum shstr_off shstr_end (i + 1) h j (by omega) hj2
    · simp at h
  · intro j hj1 hj2; omega
termination_by i _ => shnum - i

private theorem allSymsOk_imp (elf : List Nat) (sym_off nsyms str_off str_end text_idx text_sz : Nat)
    (want : List Nat) :
    ∀ k, allSymsOk elf sym_off nsyms str_off str_end text_idx text_sz want k = 1 →
      ∀ j, k ≤ j → j < nsyms → symOkOne elf sym_off str_off str_end text_idx text_sz want j = 1 := by
  intro k h
  unfold allSymsOk at h
  split at h
  · rename_i hlt
    split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk; exact h1
      · exact allSymsOk_imp elf sym_off nsyms str_off str_end text_idx text_sz want (k + 1) h j (by omega) hj2
    · simp at h
  · intro j hj1 hj2; omega
termination_by k _ => nsyms - k

private theorem allRelaEntriesOk_imp (elf : List Nat) (mach rela_off nrel text_sz nsyms : Nat) :
    ∀ r, allRelaEntriesOk elf mach rela_off nrel text_sz nsyms r = 1 →
      ∀ j, r ≤ j → j < nrel → relaEntryOk elf mach rela_off text_sz nsyms j = 1 := by
  intro r h
  unfold allRelaEntriesOk at h
  split at h
  · rename_i hlt
    split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hjr : j = r
      · subst hjr; exact h1
      · exact allRelaEntriesOk_imp elf mach rela_off nrel text_sz nsyms (r + 1) h j (by omega) hj2
    · simp at h
  · intro j hj1 hj2; omega
termination_by r _ => nrel - r

private theorem allRelasOk_imp (elf : List Nat) (mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms : Nat) :
    ∀ i, allRelasOk elf mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms i = 1 →
      ∀ j, i ≤ j → j < shnum →
        relaSecOkOne elf mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms j = 1 := by
  intro i h
  unfold allRelasOk at h
  split at h
  · rename_i hlt
    split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hji : j = i
      · subst hji; exact h1
      · exact allRelasOk_imp elf mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms (i + 1) h j (by omega) hj2
    · simp at h
  · intro j hj1 hj2; omega
termination_by i _ => shnum - i

private theorem allSecsOk_01 (elf : List Nat) (shoff shnum shstr_off shstr_end : Nat) :
    ∀ i, allSecsOk elf shoff shnum shstr_off shstr_end i = 0 ∨
         allSecsOk elf shoff shnum shstr_off shstr_end i = 1 := by
  intro i; unfold allSecsOk; split
  · split
    · exact allSecsOk_01 elf shoff shnum shstr_off shstr_end (i + 1)
    · left; rfl
  · right; rfl
termination_by i => shnum - i

private theorem allSymsOk_01 (elf : List Nat) (sym_off nsyms str_off str_end text_idx text_sz : Nat)
    (want : List Nat) :
    ∀ k, allSymsOk elf sym_off nsyms str_off str_end text_idx text_sz want k = 0 ∨
         allSymsOk elf sym_off nsyms str_off str_end text_idx text_sz want k = 1 := by
  intro k; unfold allSymsOk; split
  · split
    · exact allSymsOk_01 elf sym_off nsyms str_off str_end text_idx text_sz want (k + 1)
    · left; rfl
  · right; rfl
termination_by k => nsyms - k

private theorem allRelasOk_01 (elf : List Nat) (mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms : Nat) :
    ∀ i, allRelasOk elf mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms i = 0 ∨
         allRelasOk elf mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms i = 1 := by
  intro i; unfold allRelasOk; split
  · split
    · exact allRelasOk_01 elf mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms (i + 1)
    · left; rfl
  · right; rfl
termination_by i => shnum - i

private theorem secOkOne_imp (elf : List Nat) (shoff shnum shstr_off shstr_end i : Nat)
    (hs1 : secOkOne elf shoff shnum shstr_off shstr_end i = 1) :
    let h := shoff + 64 * i
    let sh_name := rdU32 elf h
    let sh_type := rdU32 elf (h + 4)
    let sh_flags := rdU64 elf (h + 8)
    let sh_off := rdU64 elf (h + 24)
    let sh_size := rdU64 elf (h + 32)
    (sh_type = 8 ∨ sh_off + sh_size ≤ elf.length) ∧
    sh_name < shstr_end - shstr_off ∧
    let np := shstr_off + sh_name
    let ne := cstrEnd elf np shstr_end
    ne < shstr_end ∧
    sh_type ≠ 14 ∧ sh_type ≠ 15 ∧ sh_type ≠ 16 ∧
    ¬ IsHookSectionName (byteRange elf np ne) ∧
    ((sh_flags / 4) % 2 = 1 → byteRange elf np ne = textBytes) := by
  unfold secOkOne at hs1; dsimp only at hs1 ⊢
  generalize hs_ty : rdU32 elf (shoff + 64 * i + 4) = sh_type at hs1 ⊢
  generalize hs_nm : rdU32 elf (shoff + 64 * i) = sh_name at hs1 ⊢
  generalize hs_fl : rdU64 elf (shoff + 64 * i + 8) = sh_flags at hs1 ⊢
  generalize hs_of : rdU64 elf (shoff + 64 * i + 24) = sh_off at hs1 ⊢
  generalize hs_sz : rdU64 elf (shoff + 64 * i + 32) = sh_size at hs1 ⊢
  have hbody : sh_type = 8 ∨ sh_off + sh_size ≤ elf.length := by
    by_cases ht8 : sh_type = 8
    · exact Or.inl ht8
    · by_cases hbo : sh_off ≤ elf.length ∧ sh_size ≤ elf.length - sh_off
      · exact Or.inr (by omega)
      · simp only [ht8, hbo, ↓reduceIte] at hs1; exact absurd hs1 (by decide)
  have hbo1 : (if sh_type = 8 then 1 else if sh_off ≤ elf.length ∧ sh_size ≤ elf.length - sh_off then 1 else 0) = 1 := by
    rcases hbody with ht8 | hle
    · simp [ht8]
    · split <;> simp [show sh_off ≤ elf.length ∧ sh_size ≤ elf.length - sh_off by omega]
  simp only [hbo1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hs1
  have hnm_lt : sh_name < shstr_end - shstr_off := by
    by_cases hc : sh_name ≥ shstr_end - shstr_off
    · simp only [hc, ↓reduceIte] at hs1; exact absurd hs1 (by decide)
    · omega
  simp only [show ¬(sh_name ≥ shstr_end - shstr_off) by omega, ↓reduceIte] at hs1
  have hne : shstr_off + sh_name ≤ cstrEnd elf (shstr_off + sh_name) shstr_end ∧
      cstrEnd elf (shstr_off + sh_name) shstr_end < shstr_end := by
    by_cases hc : cstrEnd elf (shstr_off + sh_name) shstr_end < shstr_off + sh_name ∨
        cstrEnd elf (shstr_off + sh_name) shstr_end ≥ shstr_end
    · simp only [hc, ↓reduceIte] at hs1; exact absurd hs1 (by decide)
    · omega
  simp only [show ¬(cstrEnd elf (shstr_off + sh_name) shstr_end < shstr_off + sh_name ∨
      cstrEnd elf (shstr_off + sh_name) shstr_end ≥ shstr_end) by omega, ↓reduceIte] at hs1
  unfold secCheckBody at hs1
  have hnohook : sh_type ≠ 14 ∧ sh_type ≠ 15 ∧ sh_type ≠ 16 ∧
      isHookName elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) = 0 := by
    by_cases hc : sh_type = 14 ∨ sh_type = 15 ∨ sh_type = 16 ∨
        isHookName elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) = 1
    · simp only [hc, ↓reduceIte] at hs1; exact absurd hs1 (by decide)
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have hne1 : isHookName elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) ≠ 1 := by omega
      unfold isHookName at hne1 ⊢
      split at hne1
      · exact absurd rfl hne1
      · rename_i hneg; simp only [hneg, ↓reduceIte]
  simp only [show ¬(sh_type = 14 ∨ sh_type = 15 ∨ sh_type = 16 ∨
      isHookName elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) = 1) by omega,
      ↓reduceIte] at hs1
  have hexec : (sh_flags / 4) % 2 = 1 → byteRange elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) = textBytes := by
    intro hf
    have ht1 : isTextName elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) = 1 := by
      by_cases ht0 : isTextName elf (shstr_off + sh_name) (cstrEnd elf (shstr_off + sh_name) shstr_end) = 0
      · simp only [hf, ht0, and_self, ↓reduceIte] at hs1; exact absurd hs1 (by decide)
      · unfold isTextName at ht0 ⊢
        split at ht0
        · rename_i hpos; exact ite_eq_left_iff.mpr fun h => absurd hpos h
        · exact absurd rfl ht0
    exact isTextName_eq _ _ _ ht1
  exact ⟨hbody, hnm_lt, hne.2, hnohook.1, hnohook.2.1, hnohook.2.2.1,
    not_hook_of_isHookName_zero _ _ _ hne.1 hnohook.2.2.2, hexec⟩

private theorem symOkOne_imp (elf want : List Nat) (hw : want.length = 52)
    (sym_off str_off str_end text_idx text_sz k : Nat)
    (hsk : symOkOne elf sym_off str_off str_end text_idx text_sz want k = 1) :
    let e := sym_off + 24 * k
    let st_name := rdU32 elf e
    let st_info := elf.getD (e + 4) 0
    let st_bind := st_info / 16
    let st_type := st_info % 16
    let st_shndx := rdU16 elf (e + 6)
    let st_val := rdU64 elf (e + 8)
    let st_sz := rdU64 elf (e + 16)
    st_name < str_end - str_off ∧
    let np := str_off + st_name
    let ne := cstrEnd elf np str_end
    ne < str_end ∧
    st_bind ≤ 2 ∧ st_shndx ≠ 0 ∧
    (st_bind > 0 →
      st_bind = 1 ∧ st_type = 2 ∧ st_shndx = text_idx ∧
      0 < st_sz ∧ st_val + st_sz ≤ text_sz ∧
      byteRange elf np ne = odePrefix ++ want) ∧
    (st_bind = 0 → st_shndx = text_idx →
      st_type = 3 ∨ (st_type = 2 ∧ np < ne ∧ st_val + st_sz ≤ text_sz)) := by
  unfold symOkOne at hsk; dsimp only at hsk ⊢
  generalize hnm : rdU32 elf (sym_off + 24 * k) = st_name at hsk ⊢
  generalize hbi : elf.getD (sym_off + 24 * k + 4) 0 / 16 = st_bind at hsk ⊢
  generalize hty : elf.getD (sym_off + 24 * k + 4) 0 % 16 = st_type at hsk ⊢
  generalize hsh : rdU16 elf (sym_off + 24 * k + 6) = st_shndx at hsk ⊢
  generalize hva : rdU64 elf (sym_off + 24 * k + 8) = st_val at hsk ⊢
  generalize hsz : rdU64 elf (sym_off + 24 * k + 16) = st_sz at hsk ⊢
  have hnm_lt : st_name < str_end - str_off := by
    by_cases hc : st_name ≥ str_end - str_off
    · simp only [hc, ↓reduceIte] at hsk; exact absurd hsk (by decide)
    · omega
  simp only [show ¬(st_name ≥ str_end - str_off) by omega, ↓reduceIte] at hsk
  have hne : str_off + st_name ≤ cstrEnd elf (str_off + st_name) str_end ∧
      cstrEnd elf (str_off + st_name) str_end < str_end := by
    by_cases hc : cstrEnd elf (str_off + st_name) str_end < str_off + st_name ∨
        cstrEnd elf (str_off + st_name) str_end ≥ str_end
    · simp only [hc, ↓reduceIte] at hsk; exact absurd hsk (by decide)
    · omega
  simp only [show ¬(cstrEnd elf (str_off + st_name) str_end < str_off + st_name ∨
      cstrEnd elf (str_off + st_name) str_end ≥ str_end) by omega, ↓reduceIte] at hsk
  have hbs : st_bind ≤ 2 ∧ st_shndx ≠ 0 := by
    by_cases hc : st_bind > 2 ∨ st_shndx = 0
    · simp only [hc, ↓reduceIte] at hsk; exact absurd hsk (by decide)
    · omega
  simp only [show ¬(st_bind > 2 ∨ st_shndx = 0) by omega, ↓reduceIte] at hsk
  refine ⟨hnm_lt, hne.2, hbs.1, hbs.2, ?_, ?_⟩
  · intro hnl
    simp only [hnl, ↓reduceIte] at hsk
    by_cases hc : st_bind = 1 ∧ st_type = 2 ∧ st_shndx = text_idx ∧
        st_sz > 0 ∧ st_val ≤ text_sz ∧ st_sz ≤ text_sz - st_val ∧
        isOdeCidName elf (str_off + st_name) (cstrEnd elf (str_off + st_name) str_end) want = 1
    · exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, by omega, isOdeCidName_eq _ _ _ _ hw hc.2.2.2.2.2.2⟩
    · simp only [hc, ↓reduceIte] at hsk; exact absurd hsk (by decide)
  · intro hb0 htxt
    simp only [show ¬(st_bind > 0) by omega, htxt, ↓reduceIte] at hsk
    by_cases ht3 : st_type = 3
    · exact Or.inl ht3
    · simp only [ht3, ↓reduceIte] at hsk
      by_cases ht2 : st_type = 2 ∧ cstrEnd elf (str_off + st_name) str_end > str_off + st_name ∧
          st_val ≤ text_sz ∧ st_sz ≤ text_sz - st_val
      · exact Or.inr ⟨ht2.1, ht2.2.1, by omega⟩
      · simp only [ht2, ↓reduceIte] at hsk; exact absurd hsk (by decide)

private theorem relaSecOkOne_imp (elf : List Nat) (e_mach shoff shnum shstr_off shstr_end
    text_idx text_sz sym_idx nsyms i : Nat)
    (hri : relaSecOkOne elf e_mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms i = 1) :
    let h := shoff + 64 * i
    let sh_type := rdU32 elf (h + 4)
    let sh_off := rdU64 elf (h + 24)
    let sh_size := rdU64 elf (h + 32)
    let sh_link := rdU32 elf (h + 40)
    let sh_info := rdU32 elf (h + 44)
    let sh_ent := rdU64 elf (h + 56)
    (sh_type = 9 → sh_info ≠ text_idx) ∧
    (sh_type = 4 → sh_info = text_idx →
      sh_link = sym_idx ∧ sh_ent = 24 ∧ sh_size % 24 = 0 ∧ sh_off + sh_size ≤ elf.length ∧
      ∀ r, r < sh_size / 24 →
        let e := sh_off + 24 * r
        let r_off := rdU64 elf e
        let r_type := rdU32 elf (e + 8)
        let r_sym := rdU32 elf (e + 12)
        r_off + 4 ≤ text_sz ∧ 0 < r_sym ∧ r_sym < nsyms ∧ AllowedRelaType e_mach r_type) := by
  unfold relaSecOkOne at hri; dsimp only at hri ⊢
  generalize hty : rdU32 elf (shoff + 64 * i + 4) = sh_type at hri ⊢
  generalize hof : rdU64 elf (shoff + 64 * i + 24) = sh_off at hri ⊢
  generalize hsz : rdU64 elf (shoff + 64 * i + 32) = sh_size at hri ⊢
  generalize hlk : rdU32 elf (shoff + 64 * i + 40) = sh_link at hri ⊢
  generalize hif : rdU32 elf (shoff + 64 * i + 44) = sh_info at hri ⊢
  generalize hen : rdU64 elf (shoff + 64 * i + 56) = sh_ent at hri ⊢
  constructor
  · intro ht9 hinf
    simp only [ht9, hinf, true_or, ↓reduceIte] at hri; exact absurd hri (by decide)
  · intro ht4 hinf
    simp only [ht4, show (4 : Nat) ≠ 9 by decide, hinf, ↓reduceIte] at hri
    generalize htgt : (if text_idx > 0 ∧ text_idx < shnum then secIsKind elf shoff shstr_off shstr_end text_idx 4 else 0) = tgt_ro at hri
    by_cases htr : tgt_ro = 1
    · simp only [htr, ↓reduceIte] at hri; exact absurd hri (by decide)
    · simp only [htr, ↓reduceIte] at hri
      by_cases hc : sh_link = sym_idx ∧ sh_ent = 24 ∧ sh_off ≤ elf.length ∧
          sh_size ≤ elf.length - sh_off ∧ sh_size % 24 = 0
      · simp only [hc] at hri
        refine ⟨hc.1, hc.2.1, hc.2.2.2.2, by omega, ?_⟩
        intro r hr
        have hre := allRelaEntriesOk_imp elf e_mach sh_off (sh_size / 24) text_sz nsyms 0 hri r (by omega) hr
        unfold relaEntryOk at hre; dsimp only at hre
        by_cases hre_c : text_sz ≥ 4 ∧ rdU64 elf (sh_off + 24 * r) ≤ text_sz - 4 ∧
            rdU32 elf (sh_off + 24 * r + 12) > 0 ∧ rdU32 elf (sh_off + 24 * r + 12) < nsyms ∧
            relaTypeOk e_mach (rdU32 elf (sh_off + 24 * r + 8)) = 1
        · refine ⟨by omega, hre_c.2.2.1, hre_c.2.2.2.1, ?_⟩
          have hrt := hre_c.2.2.2.2
          unfold relaTypeOk at hrt; unfold AllowedRelaType
          by_cases hm : e_mach = 62
          · simp only [hm, ↓reduceIte] at hrt ⊢
            by_cases hr2 : rdU32 elf (sh_off + 24 * r + 8) = 4 ∨ rdU32 elf (sh_off + 24 * r + 8) = 2
            · exact hr2
            · simp only [hr2, ↓reduceIte] at hrt; exact absurd hrt (by decide)
          · simp only [hm, ↓reduceIte] at hrt ⊢
            by_cases hr4 : rdU32 elf (sh_off + 24 * r + 8) = 283 ∨ rdU32 elf (sh_off + 24 * r + 8) = 282 ∨
                rdU32 elf (sh_off + 24 * r + 8) = 275 ∨ rdU32 elf (sh_off + 24 * r + 8) = 277
            · exact hr4
            · simp only [hr4, ↓reduceIte] at hrt; exact absurd hrt (by decide)
        · simp only [hre_c, ↓reduceIte] at hre; exact absurd hre (by decide)
      · simp only [hc, ↓reduceIte] at hri; exact absurd hri (by decide)

/-- Main mathematical soundness theorem for `elf_gate.ode`:
    whenever `elfGateOut elf want` produces output `out` with `out[0] = 1`
    (on a 52-byte expected contract ID `want`), `ValidElf64ETRel elf want (rdU64 out 8) (rdU64 out 16)`
    holds unconditionally. -/
theorem elfGateOut_sound (elf want : List Nat) (hw : want.length = 52)
    (hok : (elfGateOut elf want).getD 0 0 = 1) :
    ValidElf64ETRel elf want (rdU64 (elfGateOut elf want) 8) (rdU64 (elfGateOut elf want) 16) := by
  have hbyte0 : elfGateByte elf want 0 = 1 := by
    simpa [elfGateOut, List.getD] using hok
  unfold elfGateByte at hbyte0
  dsimp only at hbyte0
  have hgate_ok : elfGateOk elf want ≠ 0 ∧ elfOclHdrOff elf ≠ 0 ∧ elfOclHdrOff elf + 40 ≤ elf.length := by
    by_cases hc : elfGateOk elf want = 0 ∨ elfOclHdrOff elf = 0 ∨ elfOclHdrOff elf + 40 > elf.length
    · simp [hc] at hbyte0
    · omega
  obtain ⟨hg_nz, hh_nz, hh_le⟩ := hgate_ok
  have hout_rd (off : Nat) (hoff : off + 8 ≤ 24) (hge8 : 8 ≤ off) :
      rdU64 (elfGateOut elf want) off = rdU64 elf (elfOclHdrOff elf + 16 + off) := by
    have hgb (k : Nat) (hk : k < 8) :
        (elfGateOut elf want).getD (off + k) 0 = elf.getD (elfOclHdrOff elf + 16 + (off + k)) 0 := by
      have hlt24 : off + k < 24 := by omega
      have : (elfGateOut elf want).getD (off + k) 0 = elfGateByte elf want (off + k) := by
        simp [elfGateOut, List.getD, hlt24]
      rw [this]
      unfold elfGateByte; dsimp only
      have hnc : ¬(elfGateOk elf want = 0 ∨ elfOclHdrOff elf = 0 ∨ elfOclHdrOff elf + 40 > elf.length) := by omega
      simp only [hnc, show off + k ≠ 0 by omega, show ¬(off + k < 8) by omega, ↓reduceIte]
    unfold rdU64 rdU32 rdU16
    have e0 := hgb 0 (by decide)
    have e1 := hgb 1 (by decide)
    have e2 := hgb 2 (by decide)
    have e3 := hgb 3 (by decide)
    have e4 := hgb 4 (by decide)
    have e5 := hgb 5 (by decide)
    have e6 := hgb 6 (by decide)
    have e7 := hgb 7 (by decide)
    simp only [Nat.add_zero, Nat.add_assoc] at e0
    simp only [Nat.add_assoc, show (2 : Nat) + 1 = 3 by rfl, show (4 : Nat) + 1 = 5 by rfl,
      show (4 : Nat) + 2 = 6 by rfl, show (4 : Nat) + 3 = 7 by rfl] at e1 e2 e3 e4 e5 e6 e7 ⊢
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  have h_ocl_off_eq : rdU64 (elfGateOut elf want) 8 = rdU64 elf (elfOclHdrOff elf + 24) := by
    simpa [Nat.add_assoc] using hout_rd 8 (by decide) (by decide)
  have h_ocl_sz_eq : rdU64 (elfGateOut elf want) 16 = rdU64 elf (elfOclHdrOff elf + 32) := by
    simpa [Nat.add_assoc] using hout_rd 16 (by decide) (by decide)
  unfold elfGateOk at hg_nz
  have hhdr_nz : hdrOk elf ≠ 0 ∧ ¬(elf.length < 64) := by
    by_cases hc : hdrOk elf = 0 ∨ elf.length < 64
    · simp only [hc, ↓reduceIte] at hg_nz; exact absurd rfl hg_nz
    · exact ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
  obtain ⟨hhdr_ok, hlen64⟩ := hhdr_nz
  have hhdr_ok0 : hdrOk elf ≠ 0 := hhdr_ok
  have hhdr_stage : elfHdrStage elf want (rdU16 elf 18) (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62) ≠ 0 := by
    simpa [hhdr_ok, hlen64] using hg_nz
  unfold hdrOk at hhdr_ok
  simp only [hlen64, ↓reduceIte] at hhdr_ok
  have hmagic : elf.getD 0 0 = 127 ∧ elf.getD 1 0 = 69 ∧ elf.getD 2 0 = 76 ∧ elf.getD 3 0 = 70 := by
    by_cases hm : elf.getD 0 0 ≠ 127 ∨ elf.getD 1 0 ≠ 69 ∨ elf.getD 2 0 ≠ 76 ∨ elf.getD 3 0 ≠ 70
    · simp only [hm, ↓reduceIte] at hhdr_ok; exact absurd rfl hhdr_ok
    · omega
  simp only [hmagic.1, hmagic.2.1, hmagic.2.2.1, hmagic.2.2.2, ne_eq, not_true_eq_false, or_self, ↓reduceIte] at hhdr_ok
  have hcdv : elf.getD 4 0 = 2 ∧ elf.getD 5 0 = 1 ∧ elf.getD 6 0 = 1 := by
    by_cases hc : elf.getD 4 0 ≠ 2 ∨ elf.getD 5 0 ≠ 1 ∨ elf.getD 6 0 ≠ 1
    · simp only [hc, ↓reduceIte] at hhdr_ok; exact (hhdr_ok trivial).elim
    · omega
  simp only [hcdv.1, hcdv.2.1, hcdv.2.2, not_true_eq_false, or_self, ↓reduceIte] at hhdr_ok
  have hhdr_fields : rdU16 elf 16 = 1 ∧ (rdU16 elf 18 = 62 ∨ rdU16 elf 18 = 183) ∧
      rdU32 elf 20 = 1 ∧ rdU16 elf 52 = 64 ∧ rdU16 elf 58 = 64 := by
    by_cases hf : rdU16 elf 16 ≠ 1 ∨ (rdU16 elf 18 ≠ 62 ∧ rdU16 elf 18 ≠ 183) ∨
        rdU32 elf 20 ≠ 1 ∨ rdU16 elf 52 ≠ 64 ∨ rdU16 elf 58 ≠ 64
    · simp [hf] at hhdr_ok
    · omega
  have htbl_ok : hdrCheckTbl elf (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62) ≠ 0 := by
    have hf : ¬(rdU16 elf 16 ≠ 1 ∨ (rdU16 elf 18 ≠ 62 ∧ rdU16 elf 18 ≠ 183) ∨
        rdU32 elf 20 ≠ 1 ∨ rdU16 elf 52 ≠ 64 ∨ rdU16 elf 58 ≠ 64) := by omega
    simpa [hf] using hhdr_ok
  unfold hdrCheckTbl at htbl_ok
  have hshnum : 2 ≤ rdU16 elf 60 ∧ rdU16 elf 60 ≤ 64 := by
    by_cases hc : rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64
    · simp [hc] at htbl_ok
    · omega
  have hshoff : 64 ≤ rdU64 elf 40 ∧ rdU64 elf 40 + 64 * rdU16 elf 60 ≤ elf.length := by
    have h1 : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64) := by omega
    simp only [h1, ↓reduceIte] at htbl_ok
    by_cases hc : rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨ 64 * rdU16 elf 60 > elf.length - rdU64 elf 40
    · simp [hc] at htbl_ok
    · omega
  have hshstr : 0 < rdU16 elf 62 ∧ rdU16 elf 62 < rdU16 elf 60 := by
    have h1 : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64) := by omega
    have h2 : ¬(rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨ 64 * rdU16 elf 60 > elf.length - rdU64 elf 40) := by omega
    simp only [h1, h2, ↓reduceIte] at htbl_ok
    by_cases hc : rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60
    · simp [hc] at htbl_ok
    · omega
  have hs0_st :
      (rdU32 elf (rdU64 elf 40 + 4) = 0 ∧ rdU64 elf (rdU64 elf 40 + 8) = 0 ∧ rdU64 elf (rdU64 elf 40 + 32) = 0) ∧
      (let st_hdr := rdU64 elf 40 + 64 * rdU16 elf 62
       rdU32 elf (st_hdr + 4) = 3 ∧ 0 < rdU64 elf (st_hdr + 32) ∧
       rdU64 elf (st_hdr + 24) + rdU64 elf (st_hdr + 32) ≤ elf.length) := by
    have h1 : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64) := by omega
    have h2 : ¬(rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨ 64 * rdU16 elf 60 > elf.length - rdU64 elf 40) := by omega
    have h3 : ¬(rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60) := by omega
    simp only [h1, h2, h3, ↓reduceIte] at htbl_ok
    dsimp only at htbl_ok ⊢
    by_cases hc1 : rdU32 elf (rdU64 elf 40 + 4) ≠ 0 ∨ rdU64 elf (rdU64 elf 40 + 8) ≠ 0 ∨ rdU64 elf (rdU64 elf 40 + 32) ≠ 0
    · simp [hc1] at htbl_ok
    · simp only [hc1, ↓reduceIte] at htbl_ok
      by_cases hc2 : rdU32 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 4) ≠ 3 ∨
          rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) = 0 ∨
          rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24) > elf.length ∨
          rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) > elf.length - rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24)
      · simp [hc2] at htbl_ok
      · constructor <;> omega
  let e_mach := rdU16 elf 18
  let shoff := rdU64 elf 40
  let shnum := rdU16 elf 60
  let e_shstr := rdU16 elf 62
  let st_hdr := shoff + 64 * e_shstr
  let shstr_off := rdU64 elf (st_hdr + 24)
  let shstr_sz := rdU64 elf (st_hdr + 32)
  let shstr_end := shstr_off + shstr_sz
  have hsecs_stage : elfSecsStage elf want e_mach shoff shnum shstr_off shstr_end ≠ 0 := by
    unfold elfHdrStage at hhdr_stage
    have h1 : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64 ∨ rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨
        64 * rdU16 elf 60 > elf.length - rdU64 elf 40 ∨ rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60) := by omega
    have h2 : ¬(rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24) > elf.length ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) = 0 ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) > elf.length - rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24)) := by
      have := hs0_st.2; dsimp only at this; omega
    simp only [h1, h2, ↓reduceIte] at hhdr_stage
    exact hhdr_stage
  unfold elfSecsStage at hsecs_stage
  have hall_secs : allSecsOk elf shoff shnum shstr_off shstr_end 1 = 1 := by
    by_cases h0 : allSecsOk elf shoff shnum shstr_off shstr_end 1 = 0
    · simp [h0] at hsecs_stage
    · rcases allSecsOk_01 elf shoff shnum shstr_off shstr_end 1 with h | h
      · exact absurd h h0
      · exact h
  have hcounts :
      countSecKind elf shoff shnum shstr_off shstr_end 0 1 = 1 ∧
      countSecKind elf shoff shnum shstr_off shstr_end 1 1 = 1 ∧
      countSecKind elf shoff shnum shstr_off shstr_end 2 1 = 1 ∧
      countSecKind elf shoff shnum shstr_off shstr_end 3 1 = 1 := by
    simp only [hall_secs, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hsecs_stage
    by_cases hc0 : countSecKind elf shoff shnum shstr_off shstr_end 0 1 ≠ 1
    · simp [hc0] at hsecs_stage
    · simp only [hc0, ↓reduceIte] at hsecs_stage
      by_cases hc1 : countSecKind elf shoff shnum shstr_off shstr_end 1 1 ≠ 1
      · simp [hc1] at hsecs_stage
      · simp only [hc1, ↓reduceIte] at hsecs_stage
        by_cases hc2 : countSecKind elf shoff shnum shstr_off shstr_end 2 1 ≠ 1
        · simp [hc2] at hsecs_stage
        · simp only [hc2, ↓reduceIte] at hsecs_stage
          by_cases hc3 : countSecKind elf shoff shnum shstr_off shstr_end 3 1 ≠ 1
          · simp [hc3] at hsecs_stage
          · omega
  let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
  let ocl_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
  let sym_idx := findSecKind elf shoff shnum shstr_off shstr_end 3 1
  have hsr_stage : elfSymsRelasStage elf want e_mach shoff shnum shstr_off shstr_end text_idx ocl_idx sym_idx ≠ 0 := by
    simpa [hall_secs, hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2] using hsecs_stage
  unfold elfSymsRelasStage at hsr_stage
  have hidxs : 0 < text_idx ∧ text_idx < shnum ∧ 0 < ocl_idx ∧ ocl_idx < shnum ∧ 0 < sym_idx ∧ sym_idx < shnum := by
    by_cases hc : text_idx = 0 ∨ text_idx ≥ shnum ∨ ocl_idx = 0 ∨ ocl_idx ≥ shnum ∨ sym_idx = 0 ∨ sym_idx ≥ shnum
    · simp [hc] at hsr_stage
    · omega
  have hidxs_neg : ¬(text_idx = 0 ∨ text_idx ≥ shnum ∨ ocl_idx = 0 ∨ ocl_idx ≥ shnum ∨ sym_idx = 0 ∨ sym_idx ≥ shnum) := by omega
  simp only [hidxs_neg, ↓reduceIte] at hsr_stage
  have h_ocl_hdr : elfOclHdrOff elf = shoff + 64 * ocl_idx := by
    unfold elfOclHdrOff elfOclHdrStage
    have h0 : ¬(hdrOk elf = 0 ∨ elf.length < 64) := fun hc => hc.elim hhdr_ok0 hlen64
    have h1 : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64 ∨ rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨
        64 * rdU16 elf 60 > elf.length - rdU64 elf 40 ∨ rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60) := by omega
    have h2 : ¬(rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24) > elf.length ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) = 0 ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) > elf.length - rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24)) := by
      have := hs0_st.2; dsimp only at this; omega
    have h3 : ¬(ocl_idx = 0 ∨ ocl_idx ≥ shnum) := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    change (if ocl_idx = 0 ∨ ocl_idx ≥ shnum then 0 else shoff + 64 * ocl_idx) = shoff + 64 * ocl_idx
    simp only [h3, ↓reduceIte]
  rw [h_ocl_hdr] at h_ocl_off_eq h_ocl_sz_eq
  let text_sz := rdU64 elf (shoff + 64 * text_idx + 32)
  let ocl_off := rdU64 elf (shoff + 64 * ocl_idx + 24)
  let ocl_sz := rdU64 elf (shoff + 64 * ocl_idx + 32)
  let sym_hdr := shoff + 64 * sym_idx
  let sym_off := rdU64 elf (sym_hdr + 24)
  let sym_sz := rdU64 elf (sym_hdr + 32)
  let str_idx := rdU32 elf (sym_hdr + 40)
  simp at hsr_stage
  rcases hsr_stage with ⟨ho1, ho2, ho3, ho4, hs1, hs2, hs3, hs4, hsi1, hsi2, hst1, hst2, hst3, hsym0_nz, hsyms_nz, hcnt_nl, hrelas_nz⟩
  have hocl_b : 0 < ocl_sz ∧ ocl_sz ≤ 1048576 ∧ ocl_off + ocl_sz ≤ elf.length := by
    dsimp only [ocl_off, ocl_sz]; omega
  have hsym_b : sym_sz ≥ 24 ∧ sym_sz % 24 = 0 ∧ sym_off + sym_sz ≤ elf.length := by
    dsimp only [sym_off, sym_sz, sym_hdr]; omega
  have hstr_idx : 0 < str_idx ∧ str_idx < shnum := by
    dsimp only [str_idx, sym_hdr]; omega
  let nsyms := sym_sz / 24
  let str_hdr := shoff + 64 * str_idx
  let str_off := rdU64 elf (str_hdr + 24)
  let str_sz := rdU64 elf (str_hdr + 32)
  let str_end := str_off + str_sz
  have hstr_b : str_off < str_end ∧ str_end ≤ elf.length := by
    dsimp only [str_off, str_sz, str_end, str_hdr, str_idx, sym_hdr]; omega
  have hsym0 : sym0Ok elf sym_off = 1 := by
    dsimp only [sym_off, sym_hdr] at hsym0_nz ⊢
    unfold sym0Ok at hsym0_nz ⊢; split at hsym0_nz <;> simp_all
  have hall_syms : allSymsOk elf sym_off nsyms str_off str_end text_idx text_sz want 1 = 1 := by
    rcases allSymsOk_01 elf sym_off nsyms str_off str_end text_idx text_sz want 1 with h | h
    · exact absurd h hsyms_nz
    · exact h
  have hall_relas : allRelasOk elf e_mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms 1 = 1 := by
    rcases allRelasOk_01 elf e_mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms 1 with h | h
    · exact absurd h hrelas_nz
    · exact h
  refine {
    len_ge_64 := by omega
    magic := hmagic
    class_data_ver := hcdv
    et_rel := hhdr_fields.1
    machine := hhdr_fields.2.1
    elf_ver := hhdr_fields.2.2.1
    ehsize_64 := hhdr_fields.2.2.2.1
    shentsize_64 := hhdr_fields.2.2.2.2
    shnum_bounds := hshnum
    shoff_bounds := hshoff
    shstrndx_bounds := hshstr
    sec0_null := hs0_st.1
    shstrtab_valid := hs0_st.2
    all_sections_valid := ?_
    unique_required_sections := hcounts
    ocl_section_bounds := ⟨hidxs.2.2.1, hidxs.2.2.2.1, h_ocl_off_eq.symm, h_ocl_sz_eq.symm,
      by rw [h_ocl_sz_eq]; exact hocl_b.1, by rw [h_ocl_sz_eq]; exact hocl_b.2.1,
      by rw [h_ocl_off_eq, h_ocl_sz_eq]; exact hocl_b.2.2⟩
    symtab_and_exports_valid := ?_
    relocations_valid := ?_
  }
  · dsimp only; intro i hi1 hi2
    exact secOkOne_imp elf shoff shnum shstr_off shstr_end i
      (allSecsOk_imp elf shoff shnum shstr_off shstr_end 1 hall_secs i hi1 hi2)
  · dsimp only
    refine ⟨hidxs.1, hidxs.2.1, hidxs.2.2.2.2.1, hidxs.2.2.2.2.2,
      hsym_b.1, hsym_b.2.1, hsym_b.2.2, hstr_idx.1, hstr_idx.2, hstr_b.1, hstr_b.2,
      hsym0, hcnt_nl, ?_⟩
    intro k hk1 hk2
    exact symOkOne_imp elf want hw sym_off str_off str_end text_idx text_sz k
      (allSymsOk_imp elf sym_off nsyms str_off str_end text_idx text_sz want 1 hall_syms k hk1 hk2)
  · dsimp only; intro i hi1 hi2
    exact relaSecOkOne_imp elf e_mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms i
      (allRelasOk_imp elf e_mach shoff shnum shstr_off shstr_end text_idx text_sz sym_idx nsyms 1 hall_relas i hi1 hi2)

end GateElf
