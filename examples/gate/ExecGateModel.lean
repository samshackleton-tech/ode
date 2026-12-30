import ElfModel

/-!
Independent pure-Lean model of little-endian ELF64 static executable (`ET_EXEC`)
structural, W^X segment, entry-point, and `.accord` validation for Carol's
executable delivery gate (`examples/gate/exec_gate.ode`).

1. Has Lean make its definitions from the 42 definitions `f0 .. f41`
   of the contract of `exec_gate.ode`
   (byte readers, string-table scanner, hook matcher, section-kind scanner
   and null-symbol predicate are those of `GateElf`).
2. Defines the declarative specification `ValidElf64ETExec elf accordOff accordSz`
   capturing every ELF64 header, strict W^X `PT_LOAD` / `PT_GNU_STACK`,
   page-alignment, disjoint page-span, `.text` == exec `PT_LOAD`, optional
   `.rodata` containment, hook-free, extra-exec-free, protected-reloc-free,
   zero-`SHN_UNDEF`, unique `_start == e_entry`, and `.accord` bound invariant.
3. Proves `execGateOut_sound`: whenever `execGateOut elf` has byte 0 equal to `1`,
   `ValidElf64ETExec elf (rdU64 out 8) (rdU64 out 16)` holds.
-/

namespace GateExecElf
open GateElf

/-! ## Program headers and `_start`

These are the definitions that `ValidElf64ETExec` uses beside those of `ElfModel.lean`. The contract has the same: `definitions_of` below compares them. -/

/-- Program header `i` is of this kind: 0 is a loaded segment with code (`PT_LOAD`, read and execute), 1 a loaded one that is only read, 2 `PT_GNU_STACK`. -/
def phIsKind (elf : List Nat) (phoff i kind : Nat) : Nat :=
  let p := phoff + 56 * i
  let p_type := rdU32 elf p
  let p_flags := rdU32 elf (p + 4)
  if kind = 0 then if p_type = 1 ∧ p_flags = 5 then 1 else 0
  else if kind = 1 then if p_type = 1 ∧ p_flags = 4 then 1 else 0
  else if p_type = 1685382481 then 1 else 0

/-- How many program headers from `i` on are of this kind. -/
def countPhKind (elf : List Nat) (phoff phnum kind i : Nat) : Nat :=
  if i ≥ phnum then 0
  else phIsKind elf phoff i kind + countPhKind elf phoff phnum kind (i + 1)
termination_by phnum - i

/-- The first program header of this kind from `i` on, or `phnum` if there is none. -/
def findPhKind (elf : List Nat) (phoff phnum kind i : Nat) : Nat :=
  if i ≥ phnum then phnum
  else if phIsKind elf phoff i kind = 1 then i
  else findPhKind elf phoff phnum kind (i + 1)
termination_by phnum - i

/-- The pages of two loaded segments are apart. -/
def phPairDisjoint (elf : List Nat) (phoff i1 i2 : Nat) : Nat :=
  let p1 := phoff + 56 * i1
  let v1 := rdU64 elf (p1 + 16)
  let m1 := rdU64 elf (p1 + 40)
  let p2 := phoff + 56 * i2
  let v2 := rdU64 elf (p2 + 16)
  let m2 := rdU64 elf (p2 + 40)
  if v1 > 281474976710656 ∨ m1 > 8388608 ∨ v2 > 281474976710656 ∨ m2 > 8388608 then 0
  else
    let lo1 := (v1 / 4096) * 4096
    let hi1 := ((v1 + m1 + 4095) / 4096) * 4096
    let lo2 := (v2 / 4096) * 4096
    let hi2 := ((v2 + m2 + 4095) / 4096) * 4096
    if hi1 ≤ lo2 ∨ hi2 ≤ lo1 then 1 else 0

/-- From `p` to `e` stands `_start`. -/
def isStartName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 6 ∧ b.getD p 0 = 95 ∧ b.getD (p + 1) 0 = 115 ∧ b.getD (p + 2) 0 = 116 ∧
     b.getD (p + 3) 0 = 97 ∧ b.getD (p + 4) 0 = 114 ∧ b.getD (p + 5) 0 = 116
  then 1 else 0

/-- How many symbols from `k` on have the name `_start`. -/
def countStartSyms (elf : List Nat) (sym_off nsyms str_off str_end k : Nat) : Nat :=
  if k ≥ nsyms then 0
  else
    let st_name := rdU32 elf (sym_off + 24 * k)
    let here :=
      if st_name < str_end - str_off then
        let np := str_off + st_name
        let ne := cstrEnd elf np str_end
        if ne ≥ np ∧ ne < str_end then isStartName elf np ne else 0
      else 0
    here + countStartSyms elf sym_off nsyms str_off str_end (k + 1)
termination_by nsyms - k

/-! ## What the contract says -/

definitions_of (include_str "orders/mwmupmks4cbqcsxlb2z3zd6g4o6gmlefdabi6nlyhxbs3qktsvxa.acc") "f25 GateElf.rdU16 f1 GateElf.rdU32 f15 GateElf.rdU64 f2 GateElf.cstrEnd f13 GateElf.isRodataName f12 GateElf.isProofName f0 GateElf.isAccordName f4 GateElf.isTextName f29 GateElf.secIsKind f31 GateElf.findSecKind f32 execAccordHdrStage f22 hdrCheckTbls f33 hdrOk f34 execAccordHdrOff f10 phIsKind f11 countPhKind f14 findPhKind f30 GateElf.countSecKind f6 isStartName f35 countStartSyms f26 symOkOne f27 allSymsOk f28 GateElf.sym0Ok f36 execSymsStage f5 noProtRelocs f16 rodataBindOk f18 execSegBindStage f3 GateElf.isHookShort f7 GateElf.isArrayTail f8 GateElf.isHookArray f9 GateElf.isHookName f17 secCheckBody f23 secOkOne f24 allSecsOk f21 phPairDisjoint f19 phOkOne f20 allPhOk f37 execPhSecsStage f38 execHdrStage f39 execGateOk f40 execGateByte f41 execGateOut"

def startBytes : List Nat := [95, 115, 116, 97, 114, 116] -- "_start"

/-! ## Declarative ELF64 ET_EXEC validity specification & soundness proof -/

/-- Declarative specification of a valid little-endian static Linux ELF64 executable
    accepted by Carol's `exec_gate`, locating its unique `.accord` section at
    `[accordOff .. accordOff + accordSz)`. -/
structure ValidElf64ETExec (elf : List Nat) (accordOff accordSz : Nat) : Prop where
  len_ge_64 : 64 ≤ elf.length
  magic : elf.getD 0 0 = 127 ∧ elf.getD 1 0 = 69 ∧ elf.getD 2 0 = 76 ∧ elf.getD 3 0 = 70
  class_data_ver : elf.getD 4 0 = 2 ∧ elf.getD 5 0 = 1 ∧ elf.getD 6 0 = 1
  et_exec : rdU16 elf 16 = 2
  machine : rdU16 elf 18 = 62 ∨ rdU16 elf 18 = 183
  elf_ver : rdU32 elf 20 = 1
  ehsize_64 : rdU16 elf 52 = 64
  phentsize_56 : rdU16 elf 54 = 56
  shentsize_64 : rdU16 elf 58 = 64
  phnum_bounds : 2 ≤ rdU16 elf 56 ∧ rdU16 elf 56 ≤ 16
  phoff_bounds : 64 ≤ rdU64 elf 32 ∧ rdU64 elf 32 + 56 * rdU16 elf 56 ≤ elf.length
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
  all_ph_wx_valid :
    let phoff := rdU64 elf 32
    let phnum := rdU16 elf 56
    ∀ i, i < phnum →
      let p := phoff + 56 * i
      let p_type := rdU32 elf p
      let p_flags := rdU32 elf (p + 4)
      let p_off := rdU64 elf (p + 8)
      let p_vaddr := rdU64 elf (p + 16)
      let p_fsz := rdU64 elf (p + 32)
      let p_msz := rdU64 elf (p + 40)
      (p_type = 1685382481 ∧ p_flags % 2 = 0) ∨
      (p_type = 1 ∧ (p_flags = 5 ∨ p_flags = 4) ∧ p_fsz = p_msz ∧
       p_off + p_fsz ≤ elf.length ∧ p_vaddr ≤ 281474976710656 ∧
       p_vaddr % 4096 = p_off % 4096)
  ph_counts_and_disjoint :
    let phoff := rdU64 elf 32
    let phnum := rdU16 elf 56
    let ex_ph := findPhKind elf phoff phnum 0 0
    let ro_ph := findPhKind elf phoff phnum 1 0
    countPhKind elf phoff phnum 2 0 = 1 ∧
    countPhKind elf phoff phnum 0 0 = 1 ∧
    countPhKind elf phoff phnum 1 0 ≤ 1 ∧
    ex_ph < phnum ∧
    (countPhKind elf phoff phnum 1 0 = 1 →
      ro_ph < phnum ∧ phPairDisjoint elf phoff ex_ph ro_ph = 1)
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
  text_and_rodata_segment_binding :
    let phoff := rdU64 elf 32
    let phnum := rdU16 elf 56
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let ex_ph := findPhKind elf phoff phnum 0 0
    let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
    let ro_cnt := countSecKind elf shoff shnum shstr_off shstr_end 4 1
    let ro_idx := findSecKind elf shoff shnum shstr_off shstr_end 4 1
    let ep := phoff + 56 * ex_ph
    let th := shoff + 64 * text_idx
    0 < text_idx ∧ text_idx < shnum ∧
    rdU64 elf (th + 16) = rdU64 elf (ep + 16) ∧
    rdU64 elf (th + 24) = rdU64 elf (ep + 8) ∧
    rdU64 elf (th + 32) = rdU64 elf (ep + 32) ∧
    (ro_cnt = 0 ∨
      (ro_cnt = 1 ∧ 0 < ro_idx ∧ ro_idx < shnum ∧
       countPhKind elf phoff phnum 1 0 = 1 ∧
       let ro_ph := findPhKind elf phoff phnum 1 0
       ro_ph < phnum ∧
       let p := phoff + 56 * ro_ph
       let h := shoff + 64 * ro_idx
       rdU64 elf (p + 16) ≤ rdU64 elf (h + 16) ∧
       rdU64 elf (h + 16) - rdU64 elf (p + 16) + rdU64 elf (h + 32) ≤ rdU64 elf (p + 32) ∧
       rdU64 elf (h + 24) = rdU64 elf (p + 8) + (rdU64 elf (h + 16) - rdU64 elf (p + 16))))
  no_protected_relocs :
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
    let accord_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
    let proof_idx := findSecKind elf shoff shnum shstr_off shstr_end 2 1
    let ro_idx := findSecKind elf shoff shnum shstr_off shstr_end 4 1
    ∀ i, 1 ≤ i → i < shnum →
      let h := shoff + 64 * i
      let sh_type := rdU32 elf (h + 4)
      let sh_info := rdU32 elf (h + 44)
      (sh_type = 4 ∨ sh_type = 9) →
        sh_info ≠ text_idx ∧ sh_info ≠ accord_idx ∧ sh_info ≠ proof_idx ∧
        (ro_idx < shnum → sh_info ≠ ro_idx)
  accord_section_bounds :
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let accord_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
    0 < accord_idx ∧ accord_idx < shnum ∧
    rdU64 elf (shoff + 64 * accord_idx + 24) = accordOff ∧
    rdU64 elf (shoff + 64 * accord_idx + 32) = accordSz ∧
    0 < accordSz ∧ accordSz ≤ 1048576 ∧ accordOff + accordSz ≤ elf.length
  symtab_and_entry_valid :
    let e_entry := rdU64 elf 24
    let shoff := rdU64 elf 40
    let shnum := rdU16 elf 60
    let st_hdr := shoff + 64 * rdU16 elf 62
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_end := shstr_off + rdU64 elf (st_hdr + 32)
    let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
    let sym_idx := findSecKind elf shoff shnum shstr_off shstr_end 3 1
    let text_addr := rdU64 elf (shoff + 64 * text_idx + 16)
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
    countStartSyms elf sym_off nsyms str_off str_end 1 = 1 ∧
    ∀ k, 1 ≤ k → k < nsyms →
      let e := sym_off + 24 * k
      let st_name := rdU32 elf e
      let st_info := elf.getD (e + 4) 0
      let st_type := st_info % 16
      let st_shndx := rdU16 elf (e + 6)
      let st_val := rdU64 elf (e + 8)
      let st_sz := rdU64 elf (e + 16)
      st_shndx ≠ 0 ∧
      st_name < str_end - str_off ∧
      let np := str_off + st_name
      let ne := cstrEnd elf np str_end
      ne < str_end ∧
      (byteRange elf np ne = startBytes →
        st_shndx = text_idx ∧ (st_type = 0 ∨ st_type = 2) ∧
        0 < st_sz ∧ st_val = e_entry ∧
        text_addr ≤ st_val ∧ st_val - text_addr + st_sz ≤ text_sz) ∧
      (byteRange elf np ne ≠ startBytes →
        st_shndx = text_idx → (st_type = 0 ∨ st_type = 2) →
        np < ne ∧ text_addr ≤ st_val ∧ st_val - text_addr + st_sz ≤ text_sz)

/-! ## Soundness helper lemmas -/

private theorem isStartName_eq_one_iff (b : List Nat) (p e : Nat) :
    isStartName b p e = 1 ↔ byteRange b p e = startBytes := by
  constructor
  · intro h
    unfold isStartName at h
    split at h
    · rename_i hc
      rcases hc with ⟨hl, h0, h1, h2, h3, h4, h5⟩
      apply List.ext_getElem
      · simp [byteRange, startBytes, hl]
      · intro k hk1 hk2
        simp only [byteRange, List.length_map, List.length_range] at hk1
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [byteRange, startBytes] using h0
        · simpa [byteRange, startBytes] using h1
        · simpa [byteRange, startBytes] using h2
        · simpa [byteRange, startBytes] using h3
        · simpa [byteRange, startBytes] using h4
        · simpa [byteRange, startBytes] using h5
    · simp at h
  · intro heq
    have hl : e - p = 6 := by have := congrArg List.length heq; simpa [byteRange, startBytes] using this
    have hg (k : Nat) (hk : k < 6) : b.getD (p + k) 0 = startBytes[k]'hk := by
      have h1 : (byteRange b p e)[k]'(by simp [byteRange, hl]; omega) = b.getD (p + k) 0 := by simp [byteRange]
      rw [← h1]; simp only [heq]
      rfl
    have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
    unfold isStartName
    have hall : e - p = 6 ∧ b.getD p 0 = 95 ∧ b.getD (p + 1) 0 = 115 ∧ b.getD (p + 2) 0 = 116 ∧
        b.getD (p + 3) 0 = 97 ∧ b.getD (p + 4) 0 = 114 ∧ b.getD (p + 5) 0 = 116 :=
      ⟨hl, h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide)⟩
    simp only [hall, and_self, ↓reduceIte]

private theorem phOkOne_imp (elf : List Nat) (phoff i : Nat) (h : phOkOne elf phoff i = 1) :
    let p := phoff + 56 * i
    let p_type := rdU32 elf p
    let p_flags := rdU32 elf (p + 4)
    let p_off := rdU64 elf (p + 8)
    let p_vaddr := rdU64 elf (p + 16)
    let p_fsz := rdU64 elf (p + 32)
    let p_msz := rdU64 elf (p + 40)
    (p_type = 1685382481 ∧ p_flags % 2 = 0) ∨
    (p_type = 1 ∧ (p_flags = 5 ∨ p_flags = 4) ∧ p_fsz = p_msz ∧
     p_off + p_fsz ≤ elf.length ∧ p_vaddr ≤ 281474976710656 ∧
     p_vaddr % 4096 = p_off % 4096) := by
  unfold phOkOne at h; dsimp only at h ⊢
  split at h
  · rename_i hgnu
    split at h
    · rename_i hnx; exact Or.inl ⟨hgnu, hnx⟩
    · simp at h
  · split at h
    · rename_i hload
      split at h
      · rename_i hc
        rcases hc with ⟨hfl, hfm, hoff, hfsz, hva, hpg⟩
        exact Or.inr ⟨hload, hfl, hfm, by omega, hva, hpg⟩
      · simp at h
    · simp at h

private theorem secOkOne_imp (elf : List Nat) (shoff shnum shstr_off shstr_end i : Nat)
    (h : secOkOne elf shoff shnum shstr_off shstr_end i = 1) :
    let h0 := shoff + 64 * i
    let sh_name := rdU32 elf h0
    let sh_type := rdU32 elf (h0 + 4)
    let sh_flags := rdU64 elf (h0 + 8)
    let sh_off := rdU64 elf (h0 + 24)
    let sh_size := rdU64 elf (h0 + 32)
    (sh_type = 8 ∨ sh_off + sh_size ≤ elf.length) ∧
    sh_name < shstr_end - shstr_off ∧
    let np := shstr_off + sh_name
    let ne := cstrEnd elf np shstr_end
    ne < shstr_end ∧
    sh_type ≠ 14 ∧ sh_type ≠ 15 ∧ sh_type ≠ 16 ∧
    ¬ IsHookSectionName (byteRange elf np ne) ∧
    ((sh_flags / 4) % 2 = 1 → byteRange elf np ne = textBytes) := by
  unfold secOkOne at h; dsimp only at h ⊢
  have hbody : rdU32 elf (shoff + 64 * i + 4) = 8 ∨
      rdU64 elf (shoff + 64 * i + 24) + rdU64 elf (shoff + 64 * i + 32) ≤ elf.length := by
    by_cases ht : rdU32 elf (shoff + 64 * i + 4) = 8
    · exact Or.inl ht
    · by_cases hb : rdU64 elf (shoff + 64 * i + 24) ≤ elf.length ∧
          rdU64 elf (shoff + 64 * i + 32) ≤ elf.length - rdU64 elf (shoff + 64 * i + 24)
      · exact Or.inr (by omega)
      · simp [ht, hb] at h
  have hbody1 : (if rdU32 elf (shoff + 64 * i + 4) = 8 then 1
      else if rdU64 elf (shoff + 64 * i + 24) ≤ elf.length ∧
              rdU64 elf (shoff + 64 * i + 32) ≤ elf.length - rdU64 elf (shoff + 64 * i + 24)
      then 1 else 0) ≠ 0 := by
    rcases hbody with ht | hb
    · simp [ht]
    · by_cases ht : rdU32 elf (shoff + 64 * i + 4) = 8
      · simp [ht]
      · simp [ht, show rdU64 elf (shoff + 64 * i + 24) ≤ elf.length by omega,
              show rdU64 elf (shoff + 64 * i + 32) ≤ elf.length - rdU64 elf (shoff + 64 * i + 24) by omega]
  simp only [hbody1, ↓reduceIte] at h
  by_cases hnm : rdU32 elf (shoff + 64 * i) ≥ shstr_end - shstr_off
  · simp [hnm] at h
  · simp only [hnm, ↓reduceIte] at h
    by_cases hne : cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end <
          shstr_off + rdU32 elf (shoff + 64 * i) ∨
        cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end ≥ shstr_end
    · simp [hne] at h
    · simp only [hne, ↓reduceIte] at h
      unfold secCheckBody at h
      by_cases hhk : rdU32 elf (shoff + 64 * i + 4) = 14 ∨ rdU32 elf (shoff + 64 * i + 4) = 15 ∨
          rdU32 elf (shoff + 64 * i + 4) = 16 ∨
          isHookName elf (shstr_off + rdU32 elf (shoff + 64 * i))
            (cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end) = 1
      · simp [hhk] at h
      · simp only [hhk, ↓reduceIte] at h
        have hhk0 : isHookName elf (shstr_off + rdU32 elf (shoff + 64 * i))
            (cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end) = 0 := by
          unfold isHookName at hhk ⊢
          split at hhk
          · simp at hhk
          · split <;> simp_all
        refine ⟨hbody, by omega, by omega,
          fun h14 => hhk (Or.inl h14),
          fun h15 => hhk (Or.inr (Or.inl h15)),
          fun h16 => hhk (Or.inr (Or.inr (Or.inl h16))),
          not_hook_of_isHookName_zero _ _ _ (by omega) hhk0, ?_⟩
        intro hex
        by_cases htx : isTextName elf (shstr_off + rdU32 elf (shoff + 64 * i))
            (cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end) = 0
        · simp [hex, htx] at h
        · have htx1 : isTextName elf (shstr_off + rdU32 elf (shoff + 64 * i))
              (cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end) = 1 := by
            by_cases h1 : isTextName elf (shstr_off + rdU32 elf (shoff + 64 * i))
                (cstrEnd elf (shstr_off + rdU32 elf (shoff + 64 * i)) shstr_end) = 1
            · exact h1
            · unfold isTextName at htx h1
              split at htx
              · rename_i hc; simp only [hc] at h1; exact absurd rfl h1
              · exact absurd rfl htx
          exact isTextName_eq _ _ _ htx1

/-- `noProtRelocs` asks this of each section: it has no relocations of a part that the contract or the proof is about. -/
private def noProtReloc (elf : List Nat) (shoff shnum text_idx ro_idx accord_idx proof_idx i : Nat) : Nat :=
  let sh_type := rdU32 elf (shoff + 64 * i + 4)
  let sh_info := rdU32 elf (shoff + 64 * i + 44)
  if (sh_type = 4 ∨ sh_type = 9) ∧ (sh_info = text_idx ∨ sh_info = accord_idx ∨ sh_info = proof_idx ∨ ro_idx < shnum ∧ sh_info = ro_idx) then 0 else 1

private theorem noProtRelocs_eq (elf : List Nat) (shoff shnum text_idx ro_idx accord_idx proof_idx i : Nat) :
    noProtRelocs elf shoff shnum text_idx ro_idx accord_idx proof_idx i =
      if i ≥ shnum then 1
      else if noProtReloc elf shoff shnum text_idx ro_idx accord_idx proof_idx i = 1 then noProtRelocs elf shoff shnum text_idx ro_idx accord_idx proof_idx (i + 1)
      else 0 := by
  rw [noProtRelocs]; unfold noProtReloc; dsimp only
  split
  · rfl
  · split <;> simp

private theorem noProtRelocs_imp (elf : List Nat) (shoff shnum text_idx ro_idx accord_idx proof_idx : Nat)
    (h : noProtRelocs elf shoff shnum text_idx ro_idx accord_idx proof_idx 1 = 1) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < shnum) :
    let h := shoff + 64 * j
    let sh_type := rdU32 elf (h + 4)
    let sh_info := rdU32 elf (h + 44)
    (sh_type = 4 ∨ sh_type = 9) →
      sh_info ≠ text_idx ∧ sh_info ≠ accord_idx ∧ sh_info ≠ proof_idx ∧
      (ro_idx < shnum → sh_info ≠ ro_idx) := by
  dsimp only
  intro hty
  have ok := all_up (noProtRelocs_eq elf shoff shnum text_idx ro_idx accord_idx proof_idx) 1 h j hj1 hj2
  unfold noProtReloc at ok; dsimp only at ok
  split at ok
  · cases ok
  · rename_i hok
    exact ⟨fun heq => hok ⟨hty, .inl heq⟩, fun heq => hok ⟨hty, .inr (.inl heq)⟩, fun heq => hok ⟨hty, .inr (.inr (.inl heq))⟩,
      fun hro heq => hok ⟨hty, .inr (.inr (.inr ⟨hro, heq⟩))⟩⟩

private theorem symOkOne_imp (elf : List Nat) (sym_off str_off str_end text_idx text_addr text_sz e_entry k : Nat)
    (h : symOkOne elf sym_off str_off str_end text_idx text_addr text_sz e_entry k = 1) :
    let e := sym_off + 24 * k
    let st_name := rdU32 elf e
    let st_info := elf.getD (e + 4) 0
    let st_type := st_info % 16
    let st_shndx := rdU16 elf (e + 6)
    let st_val := rdU64 elf (e + 8)
    let st_sz := rdU64 elf (e + 16)
    st_shndx ≠ 0 ∧
    st_name < str_end - str_off ∧
    let np := str_off + st_name
    let ne := cstrEnd elf np str_end
    ne < str_end ∧
    (byteRange elf np ne = startBytes →
      st_shndx = text_idx ∧ (st_type = 0 ∨ st_type = 2) ∧
      0 < st_sz ∧ st_val = e_entry ∧
      text_addr ≤ st_val ∧ st_val - text_addr + st_sz ≤ text_sz) ∧
    (byteRange elf np ne ≠ startBytes →
      st_shndx = text_idx → (st_type = 0 ∨ st_type = 2) →
      np < ne ∧ text_addr ≤ st_val ∧ st_val - text_addr + st_sz ≤ text_sz) := by
  unfold symOkOne at h; dsimp only at h ⊢
  by_cases hsh0 : rdU16 elf (sym_off + 24 * k + 6) = 0
  · simp [hsh0] at h
  · simp only [hsh0, ↓reduceIte] at h
    by_cases hnm : rdU32 elf (sym_off + 24 * k) ≥ str_end - str_off
    · simp [hnm] at h
    · simp only [hnm, ↓reduceIte] at h
      by_cases hne : cstrEnd elf (str_off + rdU32 elf (sym_off + 24 * k)) str_end <
            str_off + rdU32 elf (sym_off + 24 * k) ∨
          cstrEnd elf (str_off + rdU32 elf (sym_off + 24 * k)) str_end ≥ str_end
      · simp [hne] at h
      · simp only [hne, ↓reduceIte] at h
        refine ⟨hsh0, by omega, by omega, ?_, ?_⟩
        · intro hst
          have hs1 : isStartName elf (str_off + rdU32 elf (sym_off + 24 * k))
              (cstrEnd elf (str_off + rdU32 elf (sym_off + 24 * k)) str_end) = 1 :=
            (isStartName_eq_one_iff _ _ _).mpr hst
          simp only [hs1, ↓reduceIte] at h
          split at h
          · rename_i hc; rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            exact ⟨h1, h2, h3, h4, h5, by omega⟩
          · simp at h
        · intro hnst htx hty
          have hs0 : isStartName elf (str_off + rdU32 elf (sym_off + 24 * k))
              (cstrEnd elf (str_off + rdU32 elf (sym_off + 24 * k)) str_end) ≠ 1 :=
            fun hs1 => hnst ((isStartName_eq_one_iff _ _ _).mp hs1)
          simp only [hs0, ↓reduceIte, htx, hty, and_self] at h
          split at h
          · rename_i hc; rcases hc with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, by omega⟩
          · simp at h

private theorem execGateOut_getD (elf : List Nat) (j : Nat) (hj : j < 24) :
    (execGateOut elf).getD j 0 = execGateByte elf j := by
  simp [execGateOut, List.getD, hj]

/-- Master soundness theorem for `exec_gate.ode`:
    whenever `execGateOut elf` reports byte 0 equal to `1`, `elf` satisfies
    `ValidElf64ETExec elf (rdU64 out 8) (rdU64 out 16)`. -/
theorem execGateOut_sound (elf : List Nat)
    (hflag : (execGateOut elf).getD 0 0 = 1) :
    ValidElf64ETExec elf
      (rdU64 (execGateOut elf) 8) (rdU64 (execGateOut elf) 16) := by
  rw [execGateOut_getD elf 0 (by decide)] at hflag
  unfold execGateByte at hflag
  have hok_cond : ¬(execGateOk elf = 0 ∨ execAccordHdrOff elf = 0 ∨ execAccordHdrOff elf + 40 > elf.length) := by
    intro hc; simp [hc] at hflag
  have hgate_nz : execGateOk elf ≠ 0 := fun h0 => hok_cond (Or.inl h0)
  have h_accord_off_eq : rdU64 (execGateOut elf) 8 = rdU64 elf (execAccordHdrOff elf + 24) := by
    have hb (j : Nat) (h8 : 8 ≤ j) (h24 : j < 24) :
        (execGateOut elf).getD j 0 = elf.getD (execAccordHdrOff elf + 16 + j) 0 := by
      rw [execGateOut_getD elf j h24]; unfold execGateByte
      simp only [hok_cond, show j ≠ 0 by omega, show ¬(j < 8) by omega, ↓reduceIte]
    simp only [rdU64, InLean.readLE_8, InLean.readLE_4, InLean.readLE_2]
    simp only [hb 8 (by decide) (by decide), hb 9 (by decide) (by decide),
      hb 10 (by decide) (by decide), hb 11 (by decide) (by decide),
      hb 12 (by decide) (by decide), hb 13 (by decide) (by decide),
      hb 14 (by decide) (by decide), hb 15 (by decide) (by decide), Nat.add_assoc]
  have h_accord_sz_eq : rdU64 (execGateOut elf) 16 = rdU64 elf (execAccordHdrOff elf + 32) := by
    have hb (j : Nat) (h8 : 8 ≤ j) (h24 : j < 24) :
        (execGateOut elf).getD j 0 = elf.getD (execAccordHdrOff elf + 16 + j) 0 := by
      rw [execGateOut_getD elf j h24]; unfold execGateByte
      simp only [hok_cond, show j ≠ 0 by omega, show ¬(j < 8) by omega, ↓reduceIte]
    simp only [rdU64, InLean.readLE_8, InLean.readLE_4, InLean.readLE_2]
    simp only [hb 16 (by decide) (by decide), hb 17 (by decide) (by decide),
      hb 18 (by decide) (by decide), hb 19 (by decide) (by decide),
      hb 20 (by decide) (by decide), hb 21 (by decide) (by decide),
      hb 22 (by decide) (by decide), hb 23 (by decide) (by decide), Nat.add_assoc]
  unfold execGateOk at hgate_nz
  have hhdr_ok0 : hdrOk elf ≠ 0 := fun h0 => by simp [h0] at hgate_nz
  have hlen64 : ¬(elf.length < 64) := fun h0 => by simp [h0] at hgate_nz
  have hhdr_stage : execHdrStage elf (rdU64 elf 24) (rdU64 elf 32) (rdU16 elf 56)
      (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62) ≠ 0 := by
    have hcond : ¬(hdrOk elf = 0 ∨ elf.length < 64) := fun hc => hc.elim hhdr_ok0 hlen64
    simpa [hcond] using hgate_nz
  have hhdr_ok : hdrOk elf ≠ 0 := hhdr_ok0
  unfold hdrOk at hhdr_ok
  simp only [hlen64, ↓reduceIte] at hhdr_ok
  have hmagic : elf.getD 0 0 = 127 ∧ elf.getD 1 0 = 69 ∧ elf.getD 2 0 = 76 ∧ elf.getD 3 0 = 70 := by
    by_cases hm : elf.getD 0 0 ≠ 127 ∨ elf.getD 1 0 ≠ 69 ∨ elf.getD 2 0 ≠ 76 ∨ elf.getD 3 0 ≠ 70
    · simp only [hm, ↓reduceIte] at hhdr_ok; exact absurd rfl hhdr_ok
    · omega
  have hcdv : elf.getD 4 0 = 2 ∧ elf.getD 5 0 = 1 ∧ elf.getD 6 0 = 1 := by
    have hm' : ¬(elf.getD 0 0 ≠ 127 ∨ elf.getD 1 0 ≠ 69 ∨ elf.getD 2 0 ≠ 76 ∨ elf.getD 3 0 ≠ 70) := by omega
    simp only [hm', ↓reduceIte] at hhdr_ok
    by_cases hc : elf.getD 4 0 ≠ 2 ∨ elf.getD 5 0 ≠ 1 ∨ elf.getD 6 0 ≠ 1
    · simp only [hc, ↓reduceIte] at hhdr_ok; exact absurd rfl hhdr_ok
    · omega
  have hhdr_fields :
      rdU16 elf 16 = 2 ∧ (rdU16 elf 18 = 62 ∨ rdU16 elf 18 = 183) ∧
      rdU32 elf 20 = 1 ∧ rdU16 elf 52 = 64 ∧ rdU16 elf 54 = 56 ∧ rdU16 elf 58 = 64 := by
    have hm' : ¬(elf.getD 0 0 ≠ 127 ∨ elf.getD 1 0 ≠ 69 ∨ elf.getD 2 0 ≠ 76 ∨ elf.getD 3 0 ≠ 70) := by omega
    have hc' : ¬(elf.getD 4 0 ≠ 2 ∨ elf.getD 5 0 ≠ 1 ∨ elf.getD 6 0 ≠ 1) := by omega
    simp only [hm', hc', ↓reduceIte] at hhdr_ok
    by_cases hf : rdU16 elf 16 ≠ 2 ∨ (rdU16 elf 18 ≠ 62 ∧ rdU16 elf 18 ≠ 183) ∨
        rdU32 elf 20 ≠ 1 ∨ rdU16 elf 52 ≠ 64 ∨ rdU16 elf 54 ≠ 56 ∨ rdU16 elf 58 ≠ 64
    · simp only [hf, ↓reduceIte] at hhdr_ok; exact absurd rfl hhdr_ok
    · omega
  have htbl_ok : hdrCheckTbls elf (rdU64 elf 32) (rdU16 elf 56) (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62) ≠ 0 := by
    have hm' : ¬(elf.getD 0 0 ≠ 127 ∨ elf.getD 1 0 ≠ 69 ∨ elf.getD 2 0 ≠ 76 ∨ elf.getD 3 0 ≠ 70) := by omega
    have hc' : ¬(elf.getD 4 0 ≠ 2 ∨ elf.getD 5 0 ≠ 1 ∨ elf.getD 6 0 ≠ 1) := by omega
    have hf' : ¬(rdU16 elf 16 ≠ 2 ∨ (rdU16 elf 18 ≠ 62 ∧ rdU16 elf 18 ≠ 183) ∨
        rdU32 elf 20 ≠ 1 ∨ rdU16 elf 52 ≠ 64 ∨ rdU16 elf 54 ≠ 56 ∨ rdU16 elf 58 ≠ 64) := by omega
    simp only [hm', hc', hf', ↓reduceIte] at hhdr_ok
    exact hhdr_ok
  unfold hdrCheckTbls at htbl_ok
  have hph_b : (2 ≤ rdU16 elf 56 ∧ rdU16 elf 56 ≤ 16) ∧
      (64 ≤ rdU64 elf 32 ∧ rdU64 elf 32 + 56 * rdU16 elf 56 ≤ elf.length) := by
    by_cases hc : rdU16 elf 56 < 2 ∨ rdU16 elf 56 > 16 ∨ rdU64 elf 32 < 64 ∨ rdU64 elf 32 > elf.length ∨
        56 * rdU16 elf 56 > elf.length - rdU64 elf 32
    · simp [hc] at htbl_ok
    · constructor <;> omega
  have hph_neg : ¬(rdU16 elf 56 < 2 ∨ rdU16 elf 56 > 16 ∨ rdU64 elf 32 < 64 ∨ rdU64 elf 32 > elf.length ∨
      56 * rdU16 elf 56 > elf.length - rdU64 elf 32) := by omega
  simp only [hph_neg, ↓reduceIte] at htbl_ok
  have hsh_b : (2 ≤ rdU16 elf 60 ∧ rdU16 elf 60 ≤ 64) ∧
      (64 ≤ rdU64 elf 40 ∧ rdU64 elf 40 + 64 * rdU16 elf 60 ≤ elf.length) := by
    by_cases hc : rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64 ∨ rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨
        64 * rdU16 elf 60 > elf.length - rdU64 elf 40
    · simp [hc] at htbl_ok
    · constructor <;> omega
  have hsh_neg : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64 ∨ rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨
      64 * rdU16 elf 60 > elf.length - rdU64 elf 40) := by omega
  simp only [hsh_neg, ↓reduceIte] at htbl_ok
  have hshstr : 0 < rdU16 elf 62 ∧ rdU16 elf 62 < rdU16 elf 60 := by
    by_cases hc : rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60
    · simp [hc] at htbl_ok
    · omega
  have hshstr_neg : ¬(rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60) := by omega
  simp only [hshstr_neg, ↓reduceIte] at htbl_ok
  have hs0_st :
      (rdU32 elf (rdU64 elf 40 + 4) = 0 ∧ rdU64 elf (rdU64 elf 40 + 8) = 0 ∧ rdU64 elf (rdU64 elf 40 + 32) = 0) ∧
      (let st_hdr := rdU64 elf 40 + 64 * rdU16 elf 62
       rdU32 elf (st_hdr + 4) = 3 ∧ 0 < rdU64 elf (st_hdr + 32) ∧
       rdU64 elf (st_hdr + 24) + rdU64 elf (st_hdr + 32) ≤ elf.length) := by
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
  let e_entry := rdU64 elf 24
  let phoff := rdU64 elf 32
  let phnum := rdU16 elf 56
  let shoff := rdU64 elf 40
  let shnum := rdU16 elf 60
  let e_shstr := rdU16 elf 62
  let st_hdr := shoff + 64 * e_shstr
  let shstr_off := rdU64 elf (st_hdr + 24)
  let shstr_sz := rdU64 elf (st_hdr + 32)
  let shstr_end := shstr_off + shstr_sz
  have hphsecs : execPhSecsStage elf e_entry phoff phnum shoff shnum shstr_off shstr_end ≠ 0 := by
    unfold execHdrStage at hhdr_stage
    have hst_neg : ¬(rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24) > elf.length ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) = 0 ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) > elf.length - rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24)) := by
      have := hs0_st.2; dsimp only at this; omega
    have hsh_all_neg : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64 ∨ rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨
        64 * rdU16 elf 60 > elf.length - rdU64 elf 40 ∨ rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60) := by omega
    simp only [hph_neg, hsh_all_neg, hst_neg, ↓reduceIte] at hhdr_stage
    exact hhdr_stage
  unfold execPhSecsStage at hphsecs
  have hall_ph : allPhOk elf phoff phnum 0 = 1 := all_up_01 (allPhOk.eq_1 elf phoff phnum) 0 fun h0 => by simp [h0] at hphsecs
  simp only [hall_ph, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hphsecs
  have hph_cnts : countPhKind elf phoff phnum 2 0 = 1 ∧
      countPhKind elf phoff phnum 0 0 = 1 ∧
      countPhKind elf phoff phnum 1 0 ≤ 1 := by
    by_cases h2 : countPhKind elf phoff phnum 2 0 ≠ 1
    · simp [h2] at hphsecs
    · simp only [h2, ↓reduceIte] at hphsecs
      by_cases h0 : countPhKind elf phoff phnum 0 0 ≠ 1
      · simp [h0] at hphsecs
      · simp only [h0, ↓reduceIte] at hphsecs
        by_cases h1 : countPhKind elf phoff phnum 1 0 > 1
        · simp [h1] at hphsecs
        · omega
  simp only [hph_cnts.1, hph_cnts.2.1, show ¬(countPhKind elf phoff phnum 1 0 > 1) by omega,
    ne_eq, not_true_eq_false, ↓reduceIte] at hphsecs
  let ex_ph := findPhKind elf phoff phnum 0 0
  let ro_ph := findPhKind elf phoff phnum 1 0
  have hex_ph : ex_ph < phnum := by
    by_cases hc : ex_ph ≥ phnum
    · simp [ex_ph, hc] at hphsecs
    · omega
  have hro_disj : countPhKind elf phoff phnum 1 0 = 1 →
      ro_ph < phnum ∧ phPairDisjoint elf phoff ex_ph ro_ph = 1 := by
    intro hrc
    have h1 : ¬(findPhKind elf phoff phnum 0 0 ≥ phnum) := by dsimp only [ex_ph] at hex_ph; omega
    simp only [h1, ↓reduceIte] at hphsecs
    by_cases hbad : ro_ph ≥ phnum ∨ phPairDisjoint elf phoff ex_ph ro_ph = 0
    · simp [hrc, ro_ph, ex_ph, hbad] at hphsecs
    · have hlt : ro_ph < phnum := by omega
      have hnz : phPairDisjoint elf phoff ex_ph ro_ph ≠ 0 := fun h0 => hbad (Or.inr h0)
      have hpd1 : phPairDisjoint elf phoff ex_ph ro_ph = 1 := by
        unfold phPairDisjoint at hnz ⊢
        dsimp only at hnz ⊢
        split at hnz
        · exact absurd rfl hnz
        · rename_i hc1
          simp only [hc1, ↓reduceIte]
          split at hnz
          · rename_i hc2; simp only [hc2, ↓reduceIte]
          · exact absurd rfl hnz
      exact ⟨hlt, hpd1⟩
  have hph_guard1 : ¬(findPhKind elf phoff phnum 0 0 ≥ phnum) := by dsimp only [ex_ph] at hex_ph; omega
  have hph_guard2 : ¬(countPhKind elf phoff phnum 1 0 = 1 ∧
      (findPhKind elf phoff phnum 1 0 ≥ phnum ∨
       phPairDisjoint elf phoff (findPhKind elf phoff phnum 0 0) (findPhKind elf phoff phnum 1 0) = 0)) := by
    intro ⟨hrc, hbad⟩
    have ⟨hr1, hr2⟩ := hro_disj hrc
    dsimp only [ex_ph, ro_ph] at hr1 hr2
    rcases hbad with hbad | hbad <;> omega
  simp only [hph_guard1, hph_guard2, ↓reduceIte] at hphsecs
  have hall_secs : allSecsOk elf shoff shnum shstr_off shstr_end 1 = 1 :=
    all_up_01 (allSecsOk.eq_1 elf shoff shnum shstr_off shstr_end) 1 fun h0 => by simp [h0] at hphsecs
  have hcounts :
      countSecKind elf shoff shnum shstr_off shstr_end 0 1 = 1 ∧
      countSecKind elf shoff shnum shstr_off shstr_end 1 1 = 1 ∧
      countSecKind elf shoff shnum shstr_off shstr_end 2 1 = 1 ∧
      countSecKind elf shoff shnum shstr_off shstr_end 3 1 = 1 := by
    simp only [hall_secs, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hphsecs
    by_cases hc0 : countSecKind elf shoff shnum shstr_off shstr_end 0 1 ≠ 1
    · simp [hc0] at hphsecs
    · simp only [hc0, ↓reduceIte] at hphsecs
      by_cases hc1 : countSecKind elf shoff shnum shstr_off shstr_end 1 1 ≠ 1
      · simp [hc1] at hphsecs
      · simp only [hc1, ↓reduceIte] at hphsecs
        by_cases hc2 : countSecKind elf shoff shnum shstr_off shstr_end 2 1 ≠ 1
        · simp [hc2] at hphsecs
        · simp only [hc2, ↓reduceIte] at hphsecs
          by_cases hc3 : countSecKind elf shoff shnum shstr_off shstr_end 3 1 ≠ 1
          · simp [hc3] at hphsecs
          · omega
  let text_idx := findSecKind elf shoff shnum shstr_off shstr_end 0 1
  let accord_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
  let proof_idx := findSecKind elf shoff shnum shstr_off shstr_end 2 1
  let sym_idx := findSecKind elf shoff shnum shstr_off shstr_end 3 1
  let ro_sec_cnt := countSecKind elf shoff shnum shstr_off shstr_end 4 1
  let ro_sec_idx := findSecKind elf shoff shnum shstr_off shstr_end 4 1
  simp only [hall_secs, hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2,
    show (1 : Nat) ≠ 0 by decide, not_true_eq_false, ↓reduceIte] at hphsecs
  have hproof_idx : 0 < proof_idx ∧ proof_idx < shnum := by
    by_cases hc : proof_idx = 0 ∨ proof_idx ≥ shnum
    · simp [proof_idx, hc] at hphsecs
    · omega
  have hproof_neg : ¬(findSecKind elf shoff shnum shstr_off shstr_end 2 1 = 0 ∨
      findSecKind elf shoff shnum shstr_off shstr_end 2 1 ≥ shnum) := by
    dsimp only [proof_idx] at hproof_idx; omega
  simp only [hproof_neg, ↓reduceIte] at hphsecs
  have hseg_stage : execSegBindStage elf phoff phnum shoff shnum ex_ph text_idx ro_sec_cnt ro_sec_idx ≠ 0 := by
    intro h0; simp [ex_ph, text_idx, ro_sec_cnt, ro_sec_idx, h0] at hphsecs
  have hseg_stage' : execSegBindStage elf phoff phnum shoff shnum
      (findPhKind elf phoff phnum 0 0) (findSecKind elf shoff shnum shstr_off shstr_end 0 1)
      (countSecKind elf shoff shnum shstr_off shstr_end 4 1)
      (findSecKind elf shoff shnum shstr_off shstr_end 4 1) ≠ 0 := hseg_stage
  simp only [hseg_stage', ↓reduceIte] at hphsecs
  have hno_rel : noProtRelocs elf shoff shnum text_idx ro_sec_idx accord_idx proof_idx 1 = 1 :=
    all_up_01 (noProtRelocs_eq elf shoff shnum text_idx ro_sec_idx accord_idx proof_idx) 1 fun h0 => by
      simp [text_idx, ro_sec_idx, accord_idx, proof_idx, h0] at hphsecs
  have hno_rel' : noProtRelocs elf shoff shnum
      (findSecKind elf shoff shnum shstr_off shstr_end 0 1)
      (findSecKind elf shoff shnum shstr_off shstr_end 4 1)
      (findSecKind elf shoff shnum shstr_off shstr_end 1 1)
      (findSecKind elf shoff shnum shstr_off shstr_end 2 1) 1 = 1 := hno_rel
  simp only [hno_rel', show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hphsecs
  unfold execSegBindStage at hseg_stage
  have htx_idx : 0 < text_idx ∧ text_idx < shnum := by
    by_cases hc : ex_ph ≥ phnum ∨ text_idx = 0 ∨ text_idx ≥ shnum
    · simp [hc] at hseg_stage
    · omega
  have hseg_guard : ¬(ex_ph ≥ phnum ∨ text_idx = 0 ∨ text_idx ≥ shnum) := by omega
  simp only [hseg_guard, ↓reduceIte] at hseg_stage
  have htx_bind :
      rdU64 elf (shoff + 64 * text_idx + 16) = rdU64 elf (phoff + 56 * ex_ph + 16) ∧
      rdU64 elf (shoff + 64 * text_idx + 24) = rdU64 elf (phoff + 56 * ex_ph + 8) ∧
      rdU64 elf (shoff + 64 * text_idx + 32) = rdU64 elf (phoff + 56 * ex_ph + 32) ∧
      rodataBindOk elf phoff phnum shoff shnum ro_sec_cnt ro_sec_idx ≠ 0 := by
    by_cases hc : rdU64 elf (shoff + 64 * text_idx + 16) ≠ rdU64 elf (phoff + 56 * ex_ph + 16) ∨
        rdU64 elf (shoff + 64 * text_idx + 24) ≠ rdU64 elf (phoff + 56 * ex_ph + 8) ∨
        rdU64 elf (shoff + 64 * text_idx + 32) ≠ rdU64 elf (phoff + 56 * ex_ph + 32)
    · simp [hc] at hseg_stage
    · have h1 : rdU64 elf (shoff + 64 * text_idx + 16) = rdU64 elf (phoff + 56 * ex_ph + 16) := by omega
      have h2 : rdU64 elf (shoff + 64 * text_idx + 24) = rdU64 elf (phoff + 56 * ex_ph + 8) := by omega
      have h3 : rdU64 elf (shoff + 64 * text_idx + 32) = rdU64 elf (phoff + 56 * ex_ph + 32) := by omega
      have hro : rodataBindOk elf phoff phnum shoff shnum ro_sec_cnt ro_sec_idx ≠ 0 := by
        simpa [h1, h2, h3] using hseg_stage
      exact ⟨h1, h2, h3, hro⟩
  have hro_bind :
      ro_sec_cnt = 0 ∨
      (ro_sec_cnt = 1 ∧ 0 < ro_sec_idx ∧ ro_sec_idx < shnum ∧
       countPhKind elf phoff phnum 1 0 = 1 ∧
       ro_ph < phnum ∧
       let p := phoff + 56 * ro_ph
       let h := shoff + 64 * ro_sec_idx
       rdU64 elf (p + 16) ≤ rdU64 elf (h + 16) ∧
       rdU64 elf (h + 16) - rdU64 elf (p + 16) + rdU64 elf (h + 32) ≤ rdU64 elf (p + 32) ∧
       rdU64 elf (h + 24) = rdU64 elf (p + 8) + (rdU64 elf (h + 16) - rdU64 elf (p + 16))) := by
    have hro := htx_bind.2.2.2
    unfold rodataBindOk at hro
    by_cases hrc0 : ro_sec_cnt = 0
    · exact Or.inl hrc0
    · simp only [hrc0, ↓reduceIte] at hro
      by_cases hbad : ro_sec_cnt > 1 ∨ ro_sec_idx = 0 ∨ ro_sec_idx ≥ shnum
      · simp [hbad] at hro
      · simp only [hbad, ↓reduceIte] at hro
        by_cases hpc : countPhKind elf phoff phnum 1 0 ≠ 1
        · simp [hpc] at hro
        · simp only [hpc, ↓reduceIte] at hro
          by_cases hpi : ro_ph ≥ phnum
          · simp [ro_ph, hpi] at hro
          · simp only [show ¬(findPhKind elf phoff phnum 1 0 ≥ phnum) by dsimp only [ro_ph] at hpi; omega, ↓reduceIte] at hro
            split at hro
            · rename_i hc; rcases hc with ⟨h1, h2, h3, h4, h5⟩
              exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega, h1,
                by dsimp only [ro_ph]; omega, by dsimp only [ro_ph]; omega⟩
            · simp at hro
  unfold execSymsStage at hphsecs
  simp at hphsecs
  rcases hphsecs with ⟨_ht1, _ht2, hoi1, hoi2, hsi_1, hsi_2, ho1, ho2, ho3, ho4, hs1, hs2, hs3, hs4, hsi1, hsi2, hst1, hst2, hst3, hsym0_nz, hsyms_nz, hcnt_st⟩
  have hidxs : 0 < accord_idx ∧ accord_idx < shnum ∧ 0 < sym_idx ∧ sym_idx < shnum := by
    dsimp only [accord_idx, sym_idx, shnum, shoff, shstr_off, shstr_end, shstr_sz, st_hdr, e_shstr] at *
    omega
  have h_accord_hdr : execAccordHdrOff elf = shoff + 64 * accord_idx := by
    unfold execAccordHdrOff execAccordHdrStage
    have h0 : ¬(hdrOk elf = 0 ∨ elf.length < 64) := fun hc => hc.elim hhdr_ok0 hlen64
    have h1 : ¬(rdU16 elf 60 < 2 ∨ rdU16 elf 60 > 64 ∨ rdU64 elf 40 < 64 ∨ rdU64 elf 40 > elf.length ∨
        64 * rdU16 elf 60 > elf.length - rdU64 elf 40 ∨ rdU16 elf 62 = 0 ∨ rdU16 elf 62 ≥ rdU16 elf 60) := by omega
    have h2 : ¬(rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24) > elf.length ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) = 0 ∨
        rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 32) > elf.length - rdU64 elf (rdU64 elf 40 + 64 * rdU16 elf 62 + 24)) := by
      have := hs0_st.2; dsimp only at this; omega
    have h3 : ¬(accord_idx = 0 ∨ accord_idx ≥ shnum) := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    change (if accord_idx = 0 ∨ accord_idx ≥ shnum then 0 else shoff + 64 * accord_idx) = shoff + 64 * accord_idx
    simp only [h3, ↓reduceIte]
  rw [h_accord_hdr] at h_accord_off_eq h_accord_sz_eq
  let text_addr := rdU64 elf (shoff + 64 * text_idx + 16)
  let text_sz := rdU64 elf (shoff + 64 * text_idx + 32)
  let accord_off := rdU64 elf (shoff + 64 * accord_idx + 24)
  let accord_sz := rdU64 elf (shoff + 64 * accord_idx + 32)
  let sym_hdr := shoff + 64 * sym_idx
  let sym_off := rdU64 elf (sym_hdr + 24)
  let sym_sz := rdU64 elf (sym_hdr + 32)
  let str_idx := rdU32 elf (sym_hdr + 40)
  have hacc_b : 0 < accord_sz ∧ accord_sz ≤ 1048576 ∧ accord_off + accord_sz ≤ elf.length := by
    dsimp only [accord_off, accord_sz, accord_idx]; omega
  have hsym_b : sym_sz ≥ 24 ∧ sym_sz % 24 = 0 ∧ sym_off + sym_sz ≤ elf.length := by
    dsimp only [sym_off, sym_sz, sym_hdr, sym_idx]; omega
  have hstr_idx : 0 < str_idx ∧ str_idx < shnum := by
    dsimp only [str_idx, sym_hdr, sym_idx]; omega
  let nsyms := sym_sz / 24
  let str_hdr := shoff + 64 * str_idx
  let str_off := rdU64 elf (str_hdr + 24)
  let str_sz := rdU64 elf (str_hdr + 32)
  let str_end := str_off + str_sz
  have hstr_b : str_off < str_end ∧ str_end ≤ elf.length := by
    dsimp only [str_off, str_sz, str_end, str_hdr, str_idx, sym_hdr, sym_idx]; omega
  have hsym0 : sym0Ok elf sym_off = 1 := by
    dsimp only [sym_off, sym_hdr, sym_idx] at hsym0_nz ⊢
    unfold sym0Ok at hsym0_nz ⊢; split at hsym0_nz <;> simp_all
  have hall_syms : allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry 1 = 1 :=
    all_up_01 (allSymsOk.eq_1 elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry) 1 hsyms_nz
  refine {
    len_ge_64 := by omega
    magic := hmagic
    class_data_ver := hcdv
    et_exec := hhdr_fields.1
    machine := hhdr_fields.2.1
    elf_ver := hhdr_fields.2.2.1
    ehsize_64 := hhdr_fields.2.2.2.1
    phentsize_56 := hhdr_fields.2.2.2.2.1
    shentsize_64 := hhdr_fields.2.2.2.2.2
    phnum_bounds := hph_b.1
    phoff_bounds := hph_b.2
    shnum_bounds := hsh_b.1
    shoff_bounds := hsh_b.2
    shstrndx_bounds := hshstr
    sec0_null := hs0_st.1
    shstrtab_valid := hs0_st.2
    all_ph_wx_valid := fun i hi => phOkOne_imp elf phoff i (all_up (allPhOk.eq_1 elf phoff phnum) 0 hall_ph i (Nat.zero_le _) hi)
    ph_counts_and_disjoint := ⟨hph_cnts.1, hph_cnts.2.1, hph_cnts.2.2, hex_ph, hro_disj⟩
    all_sections_valid := fun i hi1 hi2 =>
      secOkOne_imp elf shoff shnum shstr_off shstr_end i
        (all_up (allSecsOk.eq_1 elf shoff shnum shstr_off shstr_end) 1 hall_secs i hi1 hi2)
    unique_required_sections := hcounts
    text_and_rodata_segment_binding := ⟨htx_idx.1, htx_idx.2, htx_bind.1, htx_bind.2.1, htx_bind.2.2.1, hro_bind⟩
    no_protected_relocs := fun i hi1 hi2 =>
      noProtRelocs_imp elf shoff shnum text_idx ro_sec_idx accord_idx proof_idx hno_rel i hi1 hi2
    accord_section_bounds := ⟨hidxs.1, hidxs.2.1, h_accord_off_eq.symm, h_accord_sz_eq.symm,
      by rw [h_accord_sz_eq]; exact hacc_b.1, by rw [h_accord_sz_eq]; exact hacc_b.2.1,
      by rw [h_accord_off_eq, h_accord_sz_eq]; exact hacc_b.2.2⟩
    symtab_and_entry_valid := by
      dsimp only
      refine ⟨htx_idx.1, htx_idx.2, hidxs.2.2.1, hidxs.2.2.2,
        hsym_b.1, hsym_b.2.1, hsym_b.2.2, hstr_idx.1, hstr_idx.2, hstr_b.1, hstr_b.2,
        hsym0, hcnt_st, ?_⟩
      intro k hk1 hk2
      exact symOkOne_imp elf sym_off str_off str_end text_idx text_addr text_sz e_entry k
        (all_up (allSymsOk.eq_1 elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry) 1 hall_syms k hk1 hk2)
  }

end GateExecElf
