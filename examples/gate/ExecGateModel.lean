import ElfModel

/-!
Independent pure-Lean model of little-endian ELF64 static executable (`ET_EXEC`)
structural, W^X segment, entry-point, and `.ode.ocl` validation for Carol's
executable delivery gate (`examples/gate/exec_gate.ode`).

1. Defines computable mirrors of the 42 canonical definitions `f0 .. f41`
   of contract `p432mbgxz2t3pckmflz7o3w2ffjwfdxmlwchjitdsckpkc2rj5zq`
   (reusing `GateElf` byte readers, string-table scanner, hook matcher,
   section-kind scanner, and null-symbol predicate directly).
2. Defines the declarative specification `ValidElf64ETExec elf oclOff oclSz`
   capturing every ELF64 header, strict W^X `PT_LOAD` / `PT_GNU_STACK`,
   page-alignment, disjoint page-span, `.text` == exec `PT_LOAD`, optional
   `.rodata` containment, hook-free, extra-exec-free, protected-reloc-free,
   zero-`SHN_UNDEF`, unique `_start == e_entry`, and `.ode.ocl` bound invariant.
3. Proves `execGateOut_sound`: whenever `execGateOut elf` has byte 0 equal to `1`,
   `ValidElf64ETExec elf (rdU64 out 8) (rdU64 out 16)` holds.
-/

namespace GateExecElf
open GateElf

/-! ## ASCII constant and `_start` matcher -/

def startBytes : List Nat := [95, 115, 116, 97, 114, 116] -- "_start"

def isStartName (b : List Nat) (p e : Nat) : Nat :=
  if e - p = 6 ∧ b.getD p 0 = 95 ∧ b.getD (p + 1) 0 = 115 ∧ b.getD (p + 2) 0 = 116 ∧
     b.getD (p + 3) 0 = 97 ∧ b.getD (p + 4) 0 = 114 ∧ b.getD (p + 5) 0 = 116
  then 1 else 0

/-! ## Computable mirrors of `exec_gate.ode` canonical functions -/

def hdrCheckTbls (elf : List Nat) (e_phoff e_phnum e_shoff e_shnum e_shstr : Nat) : Nat :=
  if e_phnum < 2 ∨ e_phnum > 16 ∨ e_phoff < 64 ∨ e_phoff > elf.length ∨ 56 * e_phnum > elf.length - e_phoff then 0
  else if e_shnum < 2 ∨ e_shnum > 64 ∨ e_shoff < 64 ∨ e_shoff > elf.length ∨ 64 * e_shnum > elf.length - e_shoff then 0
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
    let e_phent := rdU16 elf 54
    let e_shent := rdU16 elf 58
    if e_type ≠ 2 ∨ (e_mach ≠ 62 ∧ e_mach ≠ 183) ∨ e_ver ≠ 1 ∨
       e_ehsz ≠ 64 ∨ e_phent ≠ 56 ∨ e_shent ≠ 64 then 0
    else hdrCheckTbls elf (rdU64 elf 32) (rdU16 elf 56) (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62)

def phOkOne (elf : List Nat) (phoff i : Nat) : Nat :=
  let p := phoff + 56 * i
  let p_type := rdU32 elf p
  let p_flags := rdU32 elf (p + 4)
  let p_off := rdU64 elf (p + 8)
  let p_vaddr := rdU64 elf (p + 16)
  let p_fsz := rdU64 elf (p + 32)
  let p_msz := rdU64 elf (p + 40)
  if p_type = 1685382481 then
    if p_flags % 2 = 0 then 1 else 0
  else if p_type = 1 then
    if (p_flags = 5 ∨ p_flags = 4) ∧ p_fsz = p_msz ∧
       p_off ≤ elf.length ∧ p_fsz ≤ elf.length - p_off ∧
       p_vaddr ≤ 281474976710656 ∧ p_vaddr % 4096 = p_off % 4096
    then 1 else 0
  else 0

def allPhOk (elf : List Nat) (phoff phnum i : Nat) : Nat :=
  if _h : i < phnum then
    if phOkOne elf phoff i = 1 then allPhOk elf phoff phnum (i + 1) else 0
  else 1
termination_by phnum - i

def phIsKind (elf : List Nat) (phoff i kind : Nat) : Nat :=
  let p := phoff + 56 * i
  let p_type := rdU32 elf p
  let p_flags := rdU32 elf (p + 4)
  if kind = 0 then if p_type = 1 ∧ p_flags = 5 then 1 else 0
  else if kind = 1 then if p_type = 1 ∧ p_flags = 4 then 1 else 0
  else if p_type = 1685382481 then 1 else 0

def countPhKind (elf : List Nat) (phoff phnum kind i : Nat) : Nat :=
  if _h : i < phnum then
    phIsKind elf phoff i kind + countPhKind elf phoff phnum kind (i + 1)
  else 0
termination_by phnum - i

def findPhKind (elf : List Nat) (phoff phnum kind i : Nat) : Nat :=
  if _h : i < phnum then
    if phIsKind elf phoff i kind = 1 then i else findPhKind elf phoff phnum kind (i + 1)
  else phnum
termination_by phnum - i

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

def secCheckBody (elf : List Nat) (shoff shnum h sh_type sh_flags sh_size np ne : Nat) : Nat :=
  if sh_type = 14 ∨ sh_type = 15 ∨ sh_type = 16 ∨ isHookName elf np ne = 1 then 0
  else if (sh_flags / 4) % 2 = 1 ∧ isTextName elf np ne = 0 then 0
  else if isTextName elf np ne = 1 then
    if sh_type = 1 ∧ sh_size > 0 ∧ sh_flags = 6 then 1 else 0
  else if isOclName elf np ne = 1 then
    if sh_type = 1 ∧ sh_flags = 0 ∧ sh_size > 0 ∧ sh_size ≤ 1048576 then 1 else 0
  else if isProofName elf np ne = 1 then
    if sh_type = 1 ∧ sh_flags = 0 ∧ sh_size > 0 then 1 else 0
  else if isRodataName elf np ne = 1 then
    if sh_type = 1 ∧ sh_flags % 2 = 0 ∧ (sh_flags / 4) % 2 = 0 then 1 else 0
  else if sh_type = 2 then
    let sh_link := rdU32 elf (h + 40)
    let sh_ent := rdU64 elf (h + 56)
    if sh_ent = 24 ∧ sh_size ≥ 24 ∧ sh_size ≤ elf.length ∧ sh_link > 0 ∧ sh_link < shnum ∧ sh_size % 24 = 0 then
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

def noProtRelocs (elf : List Nat) (shoff shnum text_idx ro_idx ocl_idx proof_idx i : Nat) : Nat :=
  if _h : i < shnum then
    let h := shoff + 64 * i
    let sh_type := rdU32 elf (h + 4)
    let sh_info := rdU32 elf (h + 44)
    if (sh_type = 4 ∨ sh_type = 9) ∧
       (sh_info = text_idx ∨ sh_info = ocl_idx ∨ sh_info = proof_idx ∨ (ro_idx < shnum ∧ sh_info = ro_idx))
    then 0
    else noProtRelocs elf shoff shnum text_idx ro_idx ocl_idx proof_idx (i + 1)
  else 1
termination_by shnum - i

def symOkOne (elf : List Nat) (sym_off str_off str_end text_idx text_addr text_sz e_entry k : Nat) : Nat :=
  let e := sym_off + 24 * k
  let st_name := rdU32 elf e
  let st_info := elf.getD (e + 4) 0
  let st_type := st_info % 16
  let st_shndx := rdU16 elf (e + 6)
  let st_val := rdU64 elf (e + 8)
  let st_sz := rdU64 elf (e + 16)
  if st_shndx = 0 then 0
  else if st_name ≥ str_end - str_off then 0
  else
    let np := str_off + st_name
    let ne := cstrEnd elf np str_end
    if ne < np ∨ ne ≥ str_end then 0
    else if isStartName elf np ne = 1 then
      if st_shndx = text_idx ∧ (st_type = 0 ∨ st_type = 2) ∧
         st_sz > 0 ∧ st_val = e_entry ∧
         st_val ≥ text_addr ∧ st_val - text_addr ≤ text_sz ∧
         st_sz ≤ text_sz - (st_val - text_addr)
      then 1 else 0
    else if st_shndx = text_idx ∧ (st_type = 0 ∨ st_type = 2) then
      if ne > np ∧ st_val ≥ text_addr ∧ st_val - text_addr ≤ text_sz ∧
         st_sz ≤ text_sz - (st_val - text_addr)
      then 1 else 0
    else 1

def allSymsOk (elf : List Nat) (sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry k : Nat) : Nat :=
  if _h : k < nsyms then
    if symOkOne elf sym_off str_off str_end text_idx text_addr text_sz e_entry k = 1 then
      allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry (k + 1)
    else 0
  else 1
termination_by nsyms - k

def countStartSyms (elf : List Nat) (sym_off nsyms str_off str_end k : Nat) : Nat :=
  if _h : k < nsyms then
    let e := sym_off + 24 * k
    let st_name := rdU32 elf e
    let add :=
      if st_name < str_end - str_off then
        let np := str_off + st_name
        let ne := cstrEnd elf np str_end
        if ne ≥ np ∧ ne < str_end then isStartName elf np ne else 0
      else 0
    add + countStartSyms elf sym_off nsyms str_off str_end (k + 1)
  else 0
termination_by nsyms - k

def rodataBindOk (elf : List Nat) (phoff phnum shoff shnum ro_sec_cnt ro_sec_idx : Nat) : Nat :=
  if ro_sec_cnt = 0 then 1
  else if ro_sec_cnt > 1 ∨ ro_sec_idx = 0 ∨ ro_sec_idx ≥ shnum then 0
  else if countPhKind elf phoff phnum 1 0 ≠ 1 then 0
  else
    let ro_ph := findPhKind elf phoff phnum 1 0
    if ro_ph ≥ phnum then 0
    else
      let p := phoff + 56 * ro_ph
      let ro_off := rdU64 elf (p + 8)
      let ro_vaddr := rdU64 elf (p + 16)
      let ro_fsz := rdU64 elf (p + 32)
      let h := shoff + 64 * ro_sec_idx
      let rd_addr := rdU64 elf (h + 16)
      let rd_off := rdU64 elf (h + 24)
      let rd_sz := rdU64 elf (h + 32)
      if rd_addr ≥ ro_vaddr ∧ rd_addr - ro_vaddr ≤ ro_fsz ∧
         rd_sz ≤ ro_fsz - (rd_addr - ro_vaddr) ∧
         rd_off ≥ ro_off ∧ rd_off - ro_off = rd_addr - ro_vaddr
      then 1 else 0

def execSegBindStage (elf : List Nat) (e_phoff e_phnum e_shoff e_shnum ex_ph text_idx ro_sec_cnt ro_sec_idx : Nat) : Nat :=
  if ex_ph ≥ e_phnum ∨ text_idx = 0 ∨ text_idx ≥ e_shnum then 0
  else
    let ep := e_phoff + 56 * ex_ph
    let ex_off := rdU64 elf (ep + 8)
    let ex_vaddr := rdU64 elf (ep + 16)
    let ex_fsz := rdU64 elf (ep + 32)
    let th := e_shoff + 64 * text_idx
    let text_addr := rdU64 elf (th + 16)
    let text_off := rdU64 elf (th + 24)
    let text_sz := rdU64 elf (th + 32)
    if text_addr ≠ ex_vaddr ∨ text_off ≠ ex_off ∨ text_sz ≠ ex_fsz then 0
    else rodataBindOk elf e_phoff e_phnum e_shoff e_shnum ro_sec_cnt ro_sec_idx

def execSymsStage (elf : List Nat) (e_entry e_shoff e_shnum text_idx ocl_idx sym_idx : Nat) : Nat :=
  if text_idx = 0 ∨ text_idx ≥ e_shnum ∨ ocl_idx = 0 ∨ ocl_idx ≥ e_shnum ∨ sym_idx = 0 ∨ sym_idx ≥ e_shnum then 0
  else
    let th := e_shoff + 64 * text_idx
    let text_addr := rdU64 elf (th + 16)
    let text_sz := rdU64 elf (th + 32)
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
        else if allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry 1 = 0 then 0
        else if countStartSyms elf sym_off nsyms str_off str_end 1 ≠ 1 then 0
        else 1

def execPhSecsStage (elf : List Nat) (e_entry e_phoff e_phnum e_shoff e_shnum shstr_off shstr_end : Nat) : Nat :=
  if allPhOk elf e_phoff e_phnum 0 = 0 then 0
  else if countPhKind elf e_phoff e_phnum 2 0 ≠ 1 then 0
  else if countPhKind elf e_phoff e_phnum 0 0 ≠ 1 then 0
  else
    let ro_ph_cnt := countPhKind elf e_phoff e_phnum 1 0
    if ro_ph_cnt > 1 then 0
    else
      let ex_ph := findPhKind elf e_phoff e_phnum 0 0
      let ro_ph := findPhKind elf e_phoff e_phnum 1 0
      if ex_ph ≥ e_phnum then 0
      else if ro_ph_cnt = 1 ∧ (ro_ph ≥ e_phnum ∨ phPairDisjoint elf e_phoff ex_ph ro_ph = 0) then 0
      else if allSecsOk elf e_shoff e_shnum shstr_off shstr_end 1 = 0 then 0
      else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 0 1 ≠ 1 then 0
      else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 1 1 ≠ 1 then 0
      else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 2 1 ≠ 1 then 0
      else if countSecKind elf e_shoff e_shnum shstr_off shstr_end 3 1 ≠ 1 then 0
      else
        let text_idx := findSecKind elf e_shoff e_shnum shstr_off shstr_end 0 1
        let ocl_idx := findSecKind elf e_shoff e_shnum shstr_off shstr_end 1 1
        let proof_idx := findSecKind elf e_shoff e_shnum shstr_off shstr_end 2 1
        let sym_idx := findSecKind elf e_shoff e_shnum shstr_off shstr_end 3 1
        let ro_sec_cnt := countSecKind elf e_shoff e_shnum shstr_off shstr_end 4 1
        let ro_sec_idx := findSecKind elf e_shoff e_shnum shstr_off shstr_end 4 1
        if proof_idx = 0 ∨ proof_idx ≥ e_shnum then 0
        else if execSegBindStage elf e_phoff e_phnum e_shoff e_shnum ex_ph text_idx ro_sec_cnt ro_sec_idx = 0 then 0
        else if noProtRelocs elf e_shoff e_shnum text_idx ro_sec_idx ocl_idx proof_idx 1 = 0 then 0
        else execSymsStage elf e_entry e_shoff e_shnum text_idx ocl_idx sym_idx

def execHdrStage (elf : List Nat) (e_entry e_phoff e_phnum e_shoff e_shnum e_shstr : Nat) : Nat :=
  if e_phnum < 2 ∨ e_phnum > 16 ∨ e_phoff < 64 ∨ e_phoff > elf.length ∨ 56 * e_phnum > elf.length - e_phoff then 0
  else if e_shnum < 2 ∨ e_shnum > 64 ∨ e_shoff < 64 ∨ e_shoff > elf.length ∨
          64 * e_shnum > elf.length - e_shoff ∨ e_shstr = 0 ∨ e_shstr ≥ e_shnum then 0
  else
    let st_hdr := e_shoff + 64 * e_shstr
    let shstr_off := rdU64 elf (st_hdr + 24)
    let shstr_sz := rdU64 elf (st_hdr + 32)
    if shstr_off > elf.length ∨ shstr_sz = 0 ∨ shstr_sz > elf.length - shstr_off then 0
    else execPhSecsStage elf e_entry e_phoff e_phnum e_shoff e_shnum shstr_off (shstr_off + shstr_sz)

def execGateOk (elf : List Nat) : Nat :=
  if hdrOk elf = 0 ∨ elf.length < 64 then 0
  else execHdrStage elf (rdU64 elf 24) (rdU64 elf 32) (rdU16 elf 56) (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62)

def execOclHdrStage (elf : List Nat) (e_shoff e_shnum e_shstr : Nat) : Nat :=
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

def execOclHdrOff (elf : List Nat) : Nat :=
  if hdrOk elf = 0 ∨ elf.length < 64 then 0
  else execOclHdrStage elf (rdU64 elf 40) (rdU16 elf 60) (rdU16 elf 62)

def execGateByte (elf : List Nat) (j : Nat) : Nat :=
  let h := execOclHdrOff elf
  if execGateOk elf = 0 ∨ h = 0 ∨ h + 40 > elf.length then 0
  else if j = 0 then 1
  else if j < 8 then 0
  else elf.getD (h + 16 + j) 0

def execGateOut (elf : List Nat) : List Nat :=
  (List.range 24).map fun j => execGateByte elf j

theorem execGateOut_length (elf : List Nat) : (execGateOut elf).length = 24 := by
  simp [execGateOut]

/-! ## Declarative ELF64 ET_EXEC validity specification & soundness proof -/

/-- Declarative specification of a valid little-endian static Linux ELF64 executable
    accepted by Carol's `exec_gate`, locating its unique `.ode.ocl` section at
    `[oclOff .. oclOff + oclSz)`. -/
structure ValidElf64ETExec (elf : List Nat) (oclOff oclSz : Nat) : Prop where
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
    let ocl_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
    let proof_idx := findSecKind elf shoff shnum shstr_off shstr_end 2 1
    let ro_idx := findSecKind elf shoff shnum shstr_off shstr_end 4 1
    ∀ i, 1 ≤ i → i < shnum →
      let h := shoff + 64 * i
      let sh_type := rdU32 elf (h + 4)
      let sh_info := rdU32 elf (h + 44)
      (sh_type = 4 ∨ sh_type = 9) →
        sh_info ≠ text_idx ∧ sh_info ≠ ocl_idx ∧ sh_info ≠ proof_idx ∧
        (ro_idx < shnum → sh_info ≠ ro_idx)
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

private theorem allPhOk_imp (elf : List Nat) (phoff phnum : Nat) :
    ∀ i, allPhOk elf phoff phnum i = 1 → ∀ j, i ≤ j → j < phnum → phOkOne elf phoff j = 1 := by
  intro i h
  unfold allPhOk at h
  split at h
  · split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hji : j = i
      · subst hji; exact h1
      · exact allPhOk_imp elf phoff phnum (i + 1) h j (by omega) hj2
    · simp at h
  · intro j hj1 hj2; omega
termination_by i _ => phnum - i

private theorem allPhOk_01 (elf : List Nat) (phoff phnum : Nat) :
    ∀ i, allPhOk elf phoff phnum i = 0 ∨ allPhOk elf phoff phnum i = 1 := by
  intro i; unfold allPhOk; split
  · split
    · exact allPhOk_01 elf phoff phnum (i + 1)
    · left; rfl
  · right; rfl
termination_by i => phnum - i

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

private theorem allSecsOk_imp (elf : List Nat) (shoff shnum shstr_off shstr_end : Nat) :
    ∀ i, allSecsOk elf shoff shnum shstr_off shstr_end i = 1 →
      ∀ j, i ≤ j → j < shnum → secOkOne elf shoff shnum shstr_off shstr_end j = 1 := by
  intro i h
  unfold allSecsOk at h
  split at h
  · split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hji : j = i
      · subst hji; exact h1
      · exact allSecsOk_imp elf shoff shnum shstr_off shstr_end (i + 1) h j (by omega) hj2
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

private theorem noProtRelocs_imp (elf : List Nat) (shoff shnum text_idx ro_idx ocl_idx proof_idx : Nat) :
    ∀ i, noProtRelocs elf shoff shnum text_idx ro_idx ocl_idx proof_idx i = 1 →
      ∀ j, i ≤ j → j < shnum →
        let h := shoff + 64 * j
        let sh_type := rdU32 elf (h + 4)
        let sh_info := rdU32 elf (h + 44)
        (sh_type = 4 ∨ sh_type = 9) →
          sh_info ≠ text_idx ∧ sh_info ≠ ocl_idx ∧ sh_info ≠ proof_idx ∧
          (ro_idx < shnum → sh_info ≠ ro_idx) := by
  intro i h
  unfold noProtRelocs at h; dsimp only at h
  split at h
  · split at h
    · simp at h
    · rename_i hlt hok
      intro j hj1 hj2
      dsimp only
      intro hty
      by_cases hji : j = i
      · subst hji
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hok ⟨hty, Or.inl heq⟩
        · intro heq; exact hok ⟨hty, Or.inr (Or.inl heq)⟩
        · intro heq; exact hok ⟨hty, Or.inr (Or.inr (Or.inl heq))⟩
        · intro hro heq; exact hok ⟨hty, Or.inr (Or.inr (Or.inr ⟨hro, heq⟩))⟩
      · exact noProtRelocs_imp elf shoff shnum text_idx ro_idx ocl_idx proof_idx (i + 1) h j (by omega) hj2 hty
  · intro j hj1 hj2; omega
termination_by i _ => shnum - i

private theorem noProtRelocs_01 (elf : List Nat) (shoff shnum text_idx ro_idx ocl_idx proof_idx : Nat) :
    ∀ i, noProtRelocs elf shoff shnum text_idx ro_idx ocl_idx proof_idx i = 0 ∨
         noProtRelocs elf shoff shnum text_idx ro_idx ocl_idx proof_idx i = 1 := by
  intro i; unfold noProtRelocs; dsimp only; split
  · split
    · left; rfl
    · exact noProtRelocs_01 elf shoff shnum text_idx ro_idx ocl_idx proof_idx (i + 1)
  · right; rfl
termination_by i => shnum - i

private theorem allSymsOk_imp (elf : List Nat) (sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry : Nat) :
    ∀ k, allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry k = 1 →
      ∀ j, k ≤ j → j < nsyms →
        symOkOne elf sym_off str_off str_end text_idx text_addr text_sz e_entry j = 1 := by
  intro k h
  unfold allSymsOk at h
  split at h
  · split at h
    · rename_i h1
      intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk; exact h1
      · exact allSymsOk_imp elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry (k + 1) h j (by omega) hj2
    · simp at h
  · intro j hj1 hj2; omega
termination_by k _ => nsyms - k

private theorem allSymsOk_01 (elf : List Nat) (sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry : Nat) :
    ∀ k, allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry k = 0 ∨
         allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry k = 1 := by
  intro k; unfold allSymsOk; split
  · split
    · exact allSymsOk_01 elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry (k + 1)
    · left; rfl
  · right; rfl
termination_by k => nsyms - k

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
  have hok_cond : ¬(execGateOk elf = 0 ∨ execOclHdrOff elf = 0 ∨ execOclHdrOff elf + 40 > elf.length) := by
    intro hc; simp [hc] at hflag
  have hgate_nz : execGateOk elf ≠ 0 := fun h0 => hok_cond (Or.inl h0)
  have h_ocl_off_eq : rdU64 (execGateOut elf) 8 = rdU64 elf (execOclHdrOff elf + 24) := by
    have hb (j : Nat) (h8 : 8 ≤ j) (h24 : j < 24) :
        (execGateOut elf).getD j 0 = elf.getD (execOclHdrOff elf + 16 + j) 0 := by
      rw [execGateOut_getD elf j h24]; unfold execGateByte
      simp only [hok_cond, show j ≠ 0 by omega, show ¬(j < 8) by omega, ↓reduceIte]
    unfold rdU64 rdU32 rdU16
    simp only [hb 8 (by decide) (by decide), hb 9 (by decide) (by decide),
      hb 10 (by decide) (by decide), hb 11 (by decide) (by decide),
      hb 12 (by decide) (by decide), hb 13 (by decide) (by decide),
      hb 14 (by decide) (by decide), hb 15 (by decide) (by decide), Nat.add_assoc]
  have h_ocl_sz_eq : rdU64 (execGateOut elf) 16 = rdU64 elf (execOclHdrOff elf + 32) := by
    have hb (j : Nat) (h8 : 8 ≤ j) (h24 : j < 24) :
        (execGateOut elf).getD j 0 = elf.getD (execOclHdrOff elf + 16 + j) 0 := by
      rw [execGateOut_getD elf j h24]; unfold execGateByte
      simp only [hok_cond, show j ≠ 0 by omega, show ¬(j < 8) by omega, ↓reduceIte]
    unfold rdU64 rdU32 rdU16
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
  have hall_ph : allPhOk elf phoff phnum 0 = 1 := by
    by_cases h0 : allPhOk elf phoff phnum 0 = 0
    · simp [h0] at hphsecs
    · rcases allPhOk_01 elf phoff phnum 0 with h | h
      · exact absurd h h0
      · exact h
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
  have hall_secs : allSecsOk elf shoff shnum shstr_off shstr_end 1 = 1 := by
    by_cases h0 : allSecsOk elf shoff shnum shstr_off shstr_end 1 = 0
    · simp [h0] at hphsecs
    · rcases allSecsOk_01 elf shoff shnum shstr_off shstr_end 1 with h | h
      · exact absurd h h0
      · exact h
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
  let ocl_idx := findSecKind elf shoff shnum shstr_off shstr_end 1 1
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
  have hno_rel : noProtRelocs elf shoff shnum text_idx ro_sec_idx ocl_idx proof_idx 1 = 1 := by
    by_cases h0 : noProtRelocs elf shoff shnum text_idx ro_sec_idx ocl_idx proof_idx 1 = 0
    · simp [text_idx, ro_sec_idx, ocl_idx, proof_idx, h0] at hphsecs
    · rcases noProtRelocs_01 elf shoff shnum text_idx ro_sec_idx ocl_idx proof_idx 1 with h | h
      · exact absurd h h0
      · exact h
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
  have hidxs : 0 < ocl_idx ∧ ocl_idx < shnum ∧ 0 < sym_idx ∧ sym_idx < shnum := by
    dsimp only [ocl_idx, sym_idx, shnum, shoff, shstr_off, shstr_end, shstr_sz, st_hdr, e_shstr] at *
    omega
  have h_ocl_hdr : execOclHdrOff elf = shoff + 64 * ocl_idx := by
    unfold execOclHdrOff execOclHdrStage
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
  let text_addr := rdU64 elf (shoff + 64 * text_idx + 16)
  let text_sz := rdU64 elf (shoff + 64 * text_idx + 32)
  let ocl_off := rdU64 elf (shoff + 64 * ocl_idx + 24)
  let ocl_sz := rdU64 elf (shoff + 64 * ocl_idx + 32)
  let sym_hdr := shoff + 64 * sym_idx
  let sym_off := rdU64 elf (sym_hdr + 24)
  let sym_sz := rdU64 elf (sym_hdr + 32)
  let str_idx := rdU32 elf (sym_hdr + 40)
  have hocl_b : 0 < ocl_sz ∧ ocl_sz ≤ 1048576 ∧ ocl_off + ocl_sz ≤ elf.length := by
    dsimp only [ocl_off, ocl_sz, ocl_idx]; omega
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
  have hall_syms : allSymsOk elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry 1 = 1 := by
    rcases allSymsOk_01 elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry 1 with h | h
    · exact absurd h hsyms_nz
    · exact h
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
    all_ph_wx_valid := fun i hi => phOkOne_imp elf phoff i (allPhOk_imp elf phoff phnum 0 hall_ph i (Nat.zero_le _) hi)
    ph_counts_and_disjoint := ⟨hph_cnts.1, hph_cnts.2.1, hph_cnts.2.2, hex_ph, hro_disj⟩
    all_sections_valid := fun i hi1 hi2 =>
      secOkOne_imp elf shoff shnum shstr_off shstr_end i
        (allSecsOk_imp elf shoff shnum shstr_off shstr_end 1 hall_secs i hi1 hi2)
    unique_required_sections := hcounts
    text_and_rodata_segment_binding := ⟨htx_idx.1, htx_idx.2, htx_bind.1, htx_bind.2.1, htx_bind.2.2.1, hro_bind⟩
    no_protected_relocs := fun i hi1 hi2 =>
      noProtRelocs_imp elf shoff shnum text_idx ro_sec_idx ocl_idx proof_idx 1 hno_rel i hi1 hi2
    ocl_section_bounds := ⟨hidxs.1, hidxs.2.1, h_ocl_off_eq.symm, h_ocl_sz_eq.symm,
      by rw [h_ocl_sz_eq]; exact hocl_b.1, by rw [h_ocl_sz_eq]; exact hocl_b.2.1,
      by rw [h_ocl_off_eq, h_ocl_sz_eq]; exact hocl_b.2.2⟩
    symtab_and_entry_valid := by
      dsimp only
      refine ⟨htx_idx.1, htx_idx.2, hidxs.2.2.1, hidxs.2.2.2,
        hsym_b.1, hsym_b.2.1, hsym_b.2.2, hstr_idx.1, hstr_idx.2, hstr_b.1, hstr_b.2,
        hsym0, hcnt_st, ?_⟩
      intro k hk1 hk2
      exact symOkOne_imp elf sym_off str_off str_end text_idx text_addr text_sz e_entry k
        (allSymsOk_imp elf sym_off nsyms str_off str_end text_idx text_addr text_sz e_entry 1 hall_syms k hk1 hk2)
  }

end GateExecElf
