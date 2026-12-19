import ExecGateModel
import ExecGateDefs

/-!
Contract-equation bridge for `exec_gate.ode`
(`qvmyyqoqvpwh4fp4og6szl2lswkhuigpe2iqr5v2w6iruuvuis2a`), Part 1:
lookup oracle `specTable` for all 41 helper defs (`f1 .. f41`), byte readers
(`f8, f7, f13`), string/name matchers (`f9, f12, f6, f11, f10, f21, f36, f38, f37, f35`),
null symbol (`f24`), ELF64 ET_EXEC header (`f15, f14`), and section-kind /
`.accord` header offset scanners (`f5, f4, f31, f3, f2`).
-/

namespace GateExecElfBridge
open Ode GateEval GateElf GateExecElf

theorem Shape.find {ds : List Def} (sh : Shape ds) (d : Def) (hm : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d hm

/-! ## Lookup-based `specTable` oracle (`g_f1 .. g_f41`) -/

def g_f8 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 2 ≤ b.length then some (.int (rdU16 b off)) else none
  | _ => none

def g_f7 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 4 ≤ b.length then some (.int (rdU32 b off)) else none
  | _ => none

def g_f13 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 8 ≤ b.length then some (.int (rdU64 b off)) else none
  | _ => none

def g_f9 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun pos => onNat v2 fun lim =>
      if pos ≤ lim ∧ lim ≤ b.length then some (.int (cstrEnd b pos lim)) else none
  | _ => none

def g_f12 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isTextName b p e)) else none
  | _ => none

def g_f6 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isRodataName b p e)) else none
  | _ => none

def g_f11 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isOclName b p e)) else none
  | _ => none

def g_f10 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isProofName b p e)) else none
  | _ => none

def g_f21 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isStartName b p e)) else none
  | _ => none

def g_f36 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isHookShort b p e)) else none
  | _ => none

def g_f38 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isArrayTail b p e)) else none
  | _ => none

def g_f37 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isHookArray b p e)) else none
  | _ => none

def g_f35 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e =>
      if p ≤ e ∧ e ≤ b.length then some (.int (isHookName b p e)) else none
  | _ => none

def g_f24 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 24 ≤ b.length then some (.int (sym0Ok b off)) else none
  | _ => none

def g_f15 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun phnum =>
      onNat v3 fun shoff => onNat v4 fun shnum => onNat v5 fun shstr =>
        some (.int (GateExecElf.hdrCheckTbls elf phoff phnum shoff shnum shstr))
  | _ => none

def g_f14 : List Val → Option Val
  | [v0] => onBytes v0 fun elf => some (.int (GateExecElf.hdrOk elf))
  | _ => none

def g_f5 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun so => onNat v3 fun se =>
      onNat v4 fun i => onNat v5 fun kind =>
        if shoff + 64 * i + 64 ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (secIsKind elf shoff so se i kind))
        else none
  | _ => none

def g_f4 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum => onNat v3 fun so =>
      onNat v4 fun se => onNat v5 fun kind => onNat v6 fun i =>
        if i ≤ shnum ∧ shoff + 64 * shnum ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (findSecKind elf shoff shnum so se kind i))
        else none
  | _ => none

def g_f31 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum => onNat v3 fun so =>
      onNat v4 fun se => onNat v5 fun kind => onNat v6 fun i =>
        if i ≤ shnum ∧ shoff + 64 * shnum ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (countSecKind elf shoff shnum so se kind i))
        else none
  | _ => none

def g_f3 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum => onNat v3 fun shstr =>
      some (.int (execOclHdrStage elf shoff shnum shstr))
  | _ => none

def g_f2 : List Val → Option Val
  | [v0] => onBytes v0 fun elf => some (.int (execOclHdrOff elf))
  | _ => none

def g_f41 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun i =>
      if phoff + 56 * i + 56 ≤ elf.length then some (.int (phOkOne elf phoff i)) else none
  | _ => none

def g_f40 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun phnum => onNat v3 fun i =>
      if i ≤ phnum ∧ phoff + 56 * phnum ≤ elf.length then some (.int (allPhOk elf phoff phnum i)) else none
  | _ => none

def g_f29 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun i => onNat v3 fun kind =>
      if phoff + 56 * i + 56 ≤ elf.length then some (.int (phIsKind elf phoff i kind)) else none
  | _ => none

def g_f30 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun phnum => onNat v3 fun kind => onNat v4 fun i =>
        if i ≤ phnum ∧ phoff + 56 * phnum ≤ elf.length then some (.int (countPhKind elf phoff phnum kind i)) else none
  | _ => none

def g_f28 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun phnum => onNat v3 fun kind => onNat v4 fun i =>
        if i ≤ phnum ∧ phoff + 56 * phnum ≤ elf.length then some (.int (findPhKind elf phoff phnum kind i)) else none
  | _ => none

def g_f39 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun i1 => onNat v3 fun i2 =>
      if phoff + 56 * i1 + 56 ≤ elf.length ∧ phoff + 56 * i2 + 56 ≤ elf.length then
        some (.int (phPairDisjoint elf phoff i1 i2))
      else none
  | _ => none

def g_f34 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum => onNat v3 fun h =>
      onNat v4 fun st => onNat v5 fun sf => onNat v6 fun ss => onNat v7 fun np => onNat v8 fun ne =>
        if shoff + 64 * shnum ≤ elf.length ∧ h + 64 ≤ elf.length ∧ np ≤ ne ∧ ne ≤ elf.length then
          some (.int (GateExecElf.secCheckBody elf shoff shnum h st sf ss np ne))
        else none
  | _ => none

def g_f33 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum =>
      onNat v3 fun so => onNat v4 fun se => onNat v5 fun i =>
        if i < shnum ∧ shoff + 64 * shnum ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (GateExecElf.secOkOne elf shoff shnum so se i))
        else none
  | _ => none

def g_f32 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum =>
      onNat v3 fun so => onNat v4 fun se => onNat v5 fun i =>
        if i ≤ shnum ∧ shoff + 64 * shnum ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (GateExecElf.allSecsOk elf shoff shnum so se i))
        else none
  | _ => none

def g_f25 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
      onBytes v0 fun elf => onNat v1 fun shoff => onNat v2 fun shnum => onNat v3 fun ti =>
      onNat v4 fun ri => onNat v5 fun oi => onNat v6 fun pi => onNat v7 fun i =>
        if i ≤ shnum ∧ shoff + 64 * shnum ≤ elf.length then
          some (.int (noProtRelocs elf shoff shnum ti ri oi pi i))
        else none
  | _ => none

def g_f23 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
      onBytes v0 fun elf => onNat v1 fun sym_off => onNat v2 fun so => onNat v3 fun se =>
      onNat v4 fun ti => onNat v5 fun ta => onNat v6 fun ts => onNat v7 fun ee => onNat v8 fun k =>
        if sym_off + 24 * k + 24 ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (GateExecElf.symOkOne elf sym_off so se ti ta ts ee k))
        else none
  | _ => none

def g_f22 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
      onBytes v0 fun elf => onNat v1 fun sym_off => onNat v2 fun nsyms =>
      onNat v3 fun so => onNat v4 fun se => onNat v5 fun ti => onNat v6 fun ta =>
      onNat v7 fun ts => onNat v8 fun ee => onNat v9 fun k =>
        if k ≤ nsyms ∧ sym_off + 24 * nsyms ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (GateExecElf.allSymsOk elf sym_off nsyms so se ti ta ts ee k))
        else none
  | _ => none

def g_f20 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun elf => onNat v1 fun sym_off => onNat v2 fun nsyms =>
      onNat v3 fun so => onNat v4 fun se => onNat v5 fun k =>
        if k ≤ nsyms ∧ sym_off + 24 * nsyms ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (countStartSyms elf sym_off nsyms so se k))
        else none
  | _ => none

def g_f27 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun phnum =>
      onNat v3 fun shoff => onNat v4 fun shnum => onNat v5 fun rc => onNat v6 fun ri =>
        if phoff + 56 * phnum ≤ elf.length ∧ shoff + 64 * shnum ≤ elf.length then
          some (.int (rodataBindOk elf phoff phnum shoff shnum rc ri))
        else none
  | _ => none

def g_f26 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
      onBytes v0 fun elf => onNat v1 fun phoff => onNat v2 fun phnum =>
      onNat v3 fun shoff => onNat v4 fun shnum => onNat v5 fun ex_ph =>
      onNat v6 fun ti => onNat v7 fun rc => onNat v8 fun ri =>
        if phoff + 56 * phnum ≤ elf.length ∧ shoff + 64 * shnum ≤ elf.length then
          some (.int (execSegBindStage elf phoff phnum shoff shnum ex_ph ti rc ri))
        else none
  | _ => none

def g_f19 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun elf => onNat v1 fun ee => onNat v2 fun shoff => onNat v3 fun shnum =>
      onNat v4 fun ti => onNat v5 fun oi => onNat v6 fun si =>
        if shoff + 64 * shnum ≤ elf.length then
          some (.int (execSymsStage elf ee shoff shnum ti oi si))
        else none
  | _ => none

def g_f18 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
      onBytes v0 fun elf => onNat v1 fun ee => onNat v2 fun phoff => onNat v3 fun phnum =>
      onNat v4 fun shoff => onNat v5 fun shnum => onNat v6 fun so => onNat v7 fun se =>
        if 1 ≤ shnum ∧ phoff + 56 * phnum ≤ elf.length ∧ shoff + 64 * shnum ≤ elf.length ∧ so ≤ se ∧ se ≤ elf.length then
          some (.int (execPhSecsStage elf ee phoff phnum shoff shnum so se))
        else none
  | _ => none

def g_f17 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun elf => onNat v1 fun ee => onNat v2 fun phoff => onNat v3 fun phnum =>
      onNat v4 fun shoff => onNat v5 fun shnum => onNat v6 fun shstr =>
        some (.int (execHdrStage elf ee phoff phnum shoff shnum shstr))
  | _ => none

def g_f16 : List Val → Option Val
  | [v0] => onBytes v0 fun elf => some (.int (execGateOk elf))
  | _ => none

def g_f1 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun elf => onNat v1 fun j =>
      if j < 24 then some (.int (execGateByte elf j)) else none
  | _ => none

def specTable : List (String × (List Val → Option Val)) :=
  [ ("f8", g_f8), ("f7", g_f7), ("f13", g_f13), ("f9", g_f9),
    ("f12", g_f12), ("f6", g_f6), ("f11", g_f11), ("f10", g_f10), ("f21", g_f21),
    ("f36", g_f36), ("f38", g_f38), ("f37", g_f37), ("f35", g_f35),
    ("f24", g_f24), ("f15", g_f15), ("f14", g_f14),
    ("f5", g_f5), ("f4", g_f4), ("f31", g_f31), ("f3", g_f3), ("f2", g_f2),
    ("f41", g_f41), ("f40", g_f40), ("f29", g_f29), ("f30", g_f30), ("f28", g_f28), ("f39", g_f39),
    ("f34", g_f34), ("f33", g_f33), ("f32", g_f32), ("f25", g_f25),
    ("f23", g_f23), ("f22", g_f22), ("f20", g_f20),
    ("f27", g_f27), ("f26", g_f26), ("f19", g_f19), ("f18", g_f18), ("f17", g_f17),
    ("f16", g_f16), ("f1", g_f1) ]

def specFn (f : String) (vs : List Val) : Option Val :=
  match specTable.lookup f with
  | some g => g vs
  | none => none

def only (names : List String) : Oracle :=
  fun f vs => if names.contains f then specFn f vs else none

def ValidCall (ds : List Def) (f : String) : Prop :=
  ∀ vs val, specFn f vs = some val →
    ∀ env args, Values ds env args vs → Value ds env (.call f args) val

theorem only_ok {ds : List Def} {names : List String}
    (h : ∀ f, names.contains f = true → ValidCall ds f) :
    OracleOk ds (only names) := by
  intro f vs val _ hcall env args hargs
  unfold only at hcall
  split at hcall
  · rename_i hmem; exact h f hmem vs val hcall env args hargs
  · contradiction

theorem specFn_lookup {f : String} {g : List Val → Option Val}
    (h : specTable.lookup f = some g) (vs : List Val) :
    specFn f vs = g vs := by
  simp [specFn, h]

theorem eb_only_call {names : List String} {env : List (String × Val)}
    {f : String} {g : List Val → Option Val} {args : SExpr} {vs : List Val} {val : Val}
    (hlen : (f == "len") = false) (hmem : names.contains f = true)
    (hl : specTable.lookup f = some g)
    (hargs : evalBodyArgs (only names) env args = some vs)
    (hg : g vs = some val) :
    evalBody (only names) env (.call f args) = some val :=
  eb_call hlen hargs (by simp only [only, hmem, ↓reduceIte, specFn, hl, hg])

theorem eb_ext_only_call {names : List String} {self : String} {gself : List Val → Option Val}
    {env : List (String × Val)} {f : String} {g : List Val → Option Val}
    {args : SExpr} {vs : List Val} {val : Val}
    (hlen : (f == "len") = false) (hne : f ≠ self) (hmem : names.contains f = true)
    (hl : specTable.lookup f = some g)
    (hargs : evalBodyArgs (ext (only names) self gself) env args = some vs)
    (hg : g vs = some val) :
    evalBody (ext (only names) self gself) env (.call f args) = some val :=
  eb_call hlen hargs (by simp only [ext, hne, ↓reduceIte, only, hmem, specFn, hl, hg])

theorem eb_ext_self_call {F : Oracle} {self : String} {gself : List Val → Option Val}
    {env : List (String × Val)} {args : SExpr} {vs : List Val} {val : Val}
    (hlen : (self == "len") = false)
    (hargs : evalBodyArgs (ext F self gself) env args = some vs)
    (hg : gself vs = some val) :
    evalBody (ext F self gself) env (.call self args) = some val :=
  eb_call hlen hargs (by simp only [ext, ↓reduceIte, hg])

/-! ## Group 1A: `f8`, `f7`, `f13`, `f9`, `f12`, `f6`, `f11`, `f10`, `f21` -/

theorem vc_f8 {ds : List Def} (sh : Shape ds) : ValidCall ds "f8" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f8) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hok; injection h2 with hv; subst hv
      have hd := sh.find d_f8 (by simp [expectedDefs])
      refine (Value.call (f := "f8") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int off) := rfl
      exact eb_add (eb_idx ha0 ha1 (by omega)) (eb_mul (eb_num 256) (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)))
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f8] at hs

theorem vc_f7 {ds : List Def} (sh : Shape ds) : ValidCall ds "f7" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f7) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hok; injection h2 with hv; subst hv
      have hd := sh.find d_f7 (by simp [expectedDefs])
      refine (Value.call (f := "f7") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f8"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
        subst hf; exact vc_f8 sh
      apply evalBody_sound hF
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
      have ha0 : evalBody (only ["f8"]) e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody (only ["f8"]) e (.name "a1") = some (.int off) := rfl
      have hc0 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show off + 2 ≤ b.length by omega, ↓reduceIte]; rfl)
      have hc1 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 2)) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show off + 2 + 2 ≤ b.length by omega, ↓reduceIte]; rfl)
      exact eb_add hc0 (eb_mul (eb_num 65536) hc1)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f7] at hs

theorem vc_f13 {ds : List Def} (sh : Shape ds) : ValidCall ds "f13" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f13) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hok; injection h2 with hv; subst hv
      have hd := sh.find d_f13 (by simp [expectedDefs])
      refine (Value.call (f := "f13") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
        subst hf; exact vc_f7 sh
      apply evalBody_sound hF
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
      have ha0 : evalBody (only ["f7"]) e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody (only ["f7"]) e (.name "a1") = some (.int off) := rfl
      have hc0 := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show off + 4 ≤ b.length by omega, ↓reduceIte]; rfl)
      have hc1 := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show off + 4 + 4 ≤ b.length by omega, ↓reduceIte]; rfl)
      exact eb_add hc0 (eb_mul (eb_num 4294967296) hc1)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f13] at hs

private theorem f9_rec {ds : List Def} (sh : Shape ds) (b : List Nat) (lim : Nat) (hlim : lim ≤ b.length) :
    ∀ (d pos : Nat), lim - pos = d → pos ≤ lim →
      ∀ {env args}, Values ds env args [.bytes b, .int pos, .int lim] →
        Value ds env (.call "f9" args) (.int (cstrEnd b pos lim))
  | 0, pos, hd0, hle, env, args, hargs => by
    have hpe : pos = lim := by omega
    subst hpe
    have hd := sh.find d_f9 (by simp [expectedDefs])
    refine (Value.call (f := "f9") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes b), ("a1", .int pos), ("a2", .int pos)]
    have ha1 : evalBody emptyOracle e (.name "a1") = some (.int pos) := rfl
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int pos) := rfl
    rw [cstrEnd, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_eq ha1 ha2; rw [decide_eq_true rfl] at h; exact h) ha2
  | d + 1, pos, hdd, hle, env, args, hargs => by
    have hlt : pos < lim := by omega
    have hd := sh.find d_f9 (by simp [expectedDefs])
    refine (Value.call (f := "f9") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2] => onBytes v0 fun b' => onNat v1 fun p' => onNat v2 fun l' =>
          if b' = b ∧ p' = pos + 1 ∧ l' = lim then some (.int (cstrEnd b (pos + 1) lim)) else none
      | _ => none
    have hF : OracleOk ds (ext emptyOracle "f9" gself) := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2] =>
        obtain ⟨b', rfl, h1⟩ := onBytes_elim h
        obtain ⟨p', rfl, h2⟩ := onNat_elim h1
        obtain ⟨l', rfl, h3⟩ := onNat_elim h2
        split at h3
        · rename_i hc; rcases hc with ⟨hb', hp', hl'⟩; rw [hb', hp', hl'] at hargs'
          injection h3 with hv; subst hv
          exact f9_rec sh b lim hlim d (pos + 1) (by omega) (by omega) hargs'
        · simp at h3
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext emptyOracle "f9" gself
    let e : List (String × Val) := [("a0", .bytes b), ("a1", .int pos), ("a2", .int lim)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes b) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int pos) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int lim) := rfl
    rw [cstrEnd, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_eq ha1 ha2
    rw [decide_eq_false (by omega : pos ≠ lim)] at hne
    refine eb_ite_false hne ?_
    exact eb_ite_nat (eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 0))
      (fun _ => ha1)
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 1)) (eb_cons ha2 eb_nil)))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))

theorem vc_f9 {ds : List Def} (sh : Shape ds) : ValidCall ds "f9" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f9) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨pos, rfl, h2⟩ := onNat_elim h1
    obtain ⟨lim, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      exact f9_rec sh b lim hc.2 (lim - pos) pos rfl hc.1 hargs
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f9] at hs

theorem vc_f12 {ds : List Def} (sh : Shape ds) : ValidCall ds "f12" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f12) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f12 (by simp [expectedDefs])
      refine (Value.call (f := "f12") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have hlen := eb_eq (eb_sub ha2 ha1 hc.1) (eb_num 5)
      have hc1 := eb_and_prop hlen fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46)
      have hc2 := eb_and_prop hc1 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 116)
      have hc3 := eb_and_prop hc2 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 101)
      have hc4 := eb_and_prop hc3 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 120)
      have hc5 := eb_and_prop hc4 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 116)
      unfold isTextName
      exact eb_ite_nat_r hc5 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f12] at hs

theorem vc_f6 {ds : List Def} (sh : Shape ds) : ValidCall ds "f6" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f6) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f6 (by simp [expectedDefs])
      refine (Value.call (f := "f6") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have h0 := eb_eq (eb_sub ha2 ha1 hc.1) (eb_num 7)
      have h1 := eb_and_prop h0 fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46)
      have h2 := eb_and_prop h1 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 114)
      have h3 := eb_and_prop h2 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 111)
      have h4 := eb_and_prop h3 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 100)
      have h5 := eb_and_prop h4 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 97)
      have h6 := eb_and_prop h5 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 116)
      have h7 := eb_and_prop h6 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 97)
      unfold isRodataName
      exact eb_ite_nat_r h7 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f6] at hs

theorem vc_f11 {ds : List Def} (sh : Shape ds) : ValidCall ds "f11" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f11) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f11 (by simp [expectedDefs])
      refine (Value.call (f := "f11") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have h0 := eb_eq (eb_sub ha2 ha1 hc.1) (eb_num 7)
      have h1 := eb_and_prop h0 fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46)
      have h2 := eb_and_prop h1 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 97)
      have h3 := eb_and_prop h2 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 99)
      have h4 := eb_and_prop h3 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 99)
      have h5 := eb_and_prop h4 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 111)
      have h6 := eb_and_prop h5 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 114)
      have h7 := eb_and_prop h6 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 100)
      unfold isOclName
      exact eb_ite_nat_r h7 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f11] at hs

theorem vc_f10 {ds : List Def} (sh : Shape ds) : ValidCall ds "f10" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f10) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f10 (by simp [expectedDefs])
      refine (Value.call (f := "f10") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have h0 := eb_eq (eb_sub ha2 ha1 hc.1) (eb_num 13)
      have h1 := eb_and_prop h0 fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46)
      have h2 := eb_and_prop h1 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 97)
      have h3 := eb_and_prop h2 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 99)
      have h4 := eb_and_prop h3 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 99)
      have h5 := eb_and_prop h4 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 111)
      have h6 := eb_and_prop h5 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 114)
      have h7 := eb_and_prop h6 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 100)
      have h8 := eb_and_prop h7 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 7)) (by omega)) (eb_num 46)
      have h9 := eb_and_prop h8 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 8)) (by omega)) (eb_num 112)
      have h10 := eb_and_prop h9 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 9)) (by omega)) (eb_num 114)
      have h11 := eb_and_prop h10 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 10)) (by omega)) (eb_num 111)
      have h12 := eb_and_prop h11 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 11)) (by omega)) (eb_num 111)
      have h13 := eb_and_prop h12 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 12)) (by omega)) (eb_num 102)
      unfold isProofName
      exact eb_ite_nat_r h13 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f10] at hs

theorem vc_f21 {ds : List Def} (sh : Shape ds) : ValidCall ds "f21" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f21) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f21 (by simp [expectedDefs])
      refine (Value.call (f := "f21") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have h0 := eb_eq (eb_sub ha2 ha1 hc.1) (eb_num 6)
      have h1 := eb_and_prop h0 fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 95)
      have h2 := eb_and_prop h1 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 115)
      have h3 := eb_and_prop h2 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 116)
      have h4 := eb_and_prop h3 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 97)
      have h5 := eb_and_prop h4 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 114)
      have h6 := eb_and_prop h5 fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 116)
      unfold isStartName
      exact eb_ite_nat_r h6 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f21] at hs

/-! ## Group 1B: `f36`, `f38`, `f37`, `f35`, `f24`, `f15`, `f14` -/

theorem vc_f36 {ds : List Def} (sh : Shape ds) : ValidCall ds "f36" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f36) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f36 (by simp [expectedDefs])
      refine (Value.call (f := "f36") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have hn := eb_sub ha2 ha1 hc.1
      have c1 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hn (eb_num 5))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 110))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 116)
      have c2 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hn (eb_num 5))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 102))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 110))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 105)
      have c3 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hn (eb_num 6))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 99))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 116))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 111))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 114))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 115)
      have c4 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hn (eb_num 6))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 100))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 116))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 111))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 114))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 115)
      unfold isHookShort; dsimp only
      refine eb_ite_nat_r c1 (by simp [and_assoc]) (fun _ => eb_num 1) fun _ =>
        eb_ite_nat_r c2 (by simp [and_assoc]) (fun _ => eb_num 1) fun _ =>
        eb_ite_nat_r c3 (by simp [and_assoc]) (fun h3 =>
          eb_ite_nat (eb_eq hn (eb_num 6)) (fun _ => eb_num 1) (fun hne6 =>
            eb_ite_nat (eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 46))
              (fun _ => eb_num 1) (fun _ => eb_num 0))) fun _ =>
        eb_ite_nat_r c4 (by simp [and_assoc]) (fun h4 =>
          eb_ite_nat (eb_eq hn (eb_num 6)) (fun _ => eb_num 1) (fun hne6 =>
            eb_ite_nat (eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 46))
              (fun _ => eb_num 1) (fun _ => eb_num 0))) fun _ => eb_num 0
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f36] at hs

theorem vc_f38 {ds : List Def} (sh : Shape ds) : ValidCall ds "f38" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f38) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f38 (by simp [expectedDefs])
      refine (Value.call (f := "f38") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int en) := rfl
      have hn := eb_sub ha2 ha1 hc.1
      have c1 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hn (eb_num 6))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 95))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 97))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 114))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 114))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 97))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 121)
      unfold isArrayTail; dsimp only
      exact eb_ite_nat_r c1 (by simp [and_assoc]) (fun h1 =>
        eb_ite_nat (eb_eq hn (eb_num 6)) (fun _ => eb_num 1) (fun hne6 =>
          eb_ite_nat (eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 46))
            (fun _ => eb_num 1) (fun _ => eb_num 0))) fun _ => eb_num 0
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f38] at hs

theorem vc_f37 {ds : List Def} (sh : Shape ds) : ValidCall ds "f37" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f37) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f37 (by simp [expectedDefs])
      refine (Value.call (f := "f37") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f38"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
        subst hf; exact vc_f38 sh
      apply evalBody_sound hF
      let F := only ["f38"]
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int en) := rfl
      have hn := eb_sub ha2 ha1 hc.1
      have c1 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hn (eb_num 11))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 110))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 116)
      have c2 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hn (eb_num 11))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 102))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 110))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 105)
      have c3 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hn (eb_num 14))
        fun h => eb_eq (eb_idx ha0 ha1 (by omega)) (eb_num 46))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)) (eb_num 112))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 2)) (by omega)) (eb_num 114))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 3)) (by omega)) (eb_num 101))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 5)) (by omega)) (eb_num 110))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 6)) (by omega)) (eb_num 105))
        fun h => eb_eq (eb_idx ha0 (eb_add ha1 (eb_num 7)) (by omega)) (eb_num 116)
      unfold isHookArray; dsimp only
      refine eb_ite_nat_r c1 (by simp [and_assoc]) (fun h1 =>
        eb_only_call (f := "f38") (g := g_f38) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 5)) (eb_cons ha2 eb_nil)))
          (by simp only [g_f38, onBytes_eq, onNat_eq, show p + 5 ≤ en by omega, hc.2, and_self, ↓reduceIte])) fun _ =>
        eb_ite_nat_r c2 (by simp [and_assoc]) (fun h2 =>
          eb_only_call (f := "f38") (g := g_f38) (by decide) (by decide) rfl
            (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 5)) (eb_cons ha2 eb_nil)))
            (by simp only [g_f38, onBytes_eq, onNat_eq, show p + 5 ≤ en by omega, hc.2, and_self, ↓reduceIte])) fun _ =>
        eb_ite_nat_r c3 (by simp [and_assoc]) (fun h3 =>
          eb_only_call (f := "f38") (g := g_f38) (by decide) (by decide) rfl
            (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 8)) (eb_cons ha2 eb_nil)))
            (by simp only [g_f38, onBytes_eq, onNat_eq, show p + 8 ≤ en by omega, hc.2, and_self, ↓reduceIte])) fun _ => eb_num 0
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f37] at hs

theorem vc_f35 {ds : List Def} (sh : Shape ds) : ValidCall ds "f35" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f35) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨en, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f35 (by simp [expectedDefs])
      refine (Value.call (f := "f35") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f36", "f37"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl
        · exact vc_f36 sh
        · exact vc_f37 sh
      apply evalBody_sound hF
      let F := only ["f36", "f37"]
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int en)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int p) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int en) := rfl
      have hs1 := eb_only_call (f := "f36") (g := g_f36) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 eb_nil)))
        (by simp only [g_f36, onBytes_eq, onNat_eq, hc.1, hc.2, and_self, ↓reduceIte]; rfl)
      have hs2 := eb_only_call (f := "f37") (g := g_f37) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 eb_nil)))
        (by simp only [g_f37, onBytes_eq, onNat_eq, hc.1, hc.2, and_self, ↓reduceIte]; rfl)
      unfold isHookName
      exact eb_ite_nat (eb_or_prop (eb_eq hs1 (eb_num 1)) (fun _ => eb_eq hs2 (eb_num 1)))
        (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f35] at hs

theorem vc_f24 {ds : List Def} (sh : Shape ds) : ValidCall ds "f24" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f24) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hok; injection h2 with hv; subst hv
      have hd := sh.find d_f24 (by simp [expectedDefs])
      refine (Value.call (f := "f24") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f8", "f7", "f13"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl
        · exact vc_f8 sh
        · exact vc_f7 sh
        · exact vc_f13 sh
      apply evalBody_sound hF
      let F := only ["f8", "f7", "f13"]
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int off) := rfl
      have h_nm := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show off + 4 ≤ b.length by omega, ↓reduceIte]; rfl)
      have h_in := eb_idx ha0 (eb_add ha1 (eb_num 4)) (by omega)
      have h_sh := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 6)) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show off + 6 + 2 ≤ b.length by omega, ↓reduceIte]; rfl)
      have h_vl := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 8)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show off + 8 + 8 ≤ b.length by omega, ↓reduceIte]; rfl)
      have h_sz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 16)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show off + 16 + 8 ≤ b.length by omega, ↓reduceIte]; rfl)
      have hc := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq h_nm (eb_num 0)) (fun _ => eb_eq h_in (eb_num 0)))
        (fun _ => eb_eq h_sh (eb_num 0))) (fun _ => eb_eq h_vl (eb_num 0)))
        (fun _ => eb_eq h_sz (eb_num 0))
      unfold sym0Ok
      exact eb_ite_nat_r hc (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f24] at hs

theorem vc_f15 {ds : List Def} (sh : Shape ds) : ValidCall ds "f15" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f15) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shoff, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shnum, rfl, h5⟩ := onNat_elim h4
    obtain ⟨shstr, rfl, h6⟩ := onNat_elim h5
    injection h6 with hv; subst hv
    have hd := sh.find d_f15 (by simp [expectedDefs])
    refine (Value.call (f := "f15") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hF : OracleOk ds (only ["f7", "f13"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl
      · exact vc_f7 sh
      · exact vc_f13 sh
    apply evalBody_sound hF
    let F := only ["f7", "f13"]
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int phnum),
      ("a3", .int shoff), ("a4", .int shnum), ("a5", .int shstr)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int phnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int shoff) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int shnum) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int shstr) := rfl
    have hlen := eb_len ha0
    unfold GateExecElf.hdrCheckTbls; dsimp only
    have hbad_ph := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha2 (eb_num 2)) (fun _ => eb_gt ha2 (eb_num 16)))
      (fun _ => eb_lt ha1 (eb_num 64))) (fun _ => eb_gt ha1 hlen))
      (fun hle => eb_gt (eb_mul (eb_num 56) ha2) (eb_sub hlen ha1 (by omega)))
    refine eb_ite_nat_r hbad_ph (by simp [or_assoc]) (fun _ => eb_num 0) fun hphok => ?_
    have hbad_sh := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha4 (eb_num 2)) (fun _ => eb_gt ha4 (eb_num 64)))
      (fun _ => eb_lt ha3 (eb_num 64))) (fun _ => eb_gt ha3 hlen))
      (fun hle => eb_gt (eb_mul (eb_num 64) ha4) (eb_sub hlen ha3 (by omega)))
    refine eb_ite_nat_r hbad_sh (by simp [or_assoc]) (fun _ => eb_num 0) fun hshok => ?_
    refine eb_ite_nat (eb_or_prop (eb_eq ha5 (eb_num 0)) (fun _ => eb_ge ha5 ha4))
      (fun _ => eb_num 0) fun hshstrok => ?_
    have hs0_ty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 4)) eb_nil))
      (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hs0_fl := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 8)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 8 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hs0_sz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 32)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hst := eb_add ha3 (eb_mul (eb_num 64) ha5)
    have hst_ty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 4)) eb_nil))
      (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hst_off := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 24)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hst_sz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 32)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hbad0 := eb_or_prop (eb_or_prop (eb_ne hs0_ty (eb_num 0)) (fun _ => eb_ne hs0_fl (eb_num 0)))
      (fun _ => eb_ne hs0_sz (eb_num 0))
    refine eb_ite_nat_r hbad0 (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
    have hbadst := eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne hst_ty (eb_num 3)) (fun _ => eb_eq hst_sz (eb_num 0)))
      (fun _ => eb_gt hst_off hlen))
      (fun hle => eb_gt hst_sz (eb_sub hlen hst_off (by omega)))
    exact eb_ite_nat_r hbadst (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ => eb_num 1)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f15] at hs

theorem vc_f14 {ds : List Def} (sh : Shape ds) : ValidCall ds "f14" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f14) rfl] at hs
  match vs with
  | [v0] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    injection h1 with hv; subst hv
    have hd := sh.find d_f14 (by simp [expectedDefs])
    refine (Value.call (f := "f14") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hF : OracleOk ds (only ["f8", "f7", "f13", "f15"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f8 sh
      · exact vc_f7 sh
      · exact vc_f13 sh
      · exact vc_f15 sh
    apply evalBody_sound hF
    let F := only ["f8", "f7", "f13", "f15"]
    let e : List (String × Val) := [("a0", .bytes elf)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    unfold GateExecElf.hdrOk; dsimp only
    refine eb_ite_nat (eb_lt (eb_len ha0) (eb_num 64)) (fun _ => eb_num 0) fun h64 => ?_
    have hmag := eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 127))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 1) (by omega)) (eb_num 69)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 2) (by omega)) (eb_num 76)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 3) (by omega)) (eb_num 70))
    refine eb_ite_nat_r hmag (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
    have hcdv := eb_or_prop (eb_or_prop
      (eb_ne (eb_idx ha0 (eb_num 4) (by omega)) (eb_num 2))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 5) (by omega)) (eb_num 1)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 6) (by omega)) (eb_num 1))
    refine eb_ite_nat_r hcdv (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
    have rd16 (k : Nat) (hk : k + 2 ≤ elf.length) := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num k) eb_nil))
      (by simp only [g_f8, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
    have rd32 (k : Nat) (hk : k + 4 ≤ elf.length) := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num k) eb_nil))
      (by simp only [g_f7, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
    have rd64 (k : Nat) (hk : k + 8 ≤ elf.length) := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num k) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
    have hbad := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne (rd16 16 (by omega)) (eb_num 2))
      (fun _ => eb_and_prop (eb_ne (rd16 18 (by omega)) (eb_num 62)) (fun _ => eb_ne (rd16 18 (by omega)) (eb_num 183))))
      (fun _ => eb_ne (rd32 20 (by omega)) (eb_num 1)))
      (fun _ => eb_ne (rd16 52 (by omega)) (eb_num 64)))
      (fun _ => eb_ne (rd16 54 (by omega)) (eb_num 56)))
      (fun _ => eb_ne (rd16 58 (by omega)) (eb_num 64))
    refine eb_ite_nat_r hbad (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
    exact eb_only_call (f := "f15") (g := g_f15) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (rd64 32 (by omega)) (eb_cons (rd16 56 (by omega))
        (eb_cons (rd64 40 (by omega)) (eb_cons (rd16 60 (by omega)) (eb_cons (rd16 62 (by omega)) eb_nil))))))
      (by simp only [g_f15, onBytes_eq, onNat_eq])
  | [] | _ :: _ :: _ => simp [g_f14] at hs

/-! ## Group 1C: `f5`, `f4`, `f31`, `f3`, `f2` -/

theorem vc_f5 {ds : List Def} (sh : Shape ds) : ValidCall ds "f5" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f5) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨so, rfl, h3⟩ := onNat_elim h2
    obtain ⟨se, rfl, h4⟩ := onNat_elim h3
    obtain ⟨i, rfl, h5⟩ := onNat_elim h4
    obtain ⟨kind, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hc; injection h6 with hv; subst hv
      have hd := sh.find d_f5 (by simp [expectedDefs])
      refine (Value.call (f := "f5") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7", "f9", "f12", "f11", "f10", "f6"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · exact vc_f7 sh
        · exact vc_f9 sh
        · exact vc_f12 sh
        · exact vc_f11 sh
        · exact vc_f10 sh
        · exact vc_f6 sh
      apply evalBody_sound hF
      let F := only ["f7", "f9", "f12", "f11", "f10", "f6"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int so),
        ("a3", .int se), ("a4", .int i), ("a5", .int kind)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int so) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int se) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int i) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int kind) := rfl
      have hh := eb_add ha1 (eb_mul (eb_num 64) ha4)
      have hnm := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hh eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      unfold secIsKind; dsimp only
      refine eb_ite_nat (eb_eq ha5 (eb_num 3))
        (fun _ => eb_ite_nat (eb_eq hty (eb_num 2)) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => ?_
      refine eb_ite_nat (eb_ge hnm (eb_sub ha3 ha2 hc.2.1)) (fun _ => eb_num 0) fun hnm_lt => ?_
      have hnp := eb_add ha2 hnm
      have hne := eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons ha3 eb_nil)))
        (by simp only [g_f9, onBytes_eq, onNat_eq, show so + rdU32 elf (shoff + 64 * i) ≤ se by omega, hc.2.2, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne ha3)) (fun _ => eb_num 0) fun hne_ok => ?_
      have hbd : so + rdU32 elf (shoff + 64 * i) ≤ cstrEnd elf (so + rdU32 elf (shoff + 64 * i)) se ∧
          cstrEnd elf (so + rdU32 elf (shoff + 64 * i)) se ≤ elf.length := by omega
      refine eb_ite_nat (eb_eq ha5 (eb_num 0))
        (fun _ => eb_only_call (f := "f12") (g := g_f12) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
          (by simp only [g_f12, onBytes_eq, onNat_eq, hbd.1, hbd.2, and_self, ↓reduceIte]))
        fun _ => eb_ite_nat (eb_eq ha5 (eb_num 1))
          (fun _ => eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
            (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
            (by simp only [g_f11, onBytes_eq, onNat_eq, hbd.1, hbd.2, and_self, ↓reduceIte]))
          fun _ => eb_ite_nat (eb_eq ha5 (eb_num 2))
            (fun _ => eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
              (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
              (by simp only [g_f10, onBytes_eq, onNat_eq, hbd.1, hbd.2, and_self, ↓reduceIte]))
            (fun _ => eb_only_call (f := "f6") (g := g_f6) (by decide) (by decide) rfl
              (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
              (by simp only [g_f6, onBytes_eq, onNat_eq, hbd.1, hbd.2, and_self, ↓reduceIte]))
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f5] at hs

private theorem f4_rec {ds : List Def} (sh : Shape ds) (elf : List Nat)
    (shoff shnum so se kind : Nat)
    (hsh : shoff + 64 * shnum ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d i : Nat), shnum - i = d → i ≤ shnum →
      ∀ {env args}, Values ds env args
        [.bytes elf, .int shoff, .int shnum, .int so, .int se, .int kind, .int i] →
        Value ds env (.call "f4" args) (.int (findSecKind elf shoff shnum so se kind i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = shnum := by omega
    subst hie
    have hd := sh.find d_f4 (by simp [expectedDefs])
    refine (Value.call (f := "f4") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int i),
      ("a3", .int so), ("a4", .int se), ("a5", .int kind), ("a6", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha6 : evalBody emptyOracle e (.name "a6") = some (.int i) := rfl
    rw [findSecKind, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_eq ha6 ha2; rw [decide_eq_true rfl] at h; exact h) ha2
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < shnum := by omega
    have hd := sh.find d_f4 (by simp [expectedDefs])
    refine (Value.call (f := "f4") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun sn' => onNat v3 fun so' =>
        onNat v4 fun se' => onNat v5 fun k' => onNat v6 fun i' =>
          if e' = elf ∧ s' = shoff ∧ sn' = shnum ∧ so' = so ∧ se' = se ∧ k' = kind ∧ i' = i + 1 then
            some (.int (findSecKind elf shoff shnum so se kind (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f5"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f5 sh
    have hF : OracleOk ds (ext (only ["f5"]) "f4" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨s', rfl, h2⟩ := onNat_elim h1
        obtain ⟨sn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨so', rfl, h4⟩ := onNat_elim h3
        obtain ⟨se', rfl, h5⟩ := onNat_elim h4
        obtain ⟨k', rfl, h6⟩ := onNat_elim h5
        obtain ⟨i', rfl, h7⟩ := onNat_elim h6
        split at h7
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7'⟩
          rw [h1', h2', h3', h4', h5', h6', h7'] at hargs'
          injection h7 with hv; subst hv
          exact f4_rec sh elf shoff shnum so se kind hsh hso hse d (i + 1) (by omega) (by omega) hargs'
        · simp at h7
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f5"]) "f4" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum),
      ("a3", .int so), ("a4", .int se), ("a5", .int kind), ("a6", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int kind) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int i) := rfl
    rw [findSecKind, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_eq ha6 ha2; rw [decide_eq_false (by omega : i ≠ shnum)] at hne
    refine eb_ite_false hne ?_
    have hsk := eb_ext_only_call (f := "f5") (g := g_f5) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha3 (eb_cons ha4 (eb_cons ha6 (eb_cons ha5 eb_nil))))))
      (by simp only [g_f5, onBytes_eq, onNat_eq, show shoff + 64 * i + 64 ≤ elf.length by omega, hso, hse, and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq hsk (eb_num 1)) (fun _ => ha6)
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons (eb_add ha6 (eb_num 1)) eb_nil)))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))

theorem vc_f4 {ds : List Def} (sh : Shape ds) : ValidCall ds "f4" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f4) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨kind, rfl, h6⟩ := onNat_elim h5
    obtain ⟨i, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hc; injection h7 with hv; subst hv
      exact f4_rec sh elf shoff shnum so se kind hc.2.1 hc.2.2.1 hc.2.2.2 (shnum - i) i rfl hc.1 hargs
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f4] at hs

private theorem f31_rec {ds : List Def} (sh : Shape ds) (elf : List Nat)
    (shoff shnum so se kind : Nat)
    (hsh : shoff + 64 * shnum ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d i : Nat), shnum - i = d → i ≤ shnum →
      ∀ {env args}, Values ds env args
        [.bytes elf, .int shoff, .int shnum, .int so, .int se, .int kind, .int i] →
        Value ds env (.call "f31" args) (.int (countSecKind elf shoff shnum so se kind i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = shnum := by omega
    subst hie
    have hd := sh.find d_f31 (by simp [expectedDefs])
    refine (Value.call (f := "f31") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int i),
      ("a3", .int so), ("a4", .int se), ("a5", .int kind), ("a6", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha6 : evalBody emptyOracle e (.name "a6") = some (.int i) := rfl
    rw [countSecKind, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_eq ha6 ha2; rw [decide_eq_true rfl] at h; exact h) (eb_num 0)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < shnum := by omega
    have hd := sh.find d_f31 (by simp [expectedDefs])
    refine (Value.call (f := "f31") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun sn' => onNat v3 fun so' =>
        onNat v4 fun se' => onNat v5 fun k' => onNat v6 fun i' =>
          if e' = elf ∧ s' = shoff ∧ sn' = shnum ∧ so' = so ∧ se' = se ∧ k' = kind ∧ i' = i + 1 then
            some (.int (countSecKind elf shoff shnum so se kind (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f5"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f5 sh
    have hF : OracleOk ds (ext (only ["f5"]) "f31" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨s', rfl, h2⟩ := onNat_elim h1
        obtain ⟨sn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨so', rfl, h4⟩ := onNat_elim h3
        obtain ⟨se', rfl, h5⟩ := onNat_elim h4
        obtain ⟨k', rfl, h6⟩ := onNat_elim h5
        obtain ⟨i', rfl, h7⟩ := onNat_elim h6
        split at h7
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7'⟩
          rw [h1', h2', h3', h4', h5', h6', h7'] at hargs'
          injection h7 with hv; subst hv
          exact f31_rec sh elf shoff shnum so se kind hsh hso hse d (i + 1) (by omega) (by omega) hargs'
        · simp at h7
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f5"]) "f31" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum),
      ("a3", .int so), ("a4", .int se), ("a5", .int kind), ("a6", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int kind) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int i) := rfl
    rw [countSecKind, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_eq ha6 ha2; rw [decide_eq_false (by omega : i ≠ shnum)] at hne
    refine eb_ite_false hne ?_
    have hsk := eb_ext_only_call (f := "f5") (g := g_f5) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha3 (eb_cons ha4 (eb_cons ha6 (eb_cons ha5 eb_nil))))))
      (by simp only [g_f5, onBytes_eq, onNat_eq, show shoff + 64 * i + 64 ≤ elf.length by omega, hso, hse, and_self, ↓reduceIte]; rfl)
    have hrec := eb_ext_self_call (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons (eb_add ha6 (eb_num 1)) eb_nil)))))))
      (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]; rfl)
    exact eb_add hsk hrec

theorem vc_f31 {ds : List Def} (sh : Shape ds) : ValidCall ds "f31" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f31) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨kind, rfl, h6⟩ := onNat_elim h5
    obtain ⟨i, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hc; injection h7 with hv; subst hv
      exact f31_rec sh elf shoff shnum so se kind hc.2.1 hc.2.2.1 hc.2.2.2 (shnum - i) i rfl hc.1 hargs
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f31] at hs

theorem vc_f3 {ds : List Def} (sh : Shape ds) : ValidCall ds "f3" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f3) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shstr, rfl, h4⟩ := onNat_elim h3
    injection h4 with hv; subst hv
    have hd := sh.find d_f3 (by simp [expectedDefs])
    refine (Value.call (f := "f3") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hF : OracleOk ds (only ["f13", "f4"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl
      · exact vc_f13 sh
      · exact vc_f4 sh
    apply evalBody_sound hF
    let F := only ["f13", "f4"]
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum), ("a3", .int shstr)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int shstr) := rfl
    have hlen := eb_len ha0
    unfold execOclHdrStage; dsimp only
    have hbad1 := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha2 (eb_num 2)) (fun _ => eb_gt ha2 (eb_num 64)))
      (fun _ => eb_lt ha1 (eb_num 64))) (fun _ => eb_gt ha1 hlen))
      (fun hle => eb_gt (eb_mul (eb_num 64) ha2) (eb_sub hlen ha1 (by omega))))
      (fun _ => eb_eq ha3 (eb_num 0))) (fun _ => eb_ge ha3 ha2)
    refine eb_ite_nat_r hbad1 (by simp [or_assoc]) (fun _ => eb_num 0) fun h1ok => ?_
    have hst := eb_add ha1 (eb_mul (eb_num 64) ha3)
    have hso := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 24)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hss := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 32)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hbad2 := eb_or_prop (eb_or_prop
      (eb_gt hso hlen) (fun _ => eb_eq hss (eb_num 0)))
      (fun hle => eb_gt hss (eb_sub hlen hso (by omega)))
    refine eb_ite_nat_r hbad2 (by simp [or_assoc]) (fun _ => eb_num 0) fun h2ok => ?_
    have hoi := eb_only_call (f := "f4") (g := g_f4) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons hso (eb_cons (eb_add hso hss) (eb_cons (eb_num 1) (eb_cons (eb_num 1) eb_nil)))))))
      (by simp only [g_f4, onBytes_eq, onNat_eq, show 1 ≤ shnum by omega, show shoff + 64 * shnum ≤ elf.length by omega,
        show rdU64 elf (shoff + 64 * shstr + 24) ≤ rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) by omega,
        show rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) ≤ elf.length by omega, and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_or_prop (eb_eq hoi (eb_num 0)) (fun _ => eb_ge hoi ha2))
      (fun _ => eb_num 0) (fun _ => eb_add ha1 (eb_mul (eb_num 64) hoi))
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f3] at hs

theorem vc_f2 {ds : List Def} (sh : Shape ds) : ValidCall ds "f2" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f2) rfl] at hs
  match vs with
  | [v0] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    injection h1 with hv; subst hv
    have hd := sh.find d_f2 (by simp [expectedDefs])
    refine (Value.call (f := "f2") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hF : OracleOk ds (only ["f14", "f8", "f13", "f3"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f14 sh
      · exact vc_f8 sh
      · exact vc_f13 sh
      · exact vc_f3 sh
    apply evalBody_sound hF
    let F := only ["f14", "f8", "f13", "f3"]
    let e : List (String × Val) := [("a0", .bytes elf)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have h14 := eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
      (eb_cons ha0 eb_nil) (by simp only [g_f14, onBytes_eq]; rfl)
    unfold execOclHdrOff
    refine eb_ite_nat (eb_or_prop (eb_eq h14 (eb_num 0)) (fun _ => eb_lt (eb_len ha0) (eb_num 64)))
      (fun _ => eb_num 0) fun hok => ?_
    have h40 := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num 40) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show 40 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have h60 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num 60) eb_nil))
      (by simp only [g_f8, onBytes_eq, onNat_eq, show 60 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have h62 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num 62) eb_nil))
      (by simp only [g_f8, onBytes_eq, onNat_eq, show 62 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
    exact eb_only_call (f := "f3") (g := g_f3) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons h40 (eb_cons h60 (eb_cons h62 eb_nil))))
      (by simp only [g_f3, onBytes_eq, onNat_eq])
  | [] | _ :: _ :: _ => simp [g_f2] at hs

end GateExecElfBridge
