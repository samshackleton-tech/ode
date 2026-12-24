import ElfGateBridge2
import B32Bridge
import B3HdrBridge


/-!
# The equations of `carol_gate_check.acc`

The contract of the program has 79 definitions: those of the three parts, whose names have a prefix here, and three of its own. `says` is what they come to:
the program writes `gateExecVerdict` of its input. `gateExecVerdict_sound` is what follows when that is `1`.
-/

namespace GateExec
open Ode
open GateEval GateElf GateB3Hdr GateBlake3 GateB32

/-! ## All 79 canonical definitions of `carol_gate_check.acc` -/

def d_sh_f1 : Def :=
  ⟨"sh_f1", ["a0"], .ifx (.bin "==" (.name "a0") (.num 0)) (.num 48) (.num 10)⟩

def d_sh_f0 : Def :=
  ⟨"sh_f0", [], .each (.call "sh_f1" (.cons (.name "v0") .nil)) "v0" (.num 0) (.num 2)⟩

def d_gate_exec_verdict : Def :=
  ⟨"gate_exec_verdict", ["inp"],
    .ifx (.bin "<" (.call "len" (.cons (.name "inp") .nil)) (.num 52))
      (.call "sh_f0" .nil)
      (.call "bv_f0"
        (.cons (.call "eg_f0"
          (.cons (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil)))
          (.cons (.slice (.name "inp") (.num 0) (.num 52)) .nil)))
        (.cons (.call "b3_f0"
          (.cons (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil)))
          (.cons (.call "eg_f0"
            (.cons (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil)))
            (.cons (.slice (.name "inp") (.num 0) (.num 52)) .nil))) .nil)))
        (.cons (.slice (.name "inp") (.num 0) (.num 52)) .nil))))⟩

def expectedExecDefs : List Def :=
  GateElfBridge.expectedDefs.map (renameDef ("eg_" ++ ·)) ++
  GateB3HdrBridge.expectedDefs.map (renameDef ("b3_" ++ ·)) ++
  GateB32Bridge.expectedDefs.map (renameDef ("bv_" ++ ·)) ++
  [d_sh_f1, d_sh_f0, d_gate_exec_verdict]

def ExecShape (ds : List Def) : Prop :=
  ∀ d ∈ expectedExecDefs, findDef ds d.name = some d

def checkExecShape (ds : List Def) : Bool :=
  expectedExecDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkExecShape_sound {ds : List Def} (h : checkExecShape ds = true) : ExecShape ds := by
  intro d hm
  unfold checkExecShape at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

/-! ## Pure-Lean specification mirror & soundness of `gate_exec_verdict` -/

def gateExecVerdict (inp : List Nat) : List Nat :=
  if inp.length < 52 then [48, 10]
  else
    let want := inp.take 52
    let elf := inp.drop 52
    let hdr := GateElf.elfGateOut elf want
    let dig := GateB3Hdr.b3HdrBytes elf hdr
    GateB32.verdictLine hdr dig want

theorem gateExecVerdict_sound (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (h49 : gateExecVerdict inp = [49, 10]) :
    52 ≤ inp.length ∧
    ∃ oclOff oclSz,
      GateElf.ValidElf64ETRel (inp.drop 52) (inp.take 52) oclOff oclSz ∧
      inp.take 52 = GateB32.rfc4648Lower32
        (GateBlake3.blake3_256 (((inp.drop 52).drop oclOff).take oclSz)) := by
  unfold gateExecVerdict at h49
  by_cases hlt : inp.length < 52
  · simp [hlt] at h49
  · simp only [hlt, ↓reduceIte] at h49
    have h52 : 52 ≤ inp.length := Nat.le_of_not_lt hlt
    have hwlen : (inp.take 52).length = 52 := by simp [List.length_take, h52]
    have ⟨hflag, hcid⟩ := GateB32.verdictLine_sound _ _ _ hwlen h49
    have hvalid := GateElf.elfGateOut_sound (inp.drop 52) (inp.take 52) hwlen hflag
    have hocl := hvalid.ocl_section_bounds
    have hmax : GateElf.rdU64 (elfGateOut (inp.drop 52) (inp.take 52)) 16 ≤ 1048576 :=
      hocl.2.2.2.2.2.1
    have hbd : GateElf.rdU64 (elfGateOut (inp.drop 52) (inp.take 52)) 8 +
        GateElf.rdU64 (elfGateOut (inp.drop 52) (inp.take 52)) 16 ≤ (inp.drop 52).length :=
      hocl.2.2.2.2.2.2
    have helf_bytes : ∀ x ∈ inp.drop 52, x < 256 := fun x hx =>
      hbytes x (List.mem_of_mem_drop hx)
    have hb3 := GateB3Hdr.b3HdrBytes_eq_blake3 (inp.drop 52)
      (elfGateOut (inp.drop 52) (inp.take 52)) helf_bytes hbd hmax
    rw [hb3] at hcid
    exact ⟨h52, _, _, hvalid, hcid⟩

/-! ## Transporting component bridges into `carol_gate_check.acc` via `Value_rename` -/

private theorem prefix_safe (pfx : String) (h1 : pfx = "eg_" ∨ pfx = "b3_" ∨ pfx = "bv_") :
    ∀ f, f ≠ "len" → !own.contains f → (pfx ++ f) ≠ "len" ∧ !own.contains (pfx ++ f) := by
  intro f _ _
  have htake : (pfx ++ f).toList.take 3 = pfx.toList := by
    rcases h1 with rfl | rfl | rfl <;> simp [String.toList_append]
  have hne_eq : ∀ s : String, s = "len" ∨ s ∈ own → pfx ++ f ≠ s := by
    intro s hs heq
    have hch : pfx.toList = s.toList.take 3 := htake.symm.trans (congrArg (fun t => t.toList.take 3) heq)
    rcases hs with rfl | hown
    · rcases h1 with rfl | rfl | rfl <;> simp at hch
    · simp only [own, List.mem_cons, List.not_mem_nil, or_false] at hown
      rcases hown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h1 with rfl | rfl | rfl <;> simp at hch
  refine ⟨hne_eq "len" (Or.inl rfl), ?_⟩
  cases hc : own.contains (pfx ++ f)
  · rfl
  · exact absurd rfl (hne_eq (pfx ++ f) (Or.inr (List.contains_iff_mem.mp hc)))

private theorem findDef_mem {ds : List Def} {f : String} {d : Def}
    (h : findDef ds f = some d) : d ∈ ds :=
  List.mem_of_find?_eq_some h

private theorem findDef_name {ds : List Def} {f : String} {d : Def}
    (h : findDef ds f = some d) : d.name = f :=
  eq_of_beq (List.find?_some (p := fun (x : Def) => x.name == f) h)

private theorem transport_eg {ds : List Def} (sh : ExecShape ds) {env : List (String × Val)}
    {args : SExpr} {elf want : List Nat} (hw : want.length = 52)
    (hargs : Values ds env args [.bytes elf, .bytes want]) :
    Value ds env (.call "eg_f0" args) (.bytes (elfGateOut elf want)) := by
  have hsh0 : GateElfBridge.Shape GateElfBridge.expectedDefs :=
    GateElfBridge.checkShape_sound (by decide)
  have hsub : ∀ f d, findDef GateElfBridge.expectedDefs f = some d → f ≠ "len" → !own.contains f →
      findDef ds ("eg_" ++ f) = some (renameDef ("eg_" ++ ·) d) := by
    intro f d hfd _ _
    have hm := findDef_mem hfd
    have hnm := findDef_name hfd
    have hm' : renameDef ("eg_" ++ ·) d ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨d, hm, rfl⟩))
    have hfind := sh (renameDef ("eg_" ++ ·) d) hm'
    simpa [renameDef, hnm] using hfind
  have hraw := GateElfBridge.f0_gives hsh0 hw
    (env := [("a0", .bytes elf), ("a1", .bytes want)])
    (args := .cons (.name "a0") (.cons (.name "a1") .nil))
    (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))
  have hren := Value_rename (prefix_safe "eg_" (Or.inl rfl)) hsub hraw
  have hd : findDef ds "eg_f0" = some (renameDef ("eg_" ++ ·) GateElfBridge.d_f0) := by
    have hm' : renameDef ("eg_" ++ ·) GateElfBridge.d_f0 ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨GateElfBridge.d_f0, by simp [GateElfBridge.expectedDefs], rfl⟩))
    simpa [renameDef, GateElfBridge.d_f0] using sh _ hm'
  have hbody : Value ds [("a0", .bytes elf), ("a1", .bytes want)]
      (renameDef ("eg_" ++ ·) GateElfBridge.d_f0).body (.bytes (elfGateOut elf want)) :=
    (Value.call (f := "eg_f0") (by decide) (by decide) hd rfl
      (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)) _).mp hren
  exact (Value.call (f := "eg_f0") (by decide) (by decide) hd rfl hargs _).mpr hbody

private theorem transport_b3 {ds : List Def} (sh : ExecShape ds) {env : List (String × Val)}
    {args : SExpr} {elf hdr : List Nat} (hhdr : hdr.length = 24)
    (hargs : Values ds env args [.bytes elf, .bytes hdr]) :
    Value ds env (.call "b3_f0" args) (.bytes (b3HdrBytes elf hdr)) := by
  have hsh0 : GateB3HdrBridge.Shape GateB3HdrBridge.expectedDefs :=
    GateB3HdrBridge.checkShape_sound (by decide)
  have hsub : ∀ f d, findDef GateB3HdrBridge.expectedDefs f = some d → f ≠ "len" → !own.contains f →
      findDef ds ("b3_" ++ f) = some (renameDef ("b3_" ++ ·) d) := by
    intro f d hfd _ _
    have hm := findDef_mem hfd
    have hnm := findDef_name hfd
    have hm' : renameDef ("b3_" ++ ·) d ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨d, hm, rfl⟩))
    have hfind := sh (renameDef ("b3_" ++ ·) d) hm'
    simpa [renameDef, hnm] using hfind
  have hraw := GateB3HdrBridge.f0_gives hsh0 elf hdr hhdr
    (env := [("a0", .bytes elf), ("a1", .bytes hdr)])
    (args := .cons (.name "a0") (.cons (.name "a1") .nil))
    (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))
  have hren := Value_rename (prefix_safe "b3_" (Or.inr (Or.inl rfl))) hsub hraw
  have hd : findDef ds "b3_f0" = some (renameDef ("b3_" ++ ·) GateB3HdrBridge.d_f0) := by
    have hm' : renameDef ("b3_" ++ ·) GateB3HdrBridge.d_f0 ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨GateB3HdrBridge.d_f0, by simp [GateB3HdrBridge.expectedDefs], rfl⟩))
    simpa [renameDef, GateB3HdrBridge.d_f0] using sh _ hm'
  have hbody : Value ds [("a0", .bytes elf), ("a1", .bytes hdr)]
      (renameDef ("b3_" ++ ·) GateB3HdrBridge.d_f0).body (.bytes (b3HdrBytes elf hdr)) :=
    (Value.call (f := "b3_f0") (by decide) (by decide) hd rfl
      (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)) _).mp hren
  exact (Value.call (f := "b3_f0") (by decide) (by decide) hd rfl hargs _).mpr hbody

private theorem transport_bv {ds : List Def} (sh : ExecShape ds) {env : List (String × Val)}
    {args : SExpr} {hdr dig want : List Nat}
    (hhdr : hdr.length = 24) (hdig : dig.length = 32) (hw : want.length = 52)
    (hargs : Values ds env args [.bytes hdr, .bytes dig, .bytes want]) :
    Value ds env (.call "bv_f0" args) (.bytes (verdictLine hdr dig want)) := by
  have hsh0 : GateB32Bridge.Shape GateB32Bridge.expectedDefs :=
    GateB32Bridge.checkShape_sound (by decide)
  have hsub : ∀ f d, findDef GateB32Bridge.expectedDefs f = some d → f ≠ "len" → !own.contains f →
      findDef ds ("bv_" ++ f) = some (renameDef ("bv_" ++ ·) d) := by
    intro f d hfd _ _
    have hm := findDef_mem hfd
    have hnm := findDef_name hfd
    have hm' : renameDef ("bv_" ++ ·) d ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨d, hm, rfl⟩)
    have hfind := sh (renameDef ("bv_" ++ ·) d) hm'
    simpa [renameDef, hnm] using hfind
  have hraw := GateB32Bridge.f0_gives hsh0 hhdr hdig hw
    (env := [("a1", .bytes hdr), ("a2", .bytes dig), ("a3", .bytes want)])
    (Value.name rfl) (Value.name rfl) (Value.name rfl)
  have hren := Value_rename (prefix_safe "bv_" (Or.inr (Or.inr rfl))) hsub hraw
  have hd : findDef ds "bv_f0" = some (renameDef ("bv_" ++ ·) GateB32Bridge.d_f0) := by
    have hm' : renameDef ("bv_" ++ ·) GateB32Bridge.d_f0 ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨GateB32Bridge.d_f0, by simp [GateB32Bridge.expectedDefs], rfl⟩)
    have hfind := sh (renameDef ("bv_" ++ ·) GateB32Bridge.d_f0) hm'
    simpa [renameDef, GateB32Bridge.d_f0] using hfind
  have hbody : Value ds [("a0", .bytes hdr), ("a1", .bytes dig), ("a2", .bytes want)]
      (renameDef ("bv_" ++ ·) GateB32Bridge.d_f0).body (.bytes (verdictLine hdr dig want)) :=
    (Value.call (f := "bv_f0") (by decide) (by decide) hd rfl
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) _).mp hren
  exact (Value.call (f := "bv_f0") (by decide) (by decide) hd rfl hargs _).mpr hbody

private theorem sh_f0_gives {ds : List Def} (sh : ExecShape ds) {env : List (String × Val)} :
    Value ds env (.call "sh_f0" .nil) (.bytes [48, 10]) := by
  have hd1 : findDef ds "sh_f1" = some d_sh_f1 :=
    sh d_sh_f1 (by simp [expectedExecDefs])
  have hd0 : findDef ds "sh_f0" = some d_sh_f0 :=
    sh d_sh_f0 (by simp [expectedExecDefs])
  refine (Value.call (f := "sh_f0") (by decide) (by decide) hd0 rfl .nil _).mpr ?_
  unfold d_sh_f0
  have hbody := value_each_bytes (ds := ds) (env := [])
    (e := .call "sh_f1" (.cons (.name "v0") .nil)) (x := "v0") 2
    (fun j => if j = 0 then 48 else 10) fun j _ => by
      refine (Value.call (f := "sh_f1") (by decide) (by decide) hd1 rfl
        (.cons (Value.name rfl) .nil) _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      have hj : evalBody emptyOracle [("a0", .int j)] (.name "a0") = some (.int j) := rfl
      exact eb_ite_nat (eb_eq hj (eb_num 0)) (fun _ => eb_num 48) (fun _ => eb_num 10)
  simpa [List.range, List.range.loop] using hbody

private theorem value_slice_bytes {ds : List Def} {env : List (String × Val)}
    {ea elo ehi : SExpr} {bs : List Nat} {lo hi : Nat}
    (ha : Value ds env ea (.bytes bs))
    (hlo : Value ds env elo (.int lo))
    (hhi : Value ds env ehi (.int hi))
    (hbd : lo ≤ hi ∧ hi ≤ bs.length) :
    Value ds env (.slice ea elo ehi) (.bytes ((bs.drop lo).take (hi - lo))) := by
  obtain ⟨fa, hfa⟩ := ha; obtain ⟨flo, hflo⟩ := hlo; obtain ⟨fhi, hfhi⟩ := hhi
  let f := max fa (max flo fhi)
  refine ⟨f + 1, ?_⟩
  have h1 := evalSpec_mono ds fa hfa f (Nat.le_max_left ..)
  have h2 := evalSpec_mono ds flo hflo f (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  have h3 := evalSpec_mono ds fhi hfhi f (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  simp only [evalSpec, h1, h2, h3, Val.bytes, List.length_map, Int.natCast_nonneg,
    Int.ofNat_le, hbd.1, hbd.2, and_self, ↓reduceIte, ← Int.ofNat_sub hbd.1, Int.toNat_natCast,
    ← List.map_drop, ← List.map_take]

theorem gate_exec_verdict_gives {ds : List Def} (sh : ExecShape ds) (inp : List Nat) :
    Value ds [("stdin", .bytes inp)]
      (.call "gate_exec_verdict" (.cons (.name "stdin") .nil))
      (.bytes (gateExecVerdict inp)) := by
  have hd : findDef ds "gate_exec_verdict" = some d_gate_exec_verdict :=
    sh d_gate_exec_verdict (by simp [expectedExecDefs])
  refine (Value.call (f := "gate_exec_verdict") (by decide) (by decide) hd rfl
    (.cons (Value.name rfl) .nil) _).mpr ?_
  let e : List (String × Val) := [("inp", .bytes inp)]
  have hinp : Value ds e (.name "inp") (.bytes inp) := Value.name rfl
  have hlen : Value ds e (.call "len" (.cons (.name "inp") .nil)) (.int inp.length) := by
    obtain ⟨f, hf⟩ := hinp
    refine ⟨f + 1, ?_⟩
    show evalSpec ds (f + 1) e _ = _
    unfold evalSpec; dsimp only [evalList]
    rw [hf]
    simp [Val.bytes]
  have hcmp : Value ds e (.bin "<" (.call "len" (.cons (.name "inp") .nil)) (.num 52))
      (.bool (decide (inp.length < 52))) := by
    obtain ⟨f, hf⟩ := hlen
    refine ⟨f + 2, ?_⟩
    have hf1 := evalSpec_mono ds f hf (f + 1) (Nat.le_succ f)
    have h52 : evalSpec ds (f + 1) e (.num 52) = some (.int 52) := by simp [evalSpec]
    show evalSpec ds ((f + 1) + 1) e _ = _
    unfold evalSpec; dsimp only
    rw [hf1, h52]
    simp only [binop, show ("<" == "+") = false from rfl, show ("<" == "-") = false from rfl,
      show ("<" == "*") = false from rfl, show ("<" == "==") = false from rfl,
      show ("<" == "!=") = false from rfl, show ("<" == "<") = true from rfl,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Val.bool.injEq]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  unfold d_gate_exec_verdict gateExecVerdict
  dsimp only
  by_cases hlt : inp.length < 52
  · simp only [hlt, ↓reduceIte]
    have hct : Value ds e (.bin "<" (.call "len" (.cons (.name "inp") .nil)) (.num 52)) (.bool true) := by
      simpa [hlt] using hcmp
    obtain ⟨fc, hfc⟩ := hct
    obtain ⟨ft, hft⟩ := sh_f0_gives sh (env := e)
    let f := max fc ft
    refine ⟨f + 1, ?_⟩
    show evalSpec ds (f + 1) e _ = _
    unfold evalSpec; dsimp only
    rw [evalSpec_mono ds fc hfc f (Nat.le_max_left ..),
        evalSpec_mono ds ft hft f (Nat.le_max_right ..)]
  · simp only [hlt, ↓reduceIte]
    have h52 : 52 ≤ inp.length := Nat.le_of_not_lt hlt
    have hcf : Value ds e (.bin "<" (.call "len" (.cons (.name "inp") .nil)) (.num 52)) (.bool false) := by
      simpa [hlt] using hcmp
    have hwant : Value ds e (.slice (.name "inp") (.num 0) (.num 52)) (.bytes (inp.take 52)) := by
      have hs := value_slice_bytes hinp (lo := 0) (hi := 52)
        (Value.num (by decide)) (Value.num (by decide)) ⟨by decide, h52⟩
      simpa using hs
    have helf : Value ds e (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil)))
        (.bytes (inp.drop 52)) := by
      have hs := value_slice_bytes hinp (Value.num (by decide)) hlen ⟨h52, Nat.le_refl _⟩
      have htake : (inp.drop 52).take (inp.length - 52) = inp.drop 52 := by
        rw [List.take_of_length_le]; simp
      simpa [htake] using hs
    have hwlen : (inp.take 52).length = 52 := by simp [List.length_take, h52]
    have heg := transport_eg sh hwlen (.cons helf (.cons hwant .nil))
    have hhdrlen : (elfGateOut (inp.drop 52) (inp.take 52)).length = 24 := by simp [elfGateOut]
    have hb3 := transport_b3 sh hhdrlen (.cons helf (.cons heg .nil))
    have hdiglen : (b3HdrBytes (inp.drop 52) (elfGateOut (inp.drop 52) (inp.take 52))).length = 32 := by
      unfold b3HdrBytes words8Bytes
      simp [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, u32BytesLE]
    have hbv := transport_bv sh hhdrlen hdiglen hwlen (.cons heg (.cons hb3 (.cons hwant .nil)))
    obtain ⟨fc, hfc⟩ := hcf
    obtain ⟨fb, hfb⟩ := hbv
    let f := max fc fb
    refine ⟨f + 1, ?_⟩
    show evalSpec ds (f + 1) e _ = _
    unfold evalSpec; dsimp only
    rw [evalSpec_mono ds fc hfc f (Nat.le_max_left ..),
        evalSpec_mono ds fb hfb f (Nat.le_max_right ..)]

def expectedExecDefsNew : List Def :=
  GateElfBridge.expectedDefsNew.map (renameDef ("eg_" ++ ·)) ++
  GateB3HdrBridge.expectedDefsNew.map (renameDef ("b3_" ++ ·)) ++
  GateB32Bridge.expectedDefsNew.map (renameDef ("bv_" ++ ·)) ++
  [d_sh_f1, d_sh_f0, d_gate_exec_verdict]

def renExecMap : List (String × String) :=
  (GateElfBridge.expectedDefsNew.map fun d => ("eg_" ++ d.name, "eg_" ++ GateElfBridge.renNewToOld d.name)) ++
  (GateB3HdrBridge.expectedDefsNew.map fun d => ("b3_" ++ d.name, "b3_" ++ GateB3HdrBridge.renNewToOld d.name)) ++
  (GateB32Bridge.expectedDefsNew.map fun d => ("bv_" ++ d.name, "bv_" ++ GateB32Bridge.renNewToOld d.name))

def renExecNewToOld (f : String) : String :=
  (renExecMap.lookup f).getD f

private theorem renExecMap_vals_safe :
    (renExecMap.map Prod.snd).all (fun s => s != "len" && !own.contains s) = true := by decide

private theorem renExecNewToOld_safe : ∀ f, f ≠ "len" → !own.contains f →
    renExecNewToOld f ≠ "len" ∧ !own.contains (renExecNewToOld f) := by
  have lookup_mem : ∀ (l : List (String × String)) (k v : String), l.lookup k = some v → (k, v) ∈ l := by
    intro l k v
    induction l with
    | nil => intro h; simp [List.lookup] at h
    | cons p rest ih =>
      intro h; simp only [List.lookup] at h
      split at h
      · injection h with hv; subst hv; rename_i hk; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (ih h)
  intro f h1 h2
  unfold renExecNewToOld
  cases hl : renExecMap.lookup f with
  | none => exact ⟨h1, h2⟩
  | some g =>
    have hmem : g ∈ renExecMap.map Prod.snd :=
      List.mem_map.mpr ⟨(f, g), lookup_mem renExecMap f g hl, rfl⟩
    have hok := List.all_eq_true.mp renExecMap_vals_safe g hmem
    simp only [Bool.and_eq_true, bne_iff_ne] at hok
    exact hok

theorem expectedExecDefsNew_ok : expectedExecDefsNew.all (fun dNew =>
    match findDef expectedExecDefs (renExecNewToOld dNew.name) with
    | some dOld =>
      decide (dOld.params = dNew.params) &&
      decide (dOld.body = renameExpr renExecNewToOld (unletExpr dNew.body)) &&
      isCoreExpr dNew.body && noLetShadow dNew.body &&
      callsIn (expectedExecDefsNew.map Def.name) dNew.body
    | none => false) = true := by decide

def ExecShapeNew (ds : List Def) : Prop :=
  ∀ d ∈ expectedExecDefsNew, findDef ds d.name = some d

def checkExecShapeNew (ds : List Def) : Bool :=
  expectedExecDefsNew.all fun d => decide (findDef ds d.name = some d)

theorem checkExecShapeNew_sound {ds : List Def} (h : checkExecShapeNew ds = true) :
    ExecShapeNew ds := by
  intro d hm
  unfold checkExecShapeNew at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

/-- What the equations come to. -/
theorem says {ds : List Def} (known : checkExecShapeNew ds = true) {inp out : List Nat}
    (value : Value ds [("stdin", .bytes inp)] (.call "gate_exec_verdict" (.cons (.name "stdin") .nil)) (.bytes out)) : out = gateExecVerdict inp :=
  Val.bytes_inj ((Value_unlet_rename (checkExecShapeNew_sound known) renExecNewToOld_safe expectedExecDefsNew_ok (by decide) (by decide) (by decide) value).unique
    (gate_exec_verdict_gives (checkExecShape_sound (ds := expectedExecDefs) (by decide)) inp))

end GateExec
