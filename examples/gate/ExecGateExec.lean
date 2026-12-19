import SoundExec
import ExecReader
import ExecGateBridge2
import B32Bridge
import B3HdrBridge

/-!
# Recipient executable receipt for the standalone `exec-gate-check` static Linux binary

Connects:
1. Direct parsing of Carol's raw `carol_exec_gate_check.acc` bytes inside Lean
   (`ExecRead.parseExecOcl`) and exact byte equality against the executable's
   embedded `.accord` section,
2. All 82 canonical contract equations (`xg_f0..xg_f41`, `b3_f0..b3_f29`,
   `bv_f0..bv_f6`, `sh_f1`, `sh_f0`, `exec_gate_verdict`) verified via
   `GateEval.Value_rename`,
3. Composed ELF64 `ET_EXEC` strict W^X / entry-binding hygiene
   (`GateExecElf.execGateOut_sound`), pure-Lean BLAKE3-256
   (`GateB3Hdr.b3HdrBytes_eq_blake3`), and RFC 4648 base-32 verdict
   (`GateB32.verdictLine_sound`),
4. Whole-program pure callee verification (`Ode.verify_all_sound`), and
5. Standalone static Linux ELF64 executable verification
   (`Ode.SoundExec.verifyExecBytes_sound_closed`) across both x86-64 and AArch64.
-/

namespace ExecGateExec
open Ode Ode.ExecVerify Ode.SoundExec Ode.ExecReader
open GateEval GateElf GateExecElf GateB3Hdr GateBlake3 GateB32

deriving instance DecidableEq for Ode.ExecSpec

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1785856,
    maxStdin := some 1769472,
    outExpr := .call "exec_gate_verdict" (.cons (.name "stdin") .nil),
    needs := [] }

/-! ## All 82 canonical definitions of `carol_exec_gate_check.acc` -/

def d_sh_f1 : Def :=
  ⟨"sh_f1", ["a0"], .ifx (.bin "==" (.name "a0") (.num 0)) (.num 48) (.num 10)⟩

def d_sh_f0 : Def :=
  ⟨"sh_f0", [], .each (.call "sh_f1" (.cons (.name "v0") .nil)) "v0" (.num 0) (.num 2)⟩

def d_exec_gate_verdict : Def :=
  ⟨"exec_gate_verdict", ["inp"],
    .ifx (.bin "<" (.call "len" (.cons (.name "inp") .nil)) (.num 52))
      (.call "sh_f0" .nil)
      (.call "bv_f0"
        (.cons (.call "xg_f0"
          (.cons (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil))) .nil))
        (.cons (.call "b3_f0"
          (.cons (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil)))
          (.cons (.call "xg_f0"
            (.cons (.slice (.name "inp") (.num 52) (.call "len" (.cons (.name "inp") .nil))) .nil)) .nil)))
        (.cons (.slice (.name "inp") (.num 0) (.num 52)) .nil))))⟩

def expectedExecDefs : List Def :=
  GateExecElfBridge.expectedDefs.map (renameDef ("xg_" ++ ·)) ++
  GateB3HdrBridge.expectedDefs.map (renameDef ("b3_" ++ ·)) ++
  GateB32Bridge.expectedDefs.map (renameDef ("bv_" ++ ·)) ++
  [d_sh_f1, d_sh_f0, d_exec_gate_verdict]

def ExecShape (ds : List Def) : Prop :=
  ∀ d ∈ expectedExecDefs, findDef ds d.name = some d

def checkExecShape (ds : List Def) : Bool :=
  expectedExecDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkExecShape_sound {ds : List Def} (h : checkExecShape ds = true) : ExecShape ds := by
  intro d hm
  unfold checkExecShape at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

/-! ## Pure-Lean specification mirror & soundness of `exec_gate_verdict` -/

def execGateVerdict (inp : List Nat) : List Nat :=
  if inp.length < 52 then [48, 10]
  else
    let want := inp.take 52
    let elf := inp.drop 52
    let hdr := GateExecElf.execGateOut elf
    let dig := GateB3Hdr.b3HdrBytes elf hdr
    GateB32.verdictLine hdr dig want

theorem execGateVerdict_sound (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (h49 : execGateVerdict inp = [49, 10]) :
    52 ≤ inp.length ∧
    ∃ oclOff oclSz,
      GateExecElf.ValidElf64ETExec (inp.drop 52) oclOff oclSz ∧
      inp.take 52 = GateB32.rfc4648Lower32
        (GateBlake3.blake3_256 (((inp.drop 52).drop oclOff).take oclSz)) := by
  unfold execGateVerdict at h49
  by_cases hlt : inp.length < 52
  · simp [hlt] at h49
  · simp only [hlt, ↓reduceIte] at h49
    have h52 : 52 ≤ inp.length := Nat.le_of_not_lt hlt
    have hwlen : (inp.take 52).length = 52 := by simp [List.length_take, h52]
    have ⟨hflag, hcid⟩ := GateB32.verdictLine_sound _ _ _ hwlen h49
    have hvalid := GateExecElf.execGateOut_sound (inp.drop 52) hflag
    have hocl := hvalid.ocl_section_bounds
    have hmax : GateElf.rdU64 (execGateOut (inp.drop 52)) 16 ≤ 1048576 :=
      hocl.2.2.2.2.2.1
    have hbd : GateElf.rdU64 (execGateOut (inp.drop 52)) 8 +
        GateElf.rdU64 (execGateOut (inp.drop 52)) 16 ≤ (inp.drop 52).length :=
      hocl.2.2.2.2.2.2
    have helf_bytes : ∀ x ∈ inp.drop 52, x < 256 := fun x hx =>
      hbytes x (List.mem_of_mem_drop hx)
    have hb3 := GateB3Hdr.b3HdrBytes_eq_blake3 (inp.drop 52)
      (execGateOut (inp.drop 52)) helf_bytes hbd hmax
    rw [hb3] at hcid
    exact ⟨h52, _, _, hvalid, hcid⟩

/-! ## Transporting component bridges into `carol_exec_gate_check.acc` via `Value_rename` -/

private theorem prefix_safe (pfx : String) (h1 : pfx = "xg_" ∨ pfx = "b3_" ∨ pfx = "bv_") :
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

private theorem transport_xg {ds : List Def} (sh : ExecShape ds) {env : List (String × Val)}
    {args : SExpr} {elf : List Nat}
    (hargs : Values ds env args [.bytes elf]) :
    Value ds env (.call "xg_f0" args) (.bytes (execGateOut elf)) := by
  have hsh0 : GateExecElfBridge.Shape GateExecElfBridge.expectedDefs :=
    GateExecElfBridge.checkShape_sound (by decide)
  have hsub : ∀ f d, findDef GateExecElfBridge.expectedDefs f = some d → f ≠ "len" → !own.contains f →
      findDef ds ("xg_" ++ f) = some (renameDef ("xg_" ++ ·) d) := by
    intro f d hfd _ _
    have hm := findDef_mem hfd
    have hnm := findDef_name hfd
    have hm' : renameDef ("xg_" ++ ·) d ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨d, hm, rfl⟩))
    have hfind := sh (renameDef ("xg_" ++ ·) d) hm'
    simpa [renameDef, hnm] using hfind
  have hraw := GateExecElfBridge.f0_gives hsh0
    (env := [("a0", .bytes elf)])
    (args := .cons (.name "a0") .nil)
    (.cons (Value.name rfl) .nil)
  have hren := Value_rename (prefix_safe "xg_" (Or.inl rfl)) hsub hraw
  have hd : findDef ds "xg_f0" = some (renameDef ("xg_" ++ ·) GateExecElfBridge.d_f0) := by
    have hm' : renameDef ("xg_" ++ ·) GateExecElfBridge.d_f0 ∈ expectedExecDefs := by
      simp only [expectedExecDefs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨GateExecElfBridge.d_f0, by simp [GateExecElfBridge.expectedDefs], rfl⟩))
    simpa [renameDef, GateExecElfBridge.d_f0] using sh _ hm'
  have hbody : Value ds [("a0", .bytes elf)]
      (renameDef ("xg_" ++ ·) GateExecElfBridge.d_f0).body (.bytes (execGateOut elf)) :=
    (Value.call (f := "xg_f0") (by decide) (by decide) hd rfl
      (.cons (Value.name rfl) .nil) _).mp hren
  exact (Value.call (f := "xg_f0") (by decide) (by decide) hd rfl hargs _).mpr hbody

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

theorem exec_gate_verdict_gives {ds : List Def} (sh : ExecShape ds) (inp : List Nat) :
    Value ds [("stdin", .bytes inp)]
      (.call "exec_gate_verdict" (.cons (.name "stdin") .nil))
      (.bytes (execGateVerdict inp)) := by
  have hd : findDef ds "exec_gate_verdict" = some d_exec_gate_verdict :=
    sh d_exec_gate_verdict (by simp [expectedExecDefs])
  refine (Value.call (f := "exec_gate_verdict") (by decide) (by decide) hd rfl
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
  unfold d_exec_gate_verdict execGateVerdict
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
    have hxg := transport_xg sh (.cons helf .nil)
    have hhdrlen : (execGateOut (inp.drop 52)).length = 24 := by simp [execGateOut]
    have hb3 := transport_b3 sh hhdrlen (.cons helf (.cons hxg .nil))
    have hdiglen : (b3HdrBytes (inp.drop 52) (execGateOut (inp.drop 52))).length = 32 := by
      unfold b3HdrBytes words8Bytes
      simp [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, u32BytesLE]
    have hbv := transport_bv sh hhdrlen hdiglen hwlen (.cons hxg (.cons hb3 (.cons hwant .nil)))
    obtain ⟨fc, hfc⟩ := hcf
    obtain ⟨fb, hfb⟩ := hbv
    let f := max fc fb
    refine ⟨f + 1, ?_⟩
    show evalSpec ds (f + 1) e _ = _
    unfold evalSpec; dsimp only
    rw [evalSpec_mono ds fc hfc f (Nat.le_max_left ..),
        evalSpec_mono ds fb hfb f (Nat.le_max_right ..)]

/-! ## Process-level soundness, executable receipt, and recipient CLI -/

/-- Process-level soundness consequence for the standalone zero-libc Linux executable `exec-gate-check`:
    1. If a Linux I/O error occurred, the process exits with a nonzero status in `[1, 255]`.
    2. Otherwise, it exits `0`, consumes all of `stdin`, writes `execGateVerdict stdin` to `stdout`,
       and whenever `stdout` is `"1\n"` (`[49, 10]`), `stdin` has at least 52 bytes, its payload
       `elf = stdin.drop 52` satisfies `GateExecElf.ValidElf64ETExec elf oclOff oclSz`, and
       `stdin.take 52` equals `GateB32.rfc4648Lower32 (GateBlake3.blake3_256 ((elf.drop oclOff).take oclSz))`. -/
def SoundProcess (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  if io.failed then 1 ≤ code ∧ code < 256
  else
    code = 0 ∧ io.stdin = [] ∧
    io.stdout.map (·.val) = execGateVerdict (input.map (·.val)) ∧
    (io.stdout.map (·.val) = [49, 10] →
      let inp := input.map (·.val)
      52 ≤ inp.length ∧
      ∃ oclOff oclSz,
        GateExecElf.ValidElf64ETExec (inp.drop 52) oclOff oclSz ∧
        inp.take 52 = GateB32.rfc4648Lower32
          (GateBlake3.blake3_256 (((inp.drop 52).drop oclOff).take oclSz)))

private theorem bytes_inj : ∀ {a b : List Nat}, Val.bytes a = Val.bytes b → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have hl : Val.int x :: xs.map (fun (b : Nat) => Val.int b) =
        Val.int y :: ys.map (fun (b : Nat) => Val.int b) := Val.list.inj h
    injection hl with hxy hrest
    rw [Int.ofNat_inj.mp (Val.int.inj hxy), bytes_inj (congrArg Val.list hrest)]
  | [], _ :: _, h | _ :: _, [], h => by
    have hl := Val.list.inj h; contradiction

def expectedExecDefsNew : List Def :=
  GateExecElfBridge.expectedDefsNew.map (renameDef ("xg_" ++ ·)) ++
  GateB3HdrBridge.expectedDefsNew.map (renameDef ("b3_" ++ ·)) ++
  GateB32Bridge.expectedDefsNew.map (renameDef ("bv_" ++ ·)) ++
  [d_sh_f1, d_sh_f0, d_exec_gate_verdict]

def renExecMap : List (String × String) :=
  (GateExecElfBridge.expectedDefsNew.map fun d => ("xg_" ++ d.name, "xg_" ++ GateExecElfBridge.renNewToOld d.name)) ++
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

private def checkExecDefNew (dNew : Def) : Bool :=
  match findDef expectedExecDefs (renExecNewToOld dNew.name) with
  | some dOld =>
    decide (dOld.params = dNew.params) &&
    decide (dOld.body = renameExpr renExecNewToOld (unletExpr dNew.body)) &&
    isCoreExpr dNew.body && noLetShadow dNew.body &&
    callsIn (expectedExecDefsNew.map Def.name) dNew.body
  | none => false

private theorem check_xg_1 : ((GateExecElfBridge.expectedDefsNew.take 21).map (renameDef ("xg_" ++ ·))).all checkExecDefNew = true := by decide
private theorem check_xg_2 : ((GateExecElfBridge.expectedDefsNew.drop 21).map (renameDef ("xg_" ++ ·))).all checkExecDefNew = true := by decide
private theorem check_b3_ok : (GateB3HdrBridge.expectedDefsNew.map (renameDef ("b3_" ++ ·))).all checkExecDefNew = true := by decide
private theorem check_bv_ok : (GateB32Bridge.expectedDefsNew.map (renameDef ("bv_" ++ ·))).all checkExecDefNew = true := by decide
private theorem check_tail_ok : [d_sh_f1, d_sh_f0, d_exec_gate_verdict].all checkExecDefNew = true := by decide

theorem expectedExecDefsNew_ok : expectedExecDefsNew.all checkExecDefNew = true := by
  have hxg : (GateExecElfBridge.expectedDefsNew.map (renameDef ("xg_" ++ ·))).all checkExecDefNew = true := by
    rw [← List.take_append_drop 21 GateExecElfBridge.expectedDefsNew, List.map_append, List.all_append]
    simp only [check_xg_1, check_xg_2, Bool.and_self]
  unfold expectedExecDefsNew
  simp only [List.all_append, hxg, check_b3_ok, check_bv_ok, check_tail_ok, Bool.and_self]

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

theorem observed {arm : Bool} {defs : List Def} {input : List Byte} {code : Nat} {io : IoState}
    (sh : ExecShapeNew defs) (hpost : ExecPost (execOrder arm) defs input code io) :
    SoundProcess input code io := by
  unfold ExecPost at hpost
  unfold SoundProcess
  cases hfl : io.failed with
  | true =>
    simp only [hfl, ↓reduceIte] at hpost ⊢
    exact hpost
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
    obtain ⟨hc0, hin0, out, hval, hout⟩ := hpost
    have hval' := Value_unlet_rename sh renExecNewToOld_safe expectedExecDefsNew_ok
      (by cases arm <;> decide) (by cases arm <;> decide) (by cases arm <;> decide) hval
    have hv := exec_gate_verdict_gives (checkExecShape_sound (ds := expectedExecDefs) (by decide)) (input.map (·.val))
    have heq : out = execGateVerdict (input.map (·.val)) := bytes_inj (hval'.unique hv)
    refine ⟨hc0, hin0, hout.trans heq, fun h49 => ?_⟩
    have hb : ∀ x ∈ input.map (·.val), x < 256 := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact b.isLt
    exact execGateVerdict_sound (input.map (·.val)) hb ((hout.trans heq).symm.trans h49)

/-- Whole-executable guarantee for any linked static Linux world whose pure functions match
    `pureFns` and whose `_start` program `startProg` runs on `input` (`input.length ≤ 1769472`). -/
def Meaning (pieces : List Piece) (pureFns : List Fn) (startProg : Program) (arm : Bool) : Prop :=
  ∀ world, Linked world pureFns →
    ∀ (input : List Byte) (s0 : State),
      input.length ≤ 1769472 →
      Loaded pieces s0 →
      ExecClear world pieces 1785856 s0 →
      ExecEntry 1785856 startProg s0 →
      RunsExec world pieces arm (execPerm 1785856 pieces s0) startProg
        (SoundProcess input) s0 { stdin := input, stdout := [], failed := false }

theorem certify
    {pieces : List Piece} {features : List (String × List String)} {arm : Bool}
    {expectedOcl embeddedOcl : ByteArray}
    {execDefs extraDefs : List Def} {execSpec : ExecSpec}
    {pureFns : List Fn} {startProg : Program} {ep : ExecProof}
    (hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (execDefs, execSpec))
    (hbytes : (expectedOcl == embeddedOcl) = true)
    (hshape : ExecShapeNew execDefs)
    (hspec : execSpec = execOrder arm)
    (hclosed : closedDefs execDefs execSpec.outExpr = true)
    (hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none)
    (hver : verifyExec (execDefs ++ extraDefs) features execSpec
      (pureFns.map fun f => (f.name, f.contract)) startProg ep = .ok ()) :
    Meaning pieces pureFns startProg arm := by
  intro world hlinked
  have hcallees : ∀ nm c, (nm, c) ∈ pureFns.map (fun f => (f.name, f.contract)) →
      ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c (execDefs ++ extraDefs) q := by
    intro nm c hmem
    obtain ⟨f, hf, hpair⟩ := List.mem_map.mp hmem
    have hnm : f.name = nm := congrArg Prod.fst hpair
    have hc : f.contract = c := congrArg Prod.snd hpair
    obtain ⟨q, hfound, hmeets⟩ := verify_all_sound world pieces (execDefs ++ extraDefs) pureFns hlinked hpure f hf
    obtain ⟨q', hfound', _, hfits⟩ := hlinked f hf
    rw [hfound] at hfound'
    injection hfound' with hqq; subst hqq
    exact ⟨q, hnm ▸ hfound, hfits, hc ▸ hmeets⟩
  have hmeets := verifyExecBytes_sound_closed hparse hbytes hclosed hcallees hver
  rw [hspec] at hmeets
  intro input s0 hlen hload hclear hent
  have hmax : ∀ m, (execOrder arm).maxStdin = some m → input.length ≤ m := by
    intro m hm; simp [execOrder] at hm; subst hm; exact hlen
  exact RunsExec.weaken (fun code io hp => observed hshape hp)
    (hmeets input s0 hmax hload hclear hent)

def receive
    (pieces : List Piece) (features : List (String × List String)) (arm : Bool)
    (expectedOcl embeddedOcl : ByteArray) (extraDefs : List Def)
    (pureFns : List Fn) (startProg : Program) (ep : ExecProof) :
    Except String (PLift (Meaning pieces pureFns startProg arm)) := do
  if hbytes : (expectedOcl == embeddedOcl) = true then
    match hparse : ExecRead.parseExecOcl arm expectedOcl with
    | .error e => throw s!"ocl: {e}"
    | .ok (execDefs, execSpec) =>
      if hshape : checkExecShapeNew execDefs = true then
        if hspec : execSpec = execOrder arm then
          if hclosed : closedDefs execDefs execSpec.outExpr = true then
            match hver : verifyExec (execDefs ++ extraDefs) features execSpec
                (pureFns.map fun f => (f.name, f.contract)) startProg ep with
            | .error e => throw s!"exec: {e}"
            | .ok () =>
              if hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none then
                return ⟨certify hparse hbytes (checkExecShapeNew_sound hshape) hspec hclosed hpure hver⟩
              else throw "pure-proof"
          else throw "open-defs"
        else throw "header"
      else throw "equations"
  else throw "ocl-bytes"

end ExecGateExec

/-- Standalone recipient CLI:
    `ExecGateExec TABLE ARCH MANIFEST`
    where each line of `MANIFEST` has `LABEL\tEXPECTED_OCL\tEMBEDDED_OCL\tSTATEMENT\tPROOF`.
    Checks Carol's chosen `.acc` bytes, embedded `.accord` bytes, all 82 equations (`ExecShape`),
    header (`execOrder`), pure callee proofs (`verdictAll`), and `_start` proof (`verifyExec`).
    No compiler, prover, or execution of submitted machine code is used. -/
private def checkOne (tab : Ode.MachineTable) (arm : Bool)
    (expectedPath embeddedPath statementPath proofPath : System.FilePath) : IO (Bool × String) := do
  let expectedBytes ← IO.FS.readBinFile expectedPath
  let embeddedBytes ← IO.FS.readBinFile embeddedPath
  if expectedBytes != embeddedBytes then
    return (false, "different ocl-bytes")
  let (execDefs, execSpec) ← match Ode.ExecRead.parseExecOcl arm expectedBytes with
    | .ok ds => pure ds
    | .error e => return (false, s!"different ocl: {e}")
  if !(ExecGateExec.checkExecShapeNew execDefs) then
    return (false, "different equations")
  if !(decide (execSpec = ExecGateExec.execOrder arm)) then
    return (false, "different header")
  if !(Ode.ExecVerify.closedDefs execDefs execSpec.outExpr) then
    return (false, "different open-defs")
  let job0 ← match ← Job.readFile tab false {} statementPath with
    | .ok j => pure j
    | .error e => return (false, s!"different statement: {e}")
  let (pureFns0, startFn) ← match job0.fns.reverse with
    | last :: revBefore =>
      if last.name != "_start" then return (false, "different no-start")
      pure (revBefore.reverse, last)
    | [] => return (false, "different empty-statement")
  if startFn.code.isEmpty || startFn.contract.arm64 != arm ||
      pureFns0.any (fun f => f.contract.arm64 != arm) ||
      !(Ode.ExecVerify.allDistinctStr (job0.fns.map Ode.Fn.name)) then
    return (false, "different arch-or-names")
  let execNames := execDefs.map Ode.Def.name
  if job0.defs.any (fun d => execNames.contains d.name) then
    return (false, "different def-collision")
  let some proofText := String.fromUTF8? (← IO.FS.readBinFile proofPath)
    | return (false, "different proof-utf8")
  let proofLines := proofText.lines.toList.map fun l => l.toString
  let (pureLines, startLines) ← match Ode.ExecReader.splitProofSections proofLines with
    | .ok ps => pure ps
    | .error e => return (false, s!"different proof-split: {e}")
  let pureJob ← match pureLines.foldlM (fun j s => Job.line tab true j s) { job0 with fns := pureFns0 } with
    | .error e => return (false, s!"different pure-proof-read: {e}")
    | .ok j =>
      match j.finishChecked with
      | .error e => return (false, s!"different pure-proof-finish: {e}")
      | .ok jf => pure jf
  if let .error e := pureJob.checkSections none then
    return (false, s!"different sections: {e}")
  let ep ← match Ode.ExecReader.parseExecProofLines arm startLines with
    | .ok p => pure p
    | .error e => return (false, s!"different exec-proof-read: {e}")
  let startProg : Ode.Program := { name := "_start", base := 0, code := startFn.code.reverse }
  match ExecGateExec.receive pureJob.pieces tab.features arm expectedBytes embeddedBytes
      job0.defs pureJob.fns startProg ep with
  | .ok _ => return (true, "exec_gate_exec matches")
  | .error reason => return (false, s!"different {reason}")

def main (args : List String) : IO UInt32 := do
  let [tablePath, arch, manifestPath] := args | return 2
  unless ["x86_64", "arm64"].contains arch do return 2
  let arm := arch == "arm64"
  let tab ← IO.ofExcept (Ode.readTable (← IO.FS.readFile tablePath))
  let rows ← IO.FS.lines manifestPath
  if rows.isEmpty then return 2
  let mut allOk := true
  for row in rows do
    let [label, expP, embP, stmtP, pfP] := row.splitOn "\t" | return 2
    let (ok, msg) ← checkOne tab arm expP embP stmtP pfP
    IO.println s!"{label}\t{msg}"
    if !ok then allOk := false
  return if allOk then 0 else 1

#print axioms GateExecElf.execGateOut_sound
#print axioms GateExecElfBridge.f0_gives
#print axioms ExecGateExec.execGateVerdict_sound
#print axioms ExecGateExec.exec_gate_verdict_gives
#print axioms ExecGateExec.observed
#print axioms ExecGateExec.certify
#print axioms ExecGateExec.receive
