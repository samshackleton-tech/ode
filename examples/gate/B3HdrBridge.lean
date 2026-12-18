import B3HdrDefs
import B3HdrModel

/-!
Contract-equation bridge for `b3_hdr.ode`
(`lu3rprvj77jrq5rbqbaogkm7dwxt4jzejq362urodivbx6nqyvdq`).

Proves `f0_gives`: under `Shape ds` and `hdr.length = 24`, the canonical entry
contract definition `f0(elf, hdr)` evaluates in `Ode.Value` to
`Val.bytes (GateB3Hdr.b3HdrBytes elf hdr)`.
-/

namespace GateB3HdrBridge
open Ode GateEval GateBlake3 GateB3Hdr

theorem Shape.find {ds : List Def} (sh : Shape ds) (d : Def) (hm : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d hm

private theorem onNat_some {v : Val} {k : Nat → Option Val} {res : Val}
    (h : onNat v k = some res) : ∃ n : Nat, v = .int n ∧ k n = some res :=
  onNat_elim h

private theorem onBytes_some {v : Val} {k : List Nat → Option Val} {res : Val}
    (h : onBytes v k = some res) : ∃ bs : List Nat, v = .bytes bs ∧ k bs = some res :=
  onBytes_elim h

private theorem eb_ite_nat_true {F : Oracle} {env : List (String × Val)}
    {c a b : SExpr} {P : Prop} [Decidable P] {n : Nat}
    (hc : evalBody F env c = some (.bool (decide P))) (hp : P)
    (ha : evalBody F env a = some (.int n)) :
    evalBody F env (.ifx c a b) = some (.int n) :=
  eb_ite_true (by rw [decide_eq_true hp] at hc; exact hc) ha

private theorem eb_ite_nat_false {F : Oracle} {env : List (String × Val)}
    {c a b : SExpr} {P : Prop} [Decidable P] {n : Nat}
    (hc : evalBody F env c = some (.bool (decide P))) (hp : ¬P)
    (hb : evalBody F env b = some (.int n)) :
    evalBody F env (.ifx c a b) = some (.int n) :=
  eb_ite_false (by rw [decide_eq_false hp] at hc; exact hc) hb

/-! ## Per-function `specTable` oracle (1-to-1 `g_fK`) -/

def g_f3 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o =>
      if o + 4 ≤ b.length then some (.int (rd32Le b o)) else none
  | _ => none

def g_f2 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o =>
      if o + 8 ≤ b.length then some (.int (rd64Le b o)) else none
  | _ => none

def g_f8 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr8 x))
  | _ => none

def g_f9 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr16 x))
  | _ => none

def g_f10 : List Val → Option Val
  | [v0, v1] => onNat v0 fun a => onNat v1 fun b => some (.int (add32 a b))
  | _ => none

def g_f11 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr12 x))
  | _ => none

def g_f12 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr7 x))
  | _ => none

def g_f7 : List Val → Option Val
  | [v0, v1, v2, v3] => onNat v0 fun ab => onNat v1 fun cd => onNat v2 fun mxy => onNat v3 fun k =>
      some (.int (gWordP ab cd mxy k))
  | _ => none

def g_f16 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onNat v0 fun a0 => onNat v1 fun a1 => onNat v2 fun a2 => onNat v3 fun a3 => onNat v4 fun i =>
        some (.int (pick4W a0 a1 a2 a3 i))
  | _ => none

def g_f15 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
      onNat v0 fun c0 => onNat v1 fun c1 => onNat v2 fun c2 => onNat v3 fun c3 =>
      onNat v4 fun c4 => onNat v5 fun c5 => onNat v6 fun c6 => onNat v7 fun c7 =>
      onNat v8 fun i => some (.int (pick8W c0 c1 c2 c3 c4 c5 c6 c7 i))
  | _ => none

def g_f14 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] =>
      onNat v0 fun m0 => onNat v1 fun m1 => onNat v2 fun m2 => onNat v3 fun m3 =>
      onNat v4 fun m4 => onNat v5 fun m5 => onNat v6 fun m6 => onNat v7 fun m7 =>
      onNat v8 fun m8 => onNat v9 fun m9 => onNat v10 fun m10 => onNat v11 fun m11 =>
      onNat v12 fun m12 => onNat v13 fun m13 => onNat v14 fun m14 => onNat v15 fun m15 =>
      onNat v16 fun i => some (.int (pick16W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 i))
  | _ => none

def g_f18 : List Val → Option Val
  | [v0] => onNat v0 fun i => some (.int (permIdx i))
  | _ => none

def g_f17 : List Val → Option Val
  | [v0, v1] => onNat v0 fun r => onNat v1 fun i => some (.int (msgIdx r i))
  | _ => none

def g_f13 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] =>
      onNat v0 fun m0 => onNat v1 fun m1 => onNat v2 fun m2 => onNat v3 fun m3 =>
      onNat v4 fun m4 => onNat v5 fun m5 => onNat v6 fun m6 => onNat v7 fun m7 =>
      onNat v8 fun m8 => onNat v9 fun m9 => onNat v10 fun m10 => onNat v11 fun m11 =>
      onNat v12 fun m12 => onNat v13 fun m13 => onNat v14 fun m14 => onNat v15 fun m15 =>
      onNat v16 fun r => onNat v17 fun p =>
        some (.int (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r p))
  | _ => none

def g_f6 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7,
     v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23,
     v24, v25, v26, v27, v28] =>
      onNat v0 fun c0 => onNat v1 fun c1 => onNat v2 fun c2 => onNat v3 fun c3 =>
      onNat v4 fun c4 => onNat v5 fun c5 => onNat v6 fun c6 => onNat v7 fun c7 =>
      onNat v8 fun m0 => onNat v9 fun m1 => onNat v10 fun m2 => onNat v11 fun m3 =>
      onNat v12 fun m4 => onNat v13 fun m5 => onNat v14 fun m6 => onNat v15 fun m7 =>
      onNat v16 fun m8 => onNat v17 fun m9 => onNat v18 fun m10 => onNat v19 fun m11 =>
      onNat v20 fun m12 => onNat v21 fun m13 => onNat v22 fun m14 => onNat v23 fun m15 =>
      onNat v24 fun t => onNat v25 fun blen => onNat v26 fun fl =>
      onNat v27 fun r => onNat v28 fun i =>
        if i < 16 then
          some (.int (roundRaw c0 c1 c2 c3 c4 c5 c6 c7
            m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r i))
        else none
  | _ => none

def g_f5 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7,
     v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23,
     v24, v25, v26, v27] =>
      onNat v0 fun c0 => onNat v1 fun c1 => onNat v2 fun c2 => onNat v3 fun c3 =>
      onNat v4 fun c4 => onNat v5 fun c5 => onNat v6 fun c6 => onNat v7 fun c7 =>
      onNat v8 fun m0 => onNat v9 fun m1 => onNat v10 fun m2 => onNat v11 fun m3 =>
      onNat v12 fun m4 => onNat v13 fun m5 => onNat v14 fun m6 => onNat v15 fun m7 =>
      onNat v16 fun m8 => onNat v17 fun m9 => onNat v18 fun m10 => onNat v19 fun m11 =>
      onNat v20 fun m12 => onNat v21 fun m13 => onNat v22 fun m14 => onNat v23 fun m15 =>
      onNat v24 fun t => onNat v25 fun blen => onNat v26 fun fl => onNat v27 fun i =>
        if i < 8 then
          some (.int (compRaw c0 c1 c2 c3 c4 c5 c6 c7
            m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl i))
        else none
  | _ => none

def g_f19 : List Val → Option Val
  | [v0] => onNat v0 fun i => some (.int (ivWord i))
  | _ => none

def g_f21 : List Val → Option Val
  | [v0] => onNat v0 fun n => some (.int (splitChunks n))
  | _ => none

def g_f24 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onNat v0 fun p01 => onNat v1 fun p23 => onNat v2 fun p45 => onNat v3 fun p67 =>
      onNat v4 fun i => some (.int (pack4W p01 p23 p45 p67 i))
  | _ => none

def g_f26 : List Val → Option Val
  | [v0, v1, v2, v3] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun rem => onNat v3 fun k =>
        if off + rem ≤ buf.length then some (.int (sliceByte buf off rem k)) else none
  | _ => none

def g_f25 : List Val → Option Val
  | [v0, v1, v2, v3] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun rem => onNat v3 fun i =>
        if off + rem ≤ buf.length then some (.int (blkW buf off rem i)) else none
  | _ => none

def g_f27 : List Val → Option Val
  | [v0] => onNat v0 fun rem => some (.int (chunkBlen rem))
  | _ => none

def g_f28 : List Val → Option Val
  | [v0, v1, v2] =>
      onNat v0 fun st => onNat v1 fun rem => onNat v2 fun isRoot =>
        some (.int (chunkFl st rem isRoot))
  | _ => none

def g_f23 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun buf => onNat v1 fun base => onNat v2 fun n =>
      onNat v3 fun t => onNat v4 fun isRoot => onNat v5 fun st => onNat v6 fun i =>
        if base + n ≤ buf.length ∧ (st = 0 ∨ (st - 1) * 64 ≤ n) ∧ i < 8 then
          some (.int (chunkStepW buf base n t isRoot st i))
        else none
  | _ => none

def g_f29 : List Val → Option Val
  | [v0] => onNat v0 fun n => some (.int (chunkNBlocks n))
  | _ => none

def g_f22 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun buf => onNat v1 fun base => onNat v2 fun n =>
      onNat v3 fun t => onNat v4 fun isRoot => onNat v5 fun i =>
        if base + n ≤ buf.length ∧ i < 8 then
          some (.int (chunkFinalW buf base n t isRoot i))
        else none
  | _ => none

def g_f20 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun n =>
      onNat v3 fun td => onNat v4 fun i =>
        if off + n ≤ buf.length ∧ n ≤ 1048576 ∧ i < 8 then
          some (.int (nodeW buf off n td i))
        else none
  | _ => none

def g_f4 : List Val → Option Val
  | [v0, v1, v2, v3] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun n => onNat v3 fun i =>
        if off + n ≤ buf.length ∧ n ≤ 1048576 ∧ i < 8 then
          some (.int (rootW buf off n i))
        else none
  | _ => none

def g_f1 : List Val → Option Val
  | [v0, v1, v2] =>
      onBytes v0 fun elf => onBytes v1 fun hdr => onNat v2 fun i =>
        if hdr.length = 24 ∧ i < 8 then
          some (.int (b3HdrW elf hdr i))
        else none
  | _ => none

def specTable : List (String × (List Val → Option Val)) :=
  [("f3", g_f3), ("f2", g_f2), ("f8", g_f8), ("f9", g_f9), ("f10", g_f10),
   ("f11", g_f11), ("f12", g_f12), ("f7", g_f7), ("f16", g_f16), ("f15", g_f15),
   ("f14", g_f14), ("f18", g_f18), ("f17", g_f17), ("f13", g_f13), ("f6", g_f6),
   ("f5", g_f5), ("f19", g_f19), ("f21", g_f21), ("f24", g_f24), ("f26", g_f26),
   ("f25", g_f25), ("f27", g_f27), ("f28", g_f28), ("f23", g_f23), ("f29", g_f29),
   ("f22", g_f22), ("f20", g_f20), ("f4", g_f4), ("f1", g_f1)]

def specOf (f : String) : List Val → Option Val :=
  match specTable.lookup f with
  | some g => g
  | none => fun _ => none

def only (allowed : List String) : Oracle :=
  fun f vs => if allowed.contains f then specOf f vs else none

private theorem only_ok {ds : List Def} {allowed : List String}
    (h : ∀ f ∈ allowed, ∀ vs val, specOf f vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call f args) val) :
    OracleOk ds (only allowed) := by
  intro f vs val _ hfv env args hargs
  unfold only at hfv
  split at hfv
  · rename_i hc
    exact h f (List.contains_iff_mem.mp hc) vs val hfv env args hargs
  · contradiction

private theorem eb_only_call {allowed : List String} {env : List (String × Val)}
    {f : String} {args : SExpr} {vs : List Val} {v : Val}
    {g : List Val → Option Val}
    (hlen : (f == "len") = false)
    (hmem : allowed.contains f = true)
    (hspec : specOf f = g)
    (hargs : evalBodyArgs (only allowed) env args = some vs)
    (hg : g vs = some v) :
    evalBody (only allowed) env (.call f args) = some v := by
  refine eb_call hlen hargs ?_
  simp only [only, hmem, ↓reduceIte, hspec, hg]

private theorem eb_ext_call {F : Oracle} {name : String} {g : List Val → Option Val}
    {env : List (String × Val)} {args : SExpr} {vs : List Val} {v : Val}
    (hlen : (name == "len") = false)
    (hargs : evalBodyArgs (ext F name g) env args = some vs)
    (hg : g vs = some v) :
    evalBody (ext F name g) env (.call name args) = some v := by
  refine eb_call hlen hargs ?_
  simp only [ext, ↓reduceIte, hg]

private theorem eb_ext_only_call {allowed : List String} {name : String} {gself : List Val → Option Val}
    {env : List (String × Val)} {f : String} {args : SExpr} {vs : List Val} {v : Val}
    {g : List Val → Option Val}
    (hne : f ≠ name) (hmem : allowed.contains f = true) (hlen : (f == "len") = false)
    (hspec : specOf f = g)
    (hargs : evalBodyArgs (ext (only allowed) name gself) env args = some vs)
    (hg : g vs = some v) :
    evalBody (ext (only allowed) name gself) env (.call f args) = some v := by
  refine eb_call hlen hargs ?_
  simp only [ext, hne, ↓reduceIte, only, hmem, hspec, hg]

private theorem eb_p27 {F : Oracle} {env : List (String × Val)} {t : SExpr} {vt : List Val}
    {c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t0 blen fl : Nat}
    (h0 : evalBody F env (.name "a0") = some (.int c0))
    (h1 : evalBody F env (.name "a1") = some (.int c1))
    (h2 : evalBody F env (.name "a2") = some (.int c2))
    (h3 : evalBody F env (.name "a3") = some (.int c3))
    (h4 : evalBody F env (.name "a4") = some (.int c4))
    (h5 : evalBody F env (.name "a5") = some (.int c5))
    (h6 : evalBody F env (.name "a6") = some (.int c6))
    (h7 : evalBody F env (.name "a7") = some (.int c7))
    (h8 : evalBody F env (.name "a8") = some (.int m0))
    (h9 : evalBody F env (.name "a9") = some (.int m1))
    (h10 : evalBody F env (.name "a10") = some (.int m2))
    (h11 : evalBody F env (.name "a11") = some (.int m3))
    (h12 : evalBody F env (.name "a12") = some (.int m4))
    (h13 : evalBody F env (.name "a13") = some (.int m5))
    (h14 : evalBody F env (.name "a14") = some (.int m6))
    (h15 : evalBody F env (.name "a15") = some (.int m7))
    (h16 : evalBody F env (.name "a16") = some (.int m8))
    (h17 : evalBody F env (.name "a17") = some (.int m9))
    (h18 : evalBody F env (.name "a18") = some (.int m10))
    (h19 : evalBody F env (.name "a19") = some (.int m11))
    (h20 : evalBody F env (.name "a20") = some (.int m12))
    (h21 : evalBody F env (.name "a21") = some (.int m13))
    (h22 : evalBody F env (.name "a22") = some (.int m14))
    (h23 : evalBody F env (.name "a23") = some (.int m15))
    (h24 : evalBody F env (.name "a24") = some (.int t0))
    (h25 : evalBody F env (.name "a25") = some (.int blen))
    (h26 : evalBody F env (.name "a26") = some (.int fl))
    (ht : evalBodyArgs F env t = some vt) :
    evalBodyArgs F env (p27 t) =
      some (.int c0 :: .int c1 :: .int c2 :: .int c3 :: .int c4 :: .int c5 :: .int c6 :: .int c7 ::
            .int m0 :: .int m1 :: .int m2 :: .int m3 :: .int m4 :: .int m5 :: .int m6 :: .int m7 ::
            .int m8 :: .int m9 :: .int m10 :: .int m11 :: .int m12 :: .int m13 :: .int m14 :: .int m15 ::
            .int t0 :: .int blen :: .int fl :: vt) :=
  eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 (eb_cons h5 (eb_cons h6 (eb_cons h7
  (eb_cons h8 (eb_cons h9 (eb_cons h10 (eb_cons h11 (eb_cons h12 (eb_cons h13 (eb_cons h14 (eb_cons h15
  (eb_cons h16 (eb_cons h17 (eb_cons h18 (eb_cons h19 (eb_cons h20 (eb_cons h21 (eb_cons h22 (eb_cons h23
  (eb_cons h24 (eb_cons h25 (eb_cons h26 ht))))))))))))))))))))))))))

private theorem eb_m16 {F : Oracle} {env : List (String × Val)} {t : SExpr} {vt : List Val}
    {m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat}
    (h8 : evalBody F env (.name "a8") = some (.int m0))
    (h9 : evalBody F env (.name "a9") = some (.int m1))
    (h10 : evalBody F env (.name "a10") = some (.int m2))
    (h11 : evalBody F env (.name "a11") = some (.int m3))
    (h12 : evalBody F env (.name "a12") = some (.int m4))
    (h13 : evalBody F env (.name "a13") = some (.int m5))
    (h14 : evalBody F env (.name "a14") = some (.int m6))
    (h15 : evalBody F env (.name "a15") = some (.int m7))
    (h16 : evalBody F env (.name "a16") = some (.int m8))
    (h17 : evalBody F env (.name "a17") = some (.int m9))
    (h18 : evalBody F env (.name "a18") = some (.int m10))
    (h19 : evalBody F env (.name "a19") = some (.int m11))
    (h20 : evalBody F env (.name "a20") = some (.int m12))
    (h21 : evalBody F env (.name "a21") = some (.int m13))
    (h22 : evalBody F env (.name "a22") = some (.int m14))
    (h23 : evalBody F env (.name "a23") = some (.int m15))
    (ht : evalBodyArgs F env t = some vt) :
    evalBodyArgs F env (m16 t) =
      some (.int m0 :: .int m1 :: .int m2 :: .int m3 :: .int m4 :: .int m5 :: .int m6 :: .int m7 ::
            .int m8 :: .int m9 :: .int m10 :: .int m11 :: .int m12 :: .int m13 :: .int m14 :: .int m15 :: vt) :=
  eb_cons h8 (eb_cons h9 (eb_cons h10 (eb_cons h11 (eb_cons h12 (eb_cons h13 (eb_cons h14 (eb_cons h15
  (eb_cons h16 (eb_cons h17 (eb_cons h18 (eb_cons h19 (eb_cons h20 (eb_cons h21 (eb_cons h22 (eb_cons h23 ht)))))))))))))))

/-! ## Soundness of `f3`, `f2`, `f8..f12` -/

private theorem vc_f3 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f3" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f3" args) val := by
  intro vs val hs env args hargs
  change g_f3 vs = some val at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_some hs
    obtain ⟨o, rfl, h2⟩ := onNat_some h1
    split at h2
    · rename_i hbd
      injection h2 with hval; subst hval
      have hd := sh.find d_f3 (by simp [expectedDefs])
      refine (Value.call (f := "f3") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int o)]
      have hb : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ho : evalBody emptyOracle e (.name "a1") = some (.int o) := rfl
      exact eb_add (eb_add (eb_add (eb_idx hb ho (by omega))
        (eb_mul (eb_num 256) (eb_idx hb (eb_add ho (eb_num 1)) (by omega))))
        (eb_mul (eb_num 65536) (eb_idx hb (eb_add ho (eb_num 2)) (by omega))))
        (eb_mul (eb_num 16777216) (eb_idx hb (eb_add ho (eb_num 3)) (by omega)))
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f3] at hs

private theorem vc_f2 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f2" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f2" args) val := by
  intro vs val hs env args hargs
  change g_f2 vs = some val at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_some hs
    obtain ⟨o, rfl, h2⟩ := onNat_some h1
    split at h2
    · rename_i hbd
      injection h2 with hval; subst hval
      have hd := sh.find d_f2 (by simp [expectedDefs])
      refine (Value.call (f := "f2") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hO : OracleOk ds (only ["f3"]) := only_ok fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f3 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int o)]
      have hb : evalBody (only ["f3"]) e (.name "a0") = some (.bytes b) := rfl
      have ho : evalBody (only ["f3"]) e (.name "a1") = some (.int o) := rfl
      have hc0 := eb_only_call (f := "f3") (g := g_f3) (by decide) (by decide) rfl
        (eb_cons hb (eb_cons ho eb_nil))
        (by simp only [g_f3, onBytes_eq, onNat_eq, show o + 4 ≤ b.length by omega, ↓reduceIte]; rfl)
      have hc1 := eb_only_call (f := "f3") (g := g_f3) (by decide) (by decide) rfl
        (eb_cons hb (eb_cons (eb_add ho (eb_num 4)) eb_nil))
        (by simp only [g_f3, onBytes_eq, onNat_eq, show o + 4 + 4 ≤ b.length by omega, ↓reduceIte]; rfl)
      exact eb_add hc0 (eb_mul (eb_num 4294967296) hc1)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f2] at hs

private theorem vc_f8 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f8" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f8" args) val := by
  intro vs val hs env args hargs
  change g_f8 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f8] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_some hs; injection h1 with hval; subst hval
    have hd := sh.find d_f8 (by simp [expectedDefs])
    refine (Value.call (f := "f8") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hx : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div hx (eb_num 256) (by decide))
      (eb_mul (eb_mod hx (eb_num 256) (by decide)) (eb_num 16777216))
  | [] | _ :: _ :: _ => simp [g_f8] at hs

private theorem vc_f9 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f9" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f9" args) val := by
  intro vs val hs env args hargs
  change g_f9 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f9] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_some hs; injection h1 with hval; subst hval
    have hd := sh.find d_f9 (by simp [expectedDefs])
    refine (Value.call (f := "f9") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hx : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div hx (eb_num 65536) (by decide))
      (eb_mul (eb_mod hx (eb_num 65536) (by decide)) (eb_num 65536))
  | [] | _ :: _ :: _ => simp [g_f9] at hs

private theorem vc_f10 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f10" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f10" args) val := by
  intro vs val hs env args hargs
  change g_f10 vs = some val at hs
  match vs with
  | [v0, v1] =>
    dsimp only [g_f10] at hs
    obtain ⟨a, rfl, h1⟩ := onNat_some hs; obtain ⟨b, rfl, h2⟩ := onNat_some h1
    injection h2 with hval; subst hval
    have hd := sh.find d_f10 (by simp [expectedDefs])
    refine (Value.call (f := "f10") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int a), ("a1", .int b)]
    have ha : evalBody emptyOracle e (.name "a0") = some (.int a) := rfl
    have hb : evalBody emptyOracle e (.name "a1") = some (.int b) := rfl
    exact eb_mod (eb_add ha hb) (eb_num 4294967296) (by decide)
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f10] at hs

private theorem vc_f11 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f11" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f11" args) val := by
  intro vs val hs env args hargs
  change g_f11 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f11] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_some hs; injection h1 with hval; subst hval
    have hd := sh.find d_f11 (by simp [expectedDefs])
    refine (Value.call (f := "f11") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hx : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div hx (eb_num 4096) (by decide))
      (eb_mul (eb_mod hx (eb_num 4096) (by decide)) (eb_num 1048576))
  | [] | _ :: _ :: _ => simp [g_f11] at hs

private theorem vc_f12 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f12" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f12" args) val := by
  intro vs val hs env args hargs
  change g_f12 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f12] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_some hs; injection h1 with hval; subst hval
    have hd := sh.find d_f12 (by simp [expectedDefs])
    refine (Value.call (f := "f12") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hx : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div hx (eb_num 128) (by decide))
      (eb_mul (eb_mod hx (eb_num 128) (by decide)) (eb_num 33554432))
  | [] | _ :: _ :: _ => simp [g_f12] at hs

private theorem vc_f7 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f7" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f7" args) val := by
  intro vs val hs env args hargs
  change g_f7 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3] =>
    dsimp only [g_f7] at hs
    obtain ⟨ab, rfl, h1⟩ := onNat_some hs; obtain ⟨cd, rfl, h2⟩ := onNat_some h1
    obtain ⟨mxy, rfl, h3⟩ := onNat_some h2; obtain ⟨k, rfl, h4⟩ := onNat_some h3
    injection h4 with hval; subst hval
    have hd := sh.find d_f7 (by simp [expectedDefs])
    refine (Value.call (f := "f7") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let A : List String := ["f8", "f9", "f10", "f11", "f12"]
    have hO : OracleOk ds (only A) := only_ok fun f hf => by
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact vc_f8 sh
      · exact vc_f9 sh
      · exact vc_f10 sh
      · exact vc_f11 sh
      · exact vc_f12 sh
    apply evalBody_sound hO
    let e : List (String × Val) := [("a0", .int ab), ("a1", .int cd), ("a2", .int mxy), ("a3", .int k)]
    have hab : evalBody (only A) e (.name "a0") = some (.int ab) := rfl
    have hcd : evalBody (only A) e (.name "a1") = some (.int cd) := rfl
    have hmxy : evalBody (only A) e (.name "a2") = some (.int mxy) := rfl
    have hk : evalBody (only A) e (.name "a3") = some (.int k) := rfl
    have ha0 := eb_mod hab (eb_num 4294967296) (by decide)
    have hb0 := eb_div hab (eb_num 4294967296) (by decide)
    have hc0 := eb_mod hcd (eb_num 4294967296) (by decide)
    have hd0 := eb_div hcd (eb_num 4294967296) (by decide)
    have hmx := eb_mod hmxy (eb_num 4294967296) (by decide)
    have hmy := eb_div hmxy (eb_num 4294967296) (by decide)
    have ha1 := eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
      (eb_cons (eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hb0 eb_nil)) (by simp only [g_f10, onNat_eq]; rfl))
        (eb_cons hmx eb_nil)) (by simp only [g_f10, onNat_eq]; rfl)
    have hd1 := eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
      (eb_cons (eb_xor hd0 ha1) eb_nil) (by simp only [g_f9, onNat_eq]; rfl)
    have hc1 := eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
      (eb_cons hc0 (eb_cons hd1 eb_nil)) (by simp only [g_f10, onNat_eq]; rfl)
    have hb1 := eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
      (eb_cons (eb_xor hb0 hc1) eb_nil) (by simp only [g_f11, onNat_eq]; rfl)
    have ha2 := eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
      (eb_cons (eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
        (eb_cons ha1 (eb_cons hb1 eb_nil)) (by simp only [g_f10, onNat_eq]; rfl))
        (eb_cons hmy eb_nil)) (by simp only [g_f10, onNat_eq]; rfl)
    have hd2 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
      (eb_cons (eb_xor hd1 ha2) eb_nil) (by simp only [g_f8, onNat_eq]; rfl)
    have hc2 := eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
      (eb_cons hc1 (eb_cons hd2 eb_nil)) (by simp only [g_f10, onNat_eq]; rfl)
    have hb2 := eb_only_call (f := "f12") (g := g_f12) (by decide) (by decide) rfl
      (eb_cons (eb_xor hb1 hc2) eb_nil) (by simp only [g_f12, onNat_eq]; rfl)
    unfold gWordP
    exact eb_ite_nat (eb_eq hk (eb_num 0))
      (fun _ => eb_mod ha2 (eb_num 4294967296) (by decide))
      (fun _ => eb_ite_nat (eb_eq hk (eb_num 1))
        (fun _ => eb_mod hb2 (eb_num 4294967296) (by decide))
        (fun _ => eb_ite_nat (eb_eq hk (eb_num 2))
          (fun _ => eb_mod hc2 (eb_num 4294967296) (by decide))
          (fun _ => eb_mod hd2 (eb_num 4294967296) (by decide))))
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f7] at hs

private theorem vc_f16 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f16" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f16" args) val := by
  intro vs val hs env args hargs
  change g_f16 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    dsimp only [g_f16] at hs
    obtain ⟨a0, rfl, h1⟩ := onNat_some hs; obtain ⟨a1, rfl, h2⟩ := onNat_some h1
    obtain ⟨a2, rfl, h3⟩ := onNat_some h2; obtain ⟨a3, rfl, h4⟩ := onNat_some h3
    obtain ⟨i, rfl, h5⟩ := onNat_some h4; injection h5 with hval; subst hval
    have hd := sh.find d_f16 (by simp [expectedDefs])
    refine (Value.call (f := "f16") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int a0), ("a1", .int a1), ("a2", .int a2), ("a3", .int a3), ("a4", .int i)]
    have h0 : evalBody emptyOracle e (.name "a0") = some (.int a0) := rfl
    have h1 : evalBody emptyOracle e (.name "a1") = some (.int a1) := rfl
    have h2 : evalBody emptyOracle e (.name "a2") = some (.int a2) := rfl
    have h3 : evalBody emptyOracle e (.name "a3") = some (.int a3) := rfl
    have hi : evalBody emptyOracle e (.name "a4") = some (.int i) := rfl
    unfold pick4W
    exact eb_ite_nat (eb_lt hi (eb_num 2))
      (fun _ => eb_ite_nat (eb_eq hi (eb_num 0)) (fun _ => h0) (fun _ => h1))
      (fun _ => eb_ite_nat (eb_eq hi (eb_num 2)) (fun _ => h2) (fun _ => h3))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f16] at hs

private theorem vc_f15 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f15" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f15" args) val := by
  intro vs val hs env args hargs
  change g_f15 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    dsimp only [g_f15] at hs
    obtain ⟨c0, rfl, h1⟩ := onNat_some hs; obtain ⟨c1, rfl, h2⟩ := onNat_some h1
    obtain ⟨c2, rfl, h3⟩ := onNat_some h2; obtain ⟨c3, rfl, h4⟩ := onNat_some h3
    obtain ⟨c4, rfl, h5⟩ := onNat_some h4; obtain ⟨c5, rfl, h6⟩ := onNat_some h5
    obtain ⟨c6, rfl, h7⟩ := onNat_some h6; obtain ⟨c7, rfl, h8⟩ := onNat_some h7
    obtain ⟨i, rfl, h9⟩ := onNat_some h8; injection h9 with hval; subst hval
    have hd := sh.find d_f15 (by simp [expectedDefs])
    refine (Value.call (f := "f15") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hO : OracleOk ds (only ["f16"]) := only_ok fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f16 sh
    apply evalBody_sound hO
    let e : List (String × Val) :=
      [("a0", .int c0), ("a1", .int c1), ("a2", .int c2), ("a3", .int c3),
       ("a4", .int c4), ("a5", .int c5), ("a6", .int c6), ("a7", .int c7), ("a8", .int i)]
    have h0 : evalBody (only ["f16"]) e (.name "a0") = some (.int c0) := rfl
    have h1 : evalBody (only ["f16"]) e (.name "a1") = some (.int c1) := rfl
    have h2 : evalBody (only ["f16"]) e (.name "a2") = some (.int c2) := rfl
    have h3 : evalBody (only ["f16"]) e (.name "a3") = some (.int c3) := rfl
    have h4 : evalBody (only ["f16"]) e (.name "a4") = some (.int c4) := rfl
    have h5 : evalBody (only ["f16"]) e (.name "a5") = some (.int c5) := rfl
    have h6 : evalBody (only ["f16"]) e (.name "a6") = some (.int c6) := rfl
    have h7 : evalBody (only ["f16"]) e (.name "a7") = some (.int c7) := rfl
    have hi : evalBody (only ["f16"]) e (.name "a8") = some (.int i) := rfl
    unfold pick8W
    exact eb_ite_nat (eb_lt hi (eb_num 4))
      (fun _ => eb_only_call (f := "f16") (g := g_f16) (by decide) (by decide) rfl
        (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons hi eb_nil)))))
        (by simp only [g_f16, onNat_eq]))
      (fun hge => eb_only_call (f := "f16") (g := g_f16) (by decide) (by decide) rfl
        (eb_cons h4 (eb_cons h5 (eb_cons h6 (eb_cons h7 (eb_cons (eb_sub hi (eb_num 4) (by omega)) eb_nil)))))
        (by simp only [g_f16, onNat_eq]))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f15] at hs

private theorem vc_f14 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f14" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f14" args) val := by
  intro vs val hs env args hargs
  change g_f14 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] =>
    dsimp only [g_f14] at hs
    obtain ⟨m0, rfl, h1⟩ := onNat_some hs; obtain ⟨m1, rfl, h2⟩ := onNat_some h1
    obtain ⟨m2, rfl, h3⟩ := onNat_some h2; obtain ⟨m3, rfl, h4⟩ := onNat_some h3
    obtain ⟨m4, rfl, h5⟩ := onNat_some h4; obtain ⟨m5, rfl, h6⟩ := onNat_some h5
    obtain ⟨m6, rfl, h7⟩ := onNat_some h6; obtain ⟨m7, rfl, h8⟩ := onNat_some h7
    obtain ⟨m8, rfl, h9⟩ := onNat_some h8; obtain ⟨m9, rfl, h10⟩ := onNat_some h9
    obtain ⟨m10, rfl, h11⟩ := onNat_some h10; obtain ⟨m11, rfl, h12⟩ := onNat_some h11
    obtain ⟨m12, rfl, h13⟩ := onNat_some h12; obtain ⟨m13, rfl, h14⟩ := onNat_some h13
    obtain ⟨m14, rfl, h15⟩ := onNat_some h14; obtain ⟨m15, rfl, h16⟩ := onNat_some h15
    obtain ⟨i, rfl, h17⟩ := onNat_some h16; injection h17 with hval; subst hval
    have hd := sh.find d_f14 (by simp [expectedDefs])
    refine (Value.call (f := "f14") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hO : OracleOk ds (only ["f15"]) := only_ok fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f15 sh
    apply evalBody_sound hO
    let e : List (String × Val) :=
      [("a0", .int m0), ("a1", .int m1), ("a2", .int m2), ("a3", .int m3),
       ("a4", .int m4), ("a5", .int m5), ("a6", .int m6), ("a7", .int m7),
       ("a8", .int m8), ("a9", .int m9), ("a10", .int m10), ("a11", .int m11),
       ("a12", .int m12), ("a13", .int m13), ("a14", .int m14), ("a15", .int m15), ("a16", .int i)]
    have h0 : evalBody (only ["f15"]) e (.name "a0") = some (.int m0) := rfl
    have h1 : evalBody (only ["f15"]) e (.name "a1") = some (.int m1) := rfl
    have h2 : evalBody (only ["f15"]) e (.name "a2") = some (.int m2) := rfl
    have h3 : evalBody (only ["f15"]) e (.name "a3") = some (.int m3) := rfl
    have h4 : evalBody (only ["f15"]) e (.name "a4") = some (.int m4) := rfl
    have h5 : evalBody (only ["f15"]) e (.name "a5") = some (.int m5) := rfl
    have h6 : evalBody (only ["f15"]) e (.name "a6") = some (.int m6) := rfl
    have h7 : evalBody (only ["f15"]) e (.name "a7") = some (.int m7) := rfl
    have h8 : evalBody (only ["f15"]) e (.name "a8") = some (.int m8) := rfl
    have h9 : evalBody (only ["f15"]) e (.name "a9") = some (.int m9) := rfl
    have h10 : evalBody (only ["f15"]) e (.name "a10") = some (.int m10) := rfl
    have h11 : evalBody (only ["f15"]) e (.name "a11") = some (.int m11) := rfl
    have h12 : evalBody (only ["f15"]) e (.name "a12") = some (.int m12) := rfl
    have h13 : evalBody (only ["f15"]) e (.name "a13") = some (.int m13) := rfl
    have h14 : evalBody (only ["f15"]) e (.name "a14") = some (.int m14) := rfl
    have h15 : evalBody (only ["f15"]) e (.name "a15") = some (.int m15) := rfl
    have hi : evalBody (only ["f15"]) e (.name "a16") = some (.int i) := rfl
    unfold pick16W
    exact eb_ite_nat (eb_lt hi (eb_num 8))
      (fun _ => eb_only_call (f := "f15") (g := g_f15) (by decide) (by decide) rfl
        (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 (eb_cons h5 (eb_cons h6 (eb_cons h7 (eb_cons hi eb_nil)))))))))
        (by simp only [g_f15, onNat_eq]))
      (fun hge => eb_only_call (f := "f15") (g := g_f15) (by decide) (by decide) rfl
        (eb_cons h8 (eb_cons h9 (eb_cons h10 (eb_cons h11 (eb_cons h12 (eb_cons h13 (eb_cons h14 (eb_cons h15
          (eb_cons (eb_sub hi (eb_num 8) (by omega)) eb_nil)))))))))
        (by simp only [g_f15, onNat_eq]))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f14] at hs

private theorem permIdx_tree (i : Nat) :
    (if i < 8 then
      if i < 4 then
        if i < 2 then if i = 0 then 2 else 6 else if i = 2 then 3 else 10
      else
        if i < 6 then if i = 4 then 7 else 0 else if i = 6 then 4 else 13
    else
      if i < 12 then
        if i < 10 then if i = 8 then 1 else 11 else if i = 10 then 12 else 5
      else
        if i < 14 then if i = 12 then 9 else 14 else if i = 14 then 15 else 8) = permIdx i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
  | n + 15 =>
    simp only [permIdx, show ¬(n + 15 < 8) by omega, show ¬(n + 15 < 12) by omega,
      show ¬(n + 15 < 14) by omega, show ¬(n + 15 = 14) by omega, ↓reduceIte]
    simp [show ¬(n + 15 = 1) by omega, show ¬(n + 15 = 2) by omega,
      show ¬(n + 15 = 3) by omega, show ¬(n + 15 = 4) by omega, show ¬(n + 15 = 5) by omega,
      show ¬(n + 15 = 6) by omega, show ¬(n + 15 = 7) by omega, show ¬(n + 15 = 8) by omega,
      show ¬(n + 15 = 9) by omega, show ¬(n + 15 = 10) by omega, show ¬(n + 15 = 11) by omega,
      show ¬(n + 15 = 12) by omega, show ¬(n + 15 = 13) by omega]

private theorem vc_f18 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f18" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f18" args) val := by
  intro vs val hs env args hargs
  change g_f18 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f18] at hs
    obtain ⟨i, rfl, h1⟩ := onNat_some hs; injection h1 with hval; subst hval
    have hd := sh.find d_f18 (by simp [expectedDefs])
    refine (Value.call (f := "f18") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hi : evalBody emptyOracle [("a0", .int i)] (.name "a0") = some (.int i) := rfl
    rw [← permIdx_tree i]
    exact eb_ite_nat (eb_lt hi (eb_num 8))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 4))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 2))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 0)) (fun _ => eb_num 2) (fun _ => eb_num 6))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 2)) (fun _ => eb_num 3) (fun _ => eb_num 10)))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 6))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 4)) (fun _ => eb_num 7) (fun _ => eb_num 0))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 6)) (fun _ => eb_num 4) (fun _ => eb_num 13))))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 12))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 10))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 8)) (fun _ => eb_num 1) (fun _ => eb_num 11))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 10)) (fun _ => eb_num 12) (fun _ => eb_num 5)))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 14))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 12)) (fun _ => eb_num 9) (fun _ => eb_num 14))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 14)) (fun _ => eb_num 15) (fun _ => eb_num 8))))
  | [] | _ :: _ :: _ => simp [g_f18] at hs

private theorem vc_f17_ind {ds : List Def} (sh : Shape ds) :
    ∀ (r i : Nat) env args, Values ds env args [.int r, .int i] →
      Value ds env (.call "f17" args) (.int (msgIdx r i))
  | 0, i, env, args, hargs => by
    have hd := sh.find d_f17 (by simp [expectedDefs])
    refine (Value.call (f := "f17") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int 0), ("a1", .int i)]
    have hr : evalBody emptyOracle e (.name "a0") = some (.int 0) := rfl
    have hi : evalBody emptyOracle e (.name "a1") = some (.int i) := rfl
    exact eb_ite_nat_true (eb_eq hr (eb_num 0)) rfl hi
  | r + 1, i, env, args, hargs => by
    have hd := sh.find d_f17 (by simp [expectedDefs])
    refine (Value.call (f := "f17") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let g17 : List Val → Option Val := fun
      | [v0, v1] => onNat v0 fun r' => onNat v1 fun i' =>
          if r' = r then some (.int (msgIdx r i')) else none
      | _ => none
    have hO : OracleOk ds (ext (only ["f18"]) "f17" g17) := by
      refine ext_ok (only_ok fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f18 sh) ?_
      intro vs val hg env' args' ha'
      dsimp only [g17] at hg
      split at hg
      · obtain ⟨r', rfl, h1⟩ := onNat_some hg; obtain ⟨i', rfl, h2⟩ := onNat_some h1
        split at h2
        · rename_i hr'; subst r'; injection h2 with hv; subst hv
          exact vc_f17_ind sh r i' env' args' ha'
        · simp at h2
      · simp at hg
    apply evalBody_sound hO
    let F := ext (only ["f18"]) "f17" g17
    let e : List (String × Val) := [("a0", .int ((r + 1 : Nat) : Int)), ("a1", .int i)]
    have hr : evalBody F e (.name "a0") = some (.int ((r + 1 : Nat) : Int)) := rfl
    have hi : evalBody F e (.name "a1") = some (.int i) := rfl
    have h18 := eb_ext_only_call (allowed := ["f18"]) (name := "f17") (gself := g17)
      (f := "f18") (g := g_f18) (by decide) (by decide) (by decide) rfl
      (eb_cons hi eb_nil) (by simp only [g_f18, onNat_eq]; rfl)
    refine eb_ite_nat_false (eb_eq hr (eb_num 0)) (by omega) ?_
    refine eb_ext_call (by decide) (eb_cons (eb_sub hr (eb_num 1) (by omega)) (eb_cons h18 eb_nil)) ?_
    simp only [g17, onNat_eq, show r + 1 - 1 = r by omega, ↓reduceIte, msgIdx]

private theorem vc_f17 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f17" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f17" args) val := by
  intro vs val hs env args hargs
  change g_f17 vs = some val at hs
  match vs with
  | [v0, v1] =>
    dsimp only [g_f17] at hs
    obtain ⟨r, rfl, h1⟩ := onNat_some hs; obtain ⟨i, rfl, h2⟩ := onNat_some h1
    injection h2 with hval; subst hval
    exact vc_f17_ind sh r i env args hargs
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f17] at hs

private theorem vc_f13 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f13" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f13" args) val := by
  intro vs val hs env args hargs
  change g_f13 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] =>
    dsimp only [g_f13] at hs
    obtain ⟨m0, rfl, h1⟩ := onNat_some hs; obtain ⟨m1, rfl, h2⟩ := onNat_some h1
    obtain ⟨m2, rfl, h3⟩ := onNat_some h2; obtain ⟨m3, rfl, h4⟩ := onNat_some h3
    obtain ⟨m4, rfl, h5⟩ := onNat_some h4; obtain ⟨m5, rfl, h6⟩ := onNat_some h5
    obtain ⟨m6, rfl, h7⟩ := onNat_some h6; obtain ⟨m7, rfl, h8⟩ := onNat_some h7
    obtain ⟨m8, rfl, h9⟩ := onNat_some h8; obtain ⟨m9, rfl, h10⟩ := onNat_some h9
    obtain ⟨m10, rfl, h11⟩ := onNat_some h10; obtain ⟨m11, rfl, h12⟩ := onNat_some h11
    obtain ⟨m12, rfl, h13⟩ := onNat_some h12; obtain ⟨m13, rfl, h14⟩ := onNat_some h13
    obtain ⟨m14, rfl, h15⟩ := onNat_some h14; obtain ⟨m15, rfl, h16⟩ := onNat_some h15
    obtain ⟨r, rfl, h17⟩ := onNat_some h16; obtain ⟨p, rfl, h18⟩ := onNat_some h17
    injection h18 with hval; subst hval
    have hd := sh.find d_f13 (by simp [expectedDefs])
    refine (Value.call (f := "f13") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let A : List String := ["f14", "f17"]
    have hO : OracleOk ds (only A) := only_ok fun f hf => by
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact vc_f14 sh
      · exact vc_f17 sh
    apply evalBody_sound hO
    let e : List (String × Val) :=
      [("a0", .int m0), ("a1", .int m1), ("a2", .int m2), ("a3", .int m3),
       ("a4", .int m4), ("a5", .int m5), ("a6", .int m6), ("a7", .int m7),
       ("a8", .int m8), ("a9", .int m9), ("a10", .int m10), ("a11", .int m11),
       ("a12", .int m12), ("a13", .int m13), ("a14", .int m14), ("a15", .int m15),
       ("a16", .int r), ("a17", .int p)]
    have h0 : evalBody (only A) e (.name "a0") = some (.int m0) := rfl
    have h1 : evalBody (only A) e (.name "a1") = some (.int m1) := rfl
    have h2 : evalBody (only A) e (.name "a2") = some (.int m2) := rfl
    have h3 : evalBody (only A) e (.name "a3") = some (.int m3) := rfl
    have h4 : evalBody (only A) e (.name "a4") = some (.int m4) := rfl
    have h5 : evalBody (only A) e (.name "a5") = some (.int m5) := rfl
    have h6 : evalBody (only A) e (.name "a6") = some (.int m6) := rfl
    have h7 : evalBody (only A) e (.name "a7") = some (.int m7) := rfl
    have h8 : evalBody (only A) e (.name "a8") = some (.int m8) := rfl
    have h9 : evalBody (only A) e (.name "a9") = some (.int m9) := rfl
    have h10 : evalBody (only A) e (.name "a10") = some (.int m10) := rfl
    have h11 : evalBody (only A) e (.name "a11") = some (.int m11) := rfl
    have h12 : evalBody (only A) e (.name "a12") = some (.int m12) := rfl
    have h13 : evalBody (only A) e (.name "a13") = some (.int m13) := rfl
    have h14 : evalBody (only A) e (.name "a14") = some (.int m14) := rfl
    have h15 : evalBody (only A) e (.name "a15") = some (.int m15) := rfl
    have hr : evalBody (only A) e (.name "a16") = some (.int r) := rfl
    have hp : evalBody (only A) e (.name "a17") = some (.int p) := rfl
    have hi0 := eb_only_call (f := "f17") (g := g_f17) (by decide) (by decide) rfl
      (eb_cons hr (eb_cons (eb_mul (eb_num 2) hp) eb_nil)) (by simp only [g_f17, onNat_eq]; rfl)
    have hi1 := eb_only_call (f := "f17") (g := g_f17) (by decide) (by decide) rfl
      (eb_cons hr (eb_cons (eb_add (eb_mul (eb_num 2) hp) (eb_num 1)) eb_nil)) (by simp only [g_f17, onNat_eq]; rfl)
    have hp0 := eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
      (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 (eb_cons h5 (eb_cons h6 (eb_cons h7
      (eb_cons h8 (eb_cons h9 (eb_cons h10 (eb_cons h11 (eb_cons h12 (eb_cons h13 (eb_cons h14 (eb_cons h15
      (eb_cons hi0 eb_nil))))))))))))))))) (by simp only [g_f14, onNat_eq]; rfl)
    have hp1 := eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
      (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 (eb_cons h5 (eb_cons h6 (eb_cons h7
      (eb_cons h8 (eb_cons h9 (eb_cons h10 (eb_cons h11 (eb_cons h12 (eb_cons h13 (eb_cons h14 (eb_cons h15
      (eb_cons hi1 eb_nil))))))))))))))))) (by simp only [g_f14, onNat_eq]; rfl)
    exact eb_add hp0 (eb_mul (eb_num 4294967296) hp1)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f13] at hs

private def valInts? : List Val → Option (List Int)
  | [] => some []
  | .int n :: xs => (valInts? xs).map (n :: ·)
  | _ => none

private theorem valInts?_eq_some : ∀ {vs : List Val} {ns : List Int},
    valInts? vs = some ns → vs = ns.map Val.int
  | [], [], _ => rfl
  | .int n :: xs, ns, h => by
    simp only [valInts?] at h
    cases hxs : valInts? xs with
    | none => rw [hxs] at h; simp at h
    | some ys =>
      rw [hxs] at h; simp at h; subst h
      simp [valInts?_eq_some hxs]
  | [], _ :: _, h => by simp [valInts?] at h
  | .word _ :: _, _, h | .counter _ :: _, _, h | .bool _ :: _, _, h
  | .list _ :: _, _, h | .record _ :: _, _, h => by simp [valInts?] at h

private theorem valInts?_map_int : ∀ (ns : List Int), valInts? (ns.map Val.int) = some ns
  | [] => rfl
  | n :: ns => by simp [valInts?, valInts?_map_int ns]

private theorem vc_f6_ind {ds : List Def} (sh : Shape ds)
    (c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl : Nat) :
    ∀ (r i : Nat), i < 16 → ∀ env args,
      Values ds env args
        [.int c0, .int c1, .int c2, .int c3, .int c4, .int c5, .int c6, .int c7,
         .int m0, .int m1, .int m2, .int m3, .int m4, .int m5, .int m6, .int m7,
         .int m8, .int m9, .int m10, .int m11, .int m12, .int m13, .int m14, .int m15,
         .int t, .int blen, .int fl, .int r, .int i] →
      Value ds env (.call "f6" args)
        (.int (roundRaw c0 c1 c2 c3 c4 c5 c6 c7
          m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r i))
  | 0, i, hi16, env, args, hargs => by
    have hd := sh.find d_f6 (by simp [expectedDefs])
    refine (Value.call (f := "f6") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) :=
      [("a0", .int c0), ("a1", .int c1), ("a2", .int c2), ("a3", .int c3),
       ("a4", .int c4), ("a5", .int c5), ("a6", .int c6), ("a7", .int c7),
       ("a8", .int m0), ("a9", .int m1), ("a10", .int m2), ("a11", .int m3),
       ("a12", .int m4), ("a13", .int m5), ("a14", .int m6), ("a15", .int m7),
       ("a16", .int m8), ("a17", .int m9), ("a18", .int m10), ("a19", .int m11),
       ("a20", .int m12), ("a21", .int m13), ("a22", .int m14), ("a23", .int m15),
       ("a24", .int t), ("a25", .int blen), ("a26", .int fl), ("a27", .int 0), ("a28", .int i)]
    have h0 : evalBody emptyOracle e (.name "a0") = some (.int c0) := rfl
    have h1 : evalBody emptyOracle e (.name "a1") = some (.int c1) := rfl
    have h2 : evalBody emptyOracle e (.name "a2") = some (.int c2) := rfl
    have h3 : evalBody emptyOracle e (.name "a3") = some (.int c3) := rfl
    have h4 : evalBody emptyOracle e (.name "a4") = some (.int c4) := rfl
    have h5 : evalBody emptyOracle e (.name "a5") = some (.int c5) := rfl
    have h6 : evalBody emptyOracle e (.name "a6") = some (.int c6) := rfl
    have h7 : evalBody emptyOracle e (.name "a7") = some (.int c7) := rfl
    have ht : evalBody emptyOracle e (.name "a24") = some (.int t) := rfl
    have hbl : evalBody emptyOracle e (.name "a25") = some (.int blen) := rfl
    have hfl : evalBody emptyOracle e (.name "a26") = some (.int fl) := rfl
    have hr : evalBody emptyOracle e (.name "a27") = some (.int 0) := rfl
    have hi : evalBody emptyOracle e (.name "a28") = some (.int i) := rfl
    unfold roundRaw
    refine eb_ite_nat_true (eb_eq hr (eb_num 0)) rfl ?_
    exact eb_ite_nat (eb_lt hi (eb_num 8))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 4))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 2))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 0)) (fun _ => h0) (fun _ => h1))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 2)) (fun _ => h2) (fun _ => h3)))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 6))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 4)) (fun _ => h4) (fun _ => h5))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 6)) (fun _ => h6) (fun _ => h7))))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 12))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 10))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 8)) (fun _ => eb_num 1779033703) (fun _ => eb_num 3144134277))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 10)) (fun _ => eb_num 1013904242) (fun _ => eb_num 2773480762)))
        (fun _ => eb_ite_nat (eb_lt hi (eb_num 14))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 12))
            (fun _ => eb_mod ht (eb_num 4294967296) (by decide))
            (fun _ => eb_div ht (eb_num 4294967296) (by decide)))
          (fun _ => eb_ite_nat (eb_eq hi (eb_num 14)) (fun _ => hbl) (fun _ => hfl))))
  | r + 1, i, hi16, env, args, hargs => by
    have hd := sh.find d_f6 (by simp [expectedDefs])
    refine (Value.call (f := "f6") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let pfxInts : List Int :=
      [c0, c1, c2, c3, c4, c5, c6, c7,
       m0, m1, m2, m3, m4, m5, m6, m7,
       m8, m9, m10, m11, m12, m13, m14, m15, t, blen, fl, r]
    let pfx : List Val := pfxInts.map Val.int
    let g6 : List Val → Option Val := fun vs =>
      match vs.reverse with
      | .int i' :: revRest =>
        if valInts? revRest.reverse = some pfxInts ∧ 0 ≤ i' ∧ i'.toNat < 16 then
          some (.int (roundRaw c0 c1 c2 c3 c4 c5 c6 c7
            m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r i'.toNat))
        else none
      | _ => none
    have hO : OracleOk ds (ext (only ["f7", "f13"]) "f6" g6) := by
      refine ext_ok (only_ok fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f7 sh
        · exact vc_f13 sh) ?_
      intro vs val hg env' args' ha'
      dsimp only [g6] at hg
      cases hrev : vs.reverse with
      | nil => rw [hrev] at hg; simp at hg
      | cons last revRest =>
        rw [hrev] at hg
        cases last with
        | int i' =>
          dsimp only at hg
          split at hg
          · rename_i hc
            injection hg with hv; subst hv
            have hvs : vs = pfx ++ [.int (i'.toNat : Int)] := by
              have h1 : vs = (vs.reverse).reverse := (List.reverse_reverse vs).symm
              rw [h1, hrev, List.reverse_cons, valInts?_eq_some hc.1, Int.toNat_of_nonneg hc.2.1]
            rw [hvs] at ha'
            exact vc_f6_ind sh c0 c1 c2 c3 c4 c5 c6 c7
              m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r i'.toNat hc.2.2 env' args' ha'
          · simp at hg
        | _ => simp at hg
    apply evalBody_sound hO
    let F := ext (only ["f7", "f13"]) "f6" g6
    let e : List (String × Val) :=
      [("a0", .int c0), ("a1", .int c1), ("a2", .int c2), ("a3", .int c3),
       ("a4", .int c4), ("a5", .int c5), ("a6", .int c6), ("a7", .int c7),
       ("a8", .int m0), ("a9", .int m1), ("a10", .int m2), ("a11", .int m3),
       ("a12", .int m4), ("a13", .int m5), ("a14", .int m6), ("a15", .int m7),
       ("a16", .int m8), ("a17", .int m9), ("a18", .int m10), ("a19", .int m11),
       ("a20", .int m12), ("a21", .int m13), ("a22", .int m14), ("a23", .int m15),
       ("a24", .int t), ("a25", .int blen), ("a26", .int fl),
       ("a27", .int ((r + 1 : Nat) : Int)), ("a28", .int i)]
    have hr : evalBody F e (.name "a27") = some (.int ((r + 1 : Nat) : Int)) := rfl
    have hi : evalBody F e (.name "a28") = some (.int i) := rfl
    have hrm1 := eb_sub hr (eb_num 1) (by omega)
    have hrow := eb_div hi (eb_num 4) (by decide)
    have hcol := eb_mod hi (eb_num 4) (by decide)
    have hdg := eb_mod (eb_sub (eb_add hcol (eb_num 4)) hrow (by omega)) (eb_num 4) (by decide)
    have hdglt : (i % 4 + 4 - i / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hg6_app : ∀ (idx : Nat), idx < 16 →
        g6 (pfx ++ [.int idx]) = some (.int (roundRaw c0 c1 c2 c3 c4 c5 c6 c7
          m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r idx)) := by
      intro idx hlt
      simp only [g6, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.reverse_reverse, pfx, valInts?_map_int,
        Int.natCast_nonneg, Int.toNat_natCast, hlt, and_self, ↓reduceIte]
    have call6 : ∀ {ex : SExpr} {idx : Nat},
        evalBody F e ex = some (.int idx) → idx < 16 →
        evalBody F e (.call "f6" (p27 (.cons (.bin "-" (.name "a27") (.num 1)) (.cons ex .nil)))) =
          some (.int (roundRaw c0 c1 c2 c3 c4 c5 c6 c7
            m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r idx)) := by
      intro ex idx hex hlt
      refine eb_ext_call (by decide) (eb_p27 rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (eb_cons hrm1 (eb_cons hex eb_nil))) ?_
      rw [show r + 1 - 1 = r by omega]
      exact hg6_app idx hlt
    have call13 : ∀ {ex : SExpr} {p : Nat},
        evalBody F e ex = some (.int p) →
        evalBody F e (.call "f13" (m16 (.cons (.bin "-" (.name "a27") (.num 1)) (.cons ex .nil)))) =
          some (.int (mxyRaw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 r p)) := by
      intro ex p hex
      refine eb_ext_only_call (allowed := ["f7", "f13"]) (name := "f6") (gself := g6)
        (f := "f13") (g := g_f13) (by decide) (by decide) (by decide) rfl
        (eb_m16 rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl (eb_cons hrm1 (eb_cons hex eb_nil))) ?_
      simp only [g_f13, onNat_eq, show r + 1 - 1 = r by omega]
    have call7 : ∀ {ea eb em ek : SExpr} {va vb vm vk : Nat},
        evalBody F e ea = some (.int va) → evalBody F e eb = some (.int vb) →
        evalBody F e em = some (.int vm) → evalBody F e ek = some (.int vk) →
        evalBody F e (.call "f7" (.cons ea (.cons eb (.cons em (.cons ek .nil))))) =
          some (.int (gWordP va vb vm vk)) := by
      intro ea eb em ek va vb vm vk hea heb hem hek
      refine eb_ext_only_call (allowed := ["f7", "f13"]) (name := "f6") (gself := g6)
        (f := "f7") (g := g_f7) (by decide) (by decide) (by decide) rfl
        (eb_cons hea (eb_cons heb (eb_cons hem (eb_cons hek eb_nil)))) ?_
      simp only [g_f7, onNat_eq]
    have hx1 := eb_mod (eb_add hdg (eb_num 1)) (eb_num 4) (by decide)
    have hx2 := eb_mod (eb_add hdg (eb_num 2)) (eb_num 4) (by decide)
    have hx3 := eb_mod (eb_add hdg (eb_num 3)) (eb_num 4) (by decide)
    have h1lt : ((i % 4 + 4 - i / 4) % 4 + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h2lt : ((i % 4 + 4 - i / 4) % 4 + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h3lt : ((i % 4 + 4 - i / 4) % 4 + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
    have ha := call7
      (eb_add (call6 hdg (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hdg (eb_num 4)) (by omega))))
      (eb_add (call6 (eb_add hdg (eb_num 8)) (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hdg (eb_num 12)) (by omega))))
      (call13 hdg) (eb_num 0)
    have hb := call7
      (eb_add (call6 hx1 (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hx1 (eb_num 4)) (by omega))))
      (eb_add (call6 (eb_add hx1 (eb_num 8)) (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hx1 (eb_num 12)) (by omega))))
      (call13 hx1) (eb_num 1)
    have hc := call7
      (eb_add (call6 hx2 (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hx2 (eb_num 4)) (by omega))))
      (eb_add (call6 (eb_add hx2 (eb_num 8)) (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hx2 (eb_num 12)) (by omega))))
      (call13 hx2) (eb_num 2)
    have hd' := call7
      (eb_add (call6 hx3 (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hx3 (eb_num 4)) (by omega))))
      (eb_add (call6 (eb_add hx3 (eb_num 8)) (by omega)) (eb_mul (eb_num 4294967296) (call6 (eb_add hx3 (eb_num 12)) (by omega))))
      (call13 hx3) (eb_num 3)
    unfold roundRaw
    refine eb_ite_nat_false (eb_eq hr (eb_num 0)) (by omega) ?_
    exact call7 (eb_add ha (eb_mul (eb_num 4294967296) hb))
      (eb_add hc (eb_mul (eb_num 4294967296) hd'))
      (call13 (eb_add (eb_num 4) hdg)) hrow

private theorem vc_f6 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f6" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f6" args) val := by
  intro vs val hs env args hargs
  change g_f6 vs = some val at hs
  unfold g_f6 at hs
  split at hs
  · obtain ⟨c0, rfl, h1⟩ := onNat_some hs; obtain ⟨c1, rfl, h2⟩ := onNat_some h1
    obtain ⟨c2, rfl, h3⟩ := onNat_some h2; obtain ⟨c3, rfl, h4⟩ := onNat_some h3
    obtain ⟨c4, rfl, h5⟩ := onNat_some h4; obtain ⟨c5, rfl, h6⟩ := onNat_some h5
    obtain ⟨c6, rfl, h7⟩ := onNat_some h6; obtain ⟨c7, rfl, h8⟩ := onNat_some h7
    obtain ⟨m0, rfl, h9⟩ := onNat_some h8; obtain ⟨m1, rfl, h10⟩ := onNat_some h9
    obtain ⟨m2, rfl, h11⟩ := onNat_some h10; obtain ⟨m3, rfl, h12⟩ := onNat_some h11
    obtain ⟨m4, rfl, h13⟩ := onNat_some h12; obtain ⟨m5, rfl, h14⟩ := onNat_some h13
    obtain ⟨m6, rfl, h15⟩ := onNat_some h14; obtain ⟨m7, rfl, h16⟩ := onNat_some h15
    obtain ⟨m8, rfl, h17⟩ := onNat_some h16; obtain ⟨m9, rfl, h18⟩ := onNat_some h17
    obtain ⟨m10, rfl, h19⟩ := onNat_some h18; obtain ⟨m11, rfl, h20⟩ := onNat_some h19
    obtain ⟨m12, rfl, h21⟩ := onNat_some h20; obtain ⟨m13, rfl, h22⟩ := onNat_some h21
    obtain ⟨m14, rfl, h23⟩ := onNat_some h22; obtain ⟨m15, rfl, h24⟩ := onNat_some h23
    obtain ⟨t, rfl, h25⟩ := onNat_some h24; obtain ⟨blen, rfl, h26⟩ := onNat_some h25
    obtain ⟨fl, rfl, h27⟩ := onNat_some h26; obtain ⟨r, rfl, h28⟩ := onNat_some h27
    obtain ⟨i, rfl, h29⟩ := onNat_some h28
    split at h29
    · rename_i hi16
      injection h29 with hv; subst hv
      exact vc_f6_ind sh c0 c1 c2 c3 c4 c5 c6 c7
        m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t blen fl r i hi16 env args hargs
    · simp at h29
  · simp at hs

private theorem vc_f5 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f5" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f5" args) val := by
  intro vs val hs env args hargs
  change g_f5 vs = some val at hs
  unfold g_f5 at hs
  split at hs
  · obtain ⟨c0, rfl, h1⟩ := onNat_some hs; obtain ⟨c1, rfl, h2⟩ := onNat_some h1
    obtain ⟨c2, rfl, h3⟩ := onNat_some h2; obtain ⟨c3, rfl, h4⟩ := onNat_some h3
    obtain ⟨c4, rfl, h5⟩ := onNat_some h4; obtain ⟨c5, rfl, h6⟩ := onNat_some h5
    obtain ⟨c6, rfl, h7⟩ := onNat_some h6; obtain ⟨c7, rfl, h8⟩ := onNat_some h7
    obtain ⟨m0, rfl, h9⟩ := onNat_some h8; obtain ⟨m1, rfl, h10⟩ := onNat_some h9
    obtain ⟨m2, rfl, h11⟩ := onNat_some h10; obtain ⟨m3, rfl, h12⟩ := onNat_some h11
    obtain ⟨m4, rfl, h13⟩ := onNat_some h12; obtain ⟨m5, rfl, h14⟩ := onNat_some h13
    obtain ⟨m6, rfl, h15⟩ := onNat_some h14; obtain ⟨m7, rfl, h16⟩ := onNat_some h15
    obtain ⟨m8, rfl, h17⟩ := onNat_some h16; obtain ⟨m9, rfl, h18⟩ := onNat_some h17
    obtain ⟨m10, rfl, h19⟩ := onNat_some h18; obtain ⟨m11, rfl, h20⟩ := onNat_some h19
    obtain ⟨m12, rfl, h21⟩ := onNat_some h20; obtain ⟨m13, rfl, h22⟩ := onNat_some h21
    obtain ⟨m14, rfl, h23⟩ := onNat_some h22; obtain ⟨m15, rfl, h24⟩ := onNat_some h23
    obtain ⟨t, rfl, h25⟩ := onNat_some h24; obtain ⟨blen, rfl, h26⟩ := onNat_some h25
    obtain ⟨fl, rfl, h27⟩ := onNat_some h26; obtain ⟨i, rfl, h28⟩ := onNat_some h27
    split at h28
    · rename_i hi8
      injection h28 with hv; subst hv
      have hd := sh.find d_f5 (by simp [expectedDefs])
      refine (Value.call (f := "f5") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hO : OracleOk ds (only ["f6"]) := only_ok fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f6 sh
      apply evalBody_sound hO
      let e : List (String × Val) :=
        [("a0", .int c0), ("a1", .int c1), ("a2", .int c2), ("a3", .int c3),
         ("a4", .int c4), ("a5", .int c5), ("a6", .int c6), ("a7", .int c7),
         ("a8", .int m0), ("a9", .int m1), ("a10", .int m2), ("a11", .int m3),
         ("a12", .int m4), ("a13", .int m5), ("a14", .int m6), ("a15", .int m7),
         ("a16", .int m8), ("a17", .int m9), ("a18", .int m10), ("a19", .int m11),
         ("a20", .int m12), ("a21", .int m13), ("a22", .int m14), ("a23", .int m15),
         ("a24", .int t), ("a25", .int blen), ("a26", .int fl), ("a27", .int i)]
      have hi : evalBody (only ["f6"]) e (.name "a27") = some (.int i) := rfl
      have hL := eb_only_call (f := "f6") (g := g_f6) (by decide) (by decide) rfl
        (eb_p27 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (eb_cons (eb_num 7) (eb_cons hi eb_nil)))
        (by simp only [g_f6, onNat_eq, show i < 16 by omega, ↓reduceIte]; rfl)
      have hR := eb_only_call (f := "f6") (g := g_f6) (by decide) (by decide) rfl
        (eb_p27 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (eb_cons (eb_num 7) (eb_cons (eb_add hi (eb_num 8)) eb_nil)))
        (by simp only [g_f6, onNat_eq, show i + 8 < 16 by omega, ↓reduceIte]; rfl)
      exact eb_xor hL hR
    · simp at h28
  · simp at hs

/-! ## Soundness of `f19..f29`, `f4`, `f1`, and `f0_gives` -/

private theorem ivWord_tree (i : Nat) :
    (if i < 4 then
      if i < 2 then if i = 0 then 1779033703 else 3144134277
      else if i = 2 then 1013904242 else 2773480762
    else
      if i < 6 then if i = 4 then 1359893119 else 2600822924
      else if i = 6 then 528734635 else 1541459225) = ivWord i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | n + 7 =>
    simp only [ivWord, show ¬(n + 7 < 4) by omega, show ¬(n + 7 < 6) by omega,
      show ¬(n + 7 = 6) by omega, ↓reduceIte]
    simp [show ¬(n + 7 = 1) by omega, show ¬(n + 7 = 2) by omega,
      show ¬(n + 7 = 3) by omega, show ¬(n + 7 = 4) by omega, show ¬(n + 7 = 5) by omega]

private theorem vc_f19 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f19" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f19" args) val := by
  intro vs val hs env args hargs
  change g_f19 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f19] at hs
    obtain ⟨i, rfl, h1⟩ := onNat_some hs; injection h1 with hv; subst hv
    have hd := sh.find d_f19 (by simp [expectedDefs])
    refine (Value.call (f := "f19") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hi : evalBody emptyOracle [("a0", .int i)] (.name "a0") = some (.int i) := rfl
    rw [← ivWord_tree i]
    exact eb_ite_nat (eb_lt hi (eb_num 4))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 2))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 0)) (fun _ => eb_num 1779033703) (fun _ => eb_num 3144134277))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 2)) (fun _ => eb_num 1013904242) (fun _ => eb_num 2773480762)))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 6))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 4)) (fun _ => eb_num 1359893119) (fun _ => eb_num 2600822924))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 6)) (fun _ => eb_num 528734635) (fun _ => eb_num 1541459225)))
  | [] | _ :: _ :: _ => simp [g_f19] at hs

private theorem vc_f21 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f21" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f21" args) val := by
  intro vs val hs env args hargs
  change g_f21 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f21] at hs
    obtain ⟨n, rfl, h1⟩ := onNat_some hs; injection h1 with hv; subst hv
    have hd := sh.find d_f21 (by simp [expectedDefs])
    refine (Value.call (f := "f21") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hn : evalBody emptyOracle [("a0", .int n)] (.name "a0") = some (.int n) := rfl
    unfold splitChunks
    exact eb_ite_nat (eb_gt hn (eb_num 524288)) (fun _ => eb_num 512)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 262144)) (fun _ => eb_num 256)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 131072)) (fun _ => eb_num 128)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 65536)) (fun _ => eb_num 64)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 32768)) (fun _ => eb_num 32)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 16384)) (fun _ => eb_num 16)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 8192)) (fun _ => eb_num 8)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 4096)) (fun _ => eb_num 4)
      (fun _ => eb_ite_nat (eb_gt hn (eb_num 2048)) (fun _ => eb_num 2)
        (fun _ => eb_num 1)))))))))
  | [] | _ :: _ :: _ => simp [g_f21] at hs

private theorem vc_f24 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f24" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f24" args) val := by
  intro vs val hs env args hargs
  change g_f24 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    dsimp only [g_f24] at hs
    obtain ⟨p01, rfl, h1⟩ := onNat_some hs; obtain ⟨p23, rfl, h2⟩ := onNat_some h1
    obtain ⟨p45, rfl, h3⟩ := onNat_some h2; obtain ⟨p67, rfl, h4⟩ := onNat_some h3
    obtain ⟨i, rfl, h5⟩ := onNat_some h4; injection h5 with hv; subst hv
    have hd := sh.find d_f24 (by simp [expectedDefs])
    refine (Value.call (f := "f24") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int p01), ("a1", .int p23), ("a2", .int p45), ("a3", .int p67), ("a4", .int i)]
    have h0 : evalBody emptyOracle e (.name "a0") = some (.int p01) := rfl
    have h1 : evalBody emptyOracle e (.name "a1") = some (.int p23) := rfl
    have h2 : evalBody emptyOracle e (.name "a2") = some (.int p45) := rfl
    have h3 : evalBody emptyOracle e (.name "a3") = some (.int p67) := rfl
    have hi : evalBody emptyOracle e (.name "a4") = some (.int i) := rfl
    unfold pack4W
    exact eb_ite_nat (eb_lt hi (eb_num 4))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 2))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 0))
          (fun _ => eb_mod h0 (eb_num 4294967296) (by decide))
          (fun _ => eb_div h0 (eb_num 4294967296) (by decide)))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 2))
          (fun _ => eb_mod h1 (eb_num 4294967296) (by decide))
          (fun _ => eb_div h1 (eb_num 4294967296) (by decide))))
      (fun _ => eb_ite_nat (eb_lt hi (eb_num 6))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 4))
          (fun _ => eb_mod h2 (eb_num 4294967296) (by decide))
          (fun _ => eb_div h2 (eb_num 4294967296) (by decide)))
        (fun _ => eb_ite_nat (eb_eq hi (eb_num 6))
          (fun _ => eb_mod h3 (eb_num 4294967296) (by decide))
          (fun _ => eb_div h3 (eb_num 4294967296) (by decide))))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f24] at hs

private theorem vc_f26 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f26" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f26" args) val := by
  intro vs val hs env args hargs
  change g_f26 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_some hs; obtain ⟨off, rfl, h2⟩ := onNat_some h1
    obtain ⟨rem, rfl, h3⟩ := onNat_some h2; obtain ⟨k, rfl, h4⟩ := onNat_some h3
    split at h4
    · rename_i hbd
      injection h4 with hv; subst hv
      have hd := sh.find d_f26 (by simp [expectedDefs])
      refine (Value.call (f := "f26") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int rem), ("a3", .int k)]
      have hb : evalBody emptyOracle e (.name "a0") = some (.bytes buf) := rfl
      have ho : evalBody emptyOracle e (.name "a1") = some (.int off) := rfl
      have hr : evalBody emptyOracle e (.name "a2") = some (.int rem) := rfl
      have hk : evalBody emptyOracle e (.name "a3") = some (.int k) := rfl
      unfold sliceByte
      exact eb_ite_nat (eb_lt hk hr) (fun hlt => eb_idx hb (eb_add ho hk) (by omega)) (fun _ => eb_num 0)
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f26] at hs

private theorem vc_f25 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f25" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f25" args) val := by
  intro vs val hs env args hargs
  change g_f25 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_some hs; obtain ⟨off, rfl, h2⟩ := onNat_some h1
    obtain ⟨rem, rfl, h3⟩ := onNat_some h2; obtain ⟨i, rfl, h4⟩ := onNat_some h3
    split at h4
    · rename_i hbd
      injection h4 with hv; subst hv
      have hd := sh.find d_f25 (by simp [expectedDefs])
      refine (Value.call (f := "f25") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hO : OracleOk ds (only ["f26"]) := only_ok fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f26 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int rem), ("a3", .int i)]
      have hb : evalBody (only ["f26"]) e (.name "a0") = some (.bytes buf) := rfl
      have ho : evalBody (only ["f26"]) e (.name "a1") = some (.int off) := rfl
      have hr : evalBody (only ["f26"]) e (.name "a2") = some (.int rem) := rfl
      have hi : evalBody (only ["f26"]) e (.name "a3") = some (.int i) := rfl
      have call26 : ∀ {ex : SExpr} {k : Nat}, evalBody (only ["f26"]) e ex = some (.int k) →
          evalBody (only ["f26"]) e (.call "f26" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons ex .nil))))) =
            some (.int (sliceByte buf off rem k)) := fun hex =>
        eb_only_call (f := "f26") (g := g_f26) (by decide) (by decide) rfl
          (eb_cons hb (eb_cons ho (eb_cons hr (eb_cons hex eb_nil))))
          (by simp only [g_f26, onBytes_eq, onNat_eq, hbd, ↓reduceIte])
      have h4i := eb_mul (eb_num 4) hi
      exact eb_add (eb_add (eb_add (call26 h4i)
        (eb_mul (eb_num 256) (call26 (eb_add h4i (eb_num 1)))))
        (eb_mul (eb_num 65536) (call26 (eb_add h4i (eb_num 2)))))
        (eb_mul (eb_num 16777216) (call26 (eb_add h4i (eb_num 3))))
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f25] at hs

private theorem vc_f27 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f27" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f27" args) val := by
  intro vs val hs env args hargs
  change g_f27 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f27] at hs
    obtain ⟨rem, rfl, h1⟩ := onNat_some hs; injection h1 with hv; subst hv
    have hd := sh.find d_f27 (by simp [expectedDefs])
    refine (Value.call (f := "f27") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hr : evalBody emptyOracle [("a0", .int rem)] (.name "a0") = some (.int rem) := rfl
    unfold chunkBlen
    exact eb_ite_nat (eb_le hr (eb_num 64)) (fun _ => hr) (fun _ => eb_num 64)
  | [] | _ :: _ :: _ => simp [g_f27] at hs

private theorem vc_f28 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f28" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f28" args) val := by
  intro vs val hs env args hargs
  change g_f28 vs = some val at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only [g_f28] at hs
    obtain ⟨st, rfl, h1⟩ := onNat_some hs; obtain ⟨rem, rfl, h2⟩ := onNat_some h1
    obtain ⟨isR, rfl, h3⟩ := onNat_some h2; injection h3 with hv; subst hv
    have hd := sh.find d_f28 (by simp [expectedDefs])
    refine (Value.call (f := "f28") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int st), ("a1", .int rem), ("a2", .int isR)]
    have hst : evalBody emptyOracle e (.name "a0") = some (.int st) := rfl
    have hrem : evalBody emptyOracle e (.name "a1") = some (.int rem) := rfl
    have his : evalBody emptyOracle e (.name "a2") = some (.int isR) := rfl
    unfold chunkFl
    exact eb_add
      (eb_ite_nat (eb_eq hst (eb_num 0)) (fun _ => eb_num 1) (fun _ => eb_num 0))
      (eb_ite_nat (eb_le hrem (eb_num 64))
        (fun _ => eb_add (eb_num 2) (eb_ite_nat (eb_eq his (eb_num 1)) (fun _ => eb_num 8) (fun _ => eb_num 0)))
        (fun _ => eb_num 0))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f28] at hs

private theorem vc_f29 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f29" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f29" args) val := by
  intro vs val hs env args hargs
  change g_f29 vs = some val at hs
  match vs with
  | [v0] =>
    dsimp only [g_f29] at hs
    obtain ⟨n, rfl, h1⟩ := onNat_some hs; injection h1 with hv; subst hv
    have hd := sh.find d_f29 (by simp [expectedDefs])
    refine (Value.call (f := "f29") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have hn : evalBody emptyOracle [("a0", .int n)] (.name "a0") = some (.int n) := rfl
    unfold chunkNBlocks
    exact eb_ite_nat (eb_eq hn (eb_num 0)) (fun _ => eb_num 1)
      (fun _ => eb_div (eb_add hn (eb_num 63)) (eb_num 64) (by decide))
  | [] | _ :: _ :: _ => simp [g_f29] at hs

private theorem vc_f23_ind {ds : List Def} (sh : Shape ds)
    (buf : List Nat) (base n t isRoot : Nat) (hbn : base + n ≤ buf.length) :
    ∀ (st i : Nat), (st = 0 ∨ (st - 1) * 64 ≤ n) → i < 8 → ∀ env args,
      Values ds env args [.bytes buf, .int base, .int n, .int t, .int isRoot, .int st, .int i] →
      Value ds env (.call "f23" args) (.int (chunkStepW buf base n t isRoot st i))
  | 0, i, _, _, env, args, hargs => by
    have hd := sh.find d_f23 (by simp [expectedDefs])
    refine (Value.call (f := "f23") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hO : OracleOk ds (only ["f19"]) := only_ok fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact vc_f19 sh
    apply evalBody_sound hO
    let e : List (String × Val) :=
      [("a0", .bytes buf), ("a1", .int base), ("a2", .int n), ("a3", .int t),
       ("a4", .int isRoot), ("a5", .int 0), ("a6", .int i)]
    have hst : evalBody (only ["f19"]) e (.name "a5") = some (.int 0) := rfl
    have hi : evalBody (only ["f19"]) e (.name "a6") = some (.int i) := rfl
    refine eb_ite_nat_true (eb_eq hst (eb_num 0)) rfl ?_
    exact eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
      (eb_cons hi eb_nil) (by simp only [g_f19, onNat_eq]; rfl)
  | st + 1, i, hstbd, hi8, env, args, hargs => by
    have hstn : st * 64 ≤ n := by
      rcases hstbd with h0 | hle
      · simp at h0
      · simpa using hle
    have hd := sh.find d_f23 (by simp [expectedDefs])
    refine (Value.call (f := "f23") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let g23 : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun buf' => onNat v1 fun base' => onNat v2 fun n' =>
        onNat v3 fun t' => onNat v4 fun isR' => onNat v5 fun st' => onNat v6 fun i' =>
          if buf' = buf ∧ base' = base ∧ n' = n ∧ t' = t ∧ isR' = isRoot ∧
             st' = st ∧ i' < 8 then
            some (.int (chunkStepW buf base n t isRoot st i'))
          else none
      | _ => none
    let A : List String := ["f5", "f24", "f25", "f27", "f28"]
    have hO : OracleOk ds (ext (only A) "f23" g23) := by
      refine ext_ok (only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact vc_f5 sh
        · exact vc_f24 sh
        · exact vc_f25 sh
        · exact vc_f27 sh
        · exact vc_f28 sh) ?_
      intro vs val hg env' args' ha'
      dsimp only [g23] at hg
      split at hg
      · obtain ⟨buf', rfl, h1⟩ := onBytes_some hg; obtain ⟨base', rfl, h2⟩ := onNat_some h1
        obtain ⟨n', rfl, h3⟩ := onNat_some h2; obtain ⟨t', rfl, h4⟩ := onNat_some h3
        obtain ⟨isR', rfl, h5⟩ := onNat_some h4; obtain ⟨st', rfl, h6⟩ := onNat_some h5
        obtain ⟨i', rfl, h7⟩ := onNat_some h6
        split at h7
        · rename_i hc
          injection h7 with hv; subst hv
          rcases hc with ⟨hbuf', hbase', hn', ht', his', hst', hilt⟩
          subst buf' base' n' t' isR' st'
          exact vc_f23_ind sh buf base n t isRoot hbn st i'
            (by cases st with | zero => exact Or.inl rfl | succ m => exact Or.inr (by omega))
            hilt env' args' ha'
        · simp at h7
      · simp at hg
    apply evalBody_sound hO
    let F := ext (only A) "f23" g23
    let e : List (String × Val) :=
      [("a0", .bytes buf), ("a1", .int base), ("a2", .int n), ("a3", .int t),
       ("a4", .int isRoot), ("a5", .int ((st + 1 : Nat) : Int)), ("a6", .int i)]
    have hbuf : evalBody F e (.name "a0") = some (.bytes buf) := rfl
    have hbase : evalBody F e (.name "a1") = some (.int base) := rfl
    have hn : evalBody F e (.name "a2") = some (.int n) := rfl
    have ht : evalBody F e (.name "a3") = some (.int t) := rfl
    have his : evalBody F e (.name "a4") = some (.int isRoot) := rfl
    have hst : evalBody F e (.name "a5") = some (.int ((st + 1 : Nat) : Int)) := rfl
    have hi : evalBody F e (.name "a6") = some (.int i) := rfl
    have hstm1 := eb_sub hst (eb_num 1) (by omega)
    have hoff := eb_mul hstm1 (eb_num 64)
    have hrem := eb_sub hn hoff (by omega)
    have callPrev : ∀ (k : Nat) (hk : k < 8),
        evalBody F e (.call "f23" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2")
          (.cons (.name "a3") (.cons (.name "a4") (.cons (.bin "-" (.name "a5") (.num 1)) (.cons (.num k) .nil)))))))) =
          some (.int (chunkStepW buf base n t isRoot st k)) := fun k hk => by
      refine eb_ext_call (by decide) (eb_cons hbuf (eb_cons hbase (eb_cons hn
        (eb_cons ht (eb_cons his (eb_cons hstm1 (eb_cons (eb_num k) eb_nil))))))) ?_
      simp only [g23, onBytes_eq, onNat_eq, show st + 1 - 1 = st by omega, hk, and_self, ↓reduceIte]
    have hp01 := eb_add (callPrev 0 (by decide)) (eb_mul (eb_num 4294967296) (callPrev 1 (by decide)))
    have hp23 := eb_add (callPrev 2 (by decide)) (eb_mul (eb_num 4294967296) (callPrev 3 (by decide)))
    have hp45 := eb_add (callPrev 4 (by decide)) (eb_mul (eb_num 4294967296) (callPrev 5 (by decide)))
    have hp67 := eb_add (callPrev 6 (by decide)) (eb_mul (eb_num 4294967296) (callPrev 7 (by decide)))
    let callPk (k : Nat) := eb_ext_only_call (allowed := A) (name := "f23") (gself := g23)
      (f := "f24") (g := g_f24) (by decide) (by decide) (by decide) rfl
      (eb_cons hp01 (eb_cons hp23 (eb_cons hp45 (eb_cons hp67 (eb_cons (eb_num k) eb_nil)))))
      (by simp only [g_f24, onNat_eq]; rfl)
    have callBlk : ∀ (k : Nat),
        evalBody F e (.call "f25" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.bin "*" (.bin "-" (.name "a5") (.num 1)) (.num 64)))
          (.cons (.bin "-" (.name "a2") (.bin "*" (.bin "-" (.name "a5") (.num 1)) (.num 64))) (.cons (.num k) .nil))))) =
          some (.int (blkW buf (base + st * 64) (n - st * 64) k)) := fun k => by
      refine eb_ext_only_call (allowed := A) (name := "f23") (gself := g23)
        (f := "f25") (g := g_f25) (by decide) (by decide) (by decide) rfl
        (eb_cons hbuf (eb_cons (eb_add hbase hoff) (eb_cons hrem (eb_cons (eb_num k) eb_nil)))) ?_
      simp only [g_f25, onBytes_eq, onNat_eq, show st + 1 - 1 = st by omega,
        show base + st * 64 + (n - st * 64) ≤ buf.length by omega, ↓reduceIte]
    have hblen : evalBody F e (.call "f27" (.cons (.bin "-" (.name "a2") (.bin "*" (.bin "-" (.name "a5") (.num 1)) (.num 64))) .nil)) =
        some (.int (chunkBlen (n - st * 64))) := by
      refine eb_ext_only_call (allowed := A) (name := "f23") (gself := g23)
        (f := "f27") (g := g_f27) (by decide) (by decide) (by decide) rfl (eb_cons hrem eb_nil) ?_
      simp only [g_f27, onNat_eq, show st + 1 - 1 = st by omega]
    have hfl : evalBody F e (.call "f28" (.cons (.bin "-" (.name "a5") (.num 1))
        (.cons (.bin "-" (.name "a2") (.bin "*" (.bin "-" (.name "a5") (.num 1)) (.num 64))) (.cons (.name "a4") .nil)))) =
        some (.int (chunkFl st (n - st * 64) isRoot)) := by
      refine eb_ext_only_call (allowed := A) (name := "f23") (gself := g23)
        (f := "f28") (g := g_f28) (by decide) (by decide) (by decide) rfl
        (eb_cons hstm1 (eb_cons hrem (eb_cons his eb_nil))) ?_
      simp only [g_f28, onNat_eq, show st + 1 - 1 = st by omega]
    unfold chunkStepW
    refine eb_ite_nat_false (eb_eq hst (eb_num 0)) (by omega) ?_
    refine eb_ext_only_call (allowed := A) (name := "f23") (gself := g23)
      (f := "f5") (g := g_f5) (by decide) (by decide) (by decide) rfl
      (eb_cons (callPk 0) (eb_cons (callPk 1) (eb_cons (callPk 2) (eb_cons (callPk 3)
      (eb_cons (callPk 4) (eb_cons (callPk 5) (eb_cons (callPk 6) (eb_cons (callPk 7)
      (eb_cons (callBlk 0) (eb_cons (callBlk 1) (eb_cons (callBlk 2) (eb_cons (callBlk 3)
      (eb_cons (callBlk 4) (eb_cons (callBlk 5) (eb_cons (callBlk 6) (eb_cons (callBlk 7)
      (eb_cons (callBlk 8) (eb_cons (callBlk 9) (eb_cons (callBlk 10) (eb_cons (callBlk 11)
      (eb_cons (callBlk 12) (eb_cons (callBlk 13) (eb_cons (callBlk 14) (eb_cons (callBlk 15)
      (eb_cons ht (eb_cons hblen (eb_cons hfl (eb_cons hi eb_nil)))))))))))))))))))))))))))) ?_
    simp only [g_f5, onNat_eq, hi8, ↓reduceIte]

private theorem vc_f23 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f23" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f23" args) val := by
  intro vs val hs env args hargs
  change g_f23 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_some hs; obtain ⟨base, rfl, h2⟩ := onNat_some h1
    obtain ⟨n, rfl, h3⟩ := onNat_some h2; obtain ⟨t, rfl, h4⟩ := onNat_some h3
    obtain ⟨isR, rfl, h5⟩ := onNat_some h4; obtain ⟨st, rfl, h6⟩ := onNat_some h5
    obtain ⟨i, rfl, h7⟩ := onNat_some h6
    split at h7
    · rename_i hc
      injection h7 with hv; subst hv
      exact vc_f23_ind sh buf base n t isR hc.1 st i hc.2.1 hc.2.2 env args hargs
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f23] at hs

private theorem vc_f22 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f22" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f22" args) val := by
  intro vs val hs env args hargs
  change g_f22 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_some hs; obtain ⟨base, rfl, h2⟩ := onNat_some h1
    obtain ⟨n, rfl, h3⟩ := onNat_some h2; obtain ⟨t, rfl, h4⟩ := onNat_some h3
    obtain ⟨isR, rfl, h5⟩ := onNat_some h4; obtain ⟨i, rfl, h6⟩ := onNat_some h5
    split at h6
    · rename_i hc
      injection h6 with hv; subst hv
      have hd := sh.find d_f22 (by simp [expectedDefs])
      refine (Value.call (f := "f22") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f23", "f29"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f23 sh
        · exact vc_f29 sh
      apply evalBody_sound hO
      let e : List (String × Val) :=
        [("a0", .bytes buf), ("a1", .int base), ("a2", .int n),
         ("a3", .int t), ("a4", .int isR), ("a5", .int i)]
      have hbuf : evalBody (only A) e (.name "a0") = some (.bytes buf) := rfl
      have hbase : evalBody (only A) e (.name "a1") = some (.int base) := rfl
      have hn : evalBody (only A) e (.name "a2") = some (.int n) := rfl
      have ht : evalBody (only A) e (.name "a3") = some (.int t) := rfl
      have his : evalBody (only A) e (.name "a4") = some (.int isR) := rfl
      have hi : evalBody (only A) e (.name "a5") = some (.int i) := rfl
      have hnb := eb_only_call (f := "f29") (g := g_f29) (by decide) (by decide) rfl
        (eb_cons hn eb_nil) (by simp only [g_f29, onNat_eq]; rfl)
      have hnb_le : chunkNBlocks n = 0 ∨ (chunkNBlocks n - 1) * 64 ≤ n := by
        unfold chunkNBlocks; split <;> (right; omega)
      exact eb_only_call (f := "f23") (g := g_f23) (by decide) (by decide) rfl
        (eb_cons hbuf (eb_cons hbase (eb_cons hn (eb_cons ht (eb_cons his (eb_cons hnb (eb_cons hi eb_nil)))))))
        (by simp only [g_f23, onBytes_eq, onNat_eq, hc.1, hc.2, hnb_le, and_self, ↓reduceIte]; rfl)
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f22] at hs

private theorem splitChunks_lt_n (n : Nat) (hlo : 1024 < n) (hhi : n ≤ 1048576) :
    1024 * splitChunks n < n ∧ splitChunks n ≤ 512 := by
  unfold splitChunks
  repeat (first | split | omega)

private theorem vc_f20_strong {ds : List Def} (sh : Shape ds) :
    ∀ (td : Nat) (buf : List Nat) (off n i : Nat), off + n ≤ buf.length → n ≤ 1048576 → i < 8 →
      ∀ env args, Values ds env args [.bytes buf, .int off, .int n, .int td, .int i] →
      Value ds env (.call "f20" args) (.int (nodeW buf off n td i)) := by
  intro td
  refine Nat.strongRecOn td ?_
  intro td ih buf off n i hbd hmax hi8 env args hargs
  have hd := sh.find d_f20 (by simp [expectedDefs])
  refine (Value.call (f := "f20") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let g20 : List Val → Option Val := fun vs =>
    match vs with
    | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun buf' => onNat v1 fun off' => onNat v2 fun n' =>
      onNat v3 fun td' => onNat v4 fun i' =>
        if td' < td ∧ off' + n' ≤ buf'.length ∧ n' ≤ 1048576 ∧ i' < 8 then
          some (.int (nodeW buf' off' n' td' i'))
        else none
    | _ => none
  let A : List String := ["f5", "f19", "f21", "f22"]
  have hO : OracleOk ds (ext (only A) "f20" g20) := by
    refine ext_ok (only_ok fun f hf => by
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f5 sh
      · exact vc_f19 sh
      · exact vc_f21 sh
      · exact vc_f22 sh) ?_
    intro vs val hg env' args' ha'
    dsimp only [g20] at hg
    split at hg
    · obtain ⟨buf', rfl, h1⟩ := onBytes_some hg; obtain ⟨off', rfl, h2⟩ := onNat_some h1
      obtain ⟨n', rfl, h3⟩ := onNat_some h2; obtain ⟨td', rfl, h4⟩ := onNat_some h3
      obtain ⟨i', rfl, h5⟩ := onNat_some h4
      split at h5
      · rename_i hc
        injection h5 with hv; subst hv
        exact ih td' hc.1 buf' off' n' i' hc.2.1 hc.2.2.1 hc.2.2.2 env' args' ha'
      · simp at h5
    · simp at hg
  apply evalBody_sound hO
  let F := ext (only A) "f20" g20
  let e : List (String × Val) :=
    [("a0", .bytes buf), ("a1", .int off), ("a2", .int n), ("a3", .int td), ("a4", .int i)]
  have hbuf : evalBody F e (.name "a0") = some (.bytes buf) := rfl
  have hoff : evalBody F e (.name "a1") = some (.int off) := rfl
  have hn : evalBody F e (.name "a2") = some (.int n) := rfl
  have htd : evalBody F e (.name "a3") = some (.int td) := rfl
  have hi : evalBody F e (.name "a4") = some (.int i) := rfl
  rw [nodeW]
  by_cases h1 : n ≤ 1024
  · simp only [h1, ↓reduceDIte]
    refine eb_ite_nat_true (eb_le hn (eb_num 1024)) h1 ?_
    refine eb_ext_only_call (allowed := A) (name := "f20") (gself := g20)
      (f := "f22") (g := g_f22) (by decide) (by decide) (by decide) rfl
      (eb_cons hbuf (eb_cons hoff (eb_cons hn
        (eb_cons (eb_mod htd (eb_num 65536) (by decide)) (eb_cons (eb_num 0) (eb_cons hi eb_nil)))))) ?_
    simp only [g_f22, onBytes_eq, onNat_eq, hbd, hi8, and_self, ↓reduceIte]
  · by_cases h2 : td < 65536
    · simp only [h1, h2, ↓reduceDIte]
      refine eb_ite_nat_false (eb_le hn (eb_num 1024)) h1 ?_
      exact eb_ite_nat_true (eb_lt htd (eb_num 65536)) h2 (eb_num 0)
    · simp only [h1, h2, ↓reduceDIte]
      refine eb_ite_nat_false (eb_le hn (eb_num 1024)) h1 ?_
      refine eb_ite_nat_false (eb_lt htd (eb_num 65536)) h2 ?_
      have hsc_bd := splitChunks_lt_n n (by omega) hmax
      have hsc : evalBody F e (.call "f21" (.cons (.name "a2") .nil)) = some (.int (splitChunks n)) := by
        refine eb_ext_only_call (allowed := A) (name := "f20") (gself := g20)
          (f := "f21") (g := g_f21) (by decide) (by decide) (by decide) rfl (eb_cons hn eb_nil) ?_
        simp only [g_f21, onNat_eq]
      have hln := eb_mul (eb_num 1024) hsc
      have hrn := eb_sub hn hln (by omega)
      have hltd := eb_sub htd (eb_num 65536) (by omega)
      have hrtd := eb_add hltd hsc
      have callIv : ∀ (k : Nat), evalBody F e (.call "f19" (.cons (.num k) .nil)) = some (.int (ivWord k)) := fun k => by
        refine eb_ext_only_call (allowed := A) (name := "f20") (gself := g20)
          (f := "f19") (g := g_f19) (by decide) (by decide) (by decide) rfl (eb_cons (eb_num k) eb_nil) ?_
        simp only [g_f19, onNat_eq]
      have callL : ∀ (k : Nat) (hk : k < 8),
          evalBody F e (.call "f20" (.cons (.name "a0") (.cons (.name "a1")
            (.cons (.bin "*" (.num 1024) (.call "f21" (.cons (.name "a2") .nil)))
            (.cons (.bin "-" (.name "a3") (.num 65536)) (.cons (.num k) .nil)))))) =
            some (.int (nodeW buf off (1024 * splitChunks n) (td - 65536) k)) := fun k hk => by
        refine eb_ext_call (by decide) (eb_cons hbuf (eb_cons hoff (eb_cons hln (eb_cons hltd (eb_cons (eb_num k) eb_nil))))) ?_
        simp only [g20, onBytes_eq, onNat_eq, show td - 65536 < td by omega,
          show off + 1024 * splitChunks n ≤ buf.length by omega,
          show 1024 * splitChunks n ≤ 1048576 by omega, hk, and_self, ↓reduceIte]
      have callR : ∀ (k : Nat) (hk : k < 8),
          evalBody F e (.call "f20" (.cons (.name "a0")
            (.cons (.bin "+" (.name "a1") (.bin "*" (.num 1024) (.call "f21" (.cons (.name "a2") .nil))))
            (.cons (.bin "-" (.name "a2") (.bin "*" (.num 1024) (.call "f21" (.cons (.name "a2") .nil))))
            (.cons (.bin "+" (.bin "-" (.name "a3") (.num 65536)) (.call "f21" (.cons (.name "a2") .nil)))
            (.cons (.num k) .nil)))))) =
            some (.int (nodeW buf (off + 1024 * splitChunks n) (n - 1024 * splitChunks n) (td - 65536 + splitChunks n) k)) :=
        fun k hk => by
          refine eb_ext_call (by decide) (eb_cons hbuf (eb_cons (eb_add hoff hln) (eb_cons hrn (eb_cons hrtd (eb_cons (eb_num k) eb_nil))))) ?_
          simp only [g20, onBytes_eq, onNat_eq, show td - 65536 + splitChunks n < td by omega,
            show off + 1024 * splitChunks n + (n - 1024 * splitChunks n) ≤ buf.length by omega,
            show n - 1024 * splitChunks n ≤ 1048576 by omega, hk, and_self, ↓reduceIte]
      refine eb_ext_only_call (allowed := A) (name := "f20") (gself := g20)
        (f := "f5") (g := g_f5) (by decide) (by decide) (by decide) rfl
        (eb_cons (callIv 0) (eb_cons (callIv 1) (eb_cons (callIv 2) (eb_cons (callIv 3)
        (eb_cons (callIv 4) (eb_cons (callIv 5) (eb_cons (callIv 6) (eb_cons (callIv 7)
        (eb_cons (callL 0 (by decide)) (eb_cons (callL 1 (by decide)) (eb_cons (callL 2 (by decide)) (eb_cons (callL 3 (by decide))
        (eb_cons (callL 4 (by decide)) (eb_cons (callL 5 (by decide)) (eb_cons (callL 6 (by decide)) (eb_cons (callL 7 (by decide))
        (eb_cons (callR 0 (by decide)) (eb_cons (callR 1 (by decide)) (eb_cons (callR 2 (by decide)) (eb_cons (callR 3 (by decide))
        (eb_cons (callR 4 (by decide)) (eb_cons (callR 5 (by decide)) (eb_cons (callR 6 (by decide)) (eb_cons (callR 7 (by decide))
        (eb_cons (eb_num 0) (eb_cons (eb_num 64) (eb_cons (eb_num 4) (eb_cons hi eb_nil)))))))))))))))))))))))))))) ?_
      simp only [g_f5, onNat_eq, hi8, ↓reduceIte]

private theorem vc_f20 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f20" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f20" args) val := by
  intro vs val hs env args hargs
  change g_f20 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_some hs; obtain ⟨off, rfl, h2⟩ := onNat_some h1
    obtain ⟨n, rfl, h3⟩ := onNat_some h2; obtain ⟨td, rfl, h4⟩ := onNat_some h3
    obtain ⟨i, rfl, h5⟩ := onNat_some h4
    split at h5
    · rename_i hc
      injection h5 with hv; subst hv
      exact vc_f20_strong sh td buf off n i hc.1 hc.2.1 hc.2.2 env args hargs
    · simp at h5
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f20] at hs

private theorem vc_f4 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f4" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f4" args) val := by
  intro vs val hs env args hargs
  change g_f4 vs = some val at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_some hs; obtain ⟨off, rfl, h2⟩ := onNat_some h1
    obtain ⟨n, rfl, h3⟩ := onNat_some h2; obtain ⟨i, rfl, h4⟩ := onNat_some h3
    split at h4
    · rename_i hc
      injection h4 with hv; subst hv
      have hd := sh.find d_f4 (by simp [expectedDefs])
      refine (Value.call (f := "f4") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f5", "f19", "f20", "f21", "f22"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact vc_f5 sh
        · exact vc_f19 sh
        · exact vc_f20 sh
        · exact vc_f21 sh
        · exact vc_f22 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int n), ("a3", .int i)]
      have hbuf : evalBody (only A) e (.name "a0") = some (.bytes buf) := rfl
      have hoff : evalBody (only A) e (.name "a1") = some (.int off) := rfl
      have hn : evalBody (only A) e (.name "a2") = some (.int n) := rfl
      have hi : evalBody (only A) e (.name "a3") = some (.int i) := rfl
      unfold rootW
      refine eb_ite_nat (eb_le hn (eb_num 1024)) (fun _ => ?_) (fun hgt => ?_)
      · exact eb_only_call (f := "f22") (g := g_f22) (by decide) (by decide) rfl
          (eb_cons hbuf (eb_cons hoff (eb_cons hn (eb_cons (eb_num 0) (eb_cons (eb_num 1) (eb_cons hi eb_nil))))))
          (by simp only [g_f22, onBytes_eq, onNat_eq, hc.1, hc.2.2, and_self, ↓reduceIte])
      · have hsc_bd := splitChunks_lt_n n (by omega) hc.2.1
        have hsc := eb_only_call (f := "f21") (g := g_f21) (by decide) (by decide) rfl
          (eb_cons hn eb_nil) (by simp only [g_f21, onNat_eq]; rfl)
        have hln := eb_mul (eb_num 1024) hsc
        have hrn := eb_sub hn hln (by omega)
        have callIv : ∀ (k : Nat), evalBody (only A) e (.call "f19" (.cons (.num k) .nil)) = some (.int (ivWord k)) :=
          fun k => eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
            (eb_cons (eb_num k) eb_nil) (by simp only [g_f19, onNat_eq])
        have callL : ∀ (k : Nat) (hk : k < 8),
            evalBody (only A) e (.call "f20" (.cons (.name "a0") (.cons (.name "a1")
              (.cons (.bin "*" (.num 1024) (.call "f21" (.cons (.name "a2") .nil)))
              (.cons (.num 589824) (.cons (.num k) .nil)))))) =
              some (.int (nodeW buf off (1024 * splitChunks n) 589824 k)) := fun k hk =>
          eb_only_call (f := "f20") (g := g_f20) (by decide) (by decide) rfl
            (eb_cons hbuf (eb_cons hoff (eb_cons hln (eb_cons (eb_num 589824) (eb_cons (eb_num k) eb_nil)))))
            (by simp only [g_f20, onBytes_eq, onNat_eq, show off + 1024 * splitChunks n ≤ buf.length by omega,
              show 1024 * splitChunks n ≤ 1048576 by omega, hk, and_self, ↓reduceIte])
        have callR : ∀ (k : Nat) (hk : k < 8),
            evalBody (only A) e (.call "f20" (.cons (.name "a0")
              (.cons (.bin "+" (.name "a1") (.bin "*" (.num 1024) (.call "f21" (.cons (.name "a2") .nil))))
              (.cons (.bin "-" (.name "a2") (.bin "*" (.num 1024) (.call "f21" (.cons (.name "a2") .nil))))
              (.cons (.bin "+" (.num 589824) (.call "f21" (.cons (.name "a2") .nil)))
              (.cons (.num k) .nil)))))) =
              some (.int (nodeW buf (off + 1024 * splitChunks n) (n - 1024 * splitChunks n) (589824 + splitChunks n) k)) :=
          fun k hk =>
            eb_only_call (f := "f20") (g := g_f20) (by decide) (by decide) rfl
              (eb_cons hbuf (eb_cons (eb_add hoff hln) (eb_cons hrn (eb_cons (eb_add (eb_num 589824) hsc) (eb_cons (eb_num k) eb_nil)))))
              (by simp only [g_f20, onBytes_eq, onNat_eq,
                show off + 1024 * splitChunks n + (n - 1024 * splitChunks n) ≤ buf.length by omega,
                show n - 1024 * splitChunks n ≤ 1048576 by omega, hk, and_self, ↓reduceIte])
        exact eb_only_call (f := "f5") (g := g_f5) (by decide) (by decide) rfl
          (eb_cons (callIv 0) (eb_cons (callIv 1) (eb_cons (callIv 2) (eb_cons (callIv 3)
          (eb_cons (callIv 4) (eb_cons (callIv 5) (eb_cons (callIv 6) (eb_cons (callIv 7)
          (eb_cons (callL 0 (by decide)) (eb_cons (callL 1 (by decide)) (eb_cons (callL 2 (by decide)) (eb_cons (callL 3 (by decide))
          (eb_cons (callL 4 (by decide)) (eb_cons (callL 5 (by decide)) (eb_cons (callL 6 (by decide)) (eb_cons (callL 7 (by decide))
          (eb_cons (callR 0 (by decide)) (eb_cons (callR 1 (by decide)) (eb_cons (callR 2 (by decide)) (eb_cons (callR 3 (by decide))
          (eb_cons (callR 4 (by decide)) (eb_cons (callR 5 (by decide)) (eb_cons (callR 6 (by decide)) (eb_cons (callR 7 (by decide))
          (eb_cons (eb_num 0) (eb_cons (eb_num 64) (eb_cons (eb_num 12) (eb_cons hi eb_nil))))))))))))))))))))))))))))
          (by simp only [g_f5, onNat_eq, hc.2.2, ↓reduceIte])
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f4] at hs

private theorem vc_f1 {ds : List Def} (sh : Shape ds) :
    ∀ vs val, specOf "f1" vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call "f1" args) val := by
  intro vs val hs env args hargs
  change g_f1 vs = some val at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_some hs; obtain ⟨hdr, rfl, h2⟩ := onBytes_some h1
    obtain ⟨i, rfl, h3⟩ := onNat_some h2
    split at h3
    · rename_i hc
      injection h3 with hv; subst hv
      have hd := sh.find d_f1 (by simp [expectedDefs])
      refine (Value.call (f := "f1") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f2", "f4"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f2 sh
        · exact vc_f4 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes hdr), ("a2", .int i)]
      have helf : evalBody (only A) e (.name "a0") = some (.bytes elf) := rfl
      have hhdr : evalBody (only A) e (.name "a1") = some (.bytes hdr) := rfl
      have hi : evalBody (only A) e (.name "a2") = some (.int i) := rfl
      have hlen := eb_len helf
      have hoff := eb_only_call (f := "f2") (g := g_f2) (by decide) (by decide) rfl
        (eb_cons hhdr (eb_cons (eb_num 8) eb_nil))
        (by simp only [g_f2, onBytes_eq, onNat_eq, show 8 + 8 ≤ hdr.length by omega, ↓reduceIte]; rfl)
      have hsz := eb_only_call (f := "f2") (g := g_f2) (by decide) (by decide) rfl
        (eb_cons hhdr (eb_cons (eb_num 16) eb_nil))
        (by simp only [g_f2, onBytes_eq, onNat_eq, show 16 + 8 ≤ hdr.length by omega, ↓reduceIte]; rfl)
      have hcond := eb_and_prop
        (eb_and_prop (eb_le hoff hlen) (fun h1 => eb_le hsz (eb_sub hlen hoff h1)))
        (fun _ => eb_le hsz (eb_num 1048576))
      unfold b3HdrW
      refine eb_ite_nat_r hcond (by simp [and_assoc]) (fun hok => ?_) (fun _ => eb_num 0)
      exact eb_only_call (f := "f4") (g := g_f4) (by decide) (by decide) rfl
        (eb_cons helf (eb_cons hoff (eb_cons hsz (eb_cons hi eb_nil))))
        (by simp only [g_f4, onBytes_eq, onNat_eq, show rd64Le hdr 8 + rd64Le hdr 16 ≤ elf.length by omega,
          hok.2.2, hc.2, and_self, ↓reduceIte])
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f1] at hs

/-- Top-level bridge theorem for `b3_hdr.ode`:
    under `Shape ds` and `hdr.length = 24`, the canonical entry contract definition
    `f0(elf, hdr)` evaluates in `Ode.Value` to `Val.bytes (GateB3Hdr.b3HdrBytes elf hdr)`. -/
theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)}
    {args : SExpr} (elf hdr : List Nat) (hhdr : hdr.length = 24)
    (hargs : Values ds env args [.bytes elf, .bytes hdr]) :
    Value ds env (.call "f0" args) (.bytes (b3HdrBytes elf hdr)) := by
  have hd := sh.find d_f0 (by simp [expectedDefs])
  refine (Value.call (f := "f0") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes hdr)]
  refine value_le_bytes4_each (ds := ds) (env := e) 8 (b3HdrW elf hdr) (fun i hi => ?_)
    (fun i _ => b3HdrW_lt elf hdr i)
  refine vc_f1 sh [.bytes elf, .bytes hdr, .int i] (.int (b3HdrW elf hdr i))
    (by change g_f1 [.bytes elf, .bytes hdr, .int i] = _; simp [g_f1, onBytes_eq, onNat_eq, hhdr, hi]) _ _
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))

end GateB3HdrBridge
