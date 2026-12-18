import Blake3Defs

/-!
Contract-equation bridge for `b3_slice.ode`
(`4mnmvxteiy2neocnga5tor366bido5x2k4brifgfz566wyscqjkq`).

Proves `f0_gives`: under `Shape ds`, the canonical entry contract definition
`f0(buf, off, n)` evaluates in `Ode.Value` to `Val.bytes (b3SliceDigest buf off n)`.
-/

namespace GateBlake3Bridge
open Ode GateEval GateBlake3

theorem Shape.find {ds : List Def} (sh : Shape ds) (d : Def) (hm : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d hm

/-! ## Per-function `specTable` oracle (1-to-1 `g_fK`, zero 2D match) -/

def g_f2 : List Val → Option Val
  | [v0] => onNat v0 fun j => some (.int (zero32Byte j))
  | _ => none

def g_f1 : List Val → Option Val
  | [] => some (.bytes zero32Bytes)
  | _ => none

def g_f6 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun st => onNat v1 fun j =>
      if st.length = 64 ∧ j < 32 then some (.int (xorOutByte st j)) else none
  | _ => none

def g_f5 : List Val → Option Val
  | [v0] => onBytes v0 fun st =>
      if st.length = 64 then some (.bytes (xorOutBytes st)) else none
  | _ => none

def g_f11 : List Val → Option Val
  | [v0, v1] => onNat v0 fun w => onNat v1 fun j => some (.int (byteOfU32 w j))
  | _ => none

def g_f14 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr8 x))
  | _ => none

def g_f15 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr16 x))
  | _ => none

def g_f16 : List Val → Option Val
  | [v0, v1] => onNat v0 fun a => onNat v1 fun b => some (.int (add32 a b))
  | _ => none

def g_f17 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr12 x))
  | _ => none

def g_f18 : List Val → Option Val
  | [v0] => onNat v0 fun x => some (.int (rotr7 x))
  | _ => none

def g_f13 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onNat v0 fun a => onNat v1 fun b => onNat v2 fun c => onNat v3 fun d =>
      onNat v4 fun mx => onNat v5 fun my => onNat v6 fun w =>
        some (.int (gWord a b c d mx my w))
  | _ => none

def g_f20 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 2 ≤ b.length then some (.int (rdU16 b off)) else none
  | _ => none

def g_f19 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 4 ≤ b.length then some (.int (rdU32 b off)) else none
  | _ => none

def g_f12 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun st => onBytes v1 fun msg => onNat v2 fun idx =>
      if st.length = 64 ∧ msg.length = 64 ∧ idx < 16 then
        some (.int (diagWord st msg idx))
      else none
  | _ => none

def g_f10 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun st => onBytes v1 fun msg => onNat v2 fun j =>
      if st.length = 64 ∧ msg.length = 64 ∧ j < 64 then
        some (.int (diagByte st msg j))
      else none
  | _ => none

def g_f9 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun st => onBytes v1 fun msg =>
      if st.length = 64 ∧ msg.length = 64 then some (.bytes (diagBytes st msg)) else none
  | _ => none

def g_f23 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun st => onBytes v1 fun msg =>
      onNat v2 fun col => onNat v3 fun w =>
        if st.length = 64 ∧ msg.length = 64 ∧ col < 4 then
          some (.int (colWord st msg col w))
        else none
  | _ => none

def g_f22 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun st => onBytes v1 fun msg => onNat v2 fun j =>
      if st.length = 64 ∧ msg.length = 64 ∧ j < 64 then
        some (.int (colByte st msg j))
      else none
  | _ => none

def g_f21 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun st => onBytes v1 fun msg =>
      if st.length = 64 ∧ msg.length = 64 then some (.bytes (colBytes st msg)) else none
  | _ => none

def g_f8 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun st => onBytes v1 fun msg =>
      if st.length = 64 ∧ msg.length = 64 then some (.bytes (roundBytes st msg)) else none
  | _ => none

def g_f26 : List Val → Option Val
  | [v0] => onNat v0 fun k => some (.int (permIdx k))
  | _ => none

def g_f25 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun msg => onNat v1 fun j =>
      if msg.length = 64 ∧ j < 64 then some (.int (permByte msg j)) else none
  | _ => none

def g_f24 : List Val → Option Val
  | [v0] => onBytes v0 fun msg =>
      if msg.length = 64 then some (.bytes (permBytes msg)) else none
  | _ => none

def g_f7 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun st => onBytes v1 fun msg =>
      if st.length = 64 ∧ msg.length = 64 then some (.bytes (rounds7 st msg)) else none
  | _ => none

def g_f30 : List Val → Option Val
  | [v0] => onNat v0 fun k => some (.int (ivWord k))
  | _ => none

def g_f29 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun cv => onNat v1 fun t => onNat v2 fun blen =>
      onNat v3 fun fl => onNat v4 fun k =>
        if cv.length = 32 ∧ k < 16 then some (.int (initStWord cv t blen fl k)) else none
  | _ => none

def g_f28 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun cv => onNat v1 fun t => onNat v2 fun blen =>
      onNat v3 fun fl => onNat v4 fun j =>
        if cv.length = 32 ∧ j < 64 then some (.int (initStByte cv t blen fl j)) else none
  | _ => none

def g_f27 : List Val → Option Val
  | [v0, v1, v2, v3] =>
      onBytes v0 fun cv => onNat v1 fun t => onNat v2 fun blen => onNat v3 fun fl =>
        if cv.length = 32 then some (.bytes (initStBytes cv t blen fl)) else none
  | _ => none

def g_f4 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun cv => onBytes v1 fun msg => onNat v2 fun t =>
      onNat v3 fun blen => onNat v4 fun fl =>
        if cv.length = 32 ∧ msg.length = 64 then
          some (.bytes (compressBytes cv msg t blen fl))
        else none
  | _ => none

def g_f32 : List Val → Option Val
  | [v0] => onNat v0 fun j => some (.int (ivByte j))
  | _ => none

def g_f31 : List Val → Option Val
  | [] => some (.bytes ivBytes)
  | _ => none

def g_f34 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun l => onBytes v1 fun r => onNat v2 fun j =>
      if l.length = 32 ∧ r.length = 32 ∧ j < 64 then some (.int (cat64Byte l r j)) else none
  | _ => none

def g_f33 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun l => onBytes v1 fun r =>
      if l.length = 32 ∧ r.length = 32 then some (.bytes (cat64Bytes l r)) else none
  | _ => none

def g_f36 : List Val → Option Val
  | [v0] => onNat v0 fun n => some (.int (splitChunks n))
  | _ => none

def g_f39 : List Val → Option Val
  | [v0, v1, v2, v3] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun rem => onNat v3 fun i =>
        if off + rem ≤ buf.length then some (.int (sliceByte buf off rem i)) else none
  | _ => none

def g_f38 : List Val → Option Val
  | [v0, v1, v2] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun rem =>
        if off + rem ≤ buf.length then some (.bytes (block64 buf off rem)) else none
  | _ => none

def g_f37 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun cv => onBytes v1 fun buf => onNat v2 fun base =>
      onNat v3 fun off => onNat v4 fun rem => onNat v5 fun t => onNat v6 fun isRoot =>
        if cv.length = 32 ∧ base + off + rem ≤ buf.length then
          some (.bytes (chunkBytes cv buf base off rem t isRoot))
        else none
  | _ => none

def g_f35 : List Val → Option Val
  | [v0, v1, v2, v3] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun n => onNat v3 fun td =>
        if off + n ≤ buf.length ∧ n ≤ 1048576 then
          some (.bytes (b3TreeNode buf off n td))
        else none
  | _ => none

def g_f3 : List Val → Option Val
  | [v0, v1, v2] =>
      onBytes v0 fun buf => onNat v1 fun off => onNat v2 fun n =>
        if off + n ≤ buf.length ∧ n ≤ 1048576 then
          some (.bytes (b3TreeRoot buf off n))
        else none
  | _ => none

def specTable : List (String × (List Val → Option Val)) :=
  [("f2", g_f2), ("f1", g_f1), ("f6", g_f6), ("f5", g_f5), ("f11", g_f11),
   ("f14", g_f14), ("f15", g_f15), ("f16", g_f16), ("f17", g_f17), ("f18", g_f18),
   ("f13", g_f13), ("f20", g_f20), ("f19", g_f19), ("f12", g_f12), ("f10", g_f10),
   ("f9", g_f9), ("f23", g_f23), ("f22", g_f22), ("f21", g_f21), ("f8", g_f8),
   ("f26", g_f26), ("f25", g_f25), ("f24", g_f24), ("f7", g_f7), ("f30", g_f30),
   ("f29", g_f29), ("f28", g_f28), ("f27", g_f27), ("f4", g_f4), ("f32", g_f32),
   ("f31", g_f31), ("f34", g_f34), ("f33", g_f33), ("f36", g_f36), ("f39", g_f39),
   ("f38", g_f38), ("f37", g_f37), ("f35", g_f35), ("f3", g_f3)]

def specOf (f : String) (vs : List Val) : Option Val :=
  match specTable.lookup f with
  | some g => g vs
  | none => none

def only (allowed : List String) : Oracle :=
  fun f vs => if f ∈ allowed then specOf f vs else none

def ValidCall (ds : List Def) (f : String) : Prop :=
  ∀ vs val, specOf f vs = some val →
    ∀ env args, Values ds env args vs → Value ds env (.call f args) val

theorem specOf_lookup {f : String} {g : List Val → Option Val}
    (h : specTable.lookup f = some g) (vs : List Val) :
    specOf f vs = g vs := by
  simp [specOf, h]

theorem only_ok {ds : List Def} {allowed : List String}
    (h : ∀ f ∈ allowed, ValidCall ds f) : OracleOk ds (only allowed) := by
  intro f vs val _ hspec env args hargs
  unfold only at hspec
  split at hspec
  · rename_i hmem; exact h f hmem vs val hspec env args hargs
  · contradiction

theorem eb_only_call {allowed : List String} {env : List (String × Val)}
    {f : String} {args : SExpr} {vs : List Val} {val : Val} {g : List Val → Option Val}
    (hmem : f ∈ allowed) (hlen : (f == "len") = false)
    (hlk : specTable.lookup f = some g)
    (hargs : evalBodyArgs (only allowed) env args = some vs)
    (hg : g vs = some val) :
    evalBody (only allowed) env (.call f args) = some val := by
  simp only [evalBody, hargs, hlen, Bool.false_eq_true, ↓reduceIte, only, hmem, specOf, hlk, hg]

theorem eb_ext_call {F : Oracle} {name : String} {g : List Val → Option Val}
    {env : List (String × Val)} {args : SExpr} {vs : List Val} {val : Val}
    (hlen : (name == "len") = false)
    (hargs : evalBodyArgs (ext F name g) env args = some vs)
    (hg : g vs = some val) :
    evalBody (ext F name g) env (.call name args) = some val := by
  simp only [evalBody, hargs, hlen, Bool.false_eq_true, ↓reduceIte, ext, ↓reduceIte, hg]

theorem eb_ext_only_call {allowed : List String} {name : String} {gself : List Val → Option Val}
    {env : List (String × Val)} {f : String} {args : SExpr} {vs : List Val} {val : Val}
    {g : List Val → Option Val}
    (hne : f ≠ name) (hmem : f ∈ allowed) (hlen : (f == "len") = false)
    (hlk : specTable.lookup f = some g)
    (hargs : evalBodyArgs (ext (only allowed) name gself) env args = some vs)
    (hg : g vs = some val) :
    evalBody (ext (only allowed) name gself) env (.call f args) = some val := by
  simp only [evalBody, hargs, hlen, Bool.false_eq_true, ↓reduceIte, ext, hne, ↓reduceIte,
    only, hmem, specOf, hlk, hg]

private theorem eb_ite_bytes {F : Oracle} {env : List (String × Val)}
    {c a b : SExpr} {P : Prop} [Decidable P] {ba bb : List Nat}
    (hc : evalBody F env c = some (.bool (decide P)))
    (ha : P → evalBody F env a = some (.bytes ba))
    (hb : ¬P → evalBody F env b = some (.bytes bb)) :
    evalBody F env (.ifx c a b) = some (.bytes (if P then ba else bb)) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact eb_ite_true (by rw [decide_eq_true h] at hc; exact hc) (ha h)
  · simp only [h, ↓reduceIte]; exact eb_ite_false (by rw [decide_eq_false h] at hc; exact hc) (hb h)

private theorem eb_ite_bytes_r {F : Oracle} {env : List (String × Val)}
    {c a b : SExpr} {P Q : Prop} [Decidable P] [Decidable Q] {ba bb : List Nat}
    (hc : evalBody F env c = some (.bool (decide P)))
    (heq : P ↔ Q)
    (ha : Q → evalBody F env a = some (.bytes ba))
    (hb : ¬Q → evalBody F env b = some (.bytes bb)) :
    evalBody F env (.ifx c a b) = some (.bytes (if Q then ba else bb)) := by
  have hd : decide P = decide Q := Bool.eq_iff_iff.mpr (by simpa using heq)
  rw [hd] at hc
  exact eb_ite_bytes hc ha hb

private theorem permIdx_lt (k : Nat) : permIdx k < 16 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
  | _ + 15 => simp [permIdx]

private theorem splitChunks_le_512' (n : Nat) : splitChunks n ≤ 512 := by
  unfold splitChunks
  split; · decide
  split; · decide
  split; · decide
  split; · decide
  split; · decide
  split; · decide
  split; · decide
  split; · decide
  split; · decide
  decide

private theorem splitChunks_lt_n (n : Nat) (hlo : 1024 < n) (_hhi : n ≤ 1048576) :
    1024 * splitChunks n < n := by
  unfold splitChunks; repeat (first | split | omega)

/-! ## Leaf & round `ValidCall` proofs (`f2 .. f8`) -/

theorem vc_f2 {ds : List Def} (sh : Shape ds) : ValidCall ds "f2" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f2) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f2] at hs
    obtain ⟨j, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f2 (by simp [expectedDefs])
    refine (Value.call (f := "f2") (by decide) (by decide) hd rfl hargs _).mpr ?_
    exact evalBody_sound (emptyOracle_ok ds) (eb_num 0)
  | [] | _ :: _ :: _ => simp [g_f2] at hs

theorem vc_f1 {ds : List Def} (sh : Shape ds) : ValidCall ds "f1" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f1) rfl] at hs
  match vs with
  | [] =>
    dsimp only [g_f1] at hs; injection hs with hs; subst hs
    have hd := sh.find d_f1 (by simp [expectedDefs])
    refine (Value.call (f := "f1") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply value_each_bytes 32 zero32Byte
    intro i _
    have hO : OracleOk ds (only ["f2"]) := only_ok fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf; exact vc_f2 sh
    apply evalBody_sound hO
    exact eb_only_call (f := "f2") (g := g_f2) (by decide) (by decide) rfl
      (eb_cons (show evalBody (only ["f2"]) [("v0", .int i)] (.name "v0") = some (.int i) from rfl) eb_nil)
      (by simp only [g_f2, onNat_eq])
  | _ :: _ => simp [g_f1] at hs

theorem vc_f6 {ds : List Def} (sh : Shape ds) : ValidCall ds "f6" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f6) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨j, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f6 (by simp [expectedDefs])
      refine (Value.call (f := "f6") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .int j)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int j) := rfl
      exact eb_mod (eb_xor (eb_idx ha0 ha1 (by omega))
        (eb_idx ha0 (eb_add ha1 (eb_num 32)) (by omega))) (eb_num 256) (by decide)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f6] at hs

theorem vc_f5 {ds : List Def} (sh : Shape ds) : ValidCall ds "f5" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f5) rfl] at hs
  match vs with
  | [v0] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    split at h1
    · rename_i hlen; injection h1 with h1; subst h1
      have hd := sh.find d_f5 (by simp [expectedDefs])
      refine (Value.call (f := "f5") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 32 (xorOutByte st)
      intro i hi
      have hO : OracleOk ds (only ["f6"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f6 sh
      apply evalBody_sound hO
      exact eb_only_call (f := "f6") (g := g_f6) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f6"]) [("v0", .int i), ("a0", .bytes st)] (.name "a0") = some (.bytes st) from rfl)
          (eb_cons (show evalBody (only ["f6"]) [("v0", .int i), ("a0", .bytes st)] (.name "v0") = some (.int i) from rfl) eb_nil))
        (by simp only [g_f6, onBytes_eq, onNat_eq, hlen, hi, and_self, ↓reduceIte])
    · simp at h1
  | [] | _ :: _ :: _ => simp [g_f5] at hs

theorem vc_f11 {ds : List Def} (sh : Shape ds) : ValidCall ds "f11" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f11) rfl] at hs
  match vs with
  | [v0, v1] =>
    dsimp only [g_f11] at hs
    obtain ⟨w, rfl, h1⟩ := onNat_elim hs
    obtain ⟨j, rfl, h2⟩ := onNat_elim h1
    injection h2 with h2; subst h2
    have hd := sh.find d_f11 (by simp [expectedDefs])
    refine (Value.call (f := "f11") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int w), ("a1", .int j)]
    have ha0 : evalBody emptyOracle e (.name "a0") = some (.int w) := rfl
    have ha1 : evalBody emptyOracle e (.name "a1") = some (.int j) := rfl
    unfold byteOfU32
    exact eb_ite_nat (eb_eq ha1 (eb_num 0))
      (fun _ => eb_mod (eb_mod ha0 (eb_num 256) (by decide)) (eb_num 256) (by decide))
      fun _ => eb_ite_nat (eb_eq ha1 (eb_num 1))
        (fun _ => eb_mod (eb_mod (eb_div ha0 (eb_num 256) (by decide)) (eb_num 256) (by decide)) (eb_num 256) (by decide))
        fun _ => eb_ite_nat (eb_eq ha1 (eb_num 2))
          (fun _ => eb_mod (eb_mod (eb_div ha0 (eb_num 65536) (by decide)) (eb_num 256) (by decide)) (eb_num 256) (by decide))
          fun _ => eb_mod (eb_mod (eb_div ha0 (eb_num 16777216) (by decide)) (eb_num 256) (by decide)) (eb_num 256) (by decide)
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f11] at hs

theorem vc_f14 {ds : List Def} (sh : Shape ds) : ValidCall ds "f14" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f14) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f14] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f14 (by simp [expectedDefs])
    refine (Value.call (f := "f14") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div ha0 (eb_num 256) (by decide)) (eb_mul (eb_mod ha0 (eb_num 256) (by decide)) (eb_num 16777216))
  | [] | _ :: _ :: _ => simp [g_f14] at hs

theorem vc_f15 {ds : List Def} (sh : Shape ds) : ValidCall ds "f15" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f15) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f15] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f15 (by simp [expectedDefs])
    refine (Value.call (f := "f15") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div ha0 (eb_num 65536) (by decide)) (eb_mul (eb_mod ha0 (eb_num 65536) (by decide)) (eb_num 65536))
  | [] | _ :: _ :: _ => simp [g_f15] at hs

theorem vc_f16 {ds : List Def} (sh : Shape ds) : ValidCall ds "f16" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f16) rfl] at hs
  match vs with
  | [v0, v1] =>
    dsimp only [g_f16] at hs
    obtain ⟨a, rfl, h1⟩ := onNat_elim hs
    obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    injection h2 with h2; subst h2
    have hd := sh.find d_f16 (by simp [expectedDefs])
    refine (Value.call (f := "f16") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .int a), ("a1", .int b)]
    exact eb_mod (eb_add (show evalBody emptyOracle e (.name "a0") = some (.int a) from rfl)
      (show evalBody emptyOracle e (.name "a1") = some (.int b) from rfl)) (eb_num 4294967296) (by decide)
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f16] at hs

theorem vc_f17 {ds : List Def} (sh : Shape ds) : ValidCall ds "f17" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f17) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f17] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f17 (by simp [expectedDefs])
    refine (Value.call (f := "f17") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div ha0 (eb_num 4096) (by decide)) (eb_mul (eb_mod ha0 (eb_num 4096) (by decide)) (eb_num 1048576))
  | [] | _ :: _ :: _ => simp [g_f17] at hs

theorem vc_f18 {ds : List Def} (sh : Shape ds) : ValidCall ds "f18" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f18) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f18] at hs
    obtain ⟨x, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f18 (by simp [expectedDefs])
    refine (Value.call (f := "f18") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int x)] (.name "a0") = some (.int x) := rfl
    exact eb_add (eb_div ha0 (eb_num 128) (by decide)) (eb_mul (eb_mod ha0 (eb_num 128) (by decide)) (eb_num 33554432))
  | [] | _ :: _ :: _ => simp [g_f18] at hs

theorem vc_f13 {ds : List Def} (sh : Shape ds) : ValidCall ds "f13" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f13) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    dsimp only [g_f13] at hs
    obtain ⟨a, rfl, h1⟩ := onNat_elim hs
    obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    obtain ⟨c, rfl, h3⟩ := onNat_elim h2
    obtain ⟨d, rfl, h4⟩ := onNat_elim h3
    obtain ⟨mx, rfl, h5⟩ := onNat_elim h4
    obtain ⟨my, rfl, h6⟩ := onNat_elim h5
    obtain ⟨w, rfl, h7⟩ := onNat_elim h6
    injection h7 with h7; subst h7
    have hd := sh.find d_f13 (by simp [expectedDefs])
    refine (Value.call (f := "f13") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let A : List String := ["f14", "f15", "f16", "f17", "f18"]
    have hO : OracleOk ds (only A) := only_ok fun f hf => by
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact vc_f14 sh
      · exact vc_f15 sh
      · exact vc_f16 sh
      · exact vc_f17 sh
      · exact vc_f18 sh
    apply evalBody_sound hO
    let e : List (String × Val) := [("a0", .int a), ("a1", .int b), ("a2", .int c),
      ("a3", .int d), ("a4", .int mx), ("a5", .int my), ("a6", .int w)]
    have ha0 : evalBody (only A) e (.name "a0") = some (.int a) := rfl
    have ha1 : evalBody (only A) e (.name "a1") = some (.int b) := rfl
    have ha2 : evalBody (only A) e (.name "a2") = some (.int c) := rfl
    have ha3 : evalBody (only A) e (.name "a3") = some (.int d) := rfl
    have ha4 : evalBody (only A) e (.name "a4") = some (.int mx) := rfl
    have ha5 : evalBody (only A) e (.name "a5") = some (.int my) := rfl
    have ha6 : evalBody (only A) e (.name "a6") = some (.int w) := rfl
    have mk16 : ∀ {x y : SExpr} {nx ny : Nat},
        evalBody (only A) e x = some (.int nx) → evalBody (only A) e y = some (.int ny) →
        evalBody (only A) e (.call "f16" (.cons x (.cons y .nil))) = some (.int (add32 nx ny)) :=
      fun hx hy => eb_only_call (f := "f16") (g := g_f16) (by decide) (by decide) rfl
        (eb_cons hx (eb_cons hy eb_nil)) (by simp only [g_f16, onNat_eq])
    have mk15 : ∀ {x : SExpr} {nx : Nat}, evalBody (only A) e x = some (.int nx) →
        evalBody (only A) e (.call "f15" (.cons x .nil)) = some (.int (rotr16 nx)) :=
      fun hx => eb_only_call (f := "f15") (g := g_f15) (by decide) (by decide) rfl
        (eb_cons hx eb_nil) (by simp only [g_f15, onNat_eq])
    have mk17 : ∀ {x : SExpr} {nx : Nat}, evalBody (only A) e x = some (.int nx) →
        evalBody (only A) e (.call "f17" (.cons x .nil)) = some (.int (rotr12 nx)) :=
      fun hx => eb_only_call (f := "f17") (g := g_f17) (by decide) (by decide) rfl
        (eb_cons hx eb_nil) (by simp only [g_f17, onNat_eq])
    have mk14 : ∀ {x : SExpr} {nx : Nat}, evalBody (only A) e x = some (.int nx) →
        evalBody (only A) e (.call "f14" (.cons x .nil)) = some (.int (rotr8 nx)) :=
      fun hx => eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
        (eb_cons hx eb_nil) (by simp only [g_f14, onNat_eq])
    have mk18 : ∀ {x : SExpr} {nx : Nat}, evalBody (only A) e x = some (.int nx) →
        evalBody (only A) e (.call "f18" (.cons x .nil)) = some (.int (rotr7 nx)) :=
      fun hx => eb_only_call (f := "f18") (g := g_f18) (by decide) (by decide) rfl
        (eb_cons hx eb_nil) (by simp only [g_f18, onNat_eq])
    have ha1' := mk16 (mk16 ha0 ha1) ha4
    have hd1' := mk15 (eb_xor ha3 ha1')
    have hc1' := mk16 ha2 hd1'
    have hb1' := mk17 (eb_xor ha1 hc1')
    have ha2' := mk16 (mk16 ha1' hb1') ha5
    have hd2' := mk14 (eb_xor hd1' ha2')
    have hc2' := mk16 hc1' hd2'
    have hb2' := mk18 (eb_xor hb1' hc2')
    unfold gWord; dsimp only
    exact eb_ite_nat (eb_eq ha6 (eb_num 0)) (fun _ => ha2')
      fun _ => eb_ite_nat (eb_eq ha6 (eb_num 1)) (fun _ => hb2')
        fun _ => eb_ite_nat (eb_eq ha6 (eb_num 2)) (fun _ => hc2') (fun _ => hd2')
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f13] at hs

theorem vc_f20 {ds : List Def} (sh : Shape ds) : ValidCall ds "f20" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f20) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f20 (by simp [expectedDefs])
      refine (Value.call (f := "f20") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int off) := rfl
      exact eb_add (eb_idx ha0 ha1 (by omega))
        (eb_mul (eb_num 256) (eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)))
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f20] at hs

theorem vc_f19 {ds : List Def} (sh : Shape ds) : ValidCall ds "f19" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f19) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨b, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f19 (by simp [expectedDefs])
      refine (Value.call (f := "f19") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hO : OracleOk ds (only ["f20"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f20 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
      have ha0 : evalBody (only ["f20"]) e (.name "a0") = some (.bytes b) := rfl
      have ha1 : evalBody (only ["f20"]) e (.name "a1") = some (.int off) := rfl
      have hlo := eb_only_call (f := "f20") (g := g_f20) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 eb_nil))
        (by simp only [g_f20, onBytes_eq, onNat_eq, show off + 2 ≤ b.length by omega, ↓reduceIte]; rfl)
      have hhi := eb_only_call (f := "f20") (g := g_f20) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha1 (eb_num 2)) eb_nil))
        (by simp only [g_f20, onBytes_eq, onNat_eq, show off + 2 + 2 ≤ b.length by omega, ↓reduceIte]; rfl)
      exact eb_add hlo (eb_mul (eb_num 65536) hhi)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f19] at hs

theorem vc_f12 {ds : List Def} (sh : Shape ds) : ValidCall ds "f12" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f12) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨idx, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with h3; subst h3
      have hd := sh.find d_f12 (by simp [expectedDefs])
      refine (Value.call (f := "f12") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f13", "f19"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f13 sh
        · exact vc_f19 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .bytes msg), ("a2", .int idx)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int idx) := rfl
      have hd_e := eb_mod (eb_sub (eb_add (eb_mod ha2 (eb_num 4) (by decide)) (eb_num 4))
        (eb_div ha2 (eb_num 4) (by decide)) (by omega)) (eb_num 4) (by decide)
      have hdv : ((idx % 4 + 4 - idx / 4) % 4) < 4 := Nat.mod_lt _ (by decide)
      have mk19s : ∀ {x : SExpr} {off : Nat}, evalBody (only A) e x = some (.int off) →
          off + 4 ≤ 64 →
          evalBody (only A) e (.call "f19" (.cons (.name "a0") (.cons x .nil))) = some (.int (rdU32 st off)) :=
        fun {x off} hx hle => eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hx eb_nil))
          (by simp only [g_f19, onBytes_eq, onNat_eq, show off + 4 ≤ st.length by omega, ↓reduceIte])
      have mk19m : ∀ {x : SExpr} {off : Nat}, evalBody (only A) e x = some (.int off) →
          off + 4 ≤ 64 →
          evalBody (only A) e (.call "f19" (.cons (.name "a1") (.cons x .nil))) = some (.int (rdU32 msg off)) :=
        fun {x off} hx hle => eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
          (eb_cons ha1 (eb_cons hx eb_nil))
          (by simp only [g_f19, onBytes_eq, onNat_eq, show off + 4 ≤ msg.length by omega, ↓reduceIte])
      have hw0 := mk19s (eb_mul (eb_num 4) hd_e) (by omega)
      have hw1 := mk19s (eb_mul (eb_num 4) (eb_add (eb_num 4) (eb_mod (eb_add hd_e (eb_num 1)) (eb_num 4) (by decide)))) (by omega)
      have hw2 := mk19s (eb_mul (eb_num 4) (eb_add (eb_num 8) (eb_mod (eb_add hd_e (eb_num 2)) (eb_num 4) (by decide)))) (by omega)
      have hw3 := mk19s (eb_mul (eb_num 4) (eb_add (eb_num 12) (eb_mod (eb_add hd_e (eb_num 3)) (eb_num 4) (by decide)))) (by omega)
      have hm0 := mk19m (eb_add (eb_num 32) (eb_mul (eb_num 8) hd_e)) (by omega)
      have hm1 := mk19m (eb_add (eb_add (eb_num 32) (eb_mul (eb_num 8) hd_e)) (eb_num 4)) (by omega)
      exact eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons hw0 (eb_cons hw1 (eb_cons hw2 (eb_cons hw3 (eb_cons hm0 (eb_cons hm1 (eb_cons (eb_div ha2 (eb_num 4) (by decide)) eb_nil)))))))
        (by simp only [g_f13, onNat_eq]; rfl)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f12] at hs

theorem vc_f10 {ds : List Def} (sh : Shape ds) : ValidCall ds "f10" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f10) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨j, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with h3; subst h3
      have hd := sh.find d_f10 (by simp [expectedDefs])
      refine (Value.call (f := "f10") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f11", "f12"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f11 sh
        · exact vc_f12 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .bytes msg), ("a2", .int j)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int j) := rfl
      have hdw := eb_only_call (f := "f12") (g := g_f12) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons (eb_div ha2 (eb_num 4) (by decide)) eb_nil)))
        (by simp only [g_f12, onBytes_eq, onNat_eq, hc.1, hc.2.1, show j / 4 < 16 by omega, and_self, ↓reduceIte]; rfl)
      exact eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
        (eb_cons hdw (eb_cons (eb_mod ha2 (eb_num 4) (by decide)) eb_nil))
        (by simp only [g_f11, onNat_eq]; rfl)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f10] at hs

theorem vc_f9 {ds : List Def} (sh : Shape ds) : ValidCall ds "f9" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f9) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f9 (by simp [expectedDefs])
      refine (Value.call (f := "f9") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 64 (diagByte st msg)
      intro i hi
      have hO : OracleOk ds (only ["f10"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f10 sh
      apply evalBody_sound hO
      exact eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f10"]) [("v0", .int i), ("a0", .bytes st), ("a1", .bytes msg)] (.name "a0") = some (.bytes st) from rfl)
          (eb_cons (show evalBody (only ["f10"]) [("v0", .int i), ("a0", .bytes st), ("a1", .bytes msg)] (.name "a1") = some (.bytes msg) from rfl)
            (eb_cons (show evalBody (only ["f10"]) [("v0", .int i), ("a0", .bytes st), ("a1", .bytes msg)] (.name "v0") = some (.int i) from rfl) eb_nil)))
        (by simp only [g_f10, onBytes_eq, onNat_eq, hc.1, hc.2, hi, and_self, ↓reduceIte])
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f9] at hs

theorem vc_f23 {ds : List Def} (sh : Shape ds) : ValidCall ds "f23" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f23) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨col, rfl, h3⟩ := onNat_elim h2
    obtain ⟨w, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hc; injection h4 with h4; subst h4
      have hd := sh.find d_f23 (by simp [expectedDefs])
      refine (Value.call (f := "f23") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f13", "f19"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f13 sh
        · exact vc_f19 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .bytes msg), ("a2", .int col), ("a3", .int w)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int col) := rfl
      have ha3 : evalBody (only A) e (.name "a3") = some (.int w) := rfl
      have mk19s : ∀ {x : SExpr} {off : Nat}, evalBody (only A) e x = some (.int off) →
          off + 4 ≤ 64 →
          evalBody (only A) e (.call "f19" (.cons (.name "a0") (.cons x .nil))) = some (.int (rdU32 st off)) :=
        fun {x off} hx hle => eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hx eb_nil))
          (by simp only [g_f19, onBytes_eq, onNat_eq, show off + 4 ≤ st.length by omega, ↓reduceIte])
      have mk19m : ∀ {x : SExpr} {off : Nat}, evalBody (only A) e x = some (.int off) →
          off + 4 ≤ 64 →
          evalBody (only A) e (.call "f19" (.cons (.name "a1") (.cons x .nil))) = some (.int (rdU32 msg off)) :=
        fun {x off} hx hle => eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
          (eb_cons ha1 (eb_cons hx eb_nil))
          (by simp only [g_f19, onBytes_eq, onNat_eq, show off + 4 ≤ msg.length by omega, ↓reduceIte])
      have hw0 := mk19s (eb_mul (eb_num 4) ha2) (by omega)
      have hw1 := mk19s (eb_mul (eb_num 4) (eb_add ha2 (eb_num 4))) (by omega)
      have hw2 := mk19s (eb_mul (eb_num 4) (eb_add ha2 (eb_num 8))) (by omega)
      have hw3 := mk19s (eb_mul (eb_num 4) (eb_add ha2 (eb_num 12))) (by omega)
      have hm0 := mk19m (eb_mul (eb_num 8) ha2) (by omega)
      have hm1 := mk19m (eb_add (eb_mul (eb_num 8) ha2) (eb_num 4)) (by omega)
      exact eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons hw0 (eb_cons hw1 (eb_cons hw2 (eb_cons hw3 (eb_cons hm0 (eb_cons hm1 (eb_cons ha3 eb_nil)))))))
        (by simp only [g_f13, onNat_eq]; rfl)
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f23] at hs

theorem vc_f22 {ds : List Def} (sh : Shape ds) : ValidCall ds "f22" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f22) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨j, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with h3; subst h3
      have hd := sh.find d_f22 (by simp [expectedDefs])
      refine (Value.call (f := "f22") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f11", "f23"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f11 sh
        · exact vc_f23 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .bytes msg), ("a2", .int j)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int j) := rfl
      have hcw := eb_only_call (f := "f23") (g := g_f23) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons (eb_mod (eb_div ha2 (eb_num 4) (by decide)) (eb_num 4) (by decide))
          (eb_cons (eb_div (eb_div ha2 (eb_num 4) (by decide)) (eb_num 4) (by decide)) eb_nil))))
        (by simp only [g_f23, onBytes_eq, onNat_eq, hc.1, hc.2.1, Nat.mod_lt _ (by decide : 0 < 4), and_self, ↓reduceIte]; rfl)
      exact eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
        (eb_cons hcw (eb_cons (eb_mod ha2 (eb_num 4) (by decide)) eb_nil))
        (by simp only [g_f11, onNat_eq]; rfl)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f22] at hs

theorem vc_f21 {ds : List Def} (sh : Shape ds) : ValidCall ds "f21" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f21) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f21 (by simp [expectedDefs])
      refine (Value.call (f := "f21") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 64 (colByte st msg)
      intro i hi
      have hO : OracleOk ds (only ["f22"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f22 sh
      apply evalBody_sound hO
      exact eb_only_call (f := "f22") (g := g_f22) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f22"]) [("v0", .int i), ("a0", .bytes st), ("a1", .bytes msg)] (.name "a0") = some (.bytes st) from rfl)
          (eb_cons (show evalBody (only ["f22"]) [("v0", .int i), ("a0", .bytes st), ("a1", .bytes msg)] (.name "a1") = some (.bytes msg) from rfl)
            (eb_cons (show evalBody (only ["f22"]) [("v0", .int i), ("a0", .bytes st), ("a1", .bytes msg)] (.name "v0") = some (.int i) from rfl) eb_nil)))
        (by simp only [g_f22, onBytes_eq, onNat_eq, hc.1, hc.2, hi, and_self, ↓reduceIte])
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f21] at hs

theorem vc_f8 {ds : List Def} (sh : Shape ds) : ValidCall ds "f8" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f8) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f8 (by simp [expectedDefs])
      refine (Value.call (f := "f8") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f9", "f21"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f9 sh
        · exact vc_f21 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .bytes msg)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have hcol := eb_only_call (f := "f21") (g := g_f21) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 eb_nil))
        (by simp only [g_f21, onBytes_eq, hc.1, hc.2, and_self, ↓reduceIte]; rfl)
      exact eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
        (eb_cons hcol (eb_cons ha1 eb_nil))
        (by simp only [g_f9, onBytes_eq, colBytes_length, hc.2, and_self, ↓reduceIte]; rfl)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f8] at hs

theorem vc_f26 {ds : List Def} (sh : Shape ds) : ValidCall ds "f26" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f26) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f26] at hs
    obtain ⟨k, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f26 (by simp [expectedDefs])
    refine (Value.call (f := "f26") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int k)] (.name "a0") = some (.int k) := rfl
    unfold permIdx
    exact eb_ite_nat (eb_eq ha0 (eb_num 0)) (fun _ => eb_num 2) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 1)) (fun _ => eb_num 6) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 2)) (fun _ => eb_num 3) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 3)) (fun _ => eb_num 10) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 4)) (fun _ => eb_num 7) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 5)) (fun _ => eb_num 0) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 6)) (fun _ => eb_num 4) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 7)) (fun _ => eb_num 13) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 8)) (fun _ => eb_num 1) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 9)) (fun _ => eb_num 11) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 10)) (fun _ => eb_num 12) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 11)) (fun _ => eb_num 5) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 12)) (fun _ => eb_num 9) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 13)) (fun _ => eb_num 14) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 14)) (fun _ => eb_num 15) (fun _ => eb_num 8)
  | [] | _ :: _ :: _ => simp [g_f26] at hs

theorem vc_f25 {ds : List Def} (sh : Shape ds) : ValidCall ds "f25" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f25) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨msg, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨j, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f25 (by simp [expectedDefs])
      refine (Value.call (f := "f25") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hO : OracleOk ds (only ["f26"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f26 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes msg), ("a1", .int j)]
      have ha0 : evalBody (only ["f26"]) e (.name "a0") = some (.bytes msg) := rfl
      have ha1 : evalBody (only ["f26"]) e (.name "a1") = some (.int j) := rfl
      have hp := eb_only_call (f := "f26") (g := g_f26) (by decide) (by decide) rfl
        (eb_cons (eb_div ha1 (eb_num 4) (by decide)) eb_nil)
        (by simp only [g_f26, onNat_eq]; rfl)
      have hplt := permIdx_lt (j / 4)
      have hmod : j % 4 < 4 := Nat.mod_lt _ (by decide)
      exact eb_idx ha0 (eb_add (eb_mul (eb_num 4) hp) (eb_mod ha1 (eb_num 4) (by decide))) (by omega)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f25] at hs

theorem vc_f24 {ds : List Def} (sh : Shape ds) : ValidCall ds "f24" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f24) rfl] at hs
  match vs with
  | [v0] =>
    obtain ⟨msg, rfl, h1⟩ := onBytes_elim hs
    split at h1
    · rename_i hlen; injection h1 with h1; subst h1
      have hd := sh.find d_f24 (by simp [expectedDefs])
      refine (Value.call (f := "f24") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 64 (permByte msg)
      intro i hi
      have hO : OracleOk ds (only ["f25"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f25 sh
      apply evalBody_sound hO
      exact eb_only_call (f := "f25") (g := g_f25) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f25"]) [("v0", .int i), ("a0", .bytes msg)] (.name "a0") = some (.bytes msg) from rfl)
          (eb_cons (show evalBody (only ["f25"]) [("v0", .int i), ("a0", .bytes msg)] (.name "v0") = some (.int i) from rfl) eb_nil))
        (by simp only [g_f25, onBytes_eq, onNat_eq, hlen, hi, and_self, ↓reduceIte])
    · simp at h1
  | [] | _ :: _ :: _ => simp [g_f24] at hs

theorem vc_f7 {ds : List Def} (sh : Shape ds) : ValidCall ds "f7" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f7) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨st, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f7 (by simp [expectedDefs])
      refine (Value.call (f := "f7") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f8", "f24"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f8 sh
        · exact vc_f24 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes st), ("a1", .bytes msg)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes st) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have mk8 : ∀ {sx mx : SExpr} {sb mb : List Nat},
          evalBody (only A) e sx = some (.bytes sb) → evalBody (only A) e mx = some (.bytes mb) →
          sb.length = 64 → mb.length = 64 →
          evalBody (only A) e (.call "f8" (.cons sx (.cons mx .nil))) = some (.bytes (roundBytes sb mb)) :=
        fun hsx hmx hls hlm => eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
          (eb_cons hsx (eb_cons hmx eb_nil)) (by simp only [g_f8, onBytes_eq, hls, hlm, and_self, ↓reduceIte])
      have mk24 : ∀ {mx : SExpr} {mb : List Nat},
          evalBody (only A) e mx = some (.bytes mb) → mb.length = 64 →
          evalBody (only A) e (.call "f24" (.cons mx .nil)) = some (.bytes (permBytes mb)) :=
        fun hmx hlm => eb_only_call (f := "f24") (g := g_f24) (by decide) (by decide) rfl
          (eb_cons hmx eb_nil) (by simp only [g_f24, onBytes_eq, hlm, ↓reduceIte])
      have hs1 := mk8 ha0 ha1 hc.1 hc.2
      have hm1 := mk24 ha1 hc.2
      have hs2 := mk8 hs1 hm1 (roundBytes_length _ _) (permBytes_length _)
      have hm2 := mk24 hm1 (permBytes_length _)
      have hs3 := mk8 hs2 hm2 (roundBytes_length _ _) (permBytes_length _)
      have hm3 := mk24 hm2 (permBytes_length _)
      have hs4 := mk8 hs3 hm3 (roundBytes_length _ _) (permBytes_length _)
      have hm4 := mk24 hm3 (permBytes_length _)
      have hs5 := mk8 hs4 hm4 (roundBytes_length _ _) (permBytes_length _)
      have hm5 := mk24 hm4 (permBytes_length _)
      have hs6 := mk8 hs5 hm5 (roundBytes_length _ _) (permBytes_length _)
      have hm6 := mk24 hm5 (permBytes_length _)
      exact mk8 hs6 hm6 (roundBytes_length _ _) (permBytes_length _)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f7] at hs

theorem vc_f30 {ds : List Def} (sh : Shape ds) : ValidCall ds "f30" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f30) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f30] at hs
    obtain ⟨k, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f30 (by simp [expectedDefs])
    refine (Value.call (f := "f30") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int k)] (.name "a0") = some (.int k) := rfl
    unfold ivWord
    exact eb_ite_nat (eb_eq ha0 (eb_num 0)) (fun _ => eb_num 1779033703) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 1)) (fun _ => eb_num 3144134277) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 2)) (fun _ => eb_num 1013904242) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 3)) (fun _ => eb_num 2773480762) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 4)) (fun _ => eb_num 1359893119) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 5)) (fun _ => eb_num 2600822924) fun _ =>
      eb_ite_nat (eb_eq ha0 (eb_num 6)) (fun _ => eb_num 528734635) (fun _ => eb_num 1541459225)
  | [] | _ :: _ :: _ => simp [g_f30] at hs

theorem vc_f29 {ds : List Def} (sh : Shape ds) : ValidCall ds "f29" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f29) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨cv, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨t, rfl, h2⟩ := onNat_elim h1
    obtain ⟨blen, rfl, h3⟩ := onNat_elim h2
    obtain ⟨fl, rfl, h4⟩ := onNat_elim h3
    obtain ⟨k, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hc; injection h5 with h5; subst h5
      have hd := sh.find d_f29 (by simp [expectedDefs])
      refine (Value.call (f := "f29") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f19", "f30"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f19 sh
        · exact vc_f30 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes cv), ("a1", .int t),
        ("a2", .int blen), ("a3", .int fl), ("a4", .int k)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes cv) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.int t) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int blen) := rfl
      have ha3 : evalBody (only A) e (.name "a3") = some (.int fl) := rfl
      have ha4 : evalBody (only A) e (.name "a4") = some (.int k) := rfl
      unfold initStWord
      refine eb_ite_nat (eb_lt ha4 (eb_num 8))
        (fun hlt => eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons (eb_mul (eb_num 4) ha4) eb_nil))
          (by simp only [g_f19, onBytes_eq, onNat_eq, show 4 * k + 4 ≤ cv.length by omega, ↓reduceIte]))
        fun hge8 => ?_
      refine eb_ite_nat (eb_lt ha4 (eb_num 12))
        (fun _ => eb_only_call (f := "f30") (g := g_f30) (by decide) (by decide) rfl
          (eb_cons (eb_sub ha4 (eb_num 8) (by omega)) eb_nil)
          (by simp only [g_f30, onNat_eq]))
        fun _ => ?_
      exact eb_ite_nat (eb_eq ha4 (eb_num 12))
        (fun _ => eb_mod ha1 (eb_num 4294967296) (by decide))
        fun _ => eb_ite_nat (eb_eq ha4 (eb_num 13))
          (fun _ => eb_mod (eb_div ha1 (eb_num 4294967296) (by decide)) (eb_num 4294967296) (by decide))
          fun _ => eb_ite_nat (eb_eq ha4 (eb_num 14))
            (fun _ => eb_mod ha2 (eb_num 4294967296) (by decide))
            fun _ => eb_mod ha3 (eb_num 4294967296) (by decide)
    · simp at h5
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f29] at hs

theorem vc_f28 {ds : List Def} (sh : Shape ds) : ValidCall ds "f28" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f28) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨cv, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨t, rfl, h2⟩ := onNat_elim h1
    obtain ⟨blen, rfl, h3⟩ := onNat_elim h2
    obtain ⟨fl, rfl, h4⟩ := onNat_elim h3
    obtain ⟨j, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hc; injection h5 with h5; subst h5
      have hd := sh.find d_f28 (by simp [expectedDefs])
      refine (Value.call (f := "f28") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f11", "f29"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact vc_f11 sh
        · exact vc_f29 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes cv), ("a1", .int t),
        ("a2", .int blen), ("a3", .int fl), ("a4", .int j)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes cv) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.int t) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int blen) := rfl
      have ha3 : evalBody (only A) e (.name "a3") = some (.int fl) := rfl
      have ha4 : evalBody (only A) e (.name "a4") = some (.int j) := rfl
      have hw := eb_only_call (f := "f29") (g := g_f29) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons (eb_div ha4 (eb_num 4) (by decide)) eb_nil)))))
        (by simp only [g_f29, onBytes_eq, onNat_eq, hc.1, show j / 4 < 16 by omega, and_self, ↓reduceIte]; rfl)
      exact eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
        (eb_cons hw (eb_cons (eb_mod ha4 (eb_num 4) (by decide)) eb_nil))
        (by simp only [g_f11, onNat_eq]; rfl)
    · simp at h5
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f28] at hs

theorem vc_f27 {ds : List Def} (sh : Shape ds) : ValidCall ds "f27" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f27) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨cv, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨t, rfl, h2⟩ := onNat_elim h1
    obtain ⟨blen, rfl, h3⟩ := onNat_elim h2
    obtain ⟨fl, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hlen; injection h4 with h4; subst h4
      have hd := sh.find d_f27 (by simp [expectedDefs])
      refine (Value.call (f := "f27") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 64 (initStByte cv t blen fl)
      intro i hi
      have hO : OracleOk ds (only ["f28"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f28 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("v0", .int i), ("a0", .bytes cv),
        ("a1", .int t), ("a2", .int blen), ("a3", .int fl)]
      exact eb_only_call (f := "f28") (g := g_f28) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f28"]) e (.name "a0") = some (.bytes cv) from rfl)
          (eb_cons (show evalBody (only ["f28"]) e (.name "a1") = some (.int t) from rfl)
            (eb_cons (show evalBody (only ["f28"]) e (.name "a2") = some (.int blen) from rfl)
              (eb_cons (show evalBody (only ["f28"]) e (.name "a3") = some (.int fl) from rfl)
                (eb_cons (show evalBody (only ["f28"]) e (.name "v0") = some (.int i) from rfl) eb_nil)))))
        (by simp only [g_f28, onBytes_eq, onNat_eq, hlen, hi, and_self, ↓reduceIte])
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f27] at hs

theorem vc_f4 {ds : List Def} (sh : Shape ds) : ValidCall ds "f4" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f4) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨cv, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨msg, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨t, rfl, h3⟩ := onNat_elim h2
    obtain ⟨blen, rfl, h4⟩ := onNat_elim h3
    obtain ⟨fl, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hc; injection h5 with h5; subst h5
      have hd := sh.find d_f4 (by simp [expectedDefs])
      refine (Value.call (f := "f4") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f5", "f7", "f27"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact vc_f5 sh
        · exact vc_f7 sh
        · exact vc_f27 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes cv), ("a1", .bytes msg),
        ("a2", .int t), ("a3", .int blen), ("a4", .int fl)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes cv) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.bytes msg) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int t) := rfl
      have ha3 : evalBody (only A) e (.name "a3") = some (.int blen) := rfl
      have ha4 : evalBody (only A) e (.name "a4") = some (.int fl) := rfl
      have hinit := eb_only_call (f := "f27") (g := g_f27) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 eb_nil))))
        (by simp only [g_f27, onBytes_eq, onNat_eq, hc.1, ↓reduceIte]; rfl)
      have hr7 := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons hinit (eb_cons ha1 eb_nil))
        (by simp only [g_f7, onBytes_eq, initStBytes_length, hc.2, and_self, ↓reduceIte]; rfl)
      exact eb_only_call (f := "f5") (g := g_f5) (by decide) (by decide) rfl
        (eb_cons hr7 eb_nil)
        (by simp only [g_f5, onBytes_eq, rounds7_length, ↓reduceIte]; rfl)
    · simp at h5
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f4] at hs

theorem vc_f32 {ds : List Def} (sh : Shape ds) : ValidCall ds "f32" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f32) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f32] at hs
    obtain ⟨j, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f32 (by simp [expectedDefs])
    refine (Value.call (f := "f32") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let A : List String := ["f11", "f30"]
    have hO : OracleOk ds (only A) := only_ok fun f hf => by
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact vc_f11 sh
      · exact vc_f30 sh
    apply evalBody_sound hO
    have ha0 : evalBody (only A) [("a0", .int j)] (.name "a0") = some (.int j) := rfl
    have hiv := eb_only_call (f := "f30") (g := g_f30) (by decide) (by decide) rfl
      (eb_cons (eb_div ha0 (eb_num 4) (by decide)) eb_nil)
      (by simp only [g_f30, onNat_eq]; rfl)
    exact eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
      (eb_cons hiv (eb_cons (eb_mod ha0 (eb_num 4) (by decide)) eb_nil))
      (by simp only [g_f11, onNat_eq]; rfl)
  | [] | _ :: _ :: _ => simp [g_f32] at hs

theorem vc_f31 {ds : List Def} (sh : Shape ds) : ValidCall ds "f31" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f31) rfl] at hs
  match vs with
  | [] =>
    dsimp only [g_f31] at hs; injection hs with hs; subst hs
    have hd := sh.find d_f31 (by simp [expectedDefs])
    refine (Value.call (f := "f31") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply value_each_bytes 32 ivByte
    intro i _
    have hO : OracleOk ds (only ["f32"]) := only_ok fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf; exact vc_f32 sh
    apply evalBody_sound hO
    exact eb_only_call (f := "f32") (g := g_f32) (by decide) (by decide) rfl
      (eb_cons (show evalBody (only ["f32"]) [("v0", .int i)] (.name "v0") = some (.int i) from rfl) eb_nil)
      (by simp only [g_f32, onNat_eq])
  | _ :: _ => simp [g_f31] at hs

theorem vc_f34 {ds : List Def} (sh : Shape ds) : ValidCall ds "f34" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f34) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨l, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨r, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨j, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with h3; subst h3
      have hd := sh.find d_f34 (by simp [expectedDefs])
      refine (Value.call (f := "f34") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes l), ("a1", .bytes r), ("a2", .int j)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes l) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.bytes r) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int j) := rfl
      unfold cat64Byte
      exact eb_ite_nat (eb_lt ha2 (eb_num 32))
        (fun hlt => eb_idx ha0 ha2 (by omega))
        (fun hge => eb_idx ha1 (eb_sub ha2 (eb_num 32) (by omega)) (by omega))
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f34] at hs

theorem vc_f33 {ds : List Def} (sh : Shape ds) : ValidCall ds "f33" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f33) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨l, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨r, rfl, h2⟩ := onBytes_elim h1
    split at h2
    · rename_i hc; injection h2 with h2; subst h2
      have hd := sh.find d_f33 (by simp [expectedDefs])
      refine (Value.call (f := "f33") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 64 (cat64Byte l r)
      intro i hi
      have hO : OracleOk ds (only ["f34"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f34 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("v0", .int i), ("a0", .bytes l), ("a1", .bytes r)]
      exact eb_only_call (f := "f34") (g := g_f34) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f34"]) e (.name "a0") = some (.bytes l) from rfl)
          (eb_cons (show evalBody (only ["f34"]) e (.name "a1") = some (.bytes r) from rfl)
            (eb_cons (show evalBody (only ["f34"]) e (.name "v0") = some (.int i) from rfl) eb_nil)))
        (by simp only [g_f34, onBytes_eq, onNat_eq, hc.1, hc.2, hi, and_self, ↓reduceIte])
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f33] at hs

theorem vc_f36 {ds : List Def} (sh : Shape ds) : ValidCall ds "f36" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f36) rfl] at hs
  match vs with
  | [v0] =>
    dsimp only [g_f36] at hs
    obtain ⟨n, rfl, h1⟩ := onNat_elim hs
    injection h1 with h1; subst h1
    have hd := sh.find d_f36 (by simp [expectedDefs])
    refine (Value.call (f := "f36") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    have ha0 : evalBody emptyOracle [("a0", .int n)] (.name "a0") = some (.int n) := rfl
    unfold splitChunks
    exact eb_ite_nat (eb_gt ha0 (eb_num 524288)) (fun _ => eb_num 512) fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 262144)) (fun _ => eb_num 256) fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 131072)) (fun _ => eb_num 128) fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 65536))  (fun _ => eb_num 64)  fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 32768))  (fun _ => eb_num 32)  fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 16384))  (fun _ => eb_num 16)  fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 8192))   (fun _ => eb_num 8)   fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 4096))   (fun _ => eb_num 4)   fun _ =>
      eb_ite_nat (eb_gt ha0 (eb_num 2048))   (fun _ => eb_num 2)   (fun _ => eb_num 1)
  | [] | _ :: _ :: _ => simp [g_f36] at hs

theorem vc_f39 {ds : List Def} (sh : Shape ds) : ValidCall ds "f39" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f39) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨rem, rfl, h3⟩ := onNat_elim h2
    obtain ⟨i, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hc; injection h4 with h4; subst h4
      have hd := sh.find d_f39 (by simp [expectedDefs])
      refine (Value.call (f := "f39") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply evalBody_sound (emptyOracle_ok ds)
      let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int rem), ("a3", .int i)]
      have ha0 : evalBody emptyOracle e (.name "a0") = some (.bytes buf) := rfl
      have ha1 : evalBody emptyOracle e (.name "a1") = some (.int off) := rfl
      have ha2 : evalBody emptyOracle e (.name "a2") = some (.int rem) := rfl
      have ha3 : evalBody emptyOracle e (.name "a3") = some (.int i) := rfl
      unfold sliceByte
      exact eb_ite_nat (eb_lt ha3 ha2)
        (fun hlt => eb_idx ha0 (eb_add ha1 ha3) (by omega))
        (fun _ => eb_num 0)
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f39] at hs

theorem vc_f38 {ds : List Def} (sh : Shape ds) : ValidCall ds "f38" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f38) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨rem, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with h3; subst h3
      have hd := sh.find d_f38 (by simp [expectedDefs])
      refine (Value.call (f := "f38") (by decide) (by decide) hd rfl hargs _).mpr ?_
      apply value_each_bytes 64 (sliceByte buf off rem)
      intro i _
      have hO : OracleOk ds (only ["f39"]) := only_ok fun f hf => by
        simp only [List.mem_singleton] at hf; subst hf; exact vc_f39 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("v0", .int i), ("a0", .bytes buf), ("a1", .int off), ("a2", .int rem)]
      exact eb_only_call (f := "f39") (g := g_f39) (by decide) (by decide) rfl
        (eb_cons (show evalBody (only ["f39"]) e (.name "a0") = some (.bytes buf) from rfl)
          (eb_cons (show evalBody (only ["f39"]) e (.name "a1") = some (.int off) from rfl)
            (eb_cons (show evalBody (only ["f39"]) e (.name "a2") = some (.int rem) from rfl)
              (eb_cons (show evalBody (only ["f39"]) e (.name "v0") = some (.int i) from rfl) eb_nil))))
        (by simp only [g_f39, onBytes_eq, onNat_eq, hc, ↓reduceIte])
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f38] at hs

/-! ## Recursive chunk & Merkle-tree `ValidCall` proofs (`f37`, `f35`, `f3`, `f0`) -/

private theorem f37_rec {ds : List Def} (sh : Shape ds) :
    ∀ (rem : Nat) (cv buf : List Nat) (base off t isRoot : Nat),
      cv.length = 32 → base + off + rem ≤ buf.length →
      ∀ {env args}, Values ds env args
        [.bytes cv, .bytes buf, .int base, .int off, .int rem, .int t, .int isRoot] →
        Value ds env (.call "f37" args) (.bytes (chunkBytes cv buf base off rem t isRoot)) := by
  intro rem
  refine Nat.strongRecOn rem fun rem ih => ?_
  intro cv buf base off t isRoot hcv hbd env args hargs
  have hd := sh.find d_f37 (by simp [expectedDefs])
  refine (Value.call (f := "f37") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let A : List String := ["f4", "f38"]
  have hBase : OracleOk ds (only A) := only_ok fun f hf => by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact vc_f4 sh
    · exact vc_f38 sh
  let gself : List Val → Option Val := fun vs =>
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun cv' => onBytes v1 fun buf' => onNat v2 fun base' =>
      onNat v3 fun off' => onNat v4 fun rem' => onNat v5 fun t' => onNat v6 fun ir' =>
        if rem' < rem ∧ cv'.length = 32 ∧ base' + off' + rem' ≤ buf'.length then
          some (.bytes (chunkBytes cv' buf' base' off' rem' t' ir'))
        else none
    | _ => none
  have hO : OracleOk ds (ext (only A) "f37" gself) := ext_ok hBase fun vs val hv env' args' hargs' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6] =>
      obtain ⟨cv', rfl, h1⟩ := onBytes_elim hv
      obtain ⟨buf', rfl, h2⟩ := onBytes_elim h1
      obtain ⟨base', rfl, h3⟩ := onNat_elim h2
      obtain ⟨off', rfl, h4⟩ := onNat_elim h3
      obtain ⟨rem', rfl, h5⟩ := onNat_elim h4
      obtain ⟨t', rfl, h6⟩ := onNat_elim h5
      obtain ⟨ir', rfl, h7⟩ := onNat_elim h6
      split at h7
      · rename_i hc; injection h7 with h7; subst h7
        exact ih rem' hc.1 cv' buf' base' off' t' ir' hc.2.1 hc.2.2 hargs'
      · simp at h7
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at hv
  apply evalBody_sound hO
  let F := ext (only A) "f37" gself
  let e : List (String × Val) := [("a0", .bytes cv), ("a1", .bytes buf), ("a2", .int base),
    ("a3", .int off), ("a4", .int rem), ("a5", .int t), ("a6", .int isRoot)]
  have ha0 : evalBody F e (.name "a0") = some (.bytes cv) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.bytes buf) := rfl
  have ha2 : evalBody F e (.name "a2") = some (.int base) := rfl
  have ha3 : evalBody F e (.name "a3") = some (.int off) := rfl
  have ha4 : evalBody F e (.name "a4") = some (.int rem) := rfl
  have ha5 : evalBody F e (.name "a5") = some (.int t) := rfl
  have ha6 : evalBody F e (.name "a6") = some (.int isRoot) := rfl
  have hblk := eb_ext_only_call (allowed := A) (name := "f37") (gself := gself)
    (f := "f38") (g := g_f38) (by decide) (by decide) (by decide) rfl
    (eb_cons ha1 (eb_cons (eb_add ha2 ha3) (eb_cons ha4 eb_nil)))
    (by simp only [g_f38, onBytes_eq, onNat_eq, show base + off + rem ≤ buf.length by omega, ↓reduceIte]; rfl)
  have hfl0 := eb_ite_nat (eb_eq ha3 (eb_num 0)) (fun _ => eb_num 1) (fun _ => eb_num 0)
  have hflr := eb_ite_nat (eb_eq ha6 (eb_num 1)) (fun _ => eb_num 8) (fun _ => eb_num 0)
  rw [chunkBytes]
  by_cases hle : rem ≤ 64
  · simp only [hle, ↓reduceDIte]
    refine eb_ite_true (by have h := eb_le ha4 (eb_num 64); rw [decide_eq_true hle] at h; exact h) ?_
    exact eb_ext_only_call (allowed := A) (name := "f37") (gself := gself)
      (f := "f4") (g := g_f4) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons hblk (eb_cons ha5 (eb_cons ha4 (eb_cons (eb_add (eb_add hfl0 (eb_num 2)) hflr) eb_nil)))))
      (by simp only [g_f4, onBytes_eq, onNat_eq, hcv, block64_length, and_self, ↓reduceIte])
  · simp only [hle, ↓reduceDIte]
    refine eb_ite_false (by have h := eb_le ha4 (eb_num 64); rw [decide_eq_false hle] at h; exact h) ?_
    have hnxt := eb_ext_only_call (allowed := A) (name := "f37") (gself := gself)
      (f := "f4") (g := g_f4) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons hblk (eb_cons ha5 (eb_cons (eb_num 64) (eb_cons hfl0 eb_nil)))))
      (by simp only [g_f4, onBytes_eq, onNat_eq, hcv, block64_length, and_self, ↓reduceIte]; rfl)
    exact eb_ext_call (name := "f37") (g := gself) (by decide)
      (eb_cons hnxt (eb_cons ha1 (eb_cons ha2 (eb_cons (eb_add ha3 (eb_num 64))
        (eb_cons (eb_sub ha4 (eb_num 64) (by omega)) (eb_cons ha5 (eb_cons ha6 eb_nil)))))))
      (by simp only [gself, onBytes_eq, onNat_eq, compressBytes_length,
        show rem - 64 < rem by omega, show base + (off + 64) + (rem - 64) ≤ buf.length by omega,
        and_self, ↓reduceIte])

theorem vc_f37 {ds : List Def} (sh : Shape ds) : ValidCall ds "f37" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f37) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨cv, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨buf, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨base, rfl, h3⟩ := onNat_elim h2
    obtain ⟨off, rfl, h4⟩ := onNat_elim h3
    obtain ⟨rem, rfl, h5⟩ := onNat_elim h4
    obtain ⟨t, rfl, h6⟩ := onNat_elim h5
    obtain ⟨isRoot, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hc; injection h7 with h7; subst h7
      exact f37_rec sh rem cv buf base off t isRoot hc.1 hc.2 hargs
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f37] at hs

private theorem f35_rec {ds : List Def} (sh : Shape ds) :
    ∀ (td : Nat) (buf : List Nat) (off n : Nat),
      off + n ≤ buf.length → n ≤ 1048576 →
      ∀ {env args}, Values ds env args [.bytes buf, .int off, .int n, .int td] →
        Value ds env (.call "f35" args) (.bytes (b3TreeNode buf off n td)) := by
  intro td
  refine Nat.strongRecOn td fun td ih => ?_
  intro buf off n hbd hmax env args hargs
  have hd := sh.find d_f35 (by simp [expectedDefs])
  refine (Value.call (f := "f35") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let A : List String := ["f1", "f4", "f31", "f33", "f36", "f37"]
  have hBase : OracleOk ds (only A) := only_ok fun f hf => by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vc_f1 sh
    · exact vc_f4 sh
    · exact vc_f31 sh
    · exact vc_f33 sh
    · exact vc_f36 sh
    · exact vc_f37 sh
  let gself : List Val → Option Val := fun vs =>
    match vs with
    | [v0, v1, v2, v3] =>
      onBytes v0 fun buf' => onNat v1 fun off' => onNat v2 fun n' => onNat v3 fun td' =>
        if td' < td ∧ off' + n' ≤ buf'.length ∧ n' ≤ 1048576 then
          some (.bytes (b3TreeNode buf' off' n' td'))
        else none
    | _ => none
  have hO : OracleOk ds (ext (only A) "f35" gself) := ext_ok hBase fun vs val hv env' args' hargs' => by
    match vs with
    | [v0, v1, v2, v3] =>
      obtain ⟨buf', rfl, h1⟩ := onBytes_elim hv
      obtain ⟨off', rfl, h2⟩ := onNat_elim h1
      obtain ⟨n', rfl, h3⟩ := onNat_elim h2
      obtain ⟨td', rfl, h4⟩ := onNat_elim h3
      split at h4
      · rename_i hc; injection h4 with h4; subst h4
        exact ih td' hc.1 buf' off' n' hc.2.1 hc.2.2 hargs'
      · simp at h4
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at hv
  apply evalBody_sound hO
  let F := ext (only A) "f35" gself
  let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int n), ("a3", .int td)]
  have ha0 : evalBody F e (.name "a0") = some (.bytes buf) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.int off) := rfl
  have ha2 : evalBody F e (.name "a2") = some (.int n) := rfl
  have ha3 : evalBody F e (.name "a3") = some (.int td) := rfl
  have hiv := eb_ext_only_call (allowed := A) (name := "f35") (gself := gself) (env := e)
    (f := "f31") (g := g_f31) (by decide) (by decide) (by decide) rfl (eb_nil (F := F) (env := e))
    (show g_f31 [] = some (.bytes ivBytes) from rfl)
  rw [b3TreeNode]
  by_cases h1 : n ≤ 1024
  · simp only [h1, ↓reduceDIte]
    refine eb_ite_true (by have h := eb_le ha2 (eb_num 1024); rw [decide_eq_true h1] at h; exact h) ?_
    exact eb_ext_only_call (allowed := A) (name := "f35") (gself := gself)
      (f := "f37") (g := g_f37) (by decide) (by decide) (by decide) rfl
      (eb_cons hiv (eb_cons ha0 (eb_cons ha1 (eb_cons (eb_num 0)
        (eb_cons ha2 (eb_cons (eb_mod ha3 (eb_num 65536) (by decide)) (eb_cons (eb_num 0) eb_nil)))))))
      (by simp only [g_f37, onBytes_eq, onNat_eq, ivBytes_length, show off + 0 + n ≤ buf.length by omega, and_self, ↓reduceIte])
  · simp only [h1, ↓reduceDIte]
    refine eb_ite_false (by have h := eb_le ha2 (eb_num 1024); rw [decide_eq_false h1] at h; exact h) ?_
    by_cases h2 : td < 65536
    · simp only [h2, ↓reduceDIte]
      refine eb_ite_true (by have h := eb_lt ha3 (eb_num 65536); rw [decide_eq_true h2] at h; exact h) ?_
      exact eb_ext_only_call (allowed := A) (name := "f35") (gself := gself)
        (f := "f1") (g := g_f1) (by decide) (by decide) (by decide) rfl eb_nil (show g_f1 [] = some (.bytes zero32Bytes) from rfl)
    · simp only [h2, ↓reduceDIte]
      refine eb_ite_false (by have h := eb_lt ha3 (eb_num 65536); rw [decide_eq_false h2] at h; exact h) ?_
      have hsc := eb_ext_only_call (allowed := A) (name := "f35") (gself := gself)
        (f := "f36") (g := g_f36) (by decide) (by decide) (by decide) rfl
        (eb_cons ha2 eb_nil) (by simp only [g_f36, onNat_eq]; rfl)
      have hclt := splitChunks_lt_n n (by omega) hmax
      have hcle := splitChunks_le_512' n
      have hhalf := eb_mul (eb_num 1024) hsc
      have htd1 := eb_sub ha3 (eb_num 65536) (by omega)
      have hleft := eb_ext_call (name := "f35") (g := gself) (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons hhalf (eb_cons htd1 eb_nil))))
        (by simp only [gself, onBytes_eq, onNat_eq, show td - 65536 < td by omega,
          show off + 1024 * splitChunks n ≤ buf.length by omega,
          show 1024 * splitChunks n ≤ 1048576 by omega, and_self, ↓reduceIte]; rfl)
      have hright := eb_ext_call (name := "f35") (g := gself) (by decide)
        (eb_cons ha0 (eb_cons (eb_add ha1 hhalf)
          (eb_cons (eb_sub ha2 hhalf (by omega)) (eb_cons (eb_add htd1 hsc) eb_nil))))
        (by simp only [gself, onBytes_eq, onNat_eq, show td - 65536 + splitChunks n < td by omega,
          show off + 1024 * splitChunks n + (n - 1024 * splitChunks n) ≤ buf.length by omega,
          show n - 1024 * splitChunks n ≤ 1048576 by omega, and_self, ↓reduceIte]; rfl)
      have hcat := eb_ext_only_call (allowed := A) (name := "f35") (gself := gself)
        (f := "f33") (g := g_f33) (by decide) (by decide) (by decide) rfl
        (eb_cons hleft (eb_cons hright eb_nil))
        (by simp only [g_f33, onBytes_eq, b3TreeNode_length, and_self, ↓reduceIte]; rfl)
      exact eb_ext_only_call (allowed := A) (name := "f35") (gself := gself)
        (f := "f4") (g := g_f4) (by decide) (by decide) (by decide) rfl
        (eb_cons hiv (eb_cons hcat (eb_cons (eb_num 0) (eb_cons (eb_num 64) (eb_cons (eb_num 4) eb_nil)))))
        (by simp only [g_f4, onBytes_eq, onNat_eq, ivBytes_length, cat64Bytes_length, and_self, ↓reduceIte])

theorem vc_f35 {ds : List Def} (sh : Shape ds) : ValidCall ds "f35" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f35) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨n, rfl, h3⟩ := onNat_elim h2
    obtain ⟨td, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hc; injection h4 with h4; subst h4
      exact f35_rec sh td buf off n hc.1 hc.2 hargs
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f35] at hs

theorem vc_f3 {ds : List Def} (sh : Shape ds) : ValidCall ds "f3" := by
  intro vs val hs env args hargs
  rw [specOf_lookup (g := g_f3) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨buf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨n, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with h3; subst h3
      have hd := sh.find d_f3 (by simp [expectedDefs])
      refine (Value.call (f := "f3") (by decide) (by decide) hd rfl hargs _).mpr ?_
      let A : List String := ["f4", "f31", "f33", "f35", "f36", "f37"]
      have hO : OracleOk ds (only A) := only_ok fun f hf => by
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · exact vc_f4 sh
        · exact vc_f31 sh
        · exact vc_f33 sh
        · exact vc_f35 sh
        · exact vc_f36 sh
        · exact vc_f37 sh
      apply evalBody_sound hO
      let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int n)]
      have ha0 : evalBody (only A) e (.name "a0") = some (.bytes buf) := rfl
      have ha1 : evalBody (only A) e (.name "a1") = some (.int off) := rfl
      have ha2 : evalBody (only A) e (.name "a2") = some (.int n) := rfl
      have hiv := eb_only_call (allowed := A) (env := e) (f := "f31") (g := g_f31)
        (by decide) (by decide) rfl (eb_nil (F := only A) (env := e))
        (show g_f31 [] = some (.bytes ivBytes) from rfl)
      unfold b3TreeRoot
      refine eb_ite_bytes (eb_le ha2 (eb_num 1024)) (fun _ => ?_) (fun hgt => ?_)
      · exact eb_only_call (f := "f37") (g := g_f37) (by decide) (by decide) rfl
          (eb_cons hiv (eb_cons ha0 (eb_cons ha1 (eb_cons (eb_num 0)
            (eb_cons ha2 (eb_cons (eb_num 0) (eb_cons (eb_num 1) eb_nil)))))))
          (by simp only [g_f37, onBytes_eq, onNat_eq, ivBytes_length, show off + 0 + n ≤ buf.length by omega, and_self, ↓reduceIte])
      · have hsc := eb_only_call (f := "f36") (g := g_f36) (by decide) (by decide) rfl
          (eb_cons ha2 eb_nil) (by simp only [g_f36, onNat_eq]; rfl)
        have hclt := splitChunks_lt_n n (by omega) hc.2
        have hhalf := eb_mul (eb_num 1024) hsc
        have hleft := eb_only_call (f := "f35") (g := g_f35) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons ha1 (eb_cons hhalf (eb_cons (eb_num 589824) eb_nil))))
          (by simp only [g_f35, onBytes_eq, onNat_eq,
            show off + 1024 * splitChunks n ≤ buf.length by omega,
            show 1024 * splitChunks n ≤ 1048576 by omega, and_self, ↓reduceIte]; rfl)
        have hright := eb_only_call (f := "f35") (g := g_f35) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons (eb_add ha1 hhalf)
            (eb_cons (eb_sub ha2 hhalf (by omega)) (eb_cons (eb_add (eb_num 589824) hsc) eb_nil))))
          (by simp only [g_f35, onBytes_eq, onNat_eq,
            show off + 1024 * splitChunks n + (n - 1024 * splitChunks n) ≤ buf.length by omega,
            show n - 1024 * splitChunks n ≤ 1048576 by omega, and_self, ↓reduceIte]; rfl)
        have hcat := eb_only_call (f := "f33") (g := g_f33) (by decide) (by decide) rfl
          (eb_cons hleft (eb_cons hright eb_nil))
          (by simp only [g_f33, onBytes_eq, b3TreeNode_length, and_self, ↓reduceIte]; rfl)
        exact eb_only_call (f := "f4") (g := g_f4) (by decide) (by decide) rfl
          (eb_cons hiv (eb_cons hcat (eb_cons (eb_num 0) (eb_cons (eb_num 64) (eb_cons (eb_num 12) eb_nil)))))
          (by simp only [g_f4, onBytes_eq, onNat_eq, ivBytes_length, cat64Bytes_length, and_self, ↓reduceIte])
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f3] at hs

/-- Top-level bridge theorem for `b3_slice.ode`:
    under `Shape ds`, the canonical entry contract definition `f0(buf, off, n)`
    evaluates to `Val.bytes (b3SliceDigest buf off n)`. -/
theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)}
    {args : SExpr} (buf : List Nat) (off n : Nat)
    (hargs : Values ds env args [.bytes buf, .int off, .int n]) :
    Value ds env (.call "f0" args) (.bytes (b3SliceDigest buf off n)) := by
  have hd := sh.find d_f0 (by simp [expectedDefs])
  refine (Value.call (f := "f0") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let A : List String := ["f1", "f3"]
  have hO : OracleOk ds (only A) := only_ok fun f hf => by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact vc_f1 sh
    · exact vc_f3 sh
  apply evalBody_sound hO
  let e : List (String × Val) := [("a0", .bytes buf), ("a1", .int off), ("a2", .int n)]
  have ha0 : evalBody (only A) e (.name "a0") = some (.bytes buf) := rfl
  have ha1 : evalBody (only A) e (.name "a1") = some (.int off) := rfl
  have ha2 : evalBody (only A) e (.name "a2") = some (.int n) := rfl
  have hlen := eb_len ha0
  have hcond := eb_and_prop
    (eb_and_prop (eb_le ha1 hlen) (fun h1 => eb_le ha2 (eb_sub hlen ha1 h1)))
    (fun _ => eb_le ha2 (eb_num 1048576))
  unfold b3SliceDigest
  refine eb_ite_bytes_r hcond (by simp [and_assoc]) (fun hc => ?_) (fun _ => ?_)
  · exact eb_only_call (f := "f3") (g := g_f3) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 eb_nil)))
      (by simp only [g_f3, onBytes_eq, onNat_eq, show off + n ≤ buf.length by omega, hc.2.2, and_self, ↓reduceIte])
  · exact eb_only_call (f := "f1") (g := g_f1) (by decide) (by decide) rfl eb_nil
      (show g_f1 [] = some (.bytes zero32Bytes) from rfl)

end GateBlake3Bridge
