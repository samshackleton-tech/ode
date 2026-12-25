import X86DecodeBridge
import X86TextModel

/-!
# Equation bridge for `carol_x86_decode.acc` (`r3vatnat...`, 44 canonical defs)

Proves `X86ExecBridge.f0_gives`: under `X86ExecBridge.Shape ds` and `∀ x ∈ b, x < 256`,
`f0(b)` evaluates in `Ode.Value` to `Val.bytes (X86TextModel.x86DecodeVerdict b)`.
Reuses `X86OneBridge.f6_gives_shifted` to transport all 24 core x86-64 decoder
definitions (`f6..f29`) with zero duplication.
-/

namespace X86ExecBridge
open Ode DecodeEval X86Tab X86TextModel X86ExecDefs X86Shift

def Shape (ds : List Def) : Prop :=
  ∀ d ∈ expectedDefs, findDef ds d.name = some d

def checkShape (ds : List Def) : Bool :=
  expectedDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkShape_sound {ds : List Def} (h : checkShape ds = true) : Shape ds := by
  intro d hm; unfold checkShape at h; rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

private theorem shape_find {ds : List Def} (sh : Shape ds) (d : Def) (h : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d h

private theorem binop_add_n (i j : Nat) :
    binop "+" (.int i) (.int j) = some (.int ((i + j : Nat) : Int)) := by
  simp [binop]

private theorem binop_eq_n (i j : Nat) :
    binop "==" (.int i) (.int j) = some (.bool (decide (i = j))) := by
  have h : ((i : Int) == (j : Int)) = decide (i = j) :=
    Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [binop, h]

private theorem eb_eq_true {F : Oracle} {env : List (String × Val)} {x y : SExpr} {n : Nat}
    (hx : evalBody F env x = some (.int n)) (hy : evalBody F env y = some (.int n)) :
    evalBody F env (.bin "==" x y) = some (.bool true) := by
  simpa using eb_eq hx hy

private theorem eb_ge_true {F : Oracle} {env : List (String × Val)} {x y : SExpr} {n : Nat}
    (hx : evalBody F env x = some (.int n)) (hy : evalBody F env y = some (.int n)) :
    evalBody F env (.bin ">=" x y) = some (.bool true) := by
  simpa using eb_ge hx hy

private theorem eb_ge_false {F : Oracle} {env : List (String × Val)} {x y : SExpr} {i j : Nat}
    (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : i < j) :
    evalBody F env (.bin ">=" x y) = some (.bool false) := by
  rw [← decide_eq_false (Nat.not_le.mpr h)]; exact eb_ge hx hy

private theorem eb_eq_false {F : Oracle} {env : List (String × Val)} {x y : SExpr} {i j : Nat}
    (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (hne : i ≠ j) :
    evalBody F env (.bin "==" x y) = some (.bool false) := by
  rw [← decide_eq_false hne]; exact eb_eq hx hy

private theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private theorem getD_lt256 {b : List Nat} (hb : ∀ x ∈ b, x < 256) (i : Nat) :
    b.getD i 0 < 256 := by
  unfold List.getD
  cases h : b[i]? with
  | none => decide
  | some v => exact hb v (List.mem_of_getElem? h)

private theorem rdU32_lt {b : List Nat} (hb : ∀ x ∈ b, x < 256) (off : Nat) :
    rdU32 b off < 4294967296 := by
  unfold rdU32 rdU16
  have h0 := getD_lt256 hb off
  have h1 := getD_lt256 hb (off + 1)
  have h2 := getD_lt256 hb (off + 2)
  have h3 := getD_lt256 hb (off + 2 + 1)
  omega

/-! ## Core x86-64 decoder `f6` (all 24 defs `f6..f29` via `X86OneBridge.f6_gives_shifted`) -/

private theorem shifted_in_exec :
    X86OneDefs.expectedDefs.all
      (fun d => decide (shiftDef 6 d ∈ X86ExecDefs.expectedDefs ∧ (shiftDef 6 d).name = shiftName 6 d.name)) = true := by
  decide

private theorem val_f6 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (hb : ∀ x ∈ b, x < 256)
    (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f6" args) (.int (decOne b at_)) := by
  have hsub : ∀ d ∈ X86OneDefs.expectedDefs, findDef ds (shiftName 6 d.name) = some (shiftDef 6 d) := by
    intro d hd
    have hboth := of_decide_eq_true (List.all_eq_true.mp shifted_in_exec d hd)
    rw [← hboth.2]
    exact sh (shiftDef 6 d) hboth.1
  have hcall := X86OneBridge.f6_gives_shifted hsub hat hb
    (env := [("x0", .bytes b), ("x1", .int at_)]) (a0 := .name "x0") (a1 := .name "x1")
    (Value.name rfl) (Value.name rfl)
  have hfind6 : findDef ds "f6" = some (shiftDef 6 X86OneDefs.d_f0) :=
    hsub X86OneDefs.d_f0 (by simp [X86OneDefs.expectedDefs])
  have hbody := (Value.call (f := "f6") (by decide) (by decide) hfind6 rfl
    (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)) _).mp hcall
  exact (Value.call (f := "f6") (by decide) (by decide) hfind6 rfl ha _).mpr hbody

private def g_f6 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ ≤ b.length ∧ ∀ x ∈ b, x < 256 then some (.int (decOne b at_)) else none
  | _ => none

private theorem ok_f6 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f6 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f6" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f6] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨at0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f6 sh hc.1 hc.2 ha
  · cases h2

/-! ## Byte readers `f33`, `f32`, `f36` -/

private theorem val_f33 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 2 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f33" args) (.int (rdU16 b off)) := by
  refine (Value.call (f := "f33") (by decide) (by decide) (shape_find sh d_f33 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
  have hb : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
  have ho : evalBody emptyOracle e (.name "a1") = some (.int off) := rfl
  exact eb_add (eb_idx hb ho (by omega)) (eb_mul (eb_num 256) (eb_idx hb (eb_add ho (eb_num 1)) (by omega)))

private def g_f33 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o => if o + 2 ≤ b.length then some (.int (rdU16 b o)) else none
  | _ => none

private theorem ok_f33 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f33 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f33" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f33] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f33 sh hc ha
  · cases h2

private theorem val_f32 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 4 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f32" args) (.int (rdU32 b off)) := by
  refine (Value.call (f := "f32") (by decide) (by decide) (shape_find sh d_f32 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext emptyOracle "f33" g_f33
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f33 sh))
  let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
  have hb : evalBody F e (.name "a0") = some (.bytes b) := rfl
  have ho : evalBody F e (.name "a1") = some (.int off) := rfl
  exact eb_add
    (eb_call (f := "f33") (by decide) (eb_cons hb (eb_cons ho eb_nil))
      (by simp only [ext, g_f33, ↓reduceIte, onBytes_eq, onNat_eq, show off + 2 ≤ b.length by omega]))
    (eb_mul (eb_num 65536) (eb_call (f := "f33") (by decide) (eb_cons hb (eb_cons (eb_add ho (eb_num 2)) eb_nil))
      (by simp only [ext, g_f33, ↓reduceIte, onBytes_eq, onNat_eq, show off + 2 + 2 ≤ b.length by omega])))

private def g_f32 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o => if o + 4 ≤ b.length then some (.int (rdU32 b o)) else none
  | _ => none

private theorem ok_f32 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f32 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f32" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f32] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f32 sh hc ha
  · cases h2

private theorem val_f36 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 8 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f36" args) (.int (rdU64 b off)) := by
  refine (Value.call (f := "f36") (by decide) (by decide) (shape_find sh d_f36 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext emptyOracle "f32" g_f32
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f32 sh))
  let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
  have hb : evalBody F e (.name "a0") = some (.bytes b) := rfl
  have ho : evalBody F e (.name "a1") = some (.int off) := rfl
  exact eb_add
    (eb_call (f := "f32") (by decide) (eb_cons hb (eb_cons ho eb_nil))
      (by simp only [ext, g_f32, ↓reduceIte, onBytes_eq, onNat_eq, show off + 4 ≤ b.length by omega]))
    (eb_mul (eb_num 4294967296) (eb_call (f := "f32") (by decide) (eb_cons hb (eb_cons (eb_add ho (eb_num 4)) eb_nil))
      (by simp only [ext, g_f32, ↓reduceIte, onBytes_eq, onNat_eq, show off + 4 + 4 ≤ b.length by omega])))

private def g_f36 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o => if o + 8 ≤ b.length then some (.int (rdU64 b o)) else none
  | _ => none

private theorem ok_f36 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f36 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f36" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f36] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f36 sh hc ha
  · cases h2

/-! ## Policy & branch helpers `f35`, `f34`, `f31`, `f30` -/

private theorem val_f35 {ds : List Def} (sh : Shape ds) {env args} {nd allow : Nat}
    (ha : Values ds env args [.int nd, .int allow]) :
    Value ds env (.call "f35" args) (.int (needsAllowed nd allow)) := by
  refine (Value.call (f := "f35") (by decide) (by decide) (shape_find sh d_f35 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let ev : List (String × Val) := [("a0", .int nd), ("a1", .int allow)]
  have h0 : evalBody emptyOracle ev (.name "a0") = some (.int nd) := rfl
  have h1 : evalBody emptyOracle ev (.name "a1") = some (.int allow) := rfl
  dsimp only [d_f35, needsAllowed]
  exact eb_ite_nat (eb_eq h0 (eb_num 5))
    (fun _ => eb_ite_nat (eb_ge h1 (eb_num 5)) (fun _ => eb_num 1) (fun _ => eb_num 0))
    (fun _ => eb_ite_nat (eb_ge h1 (eb_num 5))
      (fun hge => eb_ite_nat (eb_le h0 (eb_sub h1 (eb_num 5) (by omega))) (fun _ => eb_num 1) (fun _ => eb_num 0))
      (fun _ => eb_ite_nat (eb_le h0 h1) (fun _ => eb_num 1) (fun _ => eb_num 0)))

private def g_f35 : List Val → Option Val
  | [v0, v1] => onNat v0 fun nd => onNat v1 fun al => some (.int (needsAllowed nd al))
  | _ => none

private theorem ok_f35 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f35 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f35" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f35] at h
  rcases onNat_elim h with ⟨n, rfl, h1⟩; rcases onNat_elim h1 with ⟨m, rfl, h2⟩
  cases h2; exact val_f35 sh ha

private theorem val_f34 {ds : List Def} (sh : Shape ds) {env args} {d8 nxt textBase textEnd : Nat}
    (hd : d8 ≤ 256) (hlo : textBase ≤ nxt) (hhi : nxt ≤ textEnd)
    (ha : Values ds env args [.int d8, .int nxt, .int textBase, .int textEnd]) :
    Value ds env (.call "f34" args) (.int (rel8TargetOk d8 nxt textBase textEnd)) := by
  refine (Value.call (f := "f34") (by decide) (by decide) (shape_find sh d_f34 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let ev : List (String × Val) := [("a0", .int d8), ("a1", .int nxt), ("a2", .int textBase), ("a3", .int textEnd)]
  have h0 : evalBody emptyOracle ev (.name "a0") = some (.int d8) := rfl
  have h1 : evalBody emptyOracle ev (.name "a1") = some (.int nxt) := rfl
  have h2 : evalBody emptyOracle ev (.name "a2") = some (.int textBase) := rfl
  have h3 : evalBody emptyOracle ev (.name "a3") = some (.int textEnd) := rfl
  dsimp only [d_f34, rel8TargetOk]
  exact eb_ite_nat (eb_ge h0 (eb_num 128))
    (fun _ => eb_ite_nat (eb_ge (eb_sub h1 h2 hlo) (eb_sub (eb_num 256) h0 hd)) (fun _ => eb_num 1) (fun _ => eb_num 0))
    (fun _ => eb_ite_nat (eb_lt h0 (eb_sub h3 h1 hhi)) (fun _ => eb_num 1) (fun _ => eb_num 0))

private def g_f34 : List Val → Option Val
  | [v0, v1, v2, v3] => onNat v0 fun d8 => onNat v1 fun nx => onNat v2 fun tb => onNat v3 fun te =>
      if d8 ≤ 256 ∧ tb ≤ nx ∧ nx ≤ te then some (.int (rel8TargetOk d8 nx tb te)) else none
  | _ => none

private theorem ok_f34 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f34 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f34" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | _⟩⟩⟩⟩ <;> simp [g_f34] at h
  rcases onNat_elim h with ⟨d8, rfl, h1⟩; rcases onNat_elim h1 with ⟨nx, rfl, h2⟩
  rcases onNat_elim h2 with ⟨tb, rfl, h3⟩; rcases onNat_elim h3 with ⟨te, rfl, h4⟩
  split at h4
  · rename_i hc; cases h4; exact val_f34 sh hc.1 hc.2.1 hc.2.2 ha
  · cases h4

private theorem val_f31 {ds : List Def} (sh : Shape ds) {env args} {d32 nxt textBase textEnd : Nat}
    (hd : d32 ≤ 4294967296) (hlo : textBase ≤ nxt) (hhi : nxt ≤ textEnd)
    (ha : Values ds env args [.int d32, .int nxt, .int textBase, .int textEnd]) :
    Value ds env (.call "f31" args) (.int (rel32TargetOk d32 nxt textBase textEnd)) := by
  refine (Value.call (f := "f31") (by decide) (by decide) (shape_find sh d_f31 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let ev : List (String × Val) := [("a0", .int d32), ("a1", .int nxt), ("a2", .int textBase), ("a3", .int textEnd)]
  have h0 : evalBody emptyOracle ev (.name "a0") = some (.int d32) := rfl
  have h1 : evalBody emptyOracle ev (.name "a1") = some (.int nxt) := rfl
  have h2 : evalBody emptyOracle ev (.name "a2") = some (.int textBase) := rfl
  have h3 : evalBody emptyOracle ev (.name "a3") = some (.int textEnd) := rfl
  dsimp only [d_f31, rel32TargetOk]
  exact eb_ite_nat (eb_ge h0 (eb_num 2147483648))
    (fun _ => eb_ite_nat (eb_ge (eb_sub h1 h2 hlo) (eb_sub (eb_num 4294967296) h0 hd)) (fun _ => eb_num 1) (fun _ => eb_num 0))
    (fun _ => eb_ite_nat (eb_lt h0 (eb_sub h3 h1 hhi)) (fun _ => eb_num 1) (fun _ => eb_num 0))

private def g_f31 : List Val → Option Val
  | [v0, v1, v2, v3] => onNat v0 fun d32 => onNat v1 fun nx => onNat v2 fun tb => onNat v3 fun te =>
      if d32 ≤ 4294967296 ∧ tb ≤ nx ∧ nx ≤ te then some (.int (rel32TargetOk d32 nx tb te)) else none
  | _ => none

private theorem ok_f31 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f31 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f31" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | _⟩⟩⟩⟩ <;> simp [g_f31] at h
  rcases onNat_elim h with ⟨d32, rfl, h1⟩; rcases onNat_elim h1 with ⟨nx, rfl, h2⟩
  rcases onNat_elim h2 with ⟨tb, rfl, h3⟩; rcases onNat_elim h3 with ⟨te, rfl, h4⟩
  split at h4
  · rename_i hc; cases h4; exact val_f31 sh hc.1 hc.2.1 hc.2.2 ha
  · cases h4

private theorem val_f30 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {pos n wid textBase textEnd isExec : Nat}
    (hlo : textBase ≤ pos) (hhi : pos + n ≤ textEnd) (hlen : textEnd ≤ b.length)
    (hb : ∀ x ∈ b, x < 256)
    (ha : Values ds env args [.bytes b, .int pos, .int n, .int wid, .int textBase, .int textEnd, .int isExec]) :
    Value ds env (.call "f30" args) (.int (branchOk b pos n wid textBase textEnd isExec)) := by
  refine (Value.call (f := "f30") (by decide) (by decide) (shape_find sh d_f30 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext emptyOracle "f32" g_f32) "f34" g_f34) "f31" g_f31
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f32 sh)) (ok_f34 sh)) (ok_f31 sh))
  let ev : List (String × Val) :=
    [("a0", .bytes b), ("a1", .int pos), ("a2", .int n), ("a3", .int wid),
     ("a4", .int textBase), ("a5", .int textEnd), ("a6", .int isExec)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int pos) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int n) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int wid) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int textBase) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int textEnd) := rfl
  have ha6 : evalBody F ev (.name "a6") = some (.int isExec) := rfl
  have hnxt := eb_add ha1 ha2
  dsimp only [d_f30, branchOk]
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_eq ha3 (eb_num 76)) (fun _ => eb_eq ha3 (eb_num 78))) (fun _ => eb_eq ha3 (eb_num 80)))
      (fun _ => eb_eq ha3 (eb_num 82))) (fun _ => eb_eq ha3 (eb_num 84)))
      (fun _ => eb_eq ha3 (eb_num 86))) (fun _ => eb_eq ha3 (eb_num 88)))
    (by simp [or_assoc])
    (fun _ => eb_ite_nat (eb_ge ha2 (eb_num 1)) (fun hn =>
      eb_call (f := "f34") (by decide)
        (eb_cons (eb_idx ha0 (eb_sub hnxt (eb_num 1) (by omega)) (by omega))
          (eb_cons hnxt (eb_cons ha4 (eb_cons ha5 eb_nil))))
        (by simp only [ext, show ("f34" : String) ≠ "f31" by decide, ↓reduceIte, g_f34, onNat_eq,
              show b.getD (pos + n - 1) 0 ≤ 256 by have := getD_lt256 hb (pos + n - 1); omega,
              show textBase ≤ pos + n by omega, hhi, and_self]))
      (fun _ => eb_num 0))
    (fun _ => eb_ite_nat_r
      (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
        (eb_eq ha3 (eb_num 79)) (fun _ => eb_eq ha3 (eb_num 81))) (fun _ => eb_eq ha3 (eb_num 83)))
        (fun _ => eb_eq ha3 (eb_num 85))) (fun _ => eb_eq ha3 (eb_num 87))) (fun _ => eb_eq ha3 (eb_num 89)))
      (by simp [or_assoc])
      (fun _ => eb_ite_nat (eb_ge ha2 (eb_num 4)) (fun hn =>
        eb_call (f := "f31") (by decide)
          (eb_cons (eb_call (f := "f32") (val := .int (rdU32 b (pos + n - 4))) (by decide) (eb_cons ha0 (eb_cons (eb_sub hnxt (eb_num 4) (by omega)) eb_nil))
              (by simp only [ext, show ("f32" : String) ≠ "f31" by decide, show ("f32" : String) ≠ "f34" by decide,
                    ↓reduceIte, g_f32, onBytes_eq, onNat_eq, show pos + n - 4 + 4 ≤ b.length by omega]))
            (eb_cons hnxt (eb_cons ha4 (eb_cons ha5 eb_nil))))
          (by simp only [ext, ↓reduceIte, g_f31, onNat_eq,
                show rdU32 b (pos + n - 4) ≤ 4294967296 by have := rdU32_lt hb (pos + n - 4); omega,
                show textBase ≤ pos + n by omega, hhi, and_self]))
        (fun _ => eb_num 0))
      (fun _ => eb_ite_nat_r
        (eb_and_prop (eb_eq ha6 (eb_num 1)) (fun _ => eb_or_prop (eb_eq ha3 (eb_num 73)) (fun _ => eb_eq ha3 (eb_num 77))))
        (by rfl)
        (fun _ => eb_ite_nat (eb_ge ha2 (eb_num 4)) (fun hn =>
          eb_call (f := "f31") (by decide)
            (eb_cons (eb_call (f := "f32") (val := .int (rdU32 b (pos + n - 4))) (by decide) (eb_cons ha0 (eb_cons (eb_sub hnxt (eb_num 4) (by omega)) eb_nil))
                (by simp only [ext, show ("f32" : String) ≠ "f31" by decide, show ("f32" : String) ≠ "f34" by decide,
                      ↓reduceIte, g_f32, onBytes_eq, onNat_eq, show pos + n - 4 + 4 ≤ b.length by omega]))
              (eb_cons hnxt (eb_cons ha4 (eb_cons ha5 eb_nil))))
            (by simp only [ext, ↓reduceIte, g_f31, onNat_eq,
                  show rdU32 b (pos + n - 4) ≤ 4294967296 by have := rdU32_lt hb (pos + n - 4); omega,
                  show textBase ≤ pos + n by omega, hhi, and_self]))
          (fun _ => eb_num 0))
        (fun _ => eb_num 1)))

private def g_f30 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun pos => onNat v2 fun n => onNat v3 fun wid =>
      onNat v4 fun tb => onNat v5 fun te => onNat v6 fun ex =>
        if tb ≤ pos ∧ pos + n ≤ te ∧ te ≤ b.length ∧ ∀ x ∈ b, x < 256
        then some (.int (branchOk b pos n wid tb te ex)) else none
  | _ => none

private theorem ok_f30 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f30 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f30" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨s, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f30] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨pos, rfl, h2⟩
  rcases onNat_elim h2 with ⟨n, rfl, h3⟩; rcases onNat_elim h3 with ⟨wid, rfl, h4⟩
  rcases onNat_elim h4 with ⟨tb, rfl, h5⟩; rcases onNat_elim h5 with ⟨te, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ex, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f30 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

/-! ## Instruction scan loop `f5` -/

private theorem val_f5 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {pos textBase textEnd allow isExec : Nat}
    (hlo : textBase ≤ pos) (hhi : pos ≤ textEnd) (hlen : textEnd ≤ b.length)
    (hb : ∀ x ∈ b, x < 256)
    (ha : Values ds env args [.bytes b, .int pos, .int textBase, .int textEnd, .int allow, .int isExec]) :
    Value ds env (.call "f5" args) (.int (allInsnsOk b pos textBase textEnd allow isExec)) := by
  refine (Value.call (f := "f5") (by decide) (by decide) (shape_find sh d_f5 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) :=
    [("a0", .bytes b), ("a1", .int pos), ("a2", .int textBase),
     ("a3", .int textEnd), ("a4", .int allow), ("a5", .int isExec)]
  by_cases heq : pos = textEnd
  · subst heq
    have h0 : allInsnsOk b pos textBase pos allow isExec = 1 := by unfold allInsnsOk; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds)
      (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos))
        (rfl : evalBody emptyOracle ev (.name "a3") = some (.int pos))) (eb_num 1))
  · have hlt : pos < textEnd := by omega
    let F := ext (ext (ext emptyOracle "f6" g_f6) "f35" g_f35) "f30" g_f30
    have hF : OracleOk ds F := ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f6 sh)) (ok_f35 sh)) (ok_f30 sh)
    have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
    have ha1 : evalBody F ev (.name "a1") = some (.int pos) := rfl
    have ha2 : evalBody F ev (.name "a2") = some (.int textBase) := rfl
    have ha3 : evalBody F ev (.name "a3") = some (.int textEnd) := rfl
    have ha4 : evalBody F ev (.name "a4") = some (.int allow) := rfl
    have ha5 : evalBody F ev (.name "a5") = some (.int isExec) := rfl
    have hcond := evalBody_sound hF (eb_ge_false ha1 ha3 hlt)
    have hdec := eb_call (f := "f6") (val := .int (decOne b pos)) (by decide)
      (eb_cons ha0 (eb_cons ha1 eb_nil))
      (by simp only [F, ext, show ("f6" : String) ≠ "f30" by decide, show ("f6" : String) ≠ "f35" by decide,
            ↓reduceIte, g_f6, onBytes_eq, onNat_eq]; exact ite_true_eq ⟨by omega, hb⟩)
    have hn := eb_mod hdec (eb_num 16) (by decide)
    have hbad := eb_or_prop (eb_or_prop (eb_eq hdec (eb_num 0)) (fun _ => eb_eq hn (eb_num 0)))
      (fun _ => eb_gt (eb_add ha1 hn) ha3)
    conv => rhs; unfold allInsnsOk
    simp only [show ¬(pos ≥ textEnd) by omega, ↓reduceIte]
    refine (Value.ifx hcond _).mpr ((Value.ifx (evalBody_sound hF hbad) _).mpr ?_)
    by_cases hfail1 : (decOne b pos = 0 ∨ decOne b pos % 16 = 0) ∨ pos + decOne b pos % 16 > textEnd
    · have hfail1' : decOne b pos = 0 ∨ decOne b pos % 16 = 0 ∨ pos + decOne b pos % 16 > textEnd := or_assoc.mp hfail1
      simp only [hfail1, hfail1', decide_true, ↓reduceIte]
      exact Value.num (by omega)
    · have hfail1' : ¬(decOne b pos = 0 ∨ decOne b pos % 16 = 0 ∨ pos + decOne b pos % 16 > textEnd) := fun h => hfail1 (or_assoc.mpr h)
      simp only [hfail1, hfail1', decide_false, ↓reduceIte]
      have hn_pos : 1 ≤ decOne b pos % 16 := by omega
      have hn_le : pos + decOne b pos % 16 ≤ textEnd := by omega
      have hnd := eb_mod (eb_div hdec (eb_num 16) (by decide)) (eb_num 16) (by decide)
      have hallow := eb_call (f := "f35") (val := .int (needsAllowed (decOne b pos / 16 % 16) allow))
        (by decide) (eb_cons hnd (eb_cons ha4 eb_nil))
        (by simp only [F, ext, show ("f35" : String) ≠ "f30" by decide, ↓reduceIte, g_f35, onNat_eq])
      refine (Value.ifx (evalBody_sound hF (eb_eq hallow (eb_num 0))) _).mpr ?_
      by_cases hfail2 : needsAllowed (decOne b pos / 16 % 16) allow = 0
      · simp only [hfail2, decide_true, ↓reduceIte]; exact Value.num (by omega)
      · simp only [hfail2, decide_false, ↓reduceIte]
        have hwid := eb_mod (eb_div hdec (eb_num 256) (by decide)) (eb_num 256) (by decide)
        have hbr := eb_call (f := "f30")
          (val := .int (branchOk b pos (decOne b pos % 16) (decOne b pos / 256 % 256) textBase textEnd isExec))
          (by decide)
          (eb_cons ha0 (eb_cons ha1 (eb_cons hn (eb_cons hwid (eb_cons ha2 (eb_cons ha3 (eb_cons ha5 eb_nil)))))))
          (by simp only [F, ext, ↓reduceIte, g_f30, onBytes_eq, onNat_eq]; exact ite_true_eq ⟨hlo, hn_le, hlen, hb⟩)
        refine (Value.ifx (evalBody_sound hF (eb_eq hbr (eb_num 0))) _).mpr ?_
        by_cases hfail3 : branchOk b pos (decOne b pos % 16) (decOne b pos / 256 % 256) textBase textEnd isExec = 0
        · simp only [hfail3, decide_true, ↓reduceIte]; exact Value.num (by omega)
        · simp only [hfail3, decide_false, ↓reduceIte]
          exact val_f5 sh (by omega) hn_le hlen hb
            (.cons (Value.name rfl) (.cons (evalBody_sound hF (eb_add ha1 hn))
              (.cons (Value.name rfl) (.cons (Value.name rfl)
                (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
termination_by textEnd - pos

private def g_f5 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun b => onNat v1 fun pos => onNat v2 fun tb => onNat v3 fun te =>
      onNat v4 fun al => onNat v5 fun ex =>
        if tb ≤ pos ∧ pos ≤ te ∧ te ≤ b.length ∧ ∀ x ∈ b, x < 256
        then some (.int (allInsnsOk b pos tb te al ex)) else none
  | _ => none

private theorem ok_f5 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f5 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f5" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | _⟩⟩⟩⟩⟩⟩ <;> simp [g_f5] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨pos, rfl, h2⟩
  rcases onNat_elim h2 with ⟨tb, rfl, h3⟩; rcases onNat_elim h3 with ⟨te, rfl, h4⟩
  rcases onNat_elim h4 with ⟨al, rfl, h5⟩; rcases onNat_elim h5 with ⟨ex, rfl, h6⟩
  split at h6
  · rename_i hc; cases h6; exact val_f5 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h6

/-! ## Section name & executable-section helpers `f39`, `f40`, `f38`, `f43`, `f42`, `f41`, `f37` -/

private theorem val_f39 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {p e0 : Nat}
    (hpe : p ≤ e0) (he : e0 ≤ b.length) (ha : Values ds env args [.bytes b, .int p, .int e0]) :
    Value ds env (.call "f39" args) (.int (isTextName b p e0)) := by
  refine (Value.call (f := "f39") (by decide) (by decide) (shape_find sh d_f39 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int e0)]
  have hb : evalBody emptyOracle ev (.name "a0") = some (.bytes b) := rfl
  have hp : evalBody emptyOracle ev (.name "a1") = some (.int p) := rfl
  have hev : evalBody emptyOracle ev (.name "a2") = some (.int e0) := rfl
  dsimp only [d_f39, isTextName]
  refine eb_ite_nat_r
    (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
      (eb_eq (eb_sub hev hp hpe) (eb_num 5))
      (fun h => eb_eq (eb_idx hb hp (by omega)) (eb_num 46)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 1)) (by omega)) (eb_num 116)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 2)) (by omega)) (eb_num 101)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 3)) (by omega)) (eb_num 120)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 4)) (by omega)) (eb_num 116)))
    (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)

private def g_f39 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e0 =>
      if p ≤ e0 ∧ e0 ≤ b.length then some (.int (isTextName b p e0)) else none
  | _ => none

private theorem ok_f39 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f39 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f39" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp [g_f39] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨p0, rfl, h2⟩; rcases onNat_elim h2 with ⟨e0, rfl, h3⟩
  split at h3
  · rename_i hc; cases h3; exact val_f39 sh hc.1 hc.2 ha
  · cases h3

private theorem val_f40 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {pos lim : Nat}
    (hpl : pos ≤ lim) (hl : lim ≤ b.length) (ha : Values ds env args [.bytes b, .int pos, .int lim]) :
    Value ds env (.call "f40" args) (.int (cstrEnd b pos lim)) := by
  refine (Value.call (f := "f40") (by decide) (by decide) (shape_find sh d_f40 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int pos), ("a2", .int lim)]
  by_cases heq : pos = lim
  · subst heq
    have hc : cstrEnd b pos pos = pos := by unfold cstrEnd; simp
    rw [hc]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int pos))) rfl)
  · have hlt : pos < lim := by omega
    by_cases hz : b.getD pos 0 = 0
    · have hc : cstrEnd b pos lim = pos := by unfold cstrEnd; simp only [show ¬(pos ≥ lim) by omega, hz, ↓reduceIte]
      rw [hc]
      have hidx : evalBody emptyOracle ev (.index (.name "a0") (.name "a1")) = some (.int 0) := by
        have := eb_idx (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a0") = some (.bytes b)) (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (by omega)
        rwa [hz] at this
      exact evalBody_sound (emptyOracle_ok ds)
        (eb_ite_false (eb_ge_false (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int lim)) hlt)
          (eb_ite_true (eb_eq_true hidx (eb_num 0)) rfl))
    · have hc : cstrEnd b pos lim = cstrEnd b (pos + 1) lim := by
        conv => lhs; unfold cstrEnd; simp only [show ¬(pos ≥ lim) by omega, hz, ↓reduceIte]
      rw [hc]
      have h1 := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int lim)) hlt)
      have h2 := evalBody_sound (emptyOracle_ok ds) (eb_eq_false (eb_idx (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a0") = some (.bytes b)) (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (by omega)) (eb_num 0) hz)
      exact (Value.ifx h1 _).mpr ((Value.ifx h2 _).mpr (val_f40 sh (by omega) hl
        (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a1") = _) (eb_num 1))) (.cons (Value.name rfl) .nil)))))
termination_by lim - pos

private def g_f40 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun l =>
      if p ≤ l ∧ l ≤ b.length then some (.int (cstrEnd b p l)) else none
  | _ => none

private theorem ok_f40 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f40 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f40" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp [g_f40] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨p0, rfl, h2⟩; rcases onNat_elim h2 with ⟨l0, rfl, h3⟩
  split at h3
  · rename_i hc; cases h3; exact val_f40 sh hc.1 hc.2 ha
  · cases h3

private theorem val_f38 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff stOff stEnd i : Nat}
    (hb1 : base + shoff + 64 * i + 4 ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f38" args) (.int (secIsText b base shoff stOff stEnd i)) := by
  refine (Value.call (f := "f38") (by decide) (by decide) (shape_find sh d_f38 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext emptyOracle "f32" g_f32) "f39" g_f39) "f40" g_f40
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f32 sh)) (ok_f39 sh)) (ok_f40 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int stOff), ("a4", .int stEnd), ("a5", .int i)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int base) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int shoff) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int stOff) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int stEnd) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int i) := rfl
  have hnm : evalBody F ev (.call "f32" (.cons (.name "a0") (.cons (.bin "+" (.bin "+" (.name "a1") (.name "a2")) (.bin "*" (.num 64) (.name "a5"))) .nil))) =
      some (.int (rdU32 b (base + shoff + 64 * i))) :=
    eb_call (f := "f32") (by decide) (eb_cons ha0 (eb_cons (eb_add (eb_add ha1 ha2) (eb_mul (eb_num 64) ha5)) eb_nil))
      (by simp only [F, ext, show ("f32" : String) ≠ "f40" by decide, show ("f32" : String) ≠ "f39" by decide, ↓reduceIte, g_f32, onBytes_eq, onNat_eq, hb1])
  dsimp only [d_f38, secIsText]
  refine eb_ite_nat (eb_ge hnm (eb_sub ha4 ha3 hb2)) (fun _ => eb_num 0) (fun hlt => ?_)
  have hnp := eb_add (eb_add ha1 ha3) hnm
  have hend := eb_add ha1 ha4
  have hne := eb_call (f := "f40") (val := .int (cstrEnd b (base + stOff + rdU32 b (base + shoff + 64 * i)) (base + stEnd)))
    (by decide) (eb_cons ha0 (eb_cons hnp (eb_cons hend eb_nil)))
    (by simp only [F, ext, ↓reduceIte, g_f40, onBytes_eq, onNat_eq, show base + stOff + rdU32 b (base + shoff + 64 * i) ≤ base + stEnd by omega, hb3, and_self])
  refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne hend)) (fun _ => eb_num 0) (fun hok => ?_)
  exact eb_call (f := "f39") (by decide) (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
    (by simp only [ext, show ("f39" : String) ≠ "f40" by decide, ↓reduceIte, g_f39, onBytes_eq, onNat_eq,
      show base + stOff + rdU32 b (base + shoff + 64 * i) ≤ cstrEnd b (base + stOff + rdU32 b (base + shoff + 64 * i)) (base + stEnd) by omega,
      show cstrEnd b (base + stOff + rdU32 b (base + shoff + 64 * i)) (base + stEnd) ≤ b.length by omega, and_self])

private def g_f38 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun s0 => onNat v4 fun s1 => onNat v5 fun i =>
        if ba + so + 64 * i + 4 ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (secIsText b ba so s0 s1 i)) else none
  | _ => none

private theorem ok_f38 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f38 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f38" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | _⟩⟩⟩⟩⟩⟩ <;> simp [g_f38] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨s0, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s1, rfl, h5⟩; rcases onNat_elim h5 with ⟨i0, rfl, h6⟩
  split at h6
  · rename_i hc; cases h6; exact val_f38 sh hc.1 hc.2.1 hc.2.2 ha
  · cases h6

private theorem val_f43 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff stOff stEnd i : Nat}
    (hb1 : base + shoff + 64 * i + 16 ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f43" args) (.int (secExecOkOne b base shoff stOff stEnd i)) := by
  refine (Value.call (f := "f43") (by decide) (by decide) (shape_find sh d_f43 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext emptyOracle "f36" g_f36) "f38" g_f38
  apply evalBody_sound (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f36 sh)) (ok_f38 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int stOff), ("a4", .int stEnd), ("a5", .int i)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int base) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int shoff) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int stOff) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int stEnd) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int i) := rfl
  have hfl := eb_call (f := "f36") (val := .int (rdU64 b (base + shoff + 64 * i + 8))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add (eb_add (eb_add ha1 ha2) (eb_mul (eb_num 64) ha5)) (eb_num 8)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f38" by decide, ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show base + shoff + 64 * i + 8 + 8 ≤ b.length by omega])
  dsimp only [d_f43, secExecOkOne]
  refine eb_ite_nat (eb_eq (eb_mod (eb_div hfl (eb_num 4) (by decide)) (eb_num 2) (by decide)) (eb_num 1))
    (fun _ => eb_call (f := "f38") (by decide) (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 eb_nil))))))
      (by simp only [ext, ↓reduceIte, g_f38, onBytes_eq, onNat_eq, show base + shoff + 64 * i + 4 ≤ b.length by omega, hb2, hb3, and_self]))
    (fun _ => eb_num 1)

private theorem val_f42 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff shnum stOff stEnd i : Nat}
    (hi : i ≤ shnum) (hb1 : base + shoff + 64 * shnum ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int shnum, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f42" args) (.int (allSecExecOk b base shoff shnum stOff stEnd i)) := by
  refine (Value.call (f := "f42") (by decide) (by decide) (shape_find sh d_f42 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int shnum), ("a4", .int stOff), ("a5", .int stEnd), ("a6", .int i)]
  by_cases heq : i = shnum
  · subst heq
    have h0 : allSecExecOk b base shoff i stOff stEnd i = 1 := by unfold allSecExecOk; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int i))) (eb_num 1))
  · have hlt : i < shnum := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int shnum)) hlt)
    have hone := val_f43 sh (show base + shoff + 64 * i + 16 ≤ b.length by omega) hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
    have h1eq : Value ds ev (.bin "==" (.call "f43" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))) (.num 1))
        (.bool (decide (secExecOkOne b base shoff stOff stEnd i = 1))) :=
      Value.bin hone (Value.num (by omega)) (binop_eq_n _ 1)
    conv => rhs; unfold allSecExecOk
    simp only [show ¬(i ≥ shnum) by omega, ↓reduceIte]
    refine (Value.ifx hcond _).mpr ((Value.ifx h1eq _).mpr ?_)
    by_cases hok : secExecOkOne b base shoff stOff stEnd i = 1
    · simp only [hok, decide_true, ↓reduceIte]
      exact val_f42 sh (by omega) hb1 hb2 hb3
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a6") = _) (eb_num 1))) .nil)))))))
    · simp only [hok, decide_false, ↓reduceIte]; exact Value.num (by omega)
termination_by shnum - i

private theorem val_f41 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff shnum stOff stEnd i : Nat}
    (hi : i ≤ shnum) (hb1 : base + shoff + 64 * shnum ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int shnum, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f41" args) (.int (countTextSecs b base shoff shnum stOff stEnd i)) := by
  refine (Value.call (f := "f41") (by decide) (by decide) (shape_find sh d_f41 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int shnum), ("a4", .int stOff), ("a5", .int stEnd), ("a6", .int i)]
  by_cases heq : i = shnum
  · subst heq
    have h0 : countTextSecs b base shoff i stOff stEnd i = 0 := by unfold countTextSecs; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int i))) (eb_num 0))
  · have hlt : i < shnum := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int shnum)) hlt)
    have hone := val_f38 sh (show base + shoff + 64 * i + 4 ≤ b.length by omega) hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
    have hrest := val_f41 sh (by omega) hb1 hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "a4") (.cons (.name "a5") (.cons (.bin "+" (.name "a6") (.num 1)) .nil)))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a6") = _) (eb_num 1))) .nil)))))))
    conv => rhs; unfold countTextSecs
    simp only [show ¬(i ≥ shnum) by omega, ↓reduceIte]
    exact (Value.ifx hcond _).mpr (Value.bin hone hrest (binop_add_n _ _))
termination_by shnum - i

private theorem val_f37 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff shnum stOff stEnd i : Nat}
    (hi : i ≤ shnum) (hb1 : base + shoff + 64 * shnum ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int shnum, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f37" args) (.int (findTextSec b base shoff shnum stOff stEnd i)) := by
  refine (Value.call (f := "f37") (by decide) (by decide) (shape_find sh d_f37 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int shnum), ("a4", .int stOff), ("a5", .int stEnd), ("a6", .int i)]
  by_cases heq : i = shnum
  · subst heq
    have h0 : findTextSec b base shoff i stOff stEnd i = i := by unfold findTextSec; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int i))) rfl)
  · have hlt : i < shnum := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int shnum)) hlt)
    have hone := val_f38 sh (show base + shoff + 64 * i + 4 ≤ b.length by omega) hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
    have h1eq : Value ds ev (.bin "==" (.call "f38" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))) (.num 1))
        (.bool (decide (secIsText b base shoff stOff stEnd i = 1))) :=
      Value.bin hone (Value.num (by omega)) (binop_eq_n _ 1)
    conv => rhs; unfold findTextSec
    simp only [show ¬(i ≥ shnum) by omega, ↓reduceIte]
    refine (Value.ifx hcond _).mpr ((Value.ifx h1eq _).mpr ?_)
    by_cases hok : secIsText b base shoff stOff stEnd i = 1
    · simp only [hok, decide_true, ↓reduceIte]; exact Value.name rfl
    · simp only [hok, decide_false, ↓reduceIte]
      exact val_f37 sh (by omega) hb1 hb2 hb3
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a6") = _) (eb_num 1))) .nil)))))))
termination_by shnum - i

private def g_f42 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun sn =>
      onNat v4 fun s0 => onNat v5 fun s1 => onNat v6 fun i =>
        if i ≤ sn ∧ ba + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (allSecExecOk b ba so sn s0 s1 i)) else none
  | _ => none

private theorem ok_f42 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f42 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f42" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f42] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨sn, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s0, rfl, h5⟩; rcases onNat_elim h5 with ⟨s1, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ii, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f42 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

private def g_f41 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun sn =>
      onNat v4 fun s0 => onNat v5 fun s1 => onNat v6 fun i =>
        if i ≤ sn ∧ ba + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (countTextSecs b ba so sn s0 s1 i)) else none
  | _ => none

private theorem ok_f41 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f41 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f41" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f41] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨sn, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s0, rfl, h5⟩; rcases onNat_elim h5 with ⟨s1, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ii, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f41 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

private def g_f37 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun sn =>
      onNat v4 fun s0 => onNat v5 fun s1 => onNat v6 fun i =>
        if i ≤ sn ∧ ba + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (findTextSec b ba so sn s0 s1 i)) else none
  | _ => none

private theorem ok_f37 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f37 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f37" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f37] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨sn, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s0, rfl, h5⟩; rcases onNat_elim h5 with ⟨s1, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ii, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f37 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

/-! ## Top stages `f4`, `f3`, `f2`, `f1`, `f0` -/

private theorem val_f4 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {elfLen allow isExec shoff shnum stOff stEnd : Nat}
    (helen : 1 + elfLen ≤ b.length) (hsn : 1 ≤ shnum)
    (hsh : 1 + shoff + 64 * shnum ≤ b.length) (hst : stOff ≤ stEnd) (hste : 1 + stEnd ≤ b.length)
    (hb : ∀ x ∈ b, x < 256)
    (ha : Values ds env args [.bytes b, .int elfLen, .int allow, .int isExec, .int shoff, .int shnum, .int stOff, .int stEnd]) :
    Value ds env (.call "f4" args) (.int (scanTextStage b elfLen allow isExec shoff shnum stOff stEnd)) := by
  refine (Value.call (f := "f4") (by decide) (by decide) (shape_find sh d_f4 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext (ext (ext (ext emptyOracle "f32" g_f32) "f36" g_f36) "f42" g_f42) "f41" g_f41) "f37" g_f37) "f5" g_f5
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f32 sh)) (ok_f36 sh)) (ok_f42 sh)) (ok_f41 sh)) (ok_f37 sh)) (ok_f5 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int elfLen), ("a2", .int allow),
    ("a3", .int isExec), ("a4", .int shoff), ("a5", .int shnum), ("a6", .int stOff), ("a7", .int stEnd)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int elfLen) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int allow) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int isExec) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int shoff) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int shnum) := rfl
  have ha6 : evalBody F ev (.name "a6") = some (.int stOff) := rfl
  have ha7 : evalBody F ev (.name "a7") = some (.int stEnd) := rfl
  have hargs7 := eb_cons ha0 (eb_cons (eb_num 1) (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons (eb_num 1) eb_nil))))))
  have hf42 := eb_call (f := "f42") (val := .int (allSecExecOk b 1 shoff shnum stOff stEnd 1)) (by decide) hargs7
    (by simp only [F, ext, show ("f42" : String) ≠ "f5" by decide, show ("f42" : String) ≠ "f37" by decide,
      show ("f42" : String) ≠ "f41" by decide, ↓reduceIte, g_f42, onBytes_eq, onNat_eq, hsn, hsh, hst, hste, and_self])
  have hf41 := eb_call (f := "f41") (val := .int (countTextSecs b 1 shoff shnum stOff stEnd 1)) (by decide) hargs7
    (by simp only [F, ext, show ("f41" : String) ≠ "f5" by decide, show ("f41" : String) ≠ "f37" by decide,
      ↓reduceIte, g_f41, onBytes_eq, onNat_eq, hsn, hsh, hst, hste, and_self])
  have hf37 := eb_call (f := "f37") (val := .int (findTextSec b 1 shoff shnum stOff stEnd 1)) (by decide) hargs7
    (by simp only [F, ext, show ("f37" : String) ≠ "f5" by decide, ↓reduceIte, g_f37, onBytes_eq, onNat_eq, hsn, hsh, hst, hste, and_self])
  dsimp only [d_f4, scanTextStage]
  refine eb_ite_nat (eb_eq hf42 (eb_num 0)) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat (eb_ne hf41 (eb_num 1)) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat (eb_or_prop (eb_eq hf37 (eb_num 0)) (fun _ => eb_ge hf37 ha5)) (fun _ => eb_num 0) (fun hti => ?_)))
  have hti_lt : findTextSec b 1 shoff shnum stOff stEnd 1 < shnum := by omega
  have hth := eb_add (eb_add (eb_num 1) ha4) (eb_mul (eb_num 64) hf37)
  have hty := eb_call (f := "f32") (val := .int (rdU32 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 4)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 4)) eb_nil))
    (by simp only [F, ext, show ("f32" : String) ≠ "f5" by decide, show ("f32" : String) ≠ "f37" by decide,
      show ("f32" : String) ≠ "f41" by decide, show ("f32" : String) ≠ "f42" by decide, show ("f32" : String) ≠ "f36" by decide,
      ↓reduceIte, g_f32, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 4 + 4 ≤ b.length by omega])
  have hfl := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 8)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 8)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f5" by decide, show ("f36" : String) ≠ "f37" by decide,
      show ("f36" : String) ≠ "f41" by decide, show ("f36" : String) ≠ "f42" by decide,
      ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 8 + 8 ≤ b.length by omega])
  have htoff := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 24)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 24)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f5" by decide, show ("f36" : String) ≠ "f37" by decide,
      show ("f36" : String) ≠ "f41" by decide, show ("f36" : String) ≠ "f42" by decide,
      ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 24 + 8 ≤ b.length by omega])
  have htsz := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 32)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 32)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f5" by decide, show ("f36" : String) ≠ "f37" by decide,
      show ("f36" : String) ≠ "f41" by decide, show ("f36" : String) ≠ "f42" by decide,
      ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 32 + 8 ≤ b.length by omega])
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne hty (eb_num 1))
      (fun _ => eb_ne (eb_mod (eb_div hfl (eb_num 4) (by decide)) (eb_num 2) (by decide)) (eb_num 1)))
      (fun _ => eb_eq htsz (eb_num 0)))
      (fun _ => eb_gt htoff ha1))
      (fun h => eb_gt htsz (eb_sub ha1 htoff (by omega))))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun hok => ?_)
  have htbase := eb_add (eb_num 1) htoff
  exact eb_call (f := "f5") (by decide)
    (eb_cons ha0 (eb_cons htbase (eb_cons htbase (eb_cons (eb_add htbase htsz) (eb_cons ha2 (eb_cons ha3 eb_nil))))))
    (by simp only [ext, ↓reduceIte, g_f5, onBytes_eq, onNat_eq]; exact ite_true_eq ⟨Nat.le_refl _, by omega, by omega, hb⟩)

private def g_f4 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
      onBytes v0 fun b => onNat v1 fun el => onNat v2 fun al => onNat v3 fun ex =>
      onNat v4 fun so => onNat v5 fun sn => onNat v6 fun s0 => onNat v7 fun s1 =>
        if 1 + el ≤ b.length ∧ 1 ≤ sn ∧ 1 + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ 1 + s1 ≤ b.length ∧ ∀ x ∈ b, x < 256
        then some (.int (scanTextStage b el al ex so sn s0 s1)) else none
  | _ => none

private theorem ok_f4 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f4 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f4" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f4] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨el, rfl, h2⟩
  rcases onNat_elim h2 with ⟨al, rfl, h3⟩; rcases onNat_elim h3 with ⟨ex, rfl, h4⟩
  rcases onNat_elim h4 with ⟨so, rfl, h5⟩; rcases onNat_elim h5 with ⟨sn, rfl, h6⟩
  rcases onNat_elim h6 with ⟨s0, rfl, h7⟩; rcases onNat_elim h7 with ⟨s1, rfl, h8⟩
  split at h8
  · rename_i hc; cases h8; exact val_f4 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 ha
  · cases h8

private theorem val_f3 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {elfLen allow isExec shoff shnum shstr : Nat}
    (helen : 1 + elfLen ≤ b.length) (hb : ∀ x ∈ b, x < 256)
    (ha : Values ds env args [.bytes b, .int elfLen, .int allow, .int isExec, .int shoff, .int shnum, .int shstr]) :
    Value ds env (.call "f3" args) (.int (hdrStage b elfLen allow isExec shoff shnum shstr)) := by
  refine (Value.call (f := "f3") (by decide) (by decide) (shape_find sh d_f3 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext emptyOracle "f32" g_f32) "f36" g_f36) "f4" g_f4
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f32 sh)) (ok_f36 sh)) (ok_f4 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int elfLen), ("a2", .int allow),
    ("a3", .int isExec), ("a4", .int shoff), ("a5", .int shnum), ("a6", .int shstr)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int elfLen) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int allow) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int isExec) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int shoff) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int shnum) := rfl
  have ha6 : evalBody F ev (.name "a6") = some (.int shstr) := rfl
  dsimp only [d_f3, hdrStage]
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha5 (eb_num 2))
      (fun _ => eb_gt ha5 (eb_num 64)))
      (fun _ => eb_lt ha4 (eb_num 64)))
      (fun _ => eb_gt ha4 ha1))
      (fun h => eb_gt (eb_mul (eb_num 64) ha5) (eb_sub ha1 ha4 (by omega))))
      (fun _ => eb_eq ha6 (eb_num 0)))
      (fun _ => eb_ge ha6 ha5))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun hok1 => ?_)
  have h1a4 := eb_add (eb_num 1) ha4
  have hs0ty := eb_call (f := "f32") (val := .int (rdU32 b (1 + shoff + 4))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add h1a4 (eb_num 4)) eb_nil))
    (by simp only [F, ext, show ("f32" : String) ≠ "f4" by decide, show ("f32" : String) ≠ "f36" by decide, ↓reduceIte, g_f32, onBytes_eq, onNat_eq, show 1 + shoff + 4 + 4 ≤ b.length by omega])
  have hs0fl := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 8))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add h1a4 (eb_num 8)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f4" by decide, ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 8 + 8 ≤ b.length by omega])
  have hs0sz := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 32))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add h1a4 (eb_num 32)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f4" by decide, ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 32 + 8 ≤ b.length by omega])
  have hsth := eb_add h1a4 (eb_mul (eb_num 64) ha6)
  have hstty := eb_call (f := "f32") (val := .int (rdU32 b (1 + shoff + 64 * shstr + 4))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add hsth (eb_num 4)) eb_nil))
    (by simp only [F, ext, show ("f32" : String) ≠ "f4" by decide, show ("f32" : String) ≠ "f36" by decide, ↓reduceIte, g_f32, onBytes_eq, onNat_eq, show 1 + shoff + 64 * shstr + 4 + 4 ≤ b.length by omega])
  have hstoff := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 64 * shstr + 24))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add hsth (eb_num 24)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f4" by decide, ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 64 * shstr + 24 + 8 ≤ b.length by omega])
  have hstsz := eb_call (f := "f36") (val := .int (rdU64 b (1 + shoff + 64 * shstr + 32))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add hsth (eb_num 32)) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f4" by decide, ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 1 + shoff + 64 * shstr + 32 + 8 ≤ b.length by omega])
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_ne hs0ty (eb_num 0)) (fun _ => eb_ne hs0fl (eb_num 0))) (fun _ => eb_ne hs0sz (eb_num 0)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat_r
      (eb_or_prop (eb_or_prop (eb_or_prop (eb_ne hstty (eb_num 3)) (fun _ => eb_eq hstsz (eb_num 0))) (fun _ => eb_gt hstoff ha1))
        (fun h => eb_gt hstsz (eb_sub ha1 hstoff (by omega))))
      (by simp [or_assoc]) (fun _ => eb_num 0) (fun hok2 => ?_))
  exact eb_call (f := "f4") (by decide)
    (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons hstoff (eb_cons (eb_add hstoff hstsz) eb_nil))))))))
    (by simp only [ext, ↓reduceIte, g_f4, onBytes_eq, onNat_eq]; exact ite_true_eq ⟨helen, by omega, by omega, by omega, by omega, hb⟩)

private def g_f3 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun el => onNat v2 fun al => onNat v3 fun ex =>
      onNat v4 fun so => onNat v5 fun sn => onNat v6 fun ss =>
        if 1 + el ≤ b.length ∧ ∀ x ∈ b, x < 256 then some (.int (hdrStage b el al ex so sn ss)) else none
  | _ => none

private theorem ok_f3 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f3 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f3" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨s, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f3] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨el, rfl, h2⟩
  rcases onNat_elim h2 with ⟨al, rfl, h3⟩; rcases onNat_elim h3 with ⟨ex, rfl, h4⟩
  rcases onNat_elim h4 with ⟨so, rfl, h5⟩; rcases onNat_elim h5 with ⟨sn, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ss, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f3 sh hc.1 hc.2 ha
  · cases h7

private theorem val_f2 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    (hb : ∀ x ∈ b, x < 256) (ha : Values ds env args [.bytes b]) :
    Value ds env (.call "f2" args) (.int (x86DecodeOk b)) := by
  refine (Value.call (f := "f2") (by decide) (by decide) (shape_find sh d_f2 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext (ext emptyOracle "f33" g_f33) "f32" g_f32) "f36" g_f36) "f3" g_f3
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f33 sh)) (ok_f32 sh)) (ok_f36 sh)) (ok_f3 sh))
  let ev : List (String × Val) := [("a0", .bytes b)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have hlen := eb_len ha0
  dsimp only [d_f2, x86DecodeOk]
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_lt hlen (eb_num 65)) (fun h => eb_lt (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 48)))
      (fun h => eb_gt (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 57)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun h1 => ?_)
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne (eb_idx ha0 (eb_num 1) (by omega)) (eb_num 127))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 2) (by omega)) (eb_num 69)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 3) (by omega)) (eb_num 76)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 4) (by omega)) (eb_num 70)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat_r
      (eb_or_prop (eb_or_prop
        (eb_ne (eb_idx ha0 (eb_num 5) (by omega)) (eb_num 2))
        (fun _ => eb_ne (eb_idx ha0 (eb_num 6) (by omega)) (eb_num 1)))
        (fun _ => eb_ne (eb_idx ha0 (eb_num 7) (by omega)) (eb_num 1)))
      (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ => ?_))
  have h17 := eb_call (f := "f33") (val := .int (rdU16 b 17)) (by decide) (eb_cons ha0 (eb_cons (eb_num 17) eb_nil))
    (by simp only [F, ext, show ("f33" : String) ≠ "f3" by decide, show ("f33" : String) ≠ "f36" by decide, show ("f33" : String) ≠ "f32" by decide, ↓reduceIte, g_f33, onBytes_eq, onNat_eq, show 17 + 2 ≤ b.length by omega])
  have h19 := eb_call (f := "f33") (val := .int (rdU16 b 19)) (by decide) (eb_cons ha0 (eb_cons (eb_num 19) eb_nil))
    (by simp only [F, ext, show ("f33" : String) ≠ "f3" by decide, show ("f33" : String) ≠ "f36" by decide, show ("f33" : String) ≠ "f32" by decide, ↓reduceIte, g_f33, onBytes_eq, onNat_eq, show 19 + 2 ≤ b.length by omega])
  have h21 := eb_call (f := "f32") (val := .int (rdU32 b 21)) (by decide) (eb_cons ha0 (eb_cons (eb_num 21) eb_nil))
    (by simp only [F, ext, show ("f32" : String) ≠ "f3" by decide, show ("f32" : String) ≠ "f36" by decide, ↓reduceIte, g_f32, onBytes_eq, onNat_eq, show 21 + 4 ≤ b.length by omega])
  have h53 := eb_call (f := "f33") (val := .int (rdU16 b 53)) (by decide) (eb_cons ha0 (eb_cons (eb_num 53) eb_nil))
    (by simp only [F, ext, show ("f33" : String) ≠ "f3" by decide, show ("f33" : String) ≠ "f36" by decide, show ("f33" : String) ≠ "f32" by decide, ↓reduceIte, g_f33, onBytes_eq, onNat_eq, show 53 + 2 ≤ b.length by omega])
  have h59 := eb_call (f := "f33") (val := .int (rdU16 b 59)) (by decide) (eb_cons ha0 (eb_cons (eb_num 59) eb_nil))
    (by simp only [F, ext, show ("f33" : String) ≠ "f3" by decide, show ("f33" : String) ≠ "f36" by decide, show ("f33" : String) ≠ "f32" by decide, ↓reduceIte, g_f33, onBytes_eq, onNat_eq, show 59 + 2 ≤ b.length by omega])
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_and_prop (eb_ne h17 (eb_num 1)) (fun _ => eb_ne h17 (eb_num 2)))
      (fun _ => eb_ne h19 (eb_num 62)))
      (fun _ => eb_ne h21 (eb_num 1)))
      (fun _ => eb_ne h53 (eb_num 64)))
      (fun _ => eb_ne h59 (eb_num 64)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ => ?_)
  have hisEx := eb_ite_nat (eb_eq h17 (eb_num 2)) (fun _ => eb_num 1) (fun _ => eb_num 0)
  have h41 := eb_call (f := "f36") (val := .int (rdU64 b 41)) (by decide) (eb_cons ha0 (eb_cons (eb_num 41) eb_nil))
    (by simp only [F, ext, show ("f36" : String) ≠ "f3" by decide, ↓reduceIte, g_f36, onBytes_eq, onNat_eq, show 41 + 8 ≤ b.length by omega])
  have h61 := eb_call (f := "f33") (val := .int (rdU16 b 61)) (by decide) (eb_cons ha0 (eb_cons (eb_num 61) eb_nil))
    (by simp only [F, ext, show ("f33" : String) ≠ "f3" by decide, show ("f33" : String) ≠ "f36" by decide, show ("f33" : String) ≠ "f32" by decide, ↓reduceIte, g_f33, onBytes_eq, onNat_eq, show 61 + 2 ≤ b.length by omega])
  have h63 := eb_call (f := "f33") (val := .int (rdU16 b 63)) (by decide) (eb_cons ha0 (eb_cons (eb_num 63) eb_nil))
    (by simp only [F, ext, show ("f33" : String) ≠ "f3" by decide, show ("f33" : String) ≠ "f36" by decide, show ("f33" : String) ≠ "f32" by decide, ↓reduceIte, g_f33, onBytes_eq, onNat_eq, show 63 + 2 ≤ b.length by omega])
  exact eb_call (f := "f3") (by decide)
    (eb_cons ha0 (eb_cons (eb_sub hlen (eb_num 1) (by omega))
      (eb_cons (eb_sub (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 48) (by omega))
        (eb_cons hisEx (eb_cons h41 (eb_cons h61 (eb_cons h63 eb_nil)))))))
    (by simp only [ext, ↓reduceIte, g_f3, onBytes_eq, onNat_eq]; exact ite_true_eq ⟨by omega, hb⟩)

private def g_f2 : List Val → Option Val
  | [v0] => onBytes v0 fun b => if ∀ x ∈ b, x < 256 then some (.int (x86DecodeOk b)) else none
  | _ => none

private theorem val_f1 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {j : Nat}
    (hb : ∀ x ∈ b, x < 256) (ha : Values ds env args [.bytes b, .int j]) :
    Value ds env (.call "f1" args) (.int (x86DecodeByte b j)) := by
  refine (Value.call (f := "f1") (by decide) (by decide) (shape_find sh d_f1 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext emptyOracle "f2" g_f2
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs v h e a ha => by
    rcases vs with _ | ⟨x, _ | _⟩ <;> simp [g_f2] at h
    rcases onBytes_elim h with ⟨b0, rfl, h1⟩
    split at h1
    · rename_i hc; cases h1; exact val_f2 sh hc ha
    · cases h1
  apply evalBody_sound hF
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int j)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int j) := rfl
  have hf2 := eb_call (f := "f2") (val := .int (x86DecodeOk b)) (by decide) (eb_cons ha0 eb_nil)
    (by simp only [F, ext, ↓reduceIte, g_f2, onBytes_eq]; exact ite_true_eq hb)
  dsimp only [d_f1, x86DecodeByte]
  exact eb_ite_nat (eb_eq ha1 (eb_num 1)) (fun _ => eb_num 10)
    (fun _ => eb_ite_nat (eb_eq hf2 (eb_num 1)) (fun _ => eb_num 49) (fun _ => eb_num 48))

theorem f0_gives {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    (hb : ∀ x ∈ b, x < 256) (ha : Values ds env args [.bytes b]) :
    Value ds env (.call "f0" args) (.bytes (x86DecodeVerdict b)) := by
  refine (Value.call (f := "f0") (by decide) (by decide) (shape_find sh d_f0 (by simp [expectedDefs])) rfl ha _).mpr ?_
  exact value_each_bytes (ds := ds) (env := [("a0", .bytes b)]) (e := .call "f1" (.cons (.name "a0") (.cons (.name "v0") .nil)))
    (x := "v0") 2 (x86DecodeByte b)
    (fun i _ => val_f1 sh hb (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))

end X86ExecBridge
