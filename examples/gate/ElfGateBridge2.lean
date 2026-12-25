import ElfGateBridge1

/-!
Contract-equation bridge for `elf_gate.ode`, Part 2:
section count & `.accord` header offset (`f31, f3, f2`), section validation
(`f34, f33, f32`), symbol validation (`f27, f26, f25`), relocation validation
(`f23, f22, f21, f20`), top-level orchestration (`f19, f18, f17, f16, f1`),
and `f0_gives` connecting `Value ds env (.call "f0" ...)` to `elfGateOut`.
-/

namespace GateElfBridge
open Ode GateEval GateElf

/-! ## Group 2A: `f31`, `f3`, `f2`, `f34` -/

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
    exact eb_ite_true (by have h := eb_ge ha6 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 0)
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
    have hne := eb_ge ha6 ha2; rw [decide_eq_false (by omega : ¬ shnum ≤ i)] at hne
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
    unfold elfOclHdrStage; dsimp only
    have hbad1 := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha2 (eb_num 2))
      (fun _ => eb_gt ha2 (eb_num 64)))
      (fun _ => eb_lt ha1 (eb_num 64)))
      (fun _ => eb_gt ha1 hlen))
      (fun hle => eb_gt (eb_mul (eb_num 64) ha2) (eb_sub hlen ha1 (by omega))))
      (fun _ => eb_eq ha3 (eb_num 0)))
      (fun _ => eb_ge ha3 ha2)
    refine eb_ite_nat_r hbad1 (by simp [or_assoc]) (fun _ => eb_num 0) fun h1ok => ?_
    have hst := eb_add ha1 (eb_mul (eb_num 64) ha3)
    have hso := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 24)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hss := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 32)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hbad2 := eb_or_prop (eb_or_prop
      (eb_gt hso hlen)
      (fun _ => eb_eq hss (eb_num 0)))
      (fun hle => eb_gt hss (eb_sub hlen hso (by omega)))
    refine eb_ite_nat_r hbad2 (by simp [or_assoc]) (fun _ => eb_num 0) fun h2ok => ?_
    have hfind := eb_only_call (f := "f4") (g := g_f4) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons hso (eb_cons (eb_add hso hss) (eb_cons (eb_num 1) (eb_cons (eb_num 1) eb_nil)))))))
      (by simp only [g_f4, onBytes_eq, onNat_eq,
        show 1 ≤ shnum by omega, show shoff + 64 * shnum ≤ elf.length by omega,
        show rdU64 elf (shoff + 64 * shstr + 24) ≤ rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) by omega,
        show rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) ≤ elf.length by omega,
        and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_or_prop (eb_eq hfind (eb_num 0)) (fun _ => eb_ge hfind ha2))
      (fun _ => eb_num 0) (fun _ => eb_add ha1 (eb_mul (eb_num 64) hfind))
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
    have hF : OracleOk ds (only ["f14", "f13", "f8", "f3"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f14 sh
      · exact vc_f13 sh
      · exact vc_f8 sh
      · exact vc_f3 sh
    apply evalBody_sound hF
    let F := only ["f14", "f13", "f8", "f3"]
    let e : List (String × Val) := [("a0", .bytes elf)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    unfold elfOclHdrOff
    have h14 := eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
      (eb_cons ha0 eb_nil) (by simp only [g_f14, onBytes_eq]; rfl)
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

theorem vc_f34 {ds : List Def} (sh : Shape ds) : ValidCall ds "f34" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f34) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨h, rfl, h4⟩ := onNat_elim h3
    obtain ⟨st, rfl, h5⟩ := onNat_elim h4
    obtain ⟨sf, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ss, rfl, h7⟩ := onNat_elim h6
    obtain ⟨np, rfl, h8⟩ := onNat_elim h7
    obtain ⟨ne, rfl, h9⟩ := onNat_elim h8
    split at h9
    · rename_i hc; injection h9 with hv; subst hv
      have hd := sh.find d_f34 (by simp [expectedDefs])
      refine (Value.call (f := "f34") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f35", "f12", "f11", "f10", "f6", "f13", "f7"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact vc_f35 sh
        · exact vc_f12 sh
        · exact vc_f11 sh
        · exact vc_f10 sh
        · exact vc_f6 sh
        · exact vc_f13 sh
        · exact vc_f7 sh
      apply evalBody_sound hF
      let F := only ["f35", "f12", "f11", "f10", "f6", "f13", "f7"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum),
        ("a3", .int h), ("a4", .int st), ("a5", .int sf), ("a6", .int ss), ("a7", .int np), ("a8", .int ne)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int h) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int st) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int sf) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int ss) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int np) := rfl
      have ha8 : evalBody F e (.name "a8") = some (.int ne) := rfl
      have hlen := eb_len ha0
      have h35 := eb_only_call (f := "f35") (g := g_f35) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha7 (eb_cons ha8 eb_nil)))
        (by simp only [g_f35, onBytes_eq, onNat_eq, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      have h12 := eb_only_call (f := "f12") (g := g_f12) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha7 (eb_cons ha8 eb_nil)))
        (by simp only [g_f12, onBytes_eq, onNat_eq, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      have h11 := eb_only_call (f := "f11") (g := g_f11) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha7 (eb_cons ha8 eb_nil)))
        (by simp only [g_f11, onBytes_eq, onNat_eq, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      have h10 := eb_only_call (f := "f10") (g := g_f10) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha7 (eb_cons ha8 eb_nil)))
        (by simp only [g_f10, onBytes_eq, onNat_eq, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      have h6_n := eb_only_call (f := "f6") (g := g_f6) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha7 (eb_cons ha8 eb_nil)))
        (by simp only [g_f6, onBytes_eq, onNat_eq, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      have hfx := eb_mod (eb_div ha5 (eb_num 4) (by omega)) (eb_num 2) (by omega)
      have hfw := eb_mod ha5 (eb_num 2) (by omega)
      unfold secCheckBody; dsimp only
      have hhk := eb_or_prop (eb_or_prop (eb_or_prop
        (eb_eq ha4 (eb_num 14)) (fun _ => eb_eq ha4 (eb_num 15)))
        (fun _ => eb_eq ha4 (eb_num 16))) (fun _ => eb_eq h35 (eb_num 1))
      refine eb_ite_nat_r hhk (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_and_prop (eb_eq hfx (eb_num 1)) (fun _ => eb_eq h12 (eb_num 0)))
        (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_eq h12 (eb_num 1))
        (fun _ => eb_ite_nat_r
          (eb_and_prop (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_gt ha6 (eb_num 0)))
            (fun _ => eb_eq hfw (eb_num 0))) (fun _ => eb_eq hfx (eb_num 1)))
          (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)) fun _ => ?_
      refine eb_ite_nat (eb_eq h11 (eb_num 1))
        (fun _ => eb_ite_nat_r
          (eb_and_prop (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_eq ha5 (eb_num 0)))
            (fun _ => eb_gt ha6 (eb_num 0))) (fun _ => eb_le ha6 (eb_num 1048576)))
          (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)) fun _ => ?_
      refine eb_ite_nat (eb_eq h10 (eb_num 1))
        (fun _ => eb_ite_nat_r
          (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_eq ha5 (eb_num 0)))
            (fun _ => eb_gt ha6 (eb_num 0)))
          (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)) fun _ => ?_
      refine eb_ite_nat (eb_eq h6_n (eb_num 1))
        (fun _ => eb_ite_nat_r
          (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_eq hfw (eb_num 0)))
            (fun _ => eb_eq hfx (eb_num 0)))
          (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)) fun _ => ?_
      refine eb_ite_nat (eb_eq ha4 (eb_num 2)) (fun _ => ?_) (fun _ => eb_num 1)
      have hlink := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 40)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show h + 40 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hent := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 56)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show h + 56 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hsym_ok := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hent (eb_num 24))
        (fun _ => eb_ge ha6 (eb_num 24)))
        (fun _ => eb_eq (eb_mod ha6 (eb_num 24) (by omega)) (eb_num 0)))
        (fun _ => eb_gt hlink (eb_num 0)))
        (fun _ => eb_lt hlink ha2)
      refine eb_ite_nat_r hsym_ok (by simp [and_assoc]) (fun hlok => ?_) (fun _ => eb_num 0)
      have hlh := eb_add ha1 (eb_mul (eb_num 64) hlink)
      have hlty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hlh (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * rdU32 elf (h + 40) + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hloff := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hlh (eb_num 24)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * rdU32 elf (h + 40) + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hlsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hlh (eb_num 32)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * rdU32 elf (h + 40) + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hl_ok := eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hlty (eb_num 3))
        (fun _ => eb_gt hlsz (eb_num 0)))
        (fun _ => eb_le hloff hlen))
        (fun hle => eb_le hlsz (eb_sub hlen hloff (by omega)))
      exact eb_ite_nat_r hl_ok (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h9
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f34] at hs

/-! ## Group 2B: `f33`, `f32`, `f27`, `f26` -/

theorem vc_f33 {ds : List Def} (sh : Shape ds) : ValidCall ds "f33" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f33) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨i, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hc; injection h6 with hv; subst hv
      have hd := sh.find d_f33 (by simp [expectedDefs])
      refine (Value.call (f := "f33") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7", "f13", "f9", "f34"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact vc_f7 sh
        · exact vc_f13 sh
        · exact vc_f9 sh
        · exact vc_f34 sh
      apply evalBody_sound hF
      let F := only ["f7", "f13", "f9", "f34"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum),
        ("a3", .int so), ("a4", .int se), ("a5", .int i)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int i) := rfl
      have hlen := eb_len ha0
      have hh := eb_add ha1 (eb_mul (eb_num 64) ha5)
      have hnm := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hh eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hfl := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 8)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * i + 8 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hoff := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 24)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * i + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 32)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * i + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      unfold secOkOne; dsimp only
      have hbody := eb_ite_nat (eb_eq hty (eb_num 8)) (fun _ => eb_num 1) fun _ =>
        eb_ite_nat (eb_and_prop (eb_le hoff hlen) (fun hle => eb_le hsz (eb_sub hlen hoff (by omega))))
          (fun _ => eb_num 1) (fun _ => eb_num 0)
      refine eb_ite_nat (eb_eq hbody (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ge hnm (eb_sub ha4 ha3 hc.2.2.1)) (fun _ => eb_num 0) fun hnm_lt => ?_
      have hnp := eb_add ha3 hnm
      have hne := eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons ha4 eb_nil)))
        (by simp only [g_f9, onBytes_eq, onNat_eq, show so + rdU32 elf (shoff + 64 * i) ≤ se by omega, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne ha4)) (fun _ => eb_num 0) fun hne_ok => ?_
      exact eb_only_call (f := "f34") (g := g_f34) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons hh (eb_cons hty (eb_cons hfl (eb_cons hsz (eb_cons hnp (eb_cons hne eb_nil)))))))))
        (by simp only [g_f34, onBytes_eq, onNat_eq, hc.2.1, show shoff + 64 * i + 64 ≤ elf.length by omega,
          show so + rdU32 elf (shoff + 64 * i) ≤ cstrEnd elf (so + rdU32 elf (shoff + 64 * i)) se by omega,
          show cstrEnd elf (so + rdU32 elf (shoff + 64 * i)) se ≤ elf.length by omega, and_self, ↓reduceIte])
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f33] at hs

private theorem f32_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (shoff shnum so se : Nat)
    (hsh : shoff + 64 * shnum ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d i : Nat), shnum - i = d → i ≤ shnum →
      ∀ {env args}, Values ds env args [.bytes elf, .int shoff, .int shnum, .int so, .int se, .int i] →
        Value ds env (.call "f32" args) (.int (allSecsOk elf shoff shnum so se i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = shnum := by omega
    subst hie
    have hd := sh.find d_f32 (by simp [expectedDefs])
    refine (Value.call (f := "f32") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int i),
      ("a3", .int so), ("a4", .int se), ("a5", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha5 : evalBody emptyOracle e (.name "a5") = some (.int i) := rfl
    rw [allSecsOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha5 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < shnum := by omega
    have hd := sh.find d_f32 (by simp [expectedDefs])
    refine (Value.call (f := "f32") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5] =>
        onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun sn' => onNat v3 fun so' =>
        onNat v4 fun se' => onNat v5 fun i' =>
          if e' = elf ∧ s' = shoff ∧ sn' = shnum ∧ so' = so ∧ se' = se ∧ i' = i + 1 then
            some (.int (allSecsOk elf shoff shnum so se (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f33"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f33 sh
    have hF : OracleOk ds (ext (only ["f33"]) "f32" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨s', rfl, h2⟩ := onNat_elim h1
        obtain ⟨sn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨so', rfl, h4⟩ := onNat_elim h3
        obtain ⟨se', rfl, h5⟩ := onNat_elim h4
        obtain ⟨i', rfl, h6⟩ := onNat_elim h5
        split at h6
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6'⟩
          rw [h1', h2', h3', h4', h5', h6'] at hargs'
          injection h6 with hv; subst hv
          exact f32_rec sh elf shoff shnum so se hsh hso hse d (i + 1) (by omega) (by omega) hargs'
        · simp at h6
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f33"]) "f32" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum),
      ("a3", .int so), ("a4", .int se), ("a5", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int i) := rfl
    rw [allSecsOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha5 ha2; rw [decide_eq_false (by omega : ¬ shnum ≤ i)] at hne
    refine eb_ite_false hne ?_
    have h33 := eb_ext_only_call (f := "f33") (g := g_f33) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 eb_nil))))))
      (by simp only [g_f33, onBytes_eq, onNat_eq, hlt, hsh, hso, hse, and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h33 (eb_num 1))
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons (eb_add ha5 (eb_num 1)) eb_nil))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))
      (fun _ => eb_num 0)

theorem vc_f32 {ds : List Def} (sh : Shape ds) : ValidCall ds "f32" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f32) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨i, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hc; injection h6 with hv; subst hv
      exact f32_rec sh elf shoff shnum so se hc.2.1 hc.2.2.1 hc.2.2.2 (shnum - i) i rfl hc.1 hargs
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f32] at hs

theorem vc_f27 {ds : List Def} (sh : Shape ds) : ValidCall ds "f27" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f27) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨sym_off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨so, rfl, h3⟩ := onNat_elim h2
    obtain ⟨se, rfl, h4⟩ := onNat_elim h3
    obtain ⟨ti, rfl, h5⟩ := onNat_elim h4
    obtain ⟨tsz, rfl, h6⟩ := onNat_elim h5
    obtain ⟨w, rfl, h7⟩ := onBytes_elim h6
    obtain ⟨k, rfl, h8⟩ := onNat_elim h7
    split at h8
    · rename_i hc; injection h8 with hv; subst hv
      have hd := sh.find d_f27 (by simp [expectedDefs])
      refine (Value.call (f := "f27") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7", "f9", "f8", "f13", "f28"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact vc_f7 sh
        · exact vc_f9 sh
        · exact vc_f8 sh
        · exact vc_f13 sh
        · exact vc_f28 sh
      apply evalBody_sound hF
      let F := only ["f7", "f9", "f8", "f13", "f28"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int so),
        ("a3", .int se), ("a4", .int ti), ("a5", .int tsz), ("a6", .bytes w), ("a7", .int k)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int sym_off) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int so) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int se) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int ti) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int tsz) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.bytes w) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int k) := rfl
      have he := eb_add ha1 (eb_mul (eb_num 24) ha7)
      have hnm := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons he eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show sym_off + 24 * k + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hinfo := eb_idx ha0 (eb_add he (eb_num 4)) (by omega)
      have hbind := eb_div hinfo (eb_num 16) (by omega)
      have htype := eb_mod hinfo (eb_num 16) (by omega)
      have hshndx := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 6)) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show sym_off + 24 * k + 6 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hval := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 8)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show sym_off + 24 * k + 8 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 16)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show sym_off + 24 * k + 16 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      unfold symOkOne; dsimp only
      refine eb_ite_nat (eb_ge hnm (eb_sub ha3 ha2 hc.2.1)) (fun _ => eb_num 0) fun hnm_lt => ?_
      have hnp := eb_add ha2 hnm
      have hne := eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons ha3 eb_nil)))
        (by simp only [g_f9, onBytes_eq, onNat_eq, show so + rdU32 elf (sym_off + 24 * k) ≤ se by omega, hc.2.2.1, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne ha3)) (fun _ => eb_num 0) fun hne_ok => ?_
      refine eb_ite_nat (eb_or_prop (eb_gt hbind (eb_num 2)) (fun _ => eb_eq hshndx (eb_num 0))) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_gt hbind (eb_num 0)) (fun _ => ?_) (fun _ => ?_)
      · have hcid := eb_only_call (f := "f28") (g := g_f28) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hnp (eb_cons hne (eb_cons ha6 eb_nil))))
          (by simp only [g_f28, onBytes_eq, onNat_eq,
            show so + rdU32 elf (sym_off + 24 * k) ≤ cstrEnd elf (so + rdU32 elf (sym_off + 24 * k)) se by omega,
            show cstrEnd elf (so + rdU32 elf (sym_off + 24 * k)) se ≤ elf.length by omega,
            hc.2.2.2, and_self, ↓reduceIte]; rfl)
        have hgl := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
          (eb_eq hbind (eb_num 1))
          (fun _ => eb_eq htype (eb_num 2)))
          (fun _ => eb_eq hshndx ha4))
          (fun _ => eb_gt hsz (eb_num 0)))
          (fun _ => eb_le hval ha5))
          (fun hle => eb_le hsz (eb_sub ha5 hval (by omega))))
          (fun _ => eb_eq hcid (eb_num 1))
        exact eb_ite_nat_r hgl (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
      · refine eb_ite_nat (eb_eq hshndx ha4) (fun _ => ?_) (fun _ => eb_num 1)
        refine eb_ite_nat (eb_eq htype (eb_num 3)) (fun _ => eb_num 1) fun _ => ?_
        have hloc := eb_and_prop (eb_and_prop (eb_and_prop
          (eb_eq htype (eb_num 2))
          (fun _ => eb_gt hne hnp))
          (fun _ => eb_le hval ha5))
          (fun hle => eb_le hsz (eb_sub ha5 hval (by omega)))
        exact eb_ite_nat_r hloc (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h8
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f27] at hs

private theorem f26_rec {ds : List Def} (sh : Shape ds) (elf w : List Nat)
    (sym_off nsyms so se ti tsz : Nat)
    (hsym : sym_off + 24 * nsyms ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) (hw : w.length = 52) :
    ∀ (d k : Nat), nsyms - k = d → k ≤ nsyms →
      ∀ {env args}, Values ds env args
        [.bytes elf, .int sym_off, .int nsyms, .int so, .int se, .int ti, .int tsz, .bytes w, .int k] →
        Value ds env (.call "f26" args) (.int (allSymsOk elf sym_off nsyms so se ti tsz w k))
  | 0, k, hd0, hle, env, args, hargs => by
    have hke : k = nsyms := by omega
    subst hke
    have hd := sh.find d_f26 (by simp [expectedDefs])
    refine (Value.call (f := "f26") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int k),
      ("a3", .int so), ("a4", .int se), ("a5", .int ti), ("a6", .int tsz), ("a7", .bytes w), ("a8", .int k)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int k) := rfl
    have ha8 : evalBody emptyOracle e (.name "a8") = some (.int k) := rfl
    rw [allSymsOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha8 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, k, hdd, hle, env, args, hargs => by
    have hlt : k < nsyms := by omega
    have hd := sh.find d_f26 (by simp [expectedDefs])
    refine (Value.call (f := "f26") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
        onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun n' => onNat v3 fun so' =>
        onNat v4 fun se' => onNat v5 fun ti' => onNat v6 fun ts' => onBytes v7 fun w' => onNat v8 fun k' =>
          if e' = elf ∧ s' = sym_off ∧ n' = nsyms ∧ so' = so ∧ se' = se ∧
             ti' = ti ∧ ts' = tsz ∧ w' = w ∧ k' = k + 1 then
            some (.int (allSymsOk elf sym_off nsyms so se ti tsz w (k + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f27"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f27 sh
    have hF : OracleOk ds (ext (only ["f27"]) "f26" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨s', rfl, h2⟩ := onNat_elim h1
        obtain ⟨n', rfl, h3⟩ := onNat_elim h2
        obtain ⟨so', rfl, h4⟩ := onNat_elim h3
        obtain ⟨se', rfl, h5⟩ := onNat_elim h4
        obtain ⟨ti', rfl, h6⟩ := onNat_elim h5
        obtain ⟨ts', rfl, h7⟩ := onNat_elim h6
        obtain ⟨w', rfl, h8⟩ := onBytes_elim h7
        obtain ⟨k', rfl, h9⟩ := onNat_elim h8
        split at h9
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
          rw [h1', h2', h3', h4', h5', h6', h7', h8', h9'] at hargs'
          injection h9 with hv; subst hv
          exact f26_rec sh elf w sym_off nsyms so se ti tsz hsym hso hse hw d (k + 1) (by omega) (by omega) hargs'
        · simp at h9
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
      | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f27"]) "f26" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int nsyms),
      ("a3", .int so), ("a4", .int se), ("a5", .int ti), ("a6", .int tsz), ("a7", .bytes w), ("a8", .int k)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int sym_off) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int nsyms) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int ti) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int tsz) := rfl
    have ha7 : evalBody F e (.name "a7") = some (.bytes w) := rfl
    have ha8 : evalBody F e (.name "a8") = some (.int k) := rfl
    rw [allSymsOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha8 ha2; rw [decide_eq_false (by omega : ¬ nsyms ≤ k)] at hne
    refine eb_ite_false hne ?_
    have h27 := eb_ext_only_call (f := "f27") (g := g_f27) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons ha8 eb_nil))))))))
      (by simp only [g_f27, onBytes_eq, onNat_eq, show sym_off + 24 * k + 24 ≤ elf.length by omega, hso, hse, hw, and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h27 (eb_num 1))
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons (eb_add ha8 (eb_num 1)) eb_nil)))))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))
      (fun _ => eb_num 0)

theorem vc_f26 {ds : List Def} (sh : Shape ds) : ValidCall ds "f26" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f26) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨sym_off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨nsyms, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨ti, rfl, h6⟩ := onNat_elim h5
    obtain ⟨tsz, rfl, h7⟩ := onNat_elim h6
    obtain ⟨w, rfl, h8⟩ := onBytes_elim h7
    obtain ⟨k, rfl, h9⟩ := onNat_elim h8
    split at h9
    · rename_i hc; injection h9 with hv; subst hv
      exact f26_rec sh elf w sym_off nsyms so se ti tsz hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (nsyms - k) k rfl hc.1 hargs
    · simp at h9
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f26] at hs

/-! ## Group 2C: `f25`, `f23`, `f22` -/

private theorem f25_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (sym_off nsyms : Nat)
    (hsym : sym_off + 24 * nsyms ≤ elf.length) :
    ∀ (d k : Nat), nsyms - k = d → k ≤ nsyms →
      ∀ {env args}, Values ds env args [.bytes elf, .int sym_off, .int nsyms, .int k] →
        Value ds env (.call "f25" args) (.int (countNonlocalSyms elf sym_off nsyms k))
  | 0, k, hd0, hle, env, args, hargs => by
    have hke : k = nsyms := by omega
    subst hke
    have hd := sh.find d_f25 (by simp [expectedDefs])
    refine (Value.call (f := "f25") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int k), ("a3", .int k)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int k) := rfl
    have ha3 : evalBody emptyOracle e (.name "a3") = some (.int k) := rfl
    rw [countNonlocalSyms, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha3 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 0)
  | d + 1, k, hdd, hle, env, args, hargs => by
    have hlt : k < nsyms := by omega
    have hd := sh.find d_f25 (by simp [expectedDefs])
    refine (Value.call (f := "f25") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3] =>
        onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun n' => onNat v3 fun k' =>
          if e' = elf ∧ s' = sym_off ∧ n' = nsyms ∧ k' = k + 1 then
            some (.int (countNonlocalSyms elf sym_off nsyms (k + 1)))
          else none
      | _ => none
    have hF : OracleOk ds (ext emptyOracle "f25" gself) := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨s', rfl, h2⟩ := onNat_elim h1
        obtain ⟨n', rfl, h3⟩ := onNat_elim h2
        obtain ⟨k', rfl, h4⟩ := onNat_elim h3
        split at h4
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4'⟩
          rw [h1', h2', h3', h4'] at hargs'
          injection h4 with hv; subst hv
          exact f25_rec sh elf sym_off nsyms hsym d (k + 1) (by omega) (by omega) hargs'
        · simp at h4
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext emptyOracle "f25" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int nsyms), ("a3", .int k)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int sym_off) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int nsyms) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int k) := rfl
    rw [countNonlocalSyms, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha3 ha2; rw [decide_eq_false (by omega : ¬ nsyms ≤ k)] at hne
    refine eb_ite_false hne ?_
    have hbind := eb_div (eb_idx ha0 (eb_add (eb_add ha1 (eb_mul (eb_num 24) ha3)) (eb_num 4)) (by omega)) (eb_num 16) (by omega)
    have hcur := eb_ite_nat (eb_gt hbind (eb_num 0)) (fun _ => eb_num 1) (fun _ => eb_num 0)
    have hrec := eb_ext_self_call (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons (eb_add ha3 (eb_num 1)) eb_nil))))
      (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]; rfl)
    exact eb_add hcur hrec

theorem vc_f25 {ds : List Def} (sh : Shape ds) : ValidCall ds "f25" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f25) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨sym_off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨nsyms, rfl, h3⟩ := onNat_elim h2
    obtain ⟨k, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hc; injection h4 with hv; subst hv
      exact f25_rec sh elf sym_off nsyms hc.2 (nsyms - k) k rfl hc.1 hargs
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f25] at hs

theorem vc_f23 {ds : List Def} (sh : Shape ds) : ValidCall ds "f23" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f23) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨mach, rfl, h2⟩ := onNat_elim h1
    obtain ⟨roff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨tsz, rfl, h4⟩ := onNat_elim h3
    obtain ⟨nsyms, rfl, h5⟩ := onNat_elim h4
    obtain ⟨r, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hc; injection h6 with hv; subst hv
      have hd := sh.find d_f23 (by simp [expectedDefs])
      refine (Value.call (f := "f23") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f13", "f7", "f24"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl
        · exact vc_f13 sh
        · exact vc_f7 sh
        · exact vc_f24 sh
      apply evalBody_sound hF
      let F := only ["f13", "f7", "f24"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int mach), ("a2", .int roff),
        ("a3", .int tsz), ("a4", .int nsyms), ("a5", .int r)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int mach) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int roff) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int tsz) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int nsyms) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int r) := rfl
      have he := eb_add ha2 (eb_mul (eb_num 24) ha5)
      have hroff := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons he eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show roff + 24 * r + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hrt := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 8)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show roff + 24 * r + 8 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hrsym := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 12)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show roff + 24 * r + 12 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hrtok := eb_only_call (f := "f24") (g := g_f24) (by decide) (by decide) rfl
        (eb_cons ha1 (eb_cons hrt eb_nil))
        (by simp only [g_f24, onNat_eq]; rfl)
      unfold relaEntryOk; dsimp only
      have hok := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge ha3 (eb_num 4))
        (fun hge => eb_le hroff (eb_sub ha3 (eb_num 4) (by omega))))
        (fun _ => eb_gt hrsym (eb_num 0)))
        (fun _ => eb_lt hrsym ha4))
        (fun _ => eb_eq hrtok (eb_num 1))
      exact eb_ite_nat_r hok (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f23] at hs

private theorem f22_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (mach roff nrel tsz nsyms : Nat)
    (hrel : roff + 24 * nrel ≤ elf.length) :
    ∀ (d r : Nat), nrel - r = d → r ≤ nrel →
      ∀ {env args}, Values ds env args
        [.bytes elf, .int mach, .int roff, .int nrel, .int tsz, .int nsyms, .int r] →
        Value ds env (.call "f22" args) (.int (allRelaEntriesOk elf mach roff nrel tsz nsyms r))
  | 0, r, hd0, hle, env, args, hargs => by
    have hre : r = nrel := by omega
    subst hre
    have hd := sh.find d_f22 (by simp [expectedDefs])
    refine (Value.call (f := "f22") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int mach), ("a2", .int roff),
      ("a3", .int r), ("a4", .int tsz), ("a5", .int nsyms), ("a6", .int r)]
    have ha3 : evalBody emptyOracle e (.name "a3") = some (.int r) := rfl
    have ha6 : evalBody emptyOracle e (.name "a6") = some (.int r) := rfl
    rw [allRelaEntriesOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha6 ha3; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, r, hdd, hle, env, args, hargs => by
    have hlt : r < nrel := by omega
    have hd := sh.find d_f22 (by simp [expectedDefs])
    refine (Value.call (f := "f22") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun e' => onNat v1 fun m' => onNat v2 fun ro' => onNat v3 fun nr' =>
        onNat v4 fun ts' => onNat v5 fun ns' => onNat v6 fun r' =>
          if e' = elf ∧ m' = mach ∧ ro' = roff ∧ nr' = nrel ∧ ts' = tsz ∧ ns' = nsyms ∧ r' = r + 1 then
            some (.int (allRelaEntriesOk elf mach roff nrel tsz nsyms (r + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f23"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f23 sh
    have hF : OracleOk ds (ext (only ["f23"]) "f22" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨m', rfl, h2⟩ := onNat_elim h1
        obtain ⟨ro', rfl, h3⟩ := onNat_elim h2
        obtain ⟨nr', rfl, h4⟩ := onNat_elim h3
        obtain ⟨ts', rfl, h5⟩ := onNat_elim h4
        obtain ⟨ns', rfl, h6⟩ := onNat_elim h5
        obtain ⟨r', rfl, h7⟩ := onNat_elim h6
        split at h7
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7'⟩
          rw [h1', h2', h3', h4', h5', h6', h7'] at hargs'
          injection h7 with hv; subst hv
          exact f22_rec sh elf mach roff nrel tsz nsyms hrel d (r + 1) (by omega) (by omega) hargs'
        · simp at h7
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f23"]) "f22" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int mach), ("a2", .int roff),
      ("a3", .int nrel), ("a4", .int tsz), ("a5", .int nsyms), ("a6", .int r)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int mach) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int roff) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int nrel) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int tsz) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int nsyms) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int r) := rfl
    rw [allRelaEntriesOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha6 ha3; rw [decide_eq_false (by omega : ¬ nrel ≤ r)] at hne
    refine eb_ite_false hne ?_
    have h23 := eb_ext_only_call (f := "f23") (g := g_f23) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 eb_nil))))))
      (by simp only [g_f23, onBytes_eq, onNat_eq, show roff + 24 * r + 24 ≤ elf.length by omega, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h23 (eb_num 1))
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons (eb_add ha6 (eb_num 1)) eb_nil)))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))
      (fun _ => eb_num 0)

theorem vc_f22 {ds : List Def} (sh : Shape ds) : ValidCall ds "f22" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f22) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨mach, rfl, h2⟩ := onNat_elim h1
    obtain ⟨roff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨nrel, rfl, h4⟩ := onNat_elim h3
    obtain ⟨tsz, rfl, h5⟩ := onNat_elim h4
    obtain ⟨nsyms, rfl, h6⟩ := onNat_elim h5
    obtain ⟨r, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hc; injection h7 with hv; subst hv
      exact f22_rec sh elf mach roff nrel tsz nsyms hc.2 (nrel - r) r rfl hc.1 hargs
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f22] at hs

theorem vc_f21 {ds : List Def} (sh : Shape ds) : ValidCall ds "f21" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f21) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨mach, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shoff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shnum, rfl, h4⟩ := onNat_elim h3
    obtain ⟨so, rfl, h5⟩ := onNat_elim h4
    obtain ⟨se, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ti, rfl, h7⟩ := onNat_elim h6
    obtain ⟨tsz, rfl, h8⟩ := onNat_elim h7
    obtain ⟨si, rfl, h9⟩ := onNat_elim h8
    obtain ⟨nsyms, rfl, h10⟩ := onNat_elim h9
    obtain ⟨i, rfl, h11⟩ := onNat_elim h10
    split at h11
    · rename_i hc; injection h11 with hv; subst hv
      have hd := sh.find d_f21 (by simp [expectedDefs])
      refine (Value.call (f := "f21") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7", "f13", "f5", "f22"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact vc_f7 sh
        · exact vc_f13 sh
        · exact vc_f5 sh
        · exact vc_f22 sh
      apply evalBody_sound hF
      let F := only ["f7", "f13", "f5", "f22"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int mach), ("a2", .int shoff),
        ("a3", .int shnum), ("a4", .int so), ("a5", .int se), ("a6", .int ti),
        ("a7", .int tsz), ("a8", .int si), ("a9", .int nsyms), ("a10", .int i)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int mach) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int shoff) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shnum) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int so) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int se) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int ti) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int tsz) := rfl
      have ha8 : evalBody F e (.name "a8") = some (.int si) := rfl
      have ha9 : evalBody F e (.name "a9") = some (.int nsyms) := rfl
      have ha10 : evalBody F e (.name "a10") = some (.int i) := rfl
      have hlen := eb_len ha0
      have hh := eb_add ha2 (eb_mul (eb_num 64) ha10)
      have hty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hoff := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 24)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * i + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 32)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * i + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hlink := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 40)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 40 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hinfo := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 44)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 44 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hent := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hh (eb_num 56)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * i + 56 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have htgt := eb_ite_nat (eb_and_prop (eb_gt hinfo (eb_num 0)) (fun _ => eb_lt hinfo ha3))
        (fun hlt => eb_only_call (f := "f5") (g := g_f5) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons ha2 (eb_cons ha4 (eb_cons ha5 (eb_cons hinfo (eb_cons (eb_num 4) eb_nil))))))
          (by simp only [g_f5, onBytes_eq, onNat_eq, show shoff + 64 * rdU32 elf (shoff + 64 * i + 44) + 64 ≤ elf.length by omega, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl))
        (fun _ => eb_num 0)
      unfold relaSecOkOne; dsimp only
      refine eb_ite_nat (eb_eq hty (eb_num 9))
        (fun _ => eb_ite_nat (eb_or_prop (eb_eq hinfo ha6) (fun _ => eb_eq htgt (eb_num 1))) (fun _ => eb_num 0) (fun _ => eb_num 1))
        fun _ => ?_
      refine eb_ite_nat (eb_eq hty (eb_num 4)) (fun _ => ?_) (fun _ => eb_num 1)
      refine eb_ite_nat (eb_eq htgt (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_eq hinfo ha6) (fun _ => ?_) (fun _ => eb_num 1)
      have hrok := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hlink ha8)
        (fun _ => eb_eq hent (eb_num 24)))
        (fun _ => eb_le hoff hlen))
        (fun hle => eb_le hsz (eb_sub hlen hoff (by omega))))
        (fun _ => eb_eq (eb_mod hsz (eb_num 24) (by omega)) (eb_num 0))
      refine eb_ite_nat_r hrok (by simp [and_assoc]) (fun hrok_h => ?_) (fun _ => eb_num 0)
      exact eb_only_call (f := "f22") (g := g_f22) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons hoff (eb_cons (eb_div hsz (eb_num 24) (by omega)) (eb_cons ha7 (eb_cons ha9 (eb_cons (eb_num 0) eb_nil)))))))
        (by simp only [g_f22, onBytes_eq, onNat_eq, Nat.zero_le,
          show rdU64 elf (shoff + 64 * i + 24) + 24 * (rdU64 elf (shoff + 64 * i + 32) / 24) ≤ elf.length by omega,
          and_self, ↓reduceIte])
    · simp at h11
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f21] at hs

private theorem f20_rec {ds : List Def} (sh : Shape ds) (elf : List Nat)
    (mach shoff shnum so se ti tsz si nsyms : Nat)
    (hsh : shoff + 64 * shnum ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d i : Nat), shnum - i = d → i ≤ shnum →
      ∀ {env args}, Values ds env args
        [.bytes elf, .int mach, .int shoff, .int shnum, .int so, .int se,
         .int ti, .int tsz, .int si, .int nsyms, .int i] →
        Value ds env (.call "f20" args) (.int (allRelasOk elf mach shoff shnum so se ti tsz si nsyms i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = shnum := by omega
    subst hie
    have hd := sh.find d_f20 (by simp [expectedDefs])
    refine (Value.call (f := "f20") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int mach), ("a2", .int shoff),
      ("a3", .int i), ("a4", .int so), ("a5", .int se), ("a6", .int ti),
      ("a7", .int tsz), ("a8", .int si), ("a9", .int nsyms), ("a10", .int i)]
    have ha3 : evalBody emptyOracle e (.name "a3") = some (.int i) := rfl
    have ha10 : evalBody emptyOracle e (.name "a10") = some (.int i) := rfl
    rw [allRelasOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha10 ha3; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < shnum := by omega
    have hd := sh.find d_f20 (by simp [expectedDefs])
    refine (Value.call (f := "f20") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] =>
        onBytes v0 fun e' => onNat v1 fun m' => onNat v2 fun s' => onNat v3 fun sn' =>
        onNat v4 fun so' => onNat v5 fun se' => onNat v6 fun ti' => onNat v7 fun ts' =>
        onNat v8 fun si' => onNat v9 fun ns' => onNat v10 fun i' =>
          if e' = elf ∧ m' = mach ∧ s' = shoff ∧ sn' = shnum ∧ so' = so ∧ se' = se ∧
             ti' = ti ∧ ts' = tsz ∧ si' = si ∧ ns' = nsyms ∧ i' = i + 1 then
            some (.int (allRelasOk elf mach shoff shnum so se ti tsz si nsyms (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f21"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f21 sh
    have hF : OracleOk ds (ext (only ["f21"]) "f20" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨m', rfl, h2⟩ := onNat_elim h1
        obtain ⟨s', rfl, h3⟩ := onNat_elim h2
        obtain ⟨sn', rfl, h4⟩ := onNat_elim h3
        obtain ⟨so', rfl, h5⟩ := onNat_elim h4
        obtain ⟨se', rfl, h6⟩ := onNat_elim h5
        obtain ⟨ti', rfl, h7⟩ := onNat_elim h6
        obtain ⟨ts', rfl, h8⟩ := onNat_elim h7
        obtain ⟨si', rfl, h9⟩ := onNat_elim h8
        obtain ⟨ns', rfl, h10⟩ := onNat_elim h9
        obtain ⟨i', rfl, h11⟩ := onNat_elim h10
        split at h11
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11'⟩
          rw [h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11'] at hargs'
          injection h11 with hv; subst hv
          exact f20_rec sh elf mach shoff shnum so se ti tsz si nsyms hsh hso hse d (i + 1) (by omega) (by omega) hargs'
        · simp at h11
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
      | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
      | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f21"]) "f20" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int mach), ("a2", .int shoff),
      ("a3", .int shnum), ("a4", .int so), ("a5", .int se), ("a6", .int ti),
      ("a7", .int tsz), ("a8", .int si), ("a9", .int nsyms), ("a10", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int mach) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int shoff) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int shnum) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int so) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int se) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int ti) := rfl
    have ha7 : evalBody F e (.name "a7") = some (.int tsz) := rfl
    have ha8 : evalBody F e (.name "a8") = some (.int si) := rfl
    have ha9 : evalBody F e (.name "a9") = some (.int nsyms) := rfl
    have ha10 : evalBody F e (.name "a10") = some (.int i) := rfl
    rw [allRelasOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha10 ha3; rw [decide_eq_false (by omega : ¬ shnum ≤ i)] at hne
    refine eb_ite_false hne ?_
    have h21 := eb_ext_only_call (f := "f21") (g := g_f21) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons ha8 (eb_cons ha9 (eb_cons ha10 eb_nil)))))))))))
      (by simp only [g_f21, onBytes_eq, onNat_eq, hlt, hsh, hso, hse, and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h21 (eb_num 1))
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons ha8 (eb_cons ha9 (eb_cons (eb_add ha10 (eb_num 1)) eb_nil)))))))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))
      (fun _ => eb_num 0)

theorem vc_f20 {ds : List Def} (sh : Shape ds) : ValidCall ds "f20" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f20) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨mach, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shoff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shnum, rfl, h4⟩ := onNat_elim h3
    obtain ⟨so, rfl, h5⟩ := onNat_elim h4
    obtain ⟨se, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ti, rfl, h7⟩ := onNat_elim h6
    obtain ⟨tsz, rfl, h8⟩ := onNat_elim h7
    obtain ⟨si, rfl, h9⟩ := onNat_elim h8
    obtain ⟨nsyms, rfl, h10⟩ := onNat_elim h9
    obtain ⟨i, rfl, h11⟩ := onNat_elim h10
    split at h11
    · rename_i hc; injection h11 with hv; subst hv
      exact f20_rec sh elf mach shoff shnum so se ti tsz si nsyms hc.2.1 hc.2.2.1 hc.2.2.2 (shnum - i) i rfl hc.1 hargs
    · simp at h11
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f20] at hs

/-! ## Group 2D: `f19`, `f18`, `f17`, `f16`, `f1`, and `f0_gives` -/

theorem vc_f19 {ds : List Def} (sh : Shape ds) : ValidCall ds "f19" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f19) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨w, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨mach, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shoff, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shnum, rfl, h5⟩ := onNat_elim h4
    obtain ⟨so, rfl, h6⟩ := onNat_elim h5
    obtain ⟨se, rfl, h7⟩ := onNat_elim h6
    obtain ⟨ti, rfl, h8⟩ := onNat_elim h7
    obtain ⟨oi, rfl, h9⟩ := onNat_elim h8
    obtain ⟨si, rfl, h10⟩ := onNat_elim h9
    split at h10
    · rename_i hc; injection h10 with hv; subst hv
      have hd := sh.find d_f19 (by simp [expectedDefs])
      refine (Value.call (f := "f19") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f13", "f7", "f30", "f26", "f25", "f20"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · exact vc_f13 sh
        · exact vc_f7 sh
        · exact vc_f30 sh
        · exact vc_f26 sh
        · exact vc_f25 sh
        · exact vc_f20 sh
      apply evalBody_sound hF
      let F := only ["f13", "f7", "f30", "f26", "f25", "f20"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes w), ("a2", .int mach),
        ("a3", .int shoff), ("a4", .int shnum), ("a5", .int so), ("a6", .int se),
        ("a7", .int ti), ("a8", .int oi), ("a9", .int si)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.bytes w) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int mach) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shoff) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int shnum) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int so) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int se) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int ti) := rfl
      have ha8 : evalBody F e (.name "a8") = some (.int oi) := rfl
      have ha9 : evalBody F e (.name "a9") = some (.int si) := rfl
      have hlen := eb_len ha0
      unfold elfSymsRelasStage; dsimp only
      have hidx := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
        (eb_eq ha7 (eb_num 0)) (fun _ => eb_ge ha7 ha4))
        (fun _ => eb_eq ha8 (eb_num 0))) (fun _ => eb_ge ha8 ha4))
        (fun _ => eb_eq ha9 (eb_num 0))) (fun _ => eb_ge ha9 ha4)
      refine eb_ite_nat_r hidx (by simp [or_assoc]) (fun _ => eb_num 0) fun hidx_ok => ?_
      have rd64 (ex : SExpr) (k : Nat) (hex : evalBody F e ex = some (.int k)) (hk : k + 8 ≤ elf.length) :=
        eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hex eb_nil))
          (by simp only [g_f13, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
      have rd32 (ex : SExpr) (k : Nat) (hex : evalBody F e ex = some (.int k)) (hk : k + 4 ≤ elf.length) :=
        eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hex eb_nil))
          (by simp only [g_f7, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
      have hth := eb_add ha3 (eb_mul (eb_num 64) ha7)
      have hoh := eb_add ha3 (eb_mul (eb_num 64) ha8)
      have hsh_h := eb_add ha3 (eb_mul (eb_num 64) ha9)
      have htsz := rd64 _ _ (eb_add hth (eb_num 32)) (by omega)
      have ho_off := rd64 _ _ (eb_add hoh (eb_num 24)) (by omega)
      have ho_sz := rd64 _ _ (eb_add hoh (eb_num 32)) (by omega)
      have hs_off := rd64 _ _ (eb_add hsh_h (eb_num 24)) (by omega)
      have hs_sz := rd64 _ _ (eb_add hsh_h (eb_num 32)) (by omega)
      have hstr_idx := rd32 _ _ (eb_add hsh_h (eb_num 40)) (by omega)
      have ho_bad := eb_or_prop (eb_or_prop (eb_or_prop
        (eb_gt ho_off hlen) (fun _ => eb_eq ho_sz (eb_num 0)))
        (fun _ => eb_gt ho_sz (eb_num 1048576)))
        (fun hle => eb_gt ho_sz (eb_sub hlen ho_off (by omega)))
      refine eb_ite_nat_r ho_bad (by simp [or_assoc]) (fun _ => eb_num 0) fun ho_ok => ?_
      have hs_bad := eb_or_prop (eb_or_prop (eb_or_prop
        (eb_gt hs_off hlen) (fun _ => eb_lt hs_sz (eb_num 24)))
        (fun hle => eb_gt hs_sz (eb_sub hlen hs_off (by omega))))
        (fun _ => eb_ne (eb_mod hs_sz (eb_num 24) (by omega)) (eb_num 0))
      refine eb_ite_nat_r hs_bad (by simp [or_assoc]) (fun _ => eb_num 0) fun hs_ok => ?_
      refine eb_ite_nat (eb_or_prop (eb_eq hstr_idx (eb_num 0)) (fun _ => eb_ge hstr_idx ha4))
        (fun _ => eb_num 0) fun hstri_ok => ?_
      have hstr_h := eb_add ha3 (eb_mul (eb_num 64) hstr_idx)
      have hstr_off := rd64 _ _ (eb_add hstr_h (eb_num 24)) (by omega)
      have hstr_sz := rd64 _ _ (eb_add hstr_h (eb_num 32)) (by omega)
      have hstr_bad := eb_or_prop (eb_or_prop
        (eb_gt hstr_off hlen) (fun _ => eb_eq hstr_sz (eb_num 0)))
        (fun hle => eb_gt hstr_sz (eb_sub hlen hstr_off (by omega)))
      refine eb_ite_nat_r hstr_bad (by simp [or_assoc]) (fun _ => eb_num 0) fun hstr_ok => ?_
      have hnsyms := eb_div hs_sz (eb_num 24) (by omega)
      have hstr_end := eb_add hstr_off hstr_sz
      have h30 := eb_only_call (f := "f30") (g := g_f30) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hs_off eb_nil))
        (by simp only [g_f30, onBytes_eq, onNat_eq, show rdU64 elf (shoff + 64 * si + 24) + 24 ≤ elf.length by omega, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_eq h30 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      have h26 := eb_only_call (f := "f26") (g := g_f26) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hs_off (eb_cons hnsyms (eb_cons hstr_off (eb_cons hstr_end (eb_cons ha7 (eb_cons htsz (eb_cons ha1 (eb_cons (eb_num 1) eb_nil)))))))))
        (by simp only [g_f26, onBytes_eq, onNat_eq,
          show 1 ≤ rdU64 elf (shoff + 64 * si + 32) / 24 by omega,
          show rdU64 elf (shoff + 64 * si + 24) + 24 * (rdU64 elf (shoff + 64 * si + 32) / 24) ≤ elf.length by omega,
          show rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) ≤ rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) + rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 32) by omega,
          show rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) + rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 32) ≤ elf.length by omega,
          hc.2.2.2, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_eq h26 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      have h25 := eb_only_call (f := "f25") (g := g_f25) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hs_off (eb_cons hnsyms (eb_cons (eb_num 1) eb_nil))))
        (by simp only [g_f25, onBytes_eq, onNat_eq,
          show 1 ≤ rdU64 elf (shoff + 64 * si + 32) / 24 by omega,
          show rdU64 elf (shoff + 64 * si + 24) + 24 * (rdU64 elf (shoff + 64 * si + 32) / 24) ≤ elf.length by omega,
          and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_ne h25 (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      have h20 := eb_only_call (f := "f20") (g := g_f20) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons htsz (eb_cons ha9 (eb_cons hnsyms (eb_cons (eb_num 1) eb_nil)))))))))))
        (by simp only [g_f20, onBytes_eq, onNat_eq, show 1 ≤ shnum by omega, hc.1, hc.2.1, hc.2.2.1, and_self, ↓reduceIte]; rfl)
      exact eb_ite_nat (eb_eq h20 (eb_num 0)) (fun _ => eb_num 0) (fun _ => eb_num 1)
    · simp at h10
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f19] at hs

theorem vc_f18 {ds : List Def} (sh : Shape ds) : ValidCall ds "f18" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f18) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨w, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨mach, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shoff, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shnum, rfl, h5⟩ := onNat_elim h4
    obtain ⟨so, rfl, h6⟩ := onNat_elim h5
    obtain ⟨se, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hc; injection h7 with hv; subst hv
      have hd := sh.find d_f18 (by simp [expectedDefs])
      refine (Value.call (f := "f18") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f32", "f31", "f4", "f19"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact vc_f32 sh
        · exact vc_f31 sh
        · exact vc_f4 sh
        · exact vc_f19 sh
      apply evalBody_sound hF
      let F := only ["f32", "f31", "f4", "f19"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes w), ("a2", .int mach),
        ("a3", .int shoff), ("a4", .int shnum), ("a5", .int so), ("a6", .int se)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.bytes w) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int mach) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shoff) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int shnum) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int so) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int se) := rfl
      have h32 := eb_only_call (f := "f32") (g := g_f32) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons (eb_num 1) eb_nil))))))
        (by simp only [g_f32, onBytes_eq, onNat_eq, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, and_self, ↓reduceIte]; rfl)
      have hcnt (k : Nat) := eb_only_call (f := "f31") (g := g_f31) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons (eb_num k) (eb_cons (eb_num 1) eb_nil)))))))
        (by simp only [g_f31, onBytes_eq, onNat_eq, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, and_self, ↓reduceIte]; rfl)
      have hfnd (k : Nat) := eb_only_call (f := "f4") (g := g_f4) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons (eb_num k) (eb_cons (eb_num 1) eb_nil)))))))
        (by simp only [g_f4, onBytes_eq, onNat_eq, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, and_self, ↓reduceIte]; rfl)
      unfold elfSecsStage
      refine eb_ite_nat (eb_eq h32 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 0) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 1) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 2) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 3) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      exact eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons (hfnd 0) (eb_cons (hfnd 1) (eb_cons (hfnd 3) eb_nil))))))))))
        (by simp only [g_f19, onBytes_eq, onNat_eq, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, ↓reduceIte])
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f18] at hs

theorem vc_f17 {ds : List Def} (sh : Shape ds) : ValidCall ds "f17" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f17) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨w, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨mach, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shoff, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shnum, rfl, h5⟩ := onNat_elim h4
    obtain ⟨shstr, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hw; injection h6 with hv; subst hv
      have hd := sh.find d_f17 (by simp [expectedDefs])
      refine (Value.call (f := "f17") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f13", "f18"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl
        · exact vc_f13 sh
        · exact vc_f18 sh
      apply evalBody_sound hF
      let F := only ["f13", "f18"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes w), ("a2", .int mach),
        ("a3", .int shoff), ("a4", .int shnum), ("a5", .int shstr)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.bytes w) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int mach) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shoff) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int shnum) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int shstr) := rfl
      have hlen := eb_len ha0
      unfold elfHdrStage; dsimp only
      have hbad1 := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
        (eb_lt ha4 (eb_num 2)) (fun _ => eb_gt ha4 (eb_num 64)))
        (fun _ => eb_lt ha3 (eb_num 64))) (fun _ => eb_gt ha3 hlen))
        (fun hle => eb_gt (eb_mul (eb_num 64) ha4) (eb_sub hlen ha3 (by omega))))
        (fun _ => eb_eq ha5 (eb_num 0))) (fun _ => eb_ge ha5 ha4)
      refine eb_ite_nat_r hbad1 (by simp [or_assoc]) (fun _ => eb_num 0) fun h1ok => ?_
      have hst := eb_add ha3 (eb_mul (eb_num 64) ha5)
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
      exact eb_only_call (f := "f18") (g := g_f18) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons hso (eb_cons (eb_add hso hss) eb_nil)))))))
        (by simp only [g_f18, onBytes_eq, onNat_eq,
          show 1 ≤ shnum by omega, show shoff + 64 * shnum ≤ elf.length by omega,
          show rdU64 elf (shoff + 64 * shstr + 24) ≤ rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) by omega,
          show rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) ≤ elf.length by omega,
          hw, and_self, ↓reduceIte])
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f17] at hs

theorem vc_f16 {ds : List Def} (sh : Shape ds) : ValidCall ds "f16" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f16) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨w, rfl, h2⟩ := onBytes_elim h1
    split at h2
    · rename_i hw; injection h2 with hv; subst hv
      have hd := sh.find d_f16 (by simp [expectedDefs])
      refine (Value.call (f := "f16") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f14", "f8", "f13", "f17"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact vc_f14 sh
        · exact vc_f8 sh
        · exact vc_f13 sh
        · exact vc_f17 sh
      apply evalBody_sound hF
      let F := only ["f14", "f8", "f13", "f17"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes w)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.bytes w) := rfl
      unfold elfGateOk
      have h14 := eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
        (eb_cons ha0 eb_nil) (by simp only [g_f14, onBytes_eq]; rfl)
      refine eb_ite_nat (eb_or_prop (eb_eq h14 (eb_num 0)) (fun _ => eb_lt (eb_len ha0) (eb_num 64)))
        (fun _ => eb_num 0) fun hok => ?_
      have h18 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_num 18) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show 18 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have h40 := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_num 40) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show 40 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have h60 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_num 60) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show 60 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have h62 := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_num 62) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show 62 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
      exact eb_only_call (f := "f17") (g := g_f17) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons h18 (eb_cons h40 (eb_cons h60 (eb_cons h62 eb_nil))))))
        (by simp only [g_f17, onBytes_eq, onNat_eq, hw, ↓reduceIte])
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f16] at hs

theorem vc_f1 {ds : List Def} (sh : Shape ds) : ValidCall ds "f1" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f1) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨w, rfl, h2⟩ := onBytes_elim h1
    obtain ⟨j, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hc; injection h3 with hv; subst hv
      have hd := sh.find d_f1 (by simp [expectedDefs])
      refine (Value.call (f := "f1") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f16", "f2"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl
        · exact vc_f16 sh
        · exact vc_f2 sh
      apply evalBody_sound hF
      let F := only ["f16", "f2"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .bytes w), ("a2", .int j)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.bytes w) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int j) := rfl
      have h16 := eb_only_call (f := "f16") (g := g_f16) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 eb_nil))
        (by simp only [g_f16, onBytes_eq, hc.1, ↓reduceIte]; rfl)
      have h2_c := eb_only_call (f := "f2") (g := g_f2) (by decide) (by decide) rfl
        (eb_cons ha0 eb_nil) (by simp only [g_f2, onBytes_eq]; rfl)
      unfold elfGateByte; dsimp only
      have hbad := eb_or_prop (eb_or_prop
        (eb_eq h16 (eb_num 0)) (fun _ => eb_eq h2_c (eb_num 0)))
        (fun _ => eb_gt (eb_add h2_c (eb_num 40)) (eb_len ha0))
      refine eb_ite_nat_r hbad (by simp [or_assoc]) (fun _ => eb_num 0) fun hok => ?_
      refine eb_ite_nat (eb_eq ha2 (eb_num 0)) (fun _ => eb_num 1) fun _ =>
        eb_ite_nat (eb_lt ha2 (eb_num 8)) (fun _ => eb_num 0) fun _ =>
          eb_idx ha0 (eb_add (eb_add h2_c (eb_num 16)) ha2) (by omega)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f1] at hs

/-- Top-level contract-equation theorem for `elf_gate.ode`:
    `Value ds env (.call "f0" args) (.bytes (elfGateOut elf want))`. -/
theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {elf want : List Nat} (hw : want.length = 52)
    (hargs : Values ds env args [.bytes elf, .bytes want]) :
    Value ds env (.call "f0" args) (.bytes (elfGateOut elf want)) := by
  have hd := sh.find d_f0 (by simp [expectedDefs])
  refine (Value.call (f := "f0") (by decide) (by decide) hd rfl hargs _).mpr ?_
  unfold d_f0 elfGateOut
  exact value_each_bytes (ds := ds)
    (env := [("a0", .bytes elf), ("a1", .bytes want)])
    (e := .call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") .nil))))
    (x := "v0") 24 (fun j => elfGateByte elf want j) fun j hj =>
    vc_f1 sh [.bytes elf, .bytes want, .int j] (.int (elfGateByte elf want j))
      (by rw [specFn_lookup (g := g_f1) rfl]; simp only [g_f1, onBytes_eq, onNat_eq, hw, hj, and_self, ↓reduceIte])
      (("v0", .int j) :: [("a0", .bytes elf), ("a1", .bytes want)])
      (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") .nil)))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))

end GateElfBridge
