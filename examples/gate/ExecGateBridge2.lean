import ExecGateBridge1

/-!
Contract-equation bridge for `exec_gate.ode`, Part 2:
program headers (`f41, f40, f29, f30, f28, f39`), section & protected-reloc
validation (`f34, f33, f32, f25`), symbol & entry validation (`f23, f22, f20`),
segment binding & orchestration (`f27, f26, f19, f18, f17, f16, f1`), and
`f0_gives` connecting `Value ds env (.call "f0" ...)` to `execGateOut`.
-/

namespace GateExecElfBridge
open Ode GateEval GateElf GateExecElf

/-! ## Group 2A: Program headers (`f41`, `f40`, `f29`, `f30`, `f28`, `f39`) -/

theorem vc_f41 {ds : List Def} (sh : Shape ds) : ValidCall ds "f41" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f41) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨i, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hok; injection h3 with hv; subst hv
      have hd := sh.find d_f41 (by simp [expectedDefs])
      refine (Value.call (f := "f41") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7", "f13"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl
        · exact vc_f7 sh
        · exact vc_f13 sh
      apply evalBody_sound hF
      let F := only ["f7", "f13"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int i)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int i) := rfl
      have hp := eb_add ha1 (eb_mul (eb_num 56) ha2)
      have hty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hp eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show phoff + 56 * i + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hfl := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show phoff + 56 * i + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hoff := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp (eb_num 8)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i + 8 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hva := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp (eb_num 16)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i + 16 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hfsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp (eb_num 32)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hmsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp (eb_num 40)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i + 40 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hlen := eb_len ha0
      unfold phOkOne; dsimp only
      refine eb_ite_nat (eb_eq hty (eb_num 1685382481))
        (fun _ => eb_ite_nat (eb_eq (eb_mod hfl (eb_num 2) (by omega)) (eb_num 0)) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => eb_ite_nat (eb_eq hty (eb_num 1)) (fun _ => ?_) (fun _ => eb_num 0)
      have hc := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_or_prop (eb_eq hfl (eb_num 5)) (fun _ => eb_eq hfl (eb_num 4)))
        (fun _ => eb_eq hfsz hmsz))
        (fun _ => eb_le hoff hlen))
        (fun h3 => eb_le hfsz (eb_sub hlen hoff (by omega))))
        (fun _ => eb_le hva (eb_num 281474976710656)))
        (fun _ => eb_eq (eb_mod hva (eb_num 4096) (by omega)) (eb_mod hoff (eb_num 4096) (by omega)))
      exact eb_ite_nat_r hc (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h3
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [g_f41] at hs

private theorem f40_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (phoff phnum : Nat)
    (hph : phoff + 56 * phnum ≤ elf.length) :
    ∀ (d i : Nat), phnum - i = d → i ≤ phnum →
      ∀ {env args}, Values ds env args [.bytes elf, .int phoff, .int phnum, .int i] →
        Value ds env (.call "f40" args) (.int (allPhOk elf phoff phnum i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = phnum := by omega
    subst hie
    have hd := sh.find d_f40 (by simp [expectedDefs])
    refine (Value.call (f := "f40") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int i), ("a3", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha3 : evalBody emptyOracle e (.name "a3") = some (.int i) := rfl
    rw [allPhOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha3 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < phnum := by omega
    have hd := sh.find d_f40 (by simp [expectedDefs])
    refine (Value.call (f := "f40") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3] => onBytes v0 fun e' => onNat v1 fun p' => onNat v2 fun pn' => onNat v3 fun i' =>
          if e' = elf ∧ p' = phoff ∧ pn' = phnum ∧ i' = i + 1 then some (.int (allPhOk elf phoff phnum (i + 1))) else none
      | _ => none
    have hBase : OracleOk ds (only ["f41"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f41 sh
    have hF : OracleOk ds (ext (only ["f41"]) "f40" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨p', rfl, h2⟩ := onNat_elim h1
        obtain ⟨pn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨i', rfl, h4⟩ := onNat_elim h3
        split at h4
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4'⟩
          rw [h1', h2', h3', h4'] at hargs'
          injection h4 with hv; subst hv
          exact f40_rec sh elf phoff phnum hph d (i + 1) (by omega) (by omega) hargs'
        · simp at h4
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f41"]) "f40" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int phnum), ("a3", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int phnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int i) := rfl
    rw [allPhOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha3 ha2; rw [decide_eq_false (by omega : ¬ phnum ≤ i)] at hne
    refine eb_ite_false hne ?_
    have h41 := eb_ext_only_call (f := "f41") (g := g_f41) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha3 eb_nil)))
      (by simp only [g_f41, onBytes_eq, onNat_eq, show phoff + 56 * i + 56 ≤ elf.length by omega, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h41 (eb_num 1))
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons (eb_add ha3 (eb_num 1)) eb_nil))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))
      (fun _ => eb_num 0)

theorem vc_f40 {ds : List Def} (sh : Shape ds) : ValidCall ds "f40" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f40) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨i, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hc; injection h4 with hv; subst hv
      exact f40_rec sh elf phoff phnum hc.2 (phnum - i) i rfl hc.1 hargs
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f40] at hs

theorem vc_f29 {ds : List Def} (sh : Shape ds) : ValidCall ds "f29" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f29) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨i, rfl, h3⟩ := onNat_elim h2
    obtain ⟨kind, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hok; injection h4 with hv; subst hv
      have hd := sh.find d_f29 (by simp [expectedDefs])
      refine (Value.call (f := "f29") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
        subst hf; exact vc_f7 sh
      apply evalBody_sound hF
      let F := only ["f7"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int i), ("a3", .int kind)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int i) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int kind) := rfl
      have hp := eb_add ha1 (eb_mul (eb_num 56) ha2)
      have hty := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hp eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show phoff + 56 * i + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hfl := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp (eb_num 4)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show phoff + 56 * i + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      unfold phIsKind; dsimp only
      exact eb_ite_nat (eb_eq ha3 (eb_num 0))
        (fun _ => eb_ite_nat (eb_and_prop (eb_eq hty (eb_num 1)) (fun _ => eb_eq hfl (eb_num 5))) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => eb_ite_nat (eb_eq ha3 (eb_num 1))
          (fun _ => eb_ite_nat (eb_and_prop (eb_eq hty (eb_num 1)) (fun _ => eb_eq hfl (eb_num 4))) (fun _ => eb_num 1) (fun _ => eb_num 0))
          fun _ => eb_ite_nat (eb_eq hty (eb_num 1685382481)) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f29] at hs

private theorem f30_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (phoff phnum kind : Nat)
    (hph : phoff + 56 * phnum ≤ elf.length) :
    ∀ (d i : Nat), phnum - i = d → i ≤ phnum →
      ∀ {env args}, Values ds env args [.bytes elf, .int phoff, .int phnum, .int kind, .int i] →
        Value ds env (.call "f30" args) (.int (countPhKind elf phoff phnum kind i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = phnum := by omega
    subst hie
    have hd := sh.find d_f30 (by simp [expectedDefs])
    refine (Value.call (f := "f30") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int i), ("a3", .int kind), ("a4", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha4 : evalBody emptyOracle e (.name "a4") = some (.int i) := rfl
    rw [countPhKind, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha4 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 0)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < phnum := by omega
    have hd := sh.find d_f30 (by simp [expectedDefs])
    refine (Value.call (f := "f30") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4] => onBytes v0 fun e' => onNat v1 fun p' => onNat v2 fun pn' => onNat v3 fun k' => onNat v4 fun i' =>
          if e' = elf ∧ p' = phoff ∧ pn' = phnum ∧ k' = kind ∧ i' = i + 1 then
            some (.int (countPhKind elf phoff phnum kind (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f29"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f29 sh
    have hF : OracleOk ds (ext (only ["f29"]) "f30" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨p', rfl, h2⟩ := onNat_elim h1
        obtain ⟨pn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨k', rfl, h4⟩ := onNat_elim h3
        obtain ⟨i', rfl, h5⟩ := onNat_elim h4
        split at h5
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5'⟩
          rw [h1', h2', h3', h4', h5'] at hargs'
          injection h5 with hv; subst hv
          exact f30_rec sh elf phoff phnum kind hph d (i + 1) (by omega) (by omega) hargs'
        · simp at h5
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f29"]) "f30" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int phnum), ("a3", .int kind), ("a4", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int phnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int kind) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int i) := rfl
    rw [countPhKind, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha4 ha2; rw [decide_eq_false (by omega : ¬ phnum ≤ i)] at hne
    refine eb_ite_false hne ?_
    have h29 := eb_ext_only_call (f := "f29") (g := g_f29) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha4 (eb_cons ha3 eb_nil))))
      (by simp only [g_f29, onBytes_eq, onNat_eq, show phoff + 56 * i + 56 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hrec := eb_ext_self_call (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons (eb_add ha4 (eb_num 1)) eb_nil)))))
      (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]; rfl)
    exact eb_add h29 hrec

theorem vc_f30 {ds : List Def} (sh : Shape ds) : ValidCall ds "f30" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f30) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨kind, rfl, h4⟩ := onNat_elim h3
    obtain ⟨i, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hc; injection h5 with hv; subst hv
      exact f30_rec sh elf phoff phnum kind hc.2 (phnum - i) i rfl hc.1 hargs
    · simp at h5
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f30] at hs

private theorem f28_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (phoff phnum kind : Nat)
    (hph : phoff + 56 * phnum ≤ elf.length) :
    ∀ (d i : Nat), phnum - i = d → i ≤ phnum →
      ∀ {env args}, Values ds env args [.bytes elf, .int phoff, .int phnum, .int kind, .int i] →
        Value ds env (.call "f28" args) (.int (findPhKind elf phoff phnum kind i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = phnum := by omega
    subst hie
    have hd := sh.find d_f28 (by simp [expectedDefs])
    refine (Value.call (f := "f28") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int i), ("a3", .int kind), ("a4", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha4 : evalBody emptyOracle e (.name "a4") = some (.int i) := rfl
    rw [findPhKind, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha4 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) ha2
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < phnum := by omega
    have hd := sh.find d_f28 (by simp [expectedDefs])
    refine (Value.call (f := "f28") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4] => onBytes v0 fun e' => onNat v1 fun p' => onNat v2 fun pn' => onNat v3 fun k' => onNat v4 fun i' =>
          if e' = elf ∧ p' = phoff ∧ pn' = phnum ∧ k' = kind ∧ i' = i + 1 then
            some (.int (findPhKind elf phoff phnum kind (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f29"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f29 sh
    have hF : OracleOk ds (ext (only ["f29"]) "f28" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨p', rfl, h2⟩ := onNat_elim h1
        obtain ⟨pn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨k', rfl, h4⟩ := onNat_elim h3
        obtain ⟨i', rfl, h5⟩ := onNat_elim h4
        split at h5
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5'⟩
          rw [h1', h2', h3', h4', h5'] at hargs'
          injection h5 with hv; subst hv
          exact f28_rec sh elf phoff phnum kind hph d (i + 1) (by omega) (by omega) hargs'
        · simp at h5
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f29"]) "f28" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int phnum), ("a3", .int kind), ("a4", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int phnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int kind) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int i) := rfl
    rw [findPhKind, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha4 ha2; rw [decide_eq_false (by omega : ¬ phnum ≤ i)] at hne
    refine eb_ite_false hne ?_
    have h29 := eb_ext_only_call (f := "f29") (g := g_f29) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha4 (eb_cons ha3 eb_nil))))
      (by simp only [g_f29, onBytes_eq, onNat_eq, show phoff + 56 * i + 56 ≤ elf.length by omega, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h29 (eb_num 1)) (fun _ => ha4)
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons (eb_add ha4 (eb_num 1)) eb_nil)))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))

theorem vc_f28 {ds : List Def} (sh : Shape ds) : ValidCall ds "f28" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f28) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨kind, rfl, h4⟩ := onNat_elim h3
    obtain ⟨i, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hc; injection h5 with hv; subst hv
      exact f28_rec sh elf phoff phnum kind hc.2 (phnum - i) i rfl hc.1 hargs
    · simp at h5
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f28] at hs

theorem vc_f39 {ds : List Def} (sh : Shape ds) : ValidCall ds "f39" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f39) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨i1, rfl, h3⟩ := onNat_elim h2
    obtain ⟨i2, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hc; injection h4 with hv; subst hv
      have hd := sh.find d_f39 (by simp [expectedDefs])
      refine (Value.call (f := "f39") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f13"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
        subst hf; exact vc_f13 sh
      apply evalBody_sound hF
      let F := only ["f13"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int i1), ("a3", .int i2)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int i1) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int i2) := rfl
      have hp1 := eb_add ha1 (eb_mul (eb_num 56) ha2)
      have hp2 := eb_add ha1 (eb_mul (eb_num 56) ha3)
      have hv1 := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp1 (eb_num 16)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i1 + 16 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hm1 := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp1 (eb_num 40)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i1 + 40 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hv2 := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp2 (eb_num 16)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i2 + 16 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hm2 := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add hp2 (eb_num 40)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show phoff + 56 * i2 + 40 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      unfold phPairDisjoint; dsimp only
      have hbad := eb_or_prop (eb_or_prop (eb_or_prop
        (eb_gt hv1 (eb_num 281474976710656)) (fun _ => eb_gt hm1 (eb_num 8388608)))
        (fun _ => eb_gt hv2 (eb_num 281474976710656)))
        (fun _ => eb_gt hm2 (eb_num 8388608))
      refine eb_ite_nat_r hbad (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
      have hlo1 := eb_mul (eb_div hv1 (eb_num 4096) (by omega)) (eb_num 4096)
      have hhi1 := eb_mul (eb_div (eb_add (eb_add hv1 hm1) (eb_num 4095)) (eb_num 4096) (by omega)) (eb_num 4096)
      have hlo2 := eb_mul (eb_div hv2 (eb_num 4096) (by omega)) (eb_num 4096)
      have hhi2 := eb_mul (eb_div (eb_add (eb_add hv2 hm2) (eb_num 4095)) (eb_num 4096) (by omega)) (eb_num 4096)
      exact eb_ite_nat (eb_or_prop (eb_le hhi1 hlo2) (fun _ => eb_le hhi2 hlo1)) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [g_f39] at hs

/-! ## Group 2B: Sections & protected relocations (`f34`, `f33`, `f32`, `f25`) -/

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
      have hF : OracleOk ds (only ["f35", "f12", "f11", "f10", "f6", "f7", "f13"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact vc_f35 sh
        · exact vc_f12 sh
        · exact vc_f11 sh
        · exact vc_f10 sh
        · exact vc_f6 sh
        · exact vc_f7 sh
        · exact vc_f13 sh
      apply evalBody_sound hF
      let F := only ["f35", "f12", "f11", "f10", "f6", "f7", "f13"]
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
      have h6c := eb_only_call (f := "f6") (g := g_f6) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha7 (eb_cons ha8 eb_nil)))
        (by simp only [g_f6, onBytes_eq, onNat_eq, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      unfold GateExecElf.secCheckBody; dsimp only
      have hhk := eb_or_prop (eb_or_prop (eb_or_prop
        (eb_eq ha4 (eb_num 14)) (fun _ => eb_eq ha4 (eb_num 15)))
        (fun _ => eb_eq ha4 (eb_num 16))) (fun _ => eb_eq h35 (eb_num 1))
      refine eb_ite_nat_r hhk (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
      have hxb := eb_mod (eb_div ha5 (eb_num 4) (by omega)) (eb_num 2) (by omega)
      refine eb_ite_nat (eb_and_prop (eb_eq hxb (eb_num 1)) (fun _ => eb_eq h12 (eb_num 0)))
        (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_eq h12 (eb_num 1))
        (fun _ => eb_ite_nat_r (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_gt ha6 (eb_num 0)))
          (fun _ => eb_eq ha5 (eb_num 6))) (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => ?_
      refine eb_ite_nat (eb_eq h11 (eb_num 1))
        (fun _ => eb_ite_nat_r (eb_and_prop (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_eq ha5 (eb_num 0)))
          (fun _ => eb_gt ha6 (eb_num 0))) (fun _ => eb_le ha6 (eb_num 1048576)))
          (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => ?_
      refine eb_ite_nat (eb_eq h10 (eb_num 1))
        (fun _ => eb_ite_nat_r (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1)) (fun _ => eb_eq ha5 (eb_num 0)))
          (fun _ => eb_gt ha6 (eb_num 0))) (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => ?_
      refine eb_ite_nat (eb_eq h6c (eb_num 1))
        (fun _ => eb_ite_nat_r (eb_and_prop (eb_and_prop (eb_eq ha4 (eb_num 1))
          (fun _ => eb_eq (eb_mod ha5 (eb_num 2) (by omega)) (eb_num 0)))
          (fun _ => eb_eq hxb (eb_num 0))) (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0))
        fun _ => ?_
      refine eb_ite_nat (eb_eq ha4 (eb_num 2)) (fun _ => ?_) (fun _ => eb_num 1)
      have hlen := eb_len ha0
      have hlink := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 40)) eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show h + 40 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hent := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add ha3 (eb_num 56)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show h + 56 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hsym_ok := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hent (eb_num 24)) (fun _ => eb_ge ha6 (eb_num 24)))
        (fun _ => eb_le ha6 hlen))
        (fun _ => eb_gt hlink (eb_num 0)))
        (fun _ => eb_lt hlink ha2))
        (fun _ => eb_eq (eb_mod ha6 (eb_num 24) (by omega)) (eb_num 0))
      refine eb_ite_nat_r hsym_ok (by simp [and_assoc]) (fun hok => ?_) (fun _ => eb_num 0)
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
      have hlink_ok := eb_and_prop (eb_and_prop (eb_and_prop
        (eb_eq hlty (eb_num 3)) (fun _ => eb_gt hlsz (eb_num 0)))
        (fun _ => eb_le hloff hlen))
        (fun h3 => eb_le hlsz (eb_sub hlen hloff (by omega)))
      exact eb_ite_nat_r hlink_ok (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h9
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f34] at hs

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
      have hlen := eb_len ha0
      have hbody := eb_ite_nat (eb_eq hty (eb_num 8)) (fun _ => eb_num 1) fun _ =>
        eb_ite_nat (eb_and_prop (eb_le hoff hlen) (fun hle => eb_le hsz (eb_sub hlen hoff (by omega))))
          (fun _ => eb_num 1) (fun _ => eb_num 0)
      unfold GateExecElf.secOkOne; dsimp only
      refine eb_ite_nat (eb_eq hbody (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ge hnm (eb_sub ha4 ha3 hc.2.2.1)) (fun _ => eb_num 0) fun hnm_lt => ?_
      have hnp := eb_add ha3 hnm
      have hne := eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons ha4 eb_nil)))
        (by simp only [g_f9, onBytes_eq, onNat_eq, show so + rdU32 elf (shoff + 64 * i) ≤ se by omega, hc.2.2.2, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne ha4)) (fun _ => eb_num 0) fun hne_ok => ?_
      exact eb_only_call (f := "f34") (g := g_f34) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons hh (eb_cons hty (eb_cons hfl (eb_cons hsz (eb_cons hnp (eb_cons hne eb_nil)))))))))
        (by simp only [g_f34, onBytes_eq, onNat_eq, hc.2.1,
          show shoff + 64 * i + 64 ≤ elf.length by omega,
          show so + rdU32 elf (shoff + 64 * i) ≤ cstrEnd elf (so + rdU32 elf (shoff + 64 * i)) se by omega,
          show cstrEnd elf (so + rdU32 elf (shoff + 64 * i)) se ≤ elf.length by omega, and_self, ↓reduceIte])
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f33] at hs

private theorem f32_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (shoff shnum so se : Nat)
    (hsh : shoff + 64 * shnum ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d i : Nat), shnum - i = d → i ≤ shnum →
      ∀ {env args}, Values ds env args [.bytes elf, .int shoff, .int shnum, .int so, .int se, .int i] →
        Value ds env (.call "f32" args) (.int (GateExecElf.allSecsOk elf shoff shnum so se i))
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
    rw [GateExecElf.allSecsOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha5 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < shnum := by omega
    have hd := sh.find d_f32 (by simp [expectedDefs])
    refine (Value.call (f := "f32") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5] => onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun sn' =>
          onNat v3 fun so' => onNat v4 fun se' => onNat v5 fun i' =>
          if e' = elf ∧ s' = shoff ∧ sn' = shnum ∧ so' = so ∧ se' = se ∧ i' = i + 1 then
            some (.int (GateExecElf.allSecsOk elf shoff shnum so se (i + 1)))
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
    rw [GateExecElf.allSecsOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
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

private theorem f25_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (shoff shnum ti ri oi pi : Nat)
    (hsh : shoff + 64 * shnum ≤ elf.length) :
    ∀ (d i : Nat), shnum - i = d → i ≤ shnum →
      ∀ {env args}, Values ds env args [.bytes elf, .int shoff, .int shnum, .int ti, .int ri, .int oi, .int pi, .int i] →
        Value ds env (.call "f25" args) (.int (noProtRelocs elf shoff shnum ti ri oi pi i))
  | 0, i, hd0, hle, env, args, hargs => by
    have hie : i = shnum := by omega
    subst hie
    have hd := sh.find d_f25 (by simp [expectedDefs])
    refine (Value.call (f := "f25") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int i),
      ("a3", .int ti), ("a4", .int ri), ("a5", .int oi), ("a6", .int pi), ("a7", .int i)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int i) := rfl
    have ha7 : evalBody emptyOracle e (.name "a7") = some (.int i) := rfl
    rw [noProtRelocs, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha7 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, i, hdd, hle, env, args, hargs => by
    have hlt : i < shnum := by omega
    have hd := sh.find d_f25 (by simp [expectedDefs])
    refine (Value.call (f := "f25") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7] => onBytes v0 fun e' => onNat v1 fun s' => onNat v2 fun sn' =>
          onNat v3 fun ti' => onNat v4 fun ri' => onNat v5 fun oi' => onNat v6 fun pi' => onNat v7 fun i' =>
          if e' = elf ∧ s' = shoff ∧ sn' = shnum ∧ ti' = ti ∧ ri' = ri ∧ oi' = oi ∧ pi' = pi ∧ i' = i + 1 then
            some (.int (noProtRelocs elf shoff shnum ti ri oi pi (i + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f7"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f7 sh
    have hF : OracleOk ds (ext (only ["f7"]) "f25" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨s', rfl, h2⟩ := onNat_elim h1
        obtain ⟨sn', rfl, h3⟩ := onNat_elim h2
        obtain ⟨ti', rfl, h4⟩ := onNat_elim h3
        obtain ⟨ri', rfl, h5⟩ := onNat_elim h4
        obtain ⟨oi', rfl, h6⟩ := onNat_elim h5
        obtain ⟨pi', rfl, h7⟩ := onNat_elim h6
        obtain ⟨i', rfl, h8⟩ := onNat_elim h7
        split at h8
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩
          rw [h1', h2', h3', h4', h5', h6', h7', h8'] at hargs'
          injection h8 with hv; subst hv
          exact f25_rec sh elf shoff shnum ti ri oi pi hsh d (i + 1) (by omega) (by omega) hargs'
        · simp at h8
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f7"]) "f25" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int shoff), ("a2", .int shnum),
      ("a3", .int ti), ("a4", .int ri), ("a5", .int oi), ("a6", .int pi), ("a7", .int i)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int shoff) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int shnum) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int ti) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int ri) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int oi) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int pi) := rfl
    have ha7 : evalBody F e (.name "a7") = some (.int i) := rfl
    rw [noProtRelocs, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]; dsimp only
    have hne := eb_ge ha7 ha2; rw [decide_eq_false (by omega : ¬ shnum ≤ i)] at hne
    refine eb_ite_false hne ?_
    have hh := eb_add ha1 (eb_mul (eb_num 64) ha7)
    have hty := eb_ext_only_call (f := "f7") (g := g_f7) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hh (eb_num 4)) eb_nil))
      (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 4 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hinf := eb_ext_only_call (f := "f7") (g := g_f7) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hh (eb_num 44)) eb_nil))
      (by simp only [g_f7, onBytes_eq, onNat_eq, show shoff + 64 * i + 44 + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hbad := eb_and_prop
      (eb_or_prop (eb_eq hty (eb_num 4)) (fun _ => eb_eq hty (eb_num 9)))
      fun _ => eb_or_prop (eb_or_prop (eb_or_prop
        (eb_eq hinf ha3) (fun _ => eb_eq hinf ha5)) (fun _ => eb_eq hinf ha6))
        (fun _ => eb_and_prop (eb_lt ha4 ha2) (fun _ => eb_eq hinf ha4))
    exact eb_ite_nat_r hbad (by simp [or_assoc]) (fun _ => eb_num 0)
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons (eb_add ha7 (eb_num 1)) eb_nil))))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))

theorem vc_f25 {ds : List Def} (sh : Shape ds) : ValidCall ds "f25" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f25) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨shoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨ti, rfl, h4⟩ := onNat_elim h3
    obtain ⟨ri, rfl, h5⟩ := onNat_elim h4
    obtain ⟨oi, rfl, h6⟩ := onNat_elim h5
    obtain ⟨pi, rfl, h7⟩ := onNat_elim h6
    obtain ⟨i, rfl, h8⟩ := onNat_elim h7
    split at h8
    · rename_i hc; injection h8 with hv; subst hv
      exact f25_rec sh elf shoff shnum ti ri oi pi hc.2 (shnum - i) i rfl hc.1 hargs
    · simp at h8
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f25] at hs

/-! ## Group 2C: Symbols & entry binding (`f23`, `f22`, `f20`) -/

theorem vc_f23 {ds : List Def} (sh : Shape ds) : ValidCall ds "f23" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f23) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨sym_off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨so, rfl, h3⟩ := onNat_elim h2
    obtain ⟨se, rfl, h4⟩ := onNat_elim h3
    obtain ⟨ti, rfl, h5⟩ := onNat_elim h4
    obtain ⟨ta, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ts, rfl, h7⟩ := onNat_elim h6
    obtain ⟨ee, rfl, h8⟩ := onNat_elim h7
    obtain ⟨k, rfl, h9⟩ := onNat_elim h8
    split at h9
    · rename_i hc; injection h9 with hv; subst hv
      have hd := sh.find d_f23 (by simp [expectedDefs])
      refine (Value.call (f := "f23") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f8", "f7", "f13", "f9", "f21"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact vc_f8 sh
        · exact vc_f7 sh
        · exact vc_f13 sh
        · exact vc_f9 sh
        · exact vc_f21 sh
      apply evalBody_sound hF
      let F := only ["f8", "f7", "f13", "f9", "f21"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int so),
        ("a3", .int se), ("a4", .int ti), ("a5", .int ta), ("a6", .int ts), ("a7", .int ee), ("a8", .int k)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int sym_off) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int so) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int se) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int ti) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int ta) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int ts) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int ee) := rfl
      have ha8 : evalBody F e (.name "a8") = some (.int k) := rfl
      have he := eb_add ha1 (eb_mul (eb_num 24) ha8)
      have hnm := eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons he eb_nil))
        (by simp only [g_f7, onBytes_eq, onNat_eq, show sym_off + 24 * k + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hinf := eb_idx ha0 (eb_add he (eb_num 4)) (by omega)
      have hty := eb_mod hinf (eb_num 16) (by omega)
      have hsh := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 6)) eb_nil))
        (by simp only [g_f8, onBytes_eq, onNat_eq, show sym_off + 24 * k + 6 + 2 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hvl := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 8)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show sym_off + 24 * k + 8 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      have hsz := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons (eb_add he (eb_num 16)) eb_nil))
        (by simp only [g_f13, onBytes_eq, onNat_eq, show sym_off + 24 * k + 16 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
      unfold GateExecElf.symOkOne; dsimp only
      refine eb_ite_nat (eb_eq hsh (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ge hnm (eb_sub ha3 ha2 hc.2.1)) (fun _ => eb_num 0) fun hnm_lt => ?_
      have hnp := eb_add ha2 hnm
      have hne := eb_only_call (f := "f9") (g := g_f9) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons ha3 eb_nil)))
        (by simp only [g_f9, onBytes_eq, onNat_eq, show so + rdU32 elf (sym_off + 24 * k) ≤ se by omega, hc.2.2, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne ha3)) (fun _ => eb_num 0) fun hne_ok => ?_
      have hst := eb_only_call (f := "f21") (g := g_f21) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
        (by simp only [g_f21, onBytes_eq, onNat_eq,
          show so + rdU32 elf (sym_off + 24 * k) ≤ cstrEnd elf (so + rdU32 elf (sym_off + 24 * k)) se by omega,
          show cstrEnd elf (so + rdU32 elf (sym_off + 24 * k)) se ≤ elf.length by omega, and_self, ↓reduceIte]; rfl)
      have htx_cond := eb_and_prop (eb_eq hsh ha4)
        (fun _ => eb_or_prop (eb_eq hty (eb_num 0)) (fun _ => eb_eq hty (eb_num 2)))
      refine eb_ite_nat (eb_eq hst (eb_num 1)) (fun _ => ?_) fun _ => ?_
      · have hc1 := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop htx_cond
          (fun _ => eb_gt hsz (eb_num 0)))
          (fun _ => eb_eq hvl ha7))
          (fun _ => eb_ge hvl ha5))
          (fun hge => eb_le (eb_sub hvl ha5 (by omega)) ha6))
          (fun hle => eb_le hsz (eb_sub ha6 (eb_sub hvl ha5 (by omega)) (by omega)))
        exact eb_ite_nat_r hc1 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
      · refine eb_ite_nat htx_cond (fun _ => ?_) (fun _ => eb_num 1)
        have hc2 := eb_and_prop (eb_and_prop (eb_and_prop
          (eb_gt hne hnp)
          (fun _ => eb_ge hvl ha5))
          (fun hge => eb_le (eb_sub hvl ha5 (by omega)) ha6))
          (fun hle => eb_le hsz (eb_sub ha6 (eb_sub hvl ha5 (by omega)) (by omega)))
        exact eb_ite_nat_r hc2 (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h9
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f23] at hs

private theorem f22_rec {ds : List Def} (sh : Shape ds) (elf : List Nat)
    (sym_off nsyms so se ti ta ts ee : Nat)
    (hsym : sym_off + 24 * nsyms ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d k : Nat), nsyms - k = d → k ≤ nsyms →
      ∀ {env args}, Values ds env args
        [.bytes elf, .int sym_off, .int nsyms, .int so, .int se, .int ti, .int ta, .int ts, .int ee, .int k] →
        Value ds env (.call "f22" args) (.int (GateExecElf.allSymsOk elf sym_off nsyms so se ti ta ts ee k))
  | 0, k, hd0, hle, env, args, hargs => by
    have hke : k = nsyms := by omega
    subst hke
    have hd := sh.find d_f22 (by simp [expectedDefs])
    refine (Value.call (f := "f22") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int k),
      ("a3", .int so), ("a4", .int se), ("a5", .int ti), ("a6", .int ta), ("a7", .int ts), ("a8", .int ee), ("a9", .int k)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int k) := rfl
    have ha9 : evalBody emptyOracle e (.name "a9") = some (.int k) := rfl
    rw [GateExecElf.allSymsOk, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha9 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 1)
  | d + 1, k, hdd, hle, env, args, hargs => by
    have hlt : k < nsyms := by omega
    have hd := sh.find d_f22 (by simp [expectedDefs])
    refine (Value.call (f := "f22") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
        onBytes v0 fun e' => onNat v1 fun sy' => onNat v2 fun ns' => onNat v3 fun so' =>
        onNat v4 fun se' => onNat v5 fun ti' => onNat v6 fun ta' => onNat v7 fun ts' =>
        onNat v8 fun ee' => onNat v9 fun k' =>
          if e' = elf ∧ sy' = sym_off ∧ ns' = nsyms ∧ so' = so ∧ se' = se ∧
             ti' = ti ∧ ta' = ta ∧ ts' = ts ∧ ee' = ee ∧ k' = k + 1 then
            some (.int (GateExecElf.allSymsOk elf sym_off nsyms so se ti ta ts ee (k + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f23"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
      subst hf; exact vc_f23 sh
    have hF : OracleOk ds (ext (only ["f23"]) "f22" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨sy', rfl, h2⟩ := onNat_elim h1
        obtain ⟨ns', rfl, h3⟩ := onNat_elim h2
        obtain ⟨so', rfl, h4⟩ := onNat_elim h3
        obtain ⟨se', rfl, h5⟩ := onNat_elim h4
        obtain ⟨ti', rfl, h6⟩ := onNat_elim h5
        obtain ⟨ta', rfl, h7⟩ := onNat_elim h6
        obtain ⟨ts', rfl, h8⟩ := onNat_elim h7
        obtain ⟨ee', rfl, h9⟩ := onNat_elim h8
        obtain ⟨k', rfl, h10⟩ := onNat_elim h9
        split at h10
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
          rw [h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'] at hargs'
          injection h10 with hv; subst hv
          exact f22_rec sh elf sym_off nsyms so se ti ta ts ee hsym hso hse d (k + 1) (by omega) (by omega) hargs'
        · simp at h10
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
      | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f23"]) "f22" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int nsyms),
      ("a3", .int so), ("a4", .int se), ("a5", .int ti), ("a6", .int ta), ("a7", .int ts), ("a8", .int ee), ("a9", .int k)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int sym_off) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int nsyms) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int ti) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int ta) := rfl
    have ha7 : evalBody F e (.name "a7") = some (.int ts) := rfl
    have ha8 : evalBody F e (.name "a8") = some (.int ee) := rfl
    have ha9 : evalBody F e (.name "a9") = some (.int k) := rfl
    rw [GateExecElf.allSymsOk, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    have hne := eb_ge ha9 ha2; rw [decide_eq_false (by omega : ¬ nsyms ≤ k)] at hne
    refine eb_ite_false hne ?_
    have h23 := eb_ext_only_call (f := "f23") (g := g_f23) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons ha8 (eb_cons ha9 eb_nil)))))))))
      (by simp only [g_f23, onBytes_eq, onNat_eq, show sym_off + 24 * k + 24 ≤ elf.length by omega, hso, hse, and_self, ↓reduceIte]; rfl)
    exact eb_ite_nat (eb_eq h23 (eb_num 1))
      (fun _ => eb_ext_self_call (by decide)
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons ha8 (eb_cons (eb_add ha9 (eb_num 1)) eb_nil))))))))))
        (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]))
      (fun _ => eb_num 0)

theorem vc_f22 {ds : List Def} (sh : Shape ds) : ValidCall ds "f22" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f22) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨sym_off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨nsyms, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨ti, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ta, rfl, h7⟩ := onNat_elim h6
    obtain ⟨ts, rfl, h8⟩ := onNat_elim h7
    obtain ⟨ee, rfl, h9⟩ := onNat_elim h8
    obtain ⟨k, rfl, h10⟩ := onNat_elim h9
    split at h10
    · rename_i hc; injection h10 with hv; subst hv
      exact f22_rec sh elf sym_off nsyms so se ti ta ts ee hc.2.1 hc.2.2.1 hc.2.2.2 (nsyms - k) k rfl hc.1 hargs
    · simp at h10
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f22] at hs

private theorem f20_rec {ds : List Def} (sh : Shape ds) (elf : List Nat) (sym_off nsyms so se : Nat)
    (hsym : sym_off + 24 * nsyms ≤ elf.length) (hso : so ≤ se) (hse : se ≤ elf.length) :
    ∀ (d k : Nat), nsyms - k = d → k ≤ nsyms →
      ∀ {env args}, Values ds env args [.bytes elf, .int sym_off, .int nsyms, .int so, .int se, .int k] →
        Value ds env (.call "f20" args) (.int (countStartSyms elf sym_off nsyms so se k))
  | 0, k, hd0, hle, env, args, hargs => by
    have hke : k = nsyms := by omega
    subst hke
    have hd := sh.find d_f20 (by simp [expectedDefs])
    refine (Value.call (f := "f20") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int k),
      ("a3", .int so), ("a4", .int se), ("a5", .int k)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int k) := rfl
    have ha5 : evalBody emptyOracle e (.name "a5") = some (.int k) := rfl
    rw [countStartSyms, dite_eq_right_iff.mpr (by omega)]
    exact eb_ite_true (by have h := eb_ge ha5 ha2; rw [decide_eq_true (Nat.le_refl _)] at h; exact h) (eb_num 0)
  | d + 1, k, hdd, hle, env, args, hargs => by
    have hlt : k < nsyms := by omega
    have hd := sh.find d_f20 (by simp [expectedDefs])
    refine (Value.call (f := "f20") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let gself : List Val → Option Val := fun vs =>
      match vs with
      | [v0, v1, v2, v3, v4, v5] => onBytes v0 fun e' => onNat v1 fun sy' => onNat v2 fun ns' =>
          onNat v3 fun so' => onNat v4 fun se' => onNat v5 fun k' =>
          if e' = elf ∧ sy' = sym_off ∧ ns' = nsyms ∧ so' = so ∧ se' = se ∧ k' = k + 1 then
            some (.int (countStartSyms elf sym_off nsyms so se (k + 1)))
          else none
      | _ => none
    have hBase : OracleOk ds (only ["f7", "f9", "f21"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl | rfl
      · exact vc_f7 sh
      · exact vc_f9 sh
      · exact vc_f21 sh
    have hF : OracleOk ds (ext (only ["f7", "f9", "f21"]) "f20" gself) := ext_ok hBase fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5] =>
        obtain ⟨e', rfl, h1⟩ := onBytes_elim h
        obtain ⟨sy', rfl, h2⟩ := onNat_elim h1
        obtain ⟨ns', rfl, h3⟩ := onNat_elim h2
        obtain ⟨so', rfl, h4⟩ := onNat_elim h3
        obtain ⟨se', rfl, h5⟩ := onNat_elim h4
        obtain ⟨k', rfl, h6⟩ := onNat_elim h5
        split at h6
        · rename_i hc; rcases hc with ⟨h1', h2', h3', h4', h5', h6'⟩
          rw [h1', h2', h3', h4', h5', h6'] at hargs'
          injection h6 with hv; subst hv
          exact f20_rec sh elf sym_off nsyms so se hsym hso hse d (k + 1) (by omega) (by omega) hargs'
        · simp at h6
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp [gself] at h
    apply evalBody_sound hF
    let F := ext (only ["f7", "f9", "f21"]) "f20" gself
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int sym_off), ("a2", .int nsyms),
      ("a3", .int so), ("a4", .int se), ("a5", .int k)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int sym_off) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int nsyms) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int so) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int se) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int k) := rfl
    rw [countStartSyms, dite_eq_left_iff.mpr (fun hn => absurd hlt hn)]; dsimp only
    have hne := eb_ge ha5 ha2; rw [decide_eq_false (by omega : ¬ nsyms ≤ k)] at hne
    refine eb_ite_false hne ?_
    have he := eb_add ha1 (eb_mul (eb_num 24) ha5)
    have hnm := eb_ext_only_call (f := "f7") (g := g_f7) (by decide) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons he eb_nil))
      (by simp only [g_f7, onBytes_eq, onNat_eq, show sym_off + 24 * k + 4 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hadd := eb_ite_nat (eb_lt hnm (eb_sub ha4 ha3 hso)) (fun hlt_nm =>
      let hnp := eb_add ha3 hnm
      let hne_c := eb_ext_only_call (f := "f9") (g := g_f9) (by decide) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hnp (eb_cons ha4 eb_nil)))
        (by simp only [g_f9, onBytes_eq, onNat_eq, show so + rdU32 elf (sym_off + 24 * k) ≤ se by omega, hse, and_self, ↓reduceIte]; rfl)
      eb_ite_nat (eb_and_prop (eb_ge hne_c hnp) (fun _ => eb_lt hne_c ha4))
        (fun hok => eb_ext_only_call (f := "f21") (g := g_f21) (by decide) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hnp (eb_cons hne_c eb_nil)))
          (by simp only [g_f21, onBytes_eq, onNat_eq,
            show so + rdU32 elf (sym_off + 24 * k) ≤ cstrEnd elf (so + rdU32 elf (sym_off + 24 * k)) se by omega,
            show cstrEnd elf (so + rdU32 elf (sym_off + 24 * k)) se ≤ elf.length by omega, and_self, ↓reduceIte]; rfl))
        (fun _ => eb_num 0))
      (fun _ => eb_num 0)
    have hrec := eb_ext_self_call (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons (eb_add ha5 (eb_num 1)) eb_nil))))))
      (by simp only [gself, onBytes_eq, onNat_eq, and_self, ↓reduceIte]; rfl)
    exact eb_add hadd hrec

theorem vc_f20 {ds : List Def} (sh : Shape ds) : ValidCall ds "f20" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f20) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨sym_off, rfl, h2⟩ := onNat_elim h1
    obtain ⟨nsyms, rfl, h3⟩ := onNat_elim h2
    obtain ⟨so, rfl, h4⟩ := onNat_elim h3
    obtain ⟨se, rfl, h5⟩ := onNat_elim h4
    obtain ⟨k, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hc; injection h6 with hv; subst hv
      exact f20_rec sh elf sym_off nsyms so se hc.2.1 hc.2.2.1 hc.2.2.2 (nsyms - k) k rfl hc.1 hargs
    · simp at h6
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f20] at hs

/-! ## Group 2D: Segment binding & top-level orchestration (`f27`, `f26`, `f19`, `f18`, `f17`, `f16`, `f1`, `f0`) -/

theorem vc_f27 {ds : List Def} (sh : Shape ds) : ValidCall ds "f27" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f27) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shoff, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shnum, rfl, h5⟩ := onNat_elim h4
    obtain ⟨rc, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ri, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hc; injection h7 with hv; subst hv
      have hd := sh.find d_f27 (by simp [expectedDefs])
      refine (Value.call (f := "f27") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f30", "f28", "f13"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl
        · exact vc_f30 sh
        · exact vc_f28 sh
        · exact vc_f13 sh
      apply evalBody_sound hF
      let F := only ["f30", "f28", "f13"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int phnum),
        ("a3", .int shoff), ("a4", .int shnum), ("a5", .int rc), ("a6", .int ri)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int phnum) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shoff) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int shnum) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int rc) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int ri) := rfl
      unfold rodataBindOk; dsimp only
      refine eb_ite_nat (eb_eq ha5 (eb_num 0)) (fun _ => eb_num 1) fun _ => ?_
      have hbad1 := eb_or_prop (eb_or_prop (eb_gt ha5 (eb_num 1)) (fun _ => eb_eq ha6 (eb_num 0)))
        (fun _ => eb_ge ha6 ha4)
      refine eb_ite_nat_r hbad1 (by simp [or_assoc]) (fun _ => eb_num 0) fun hri_ok => ?_
      have h30 := eb_only_call (f := "f30") (g := g_f30) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons (eb_num 1) (eb_cons (eb_num 0) eb_nil)))))
        (by simp only [g_f30, onBytes_eq, onNat_eq, Nat.zero_le, hc.1, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_ne h30 (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      have h28 := eb_only_call (f := "f28") (g := g_f28) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons (eb_num 1) (eb_cons (eb_num 0) eb_nil)))))
        (by simp only [g_f28, onBytes_eq, onNat_eq, Nat.zero_le, hc.1, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_ge h28 ha2) (fun _ => eb_num 0) fun hro_lt => ?_
      have hp := eb_add ha1 (eb_mul (eb_num 56) h28)
      have hh := eb_add ha3 (eb_mul (eb_num 64) ha6)
      have rd64 (ex : SExpr) (v : Nat) (hex : evalBody F e ex = some (.int v)) (hv : v + 8 ≤ elf.length) :=
        eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hex eb_nil))
          (by simp only [g_f13, onBytes_eq, onNat_eq, hv, ↓reduceIte]; rfl)
      have hro_off := rd64 _ _ (eb_add hp (eb_num 8)) (by omega)
      have hro_va := rd64 _ _ (eb_add hp (eb_num 16)) (by omega)
      have hro_fsz := rd64 _ _ (eb_add hp (eb_num 32)) (by omega)
      have hrd_va := rd64 _ _ (eb_add hh (eb_num 16)) (by omega)
      have hrd_off := rd64 _ _ (eb_add hh (eb_num 24)) (by omega)
      have hrd_sz := rd64 _ _ (eb_add hh (eb_num 32)) (by omega)
      have hcond := eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
        (eb_ge hrd_va hro_va)
        (fun hge => eb_le (eb_sub hrd_va hro_va (by omega)) hro_fsz))
        (fun hle => eb_le hrd_sz (eb_sub hro_fsz (eb_sub hrd_va hro_va (by omega)) (by omega))))
        (fun _ => eb_ge hrd_off hro_off))
        (fun hge2 => eb_eq (eb_sub hrd_off hro_off (by omega)) (eb_sub hrd_va hro_va (by omega)))
      exact eb_ite_nat_r hcond (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f27] at hs

theorem vc_f26 {ds : List Def} (sh : Shape ds) : ValidCall ds "f26" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f26) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨phoff, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phnum, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shoff, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shnum, rfl, h5⟩ := onNat_elim h4
    obtain ⟨ex_ph, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ti, rfl, h7⟩ := onNat_elim h6
    obtain ⟨rc, rfl, h8⟩ := onNat_elim h7
    obtain ⟨ri, rfl, h9⟩ := onNat_elim h8
    split at h9
    · rename_i hc; injection h9 with hv; subst hv
      have hd := sh.find d_f26 (by simp [expectedDefs])
      refine (Value.call (f := "f26") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f13", "f27"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl
        · exact vc_f13 sh
        · exact vc_f27 sh
      apply evalBody_sound hF
      let F := only ["f13", "f27"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int phoff), ("a2", .int phnum),
        ("a3", .int shoff), ("a4", .int shnum), ("a5", .int ex_ph), ("a6", .int ti), ("a7", .int rc), ("a8", .int ri)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int phoff) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int phnum) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shoff) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int shnum) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int ex_ph) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int ti) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int rc) := rfl
      have ha8 : evalBody F e (.name "a8") = some (.int ri) := rfl
      unfold execSegBindStage; dsimp only
      have hbad1 := eb_or_prop (eb_or_prop (eb_ge ha5 ha2) (fun _ => eb_eq ha6 (eb_num 0))) (fun _ => eb_ge ha6 ha4)
      refine eb_ite_nat_r hbad1 (by simp [or_assoc]) (fun _ => eb_num 0) fun hok => ?_
      have hep := eb_add ha1 (eb_mul (eb_num 56) ha5)
      have hth := eb_add ha3 (eb_mul (eb_num 64) ha6)
      have rd64 (ex : SExpr) (v : Nat) (hex : evalBody F e ex = some (.int v)) (hv : v + 8 ≤ elf.length) :=
        eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hex eb_nil))
          (by simp only [g_f13, onBytes_eq, onNat_eq, hv, ↓reduceIte]; rfl)
      have hex_off := rd64 _ _ (eb_add hep (eb_num 8)) (by omega)
      have hex_va := rd64 _ _ (eb_add hep (eb_num 16)) (by omega)
      have hex_fsz := rd64 _ _ (eb_add hep (eb_num 32)) (by omega)
      have htx_va := rd64 _ _ (eb_add hth (eb_num 16)) (by omega)
      have htx_off := rd64 _ _ (eb_add hth (eb_num 24)) (by omega)
      have htx_sz := rd64 _ _ (eb_add hth (eb_num 32)) (by omega)
      have hbad2 := eb_or_prop (eb_or_prop (eb_ne htx_va hex_va) (fun _ => eb_ne htx_off hex_off)) (fun _ => eb_ne htx_sz hex_fsz)
      refine eb_ite_nat_r hbad2 (by simp [or_assoc]) (fun _ => eb_num 0) fun _ => ?_
      exact eb_only_call (f := "f27") (g := g_f27) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha7 (eb_cons ha8 eb_nil)))))))
        (by simp only [g_f27, onBytes_eq, onNat_eq, hc.1, hc.2, and_self, ↓reduceIte])
    · simp at h9
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [g_f26] at hs

theorem vc_f19 {ds : List Def} (sh : Shape ds) : ValidCall ds "f19" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f19) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨ee, rfl, h2⟩ := onNat_elim h1
    obtain ⟨shoff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨shnum, rfl, h4⟩ := onNat_elim h3
    obtain ⟨ti, rfl, h5⟩ := onNat_elim h4
    obtain ⟨oi, rfl, h6⟩ := onNat_elim h5
    obtain ⟨si, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hsh; injection h7 with hv; subst hv
      have hd := sh.find d_f19 (by simp [expectedDefs])
      refine (Value.call (f := "f19") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f7", "f13", "f24", "f22", "f20"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact vc_f7 sh
        · exact vc_f13 sh
        · exact vc_f24 sh
        · exact vc_f22 sh
        · exact vc_f20 sh
      apply evalBody_sound hF
      let F := only ["f7", "f13", "f24", "f22", "f20"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int ee), ("a2", .int shoff),
        ("a3", .int shnum), ("a4", .int ti), ("a5", .int oi), ("a6", .int si)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int ee) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int shoff) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int shnum) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int ti) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int oi) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int si) := rfl
      have hlen := eb_len ha0
      unfold execSymsStage; dsimp only
      have hbad_idx := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
        (eb_eq ha4 (eb_num 0)) (fun _ => eb_ge ha4 ha3))
        (fun _ => eb_eq ha5 (eb_num 0))) (fun _ => eb_ge ha5 ha3))
        (fun _ => eb_eq ha6 (eb_num 0))) (fun _ => eb_ge ha6 ha3)
      refine eb_ite_nat_r hbad_idx (by simp [or_assoc]) (fun _ => eb_num 0) fun hidx => ?_
      have rd32 (ex : SExpr) (v : Nat) (hex : evalBody F e ex = some (.int v)) (hv : v + 4 ≤ elf.length) :=
        eb_only_call (f := "f7") (g := g_f7) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hex eb_nil))
          (by simp only [g_f7, onBytes_eq, onNat_eq, hv, ↓reduceIte]; rfl)
      have rd64 (ex : SExpr) (v : Nat) (hex : evalBody F e ex = some (.int v)) (hv : v + 8 ≤ elf.length) :=
        eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
          (eb_cons ha0 (eb_cons hex eb_nil))
          (by simp only [g_f13, onBytes_eq, onNat_eq, hv, ↓reduceIte]; rfl)
      have hth := eb_add ha2 (eb_mul (eb_num 64) ha4)
      have hoh := eb_add ha2 (eb_mul (eb_num 64) ha5)
      have hsh_h := eb_add ha2 (eb_mul (eb_num 64) ha6)
      have ht_va := rd64 _ _ (eb_add hth (eb_num 16)) (by omega)
      have ht_sz := rd64 _ _ (eb_add hth (eb_num 32)) (by omega)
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
      refine eb_ite_nat (eb_or_prop (eb_eq hstr_idx (eb_num 0)) (fun _ => eb_ge hstr_idx ha3))
        (fun _ => eb_num 0) fun hstri_ok => ?_
      have hstr_h := eb_add ha2 (eb_mul (eb_num 64) hstr_idx)
      have hstr_off := rd64 _ _ (eb_add hstr_h (eb_num 24)) (by omega)
      have hstr_sz := rd64 _ _ (eb_add hstr_h (eb_num 32)) (by omega)
      have hstr_bad := eb_or_prop (eb_or_prop
        (eb_gt hstr_off hlen) (fun _ => eb_eq hstr_sz (eb_num 0)))
        (fun hle => eb_gt hstr_sz (eb_sub hlen hstr_off (by omega)))
      refine eb_ite_nat_r hstr_bad (by simp [or_assoc]) (fun _ => eb_num 0) fun hstr_ok => ?_
      have hnsyms := eb_div hs_sz (eb_num 24) (by omega)
      have hstr_end := eb_add hstr_off hstr_sz
      have h24 := eb_only_call (f := "f24") (g := g_f24) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hs_off eb_nil))
        (by simp only [g_f24, onBytes_eq, onNat_eq, show rdU64 elf (shoff + 64 * si + 24) + 24 ≤ elf.length by omega, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_eq h24 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      have h22 := eb_only_call (f := "f22") (g := g_f22) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hs_off (eb_cons hnsyms (eb_cons hstr_off (eb_cons hstr_end (eb_cons ha4 (eb_cons ht_va (eb_cons ht_sz (eb_cons ha1 (eb_cons (eb_num 1) eb_nil))))))))))
        (by simp only [g_f22, onBytes_eq, onNat_eq,
          show 1 ≤ rdU64 elf (shoff + 64 * si + 32) / 24 by omega,
          show rdU64 elf (shoff + 64 * si + 24) + 24 * (rdU64 elf (shoff + 64 * si + 32) / 24) ≤ elf.length by omega,
          show rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) ≤ rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) + rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 32) by omega,
          show rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) + rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 32) ≤ elf.length by omega,
          and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_eq h22 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      have h20 := eb_only_call (f := "f20") (g := g_f20) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons hs_off (eb_cons hnsyms (eb_cons hstr_off (eb_cons hstr_end (eb_cons (eb_num 1) eb_nil))))))
        (by simp only [g_f20, onBytes_eq, onNat_eq,
          show 1 ≤ rdU64 elf (shoff + 64 * si + 32) / 24 by omega,
          show rdU64 elf (shoff + 64 * si + 24) + 24 * (rdU64 elf (shoff + 64 * si + 32) / 24) ≤ elf.length by omega,
          show rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) ≤ rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) + rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 32) by omega,
          show rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 24) + rdU64 elf (shoff + 64 * rdU32 elf (shoff + 64 * si + 40) + 32) ≤ elf.length by omega,
          and_self, ↓reduceIte]; rfl)
      exact eb_ite_nat (eb_ne h20 (eb_num 1)) (fun _ => eb_num 0) (fun _ => eb_num 1)
    · simp at h7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f19] at hs

theorem vc_f18 {ds : List Def} (sh : Shape ds) : ValidCall ds "f18" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f18) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨ee, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phoff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨phnum, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shoff, rfl, h5⟩ := onNat_elim h4
    obtain ⟨shnum, rfl, h6⟩ := onNat_elim h5
    obtain ⟨so, rfl, h7⟩ := onNat_elim h6
    obtain ⟨se, rfl, h8⟩ := onNat_elim h7
    split at h8
    · rename_i hc; injection h8 with hv; subst hv
      have hd := sh.find d_f18 (by simp [expectedDefs])
      refine (Value.call (f := "f18") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f40", "f30", "f28", "f39", "f32", "f31", "f4", "f26", "f25", "f19"]) :=
        only_ok fun f hf => by
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact vc_f40 sh
          · exact vc_f30 sh
          · exact vc_f28 sh
          · exact vc_f39 sh
          · exact vc_f32 sh
          · exact vc_f31 sh
          · exact vc_f4 sh
          · exact vc_f26 sh
          · exact vc_f25 sh
          · exact vc_f19 sh
      apply evalBody_sound hF
      let F := only ["f40", "f30", "f28", "f39", "f32", "f31", "f4", "f26", "f25", "f19"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int ee), ("a2", .int phoff),
        ("a3", .int phnum), ("a4", .int shoff), ("a5", .int shnum), ("a6", .int so), ("a7", .int se)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int ee) := rfl
      have ha2 : evalBody F e (.name "a2") = some (.int phoff) := rfl
      have ha3 : evalBody F e (.name "a3") = some (.int phnum) := rfl
      have ha4 : evalBody F e (.name "a4") = some (.int shoff) := rfl
      have ha5 : evalBody F e (.name "a5") = some (.int shnum) := rfl
      have ha6 : evalBody F e (.name "a6") = some (.int so) := rfl
      have ha7 : evalBody F e (.name "a7") = some (.int se) := rfl
      have h40 := eb_only_call (f := "f40") (g := g_f40) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha2 (eb_cons ha3 (eb_cons (eb_num 0) eb_nil))))
        (by simp only [g_f40, onBytes_eq, onNat_eq, Nat.zero_le, hc.2.1, and_self, ↓reduceIte]; rfl)
      have hphc (k : Nat) := eb_only_call (f := "f30") (g := g_f30) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha2 (eb_cons ha3 (eb_cons (eb_num k) (eb_cons (eb_num 0) eb_nil)))))
        (by simp only [g_f30, onBytes_eq, onNat_eq, Nat.zero_le, hc.2.1, and_self, ↓reduceIte]; rfl)
      have hphf (k : Nat) := eb_only_call (f := "f28") (g := g_f28) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha2 (eb_cons ha3 (eb_cons (eb_num k) (eb_cons (eb_num 0) eb_nil)))))
        (by simp only [g_f28, onBytes_eq, onNat_eq, Nat.zero_le, hc.2.1, and_self, ↓reduceIte]; rfl)
      have h32 := eb_only_call (f := "f32") (g := g_f32) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons (eb_num 1) eb_nil))))))
        (by simp only [g_f32, onBytes_eq, onNat_eq, hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, ↓reduceIte]; rfl)
      have hcnt (k : Nat) := eb_only_call (f := "f31") (g := g_f31) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons (eb_num k) (eb_cons (eb_num 1) eb_nil)))))))
        (by simp only [g_f31, onBytes_eq, onNat_eq, hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, ↓reduceIte]; rfl)
      have hfnd (k : Nat) := eb_only_call (f := "f4") (g := g_f4) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons ha7 (eb_cons (eb_num k) (eb_cons (eb_num 1) eb_nil)))))))
        (by simp only [g_f4, onBytes_eq, onNat_eq, hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, ↓reduceIte]; rfl)
      unfold execPhSecsStage; dsimp only
      refine eb_ite_nat (eb_eq h40 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hphc 2) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hphc 0) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_gt (hphc 1) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ge (hphf 0) ha3) (fun _ => eb_num 0) fun hex_lt => ?_
      have hro_bad := eb_and_prop (eb_eq (hphc 1) (eb_num 1)) fun _ =>
        eb_or_prop (eb_ge (hphf 1) ha3) fun hro_lt =>
          eb_eq (eb_only_call (f := "f39") (g := g_f39) (by decide) (by decide) rfl
            (eb_cons ha0 (eb_cons ha2 (eb_cons (hphf 0) (eb_cons (hphf 1) eb_nil))))
            (by simp only [g_f39, onBytes_eq, onNat_eq,
              show phoff + 56 * findPhKind elf phoff phnum 0 0 + 56 ≤ elf.length by omega,
              show phoff + 56 * findPhKind elf phoff phnum 1 0 + 56 ≤ elf.length by omega, and_self, ↓reduceIte]; rfl))
            (eb_num 0)
      refine eb_ite_nat hro_bad (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_eq h32 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 0) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 1) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 2) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_ne (hcnt 3) (eb_num 1)) (fun _ => eb_num 0) fun _ => ?_
      refine eb_ite_nat (eb_or_prop (eb_eq (hfnd 2) (eb_num 0)) (fun _ => eb_ge (hfnd 2) ha5))
        (fun _ => eb_num 0) fun _ => ?_
      have h26 := eb_only_call (f := "f26") (g := g_f26) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons (hphf 0) (eb_cons (hfnd 0) (eb_cons (hcnt 4) (eb_cons (hfnd 4) eb_nil)))))))))
        (by simp only [g_f26, onBytes_eq, onNat_eq, hc.2.1, hc.2.2.1, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_eq h26 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      have h25 := eb_only_call (f := "f25") (g := g_f25) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha4 (eb_cons ha5 (eb_cons (hfnd 0) (eb_cons (hfnd 4) (eb_cons (hfnd 1) (eb_cons (hfnd 2) (eb_cons (eb_num 1) eb_nil))))))))
        (by simp only [g_f25, onBytes_eq, onNat_eq, hc.1, hc.2.2.1, and_self, ↓reduceIte]; rfl)
      refine eb_ite_nat (eb_eq h25 (eb_num 0)) (fun _ => eb_num 0) fun _ => ?_
      exact eb_only_call (f := "f19") (g := g_f19) (by decide) (by decide) rfl
        (eb_cons ha0 (eb_cons ha1 (eb_cons ha4 (eb_cons ha5 (eb_cons (hfnd 0) (eb_cons (hfnd 1) (eb_cons (hfnd 3) eb_nil)))))))
        (by simp only [g_f19, onBytes_eq, onNat_eq, hc.2.2.1, ↓reduceIte])
    · simp at h8
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f18] at hs

theorem vc_f17 {ds : List Def} (sh : Shape ds) : ValidCall ds "f17" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f17) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨ee, rfl, h2⟩ := onNat_elim h1
    obtain ⟨phoff, rfl, h3⟩ := onNat_elim h2
    obtain ⟨phnum, rfl, h4⟩ := onNat_elim h3
    obtain ⟨shoff, rfl, h5⟩ := onNat_elim h4
    obtain ⟨shnum, rfl, h6⟩ := onNat_elim h5
    obtain ⟨shstr, rfl, h7⟩ := onNat_elim h6
    injection h7 with hv; subst hv
    have hd := sh.find d_f17 (by simp [expectedDefs])
    refine (Value.call (f := "f17") (by decide) (by decide) hd rfl hargs _).mpr ?_
    have hF : OracleOk ds (only ["f13", "f18"]) := only_ok fun f hf => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | rfl
      · exact vc_f13 sh
      · exact vc_f18 sh
    apply evalBody_sound hF
    let F := only ["f13", "f18"]
    let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int ee), ("a2", .int phoff),
      ("a3", .int phnum), ("a4", .int shoff), ("a5", .int shnum), ("a6", .int shstr)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.int ee) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int phoff) := rfl
    have ha3 : evalBody F e (.name "a3") = some (.int phnum) := rfl
    have ha4 : evalBody F e (.name "a4") = some (.int shoff) := rfl
    have ha5 : evalBody F e (.name "a5") = some (.int shnum) := rfl
    have ha6 : evalBody F e (.name "a6") = some (.int shstr) := rfl
    have hlen := eb_len ha0
    unfold execHdrStage; dsimp only
    have hbad1 := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha3 (eb_num 2)) (fun _ => eb_gt ha3 (eb_num 16)))
      (fun _ => eb_lt ha2 (eb_num 64))) (fun _ => eb_gt ha2 hlen))
      (fun hle => eb_gt (eb_mul (eb_num 56) ha3) (eb_sub hlen ha2 (by omega)))
    refine eb_ite_nat_r hbad1 (by simp [or_assoc]) (fun _ => eb_num 0) fun hphok => ?_
    have hbad2 := eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha5 (eb_num 2)) (fun _ => eb_gt ha5 (eb_num 64)))
      (fun _ => eb_lt ha4 (eb_num 64))) (fun _ => eb_gt ha4 hlen))
      (fun hle => eb_gt (eb_mul (eb_num 64) ha5) (eb_sub hlen ha4 (by omega))))
      (fun _ => eb_eq ha6 (eb_num 0))) (fun _ => eb_ge ha6 ha5)
    refine eb_ite_nat_r hbad2 (by simp [or_assoc]) (fun _ => eb_num 0) fun hshok => ?_
    have hst := eb_add ha4 (eb_mul (eb_num 64) ha6)
    have hso := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 24)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 24 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hss := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_add hst (eb_num 32)) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, show shoff + 64 * shstr + 32 + 8 ≤ elf.length by omega, ↓reduceIte]; rfl)
    have hbad3 := eb_or_prop (eb_or_prop (eb_gt hso hlen) (fun _ => eb_eq hss (eb_num 0)))
      (fun hle => eb_gt hss (eb_sub hlen hso (by omega)))
    refine eb_ite_nat_r hbad3 (by simp [or_assoc]) (fun _ => eb_num 0) fun hstok => ?_
    exact eb_only_call (f := "f18") (g := g_f18) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons hso (eb_cons (eb_add hso hss) eb_nil))))))))
      (by simp only [g_f18, onBytes_eq, onNat_eq,
        show 1 ≤ shnum by omega, show phoff + 56 * phnum ≤ elf.length by omega,
        show shoff + 64 * shnum ≤ elf.length by omega,
        show rdU64 elf (shoff + 64 * shstr + 24) ≤ rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) by omega,
        show rdU64 elf (shoff + 64 * shstr + 24) + rdU64 elf (shoff + 64 * shstr + 32) ≤ elf.length by omega,
        and_self, ↓reduceIte])
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [g_f17] at hs

theorem vc_f16 {ds : List Def} (sh : Shape ds) : ValidCall ds "f16" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f16) rfl] at hs
  match vs with
  | [v0] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    injection h1 with hv; subst hv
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
    let e : List (String × Val) := [("a0", .bytes elf)]
    have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
    have h14 := eb_only_call (f := "f14") (g := g_f14) (by decide) (by decide) rfl
      (eb_cons ha0 eb_nil) (by simp only [g_f14, onBytes_eq]; rfl)
    unfold execGateOk
    refine eb_ite_nat (eb_or_prop (eb_eq h14 (eb_num 0)) (fun _ => eb_lt (eb_len ha0) (eb_num 64)))
      (fun _ => eb_num 0) fun hok => ?_
    have rd16 (k : Nat) (hk : k + 2 ≤ elf.length) := eb_only_call (f := "f8") (g := g_f8) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num k) eb_nil))
      (by simp only [g_f8, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
    have rd64 (k : Nat) (hk : k + 8 ≤ elf.length) := eb_only_call (f := "f13") (g := g_f13) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (eb_num k) eb_nil))
      (by simp only [g_f13, onBytes_eq, onNat_eq, hk, ↓reduceIte]; rfl)
    exact eb_only_call (f := "f17") (g := g_f17) (by decide) (by decide) rfl
      (eb_cons ha0 (eb_cons (rd64 24 (by omega)) (eb_cons (rd64 32 (by omega)) (eb_cons (rd16 56 (by omega))
        (eb_cons (rd64 40 (by omega)) (eb_cons (rd16 60 (by omega)) (eb_cons (rd16 62 (by omega)) eb_nil)))))))
      (by simp only [g_f17, onBytes_eq, onNat_eq])
  | [] | _ :: _ :: _ => simp [g_f16] at hs

theorem vc_f1 {ds : List Def} (sh : Shape ds) : ValidCall ds "f1" := by
  intro vs val hs env args hargs
  rw [specFn_lookup (g := g_f1) rfl] at hs
  match vs with
  | [v0, v1] =>
    obtain ⟨elf, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨j, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hj; injection h2 with hv; subst hv
      have hd := sh.find d_f1 (by simp [expectedDefs])
      refine (Value.call (f := "f1") (by decide) (by decide) hd rfl hargs _).mpr ?_
      have hF : OracleOk ds (only ["f16", "f2"]) := only_ok fun f hf => by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf with rfl | rfl
        · exact vc_f16 sh
        · exact vc_f2 sh
      apply evalBody_sound hF
      let F := only ["f16", "f2"]
      let e : List (String × Val) := [("a0", .bytes elf), ("a1", .int j)]
      have ha0 : evalBody F e (.name "a0") = some (.bytes elf) := rfl
      have ha1 : evalBody F e (.name "a1") = some (.int j) := rfl
      have h16 := eb_only_call (f := "f16") (g := g_f16) (by decide) (by decide) rfl
        (eb_cons ha0 eb_nil) (by simp only [g_f16, onBytes_eq]; rfl)
      have h2_c := eb_only_call (f := "f2") (g := g_f2) (by decide) (by decide) rfl
        (eb_cons ha0 eb_nil) (by simp only [g_f2, onBytes_eq]; rfl)
      unfold execGateByte; dsimp only
      have hbad := eb_or_prop (eb_or_prop
        (eb_eq h16 (eb_num 0)) (fun _ => eb_eq h2_c (eb_num 0)))
        (fun _ => eb_gt (eb_add h2_c (eb_num 40)) (eb_len ha0))
      refine eb_ite_nat_r hbad (by simp [or_assoc]) (fun _ => eb_num 0) fun hok => ?_
      refine eb_ite_nat (eb_eq ha1 (eb_num 0)) (fun _ => eb_num 1) fun _ =>
        eb_ite_nat (eb_lt ha1 (eb_num 8)) (fun _ => eb_num 0) fun _ =>
          eb_idx ha0 (eb_add (eb_add h2_c (eb_num 16)) ha1) (by omega)
    · simp at h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [g_f1] at hs

/-- Top-level contract-equation theorem for `exec_gate.ode`:
    `Value ds env (.call "f0" args) (.bytes (execGateOut elf))`. -/
theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {elf : List Nat} (hargs : Values ds env args [.bytes elf]) :
    Value ds env (.call "f0" args) (.bytes (execGateOut elf)) := by
  have hd := sh.find d_f0 (by simp [expectedDefs])
  refine (Value.call (f := "f0") (by decide) (by decide) hd rfl hargs _).mpr ?_
  unfold d_f0 execGateOut
  exact value_each_bytes (ds := ds)
    (env := [("a0", .bytes elf)])
    (e := .call "f1" (.cons (.name "a0") (.cons (.name "v0") .nil)))
    (x := "v0") 24 (fun j => execGateByte elf j) fun j hj =>
    vc_f1 sh [.bytes elf, .int j] (.int (execGateByte elf j))
      (by rw [specFn_lookup (g := g_f1) rfl]; simp only [g_f1, onBytes_eq, onNat_eq, hj, ↓reduceIte])
      (("v0", .int j) :: [("a0", .bytes elf)])
      (.cons (.name "a0") (.cons (.name "v0") .nil))
      (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))

end GateExecElfBridge
