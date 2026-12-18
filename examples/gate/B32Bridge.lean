import B32Defs

/-!
Contract-equation bridge for `b32_verdict.ode`
(`kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq`).

Proves `f0_gives`: under `Shape ds`, evaluating `f0(elfHdr, dig, want)` on
valid 24-byte `elfHdr`, 32-byte `dig`, and 52-byte `want` produces
`Val.bytes (GateB32.verdictLine elfHdr dig want)`.
-/

namespace GateB32Bridge
open Ode GateEval GateB32

private theorem Shape.find {ds : List Def} (sh : Shape ds) (d : Def) (hm : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d hm

theorem f6_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {pair bo : Nat} (hargs : Values ds env args [.int pair, .int bo]) :
    Value ds env (.call "f6" args) (.int (b32Idx pair bo)) := by
  have hd := sh.find d_f6 (by simp [expectedDefs])
  refine (Value.call (f := "f6") (by decide) (by decide) hd rfl hargs _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let e : List (String × Val) := [("a0", .int pair), ("a1", .int bo)]
  have ha0 : evalBody emptyOracle e (.name "a0") = some (.int pair) := rfl
  have ha1 : evalBody emptyOracle e (.name "a1") = some (.int bo) := rfl
  have step (k : Nat) (hk : 0 < k) :
      evalBody emptyOracle e (.bin "%" (.bin "/" (.name "a0") (.num k)) (.num 32)) =
      some (.int ((pair / k) % 32 : Nat)) :=
    eb_mod (eb_div ha0 (eb_num k) hk) (eb_num 32) (by decide)
  change evalBody emptyOracle e d_f6.body = some (.int (b32Idx pair bo))
  unfold d_f6 b32Idx
  by_cases h0 : bo = 0
  · subst h0; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 0)) (step 2048 (by decide))
  · simp only [h0, ↓reduceIte]; refine eb_ite_false (by simpa [h0] using eb_eq ha1 (eb_num 0)) ?_
    by_cases h1 : bo = 1
    · subst h1; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 1)) (step 1024 (by decide))
    · simp only [h1, ↓reduceIte]; refine eb_ite_false (by simpa [h1] using eb_eq ha1 (eb_num 1)) ?_
      by_cases h2 : bo = 2
      · subst h2; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 2)) (step 512 (by decide))
      · simp only [h2, ↓reduceIte]; refine eb_ite_false (by simpa [h2] using eb_eq ha1 (eb_num 2)) ?_
        by_cases h3 : bo = 3
        · subst h3; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 3)) (step 256 (by decide))
        · simp only [h3, ↓reduceIte]; refine eb_ite_false (by simpa [h3] using eb_eq ha1 (eb_num 3)) ?_
          by_cases h4 : bo = 4
          · subst h4; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 4)) (step 128 (by decide))
          · simp only [h4, ↓reduceIte]; refine eb_ite_false (by simpa [h4] using eb_eq ha1 (eb_num 4)) ?_
            by_cases h5 : bo = 5
            · subst h5; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 5)) (step 64 (by decide))
            · simp only [h5, ↓reduceIte]; refine eb_ite_false (by simpa [h5] using eb_eq ha1 (eb_num 5)) ?_
              by_cases h6 : bo = 6
              · subst h6; exact eb_ite_true (by simpa using eb_eq ha1 (eb_num 6)) (step 32 (by decide))
              · simp only [h6, ↓reduceIte]; refine eb_ite_false (by simpa [h6] using eb_eq ha1 (eb_num 6)) ?_
                exact step 16 (by decide)

theorem f5_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {d : List Nat} {i : Nat} (hdlen : d.length = 32) (hi : i < 52)
    (hargs : Values ds env args [.bytes d, .int i]) :
    Value ds env (.call "f5" args) (.int (b32Char d i)) := by
  have hd := sh.find d_f5 (by simp [expectedDefs])
  refine (Value.call (f := "f5") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let F : Oracle := ext emptyOracle "f6" fun vs =>
    match vs with
    | [v0, v1] => onNat v0 fun p => onNat v1 fun bo => some (.int (b32Idx p bo))
    | _ => none
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
    match vs with
    | [v0, v1] =>
      obtain ⟨p, rfl, h1⟩ := onNat_elim h
      obtain ⟨bo, rfl, h2⟩ := onNat_elim h1
      injection h2 with hv; subst hv
      exact f6_gives sh hargs'
    | [] | [_] | _ :: _ :: _ :: _ => simp at h
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .bytes d), ("a1", .int i)]
  have ha0 : evalBody F e (.name "a0") = some (.bytes d) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.int i) := rfl
  have hbp := eb_mul (eb_num 5) ha1
  have hbi := eb_div hbp (eb_num 8) (by decide)
  have hbo := eb_mod hbp (eb_num 8) (by decide)
  have hb0 := eb_idx ha0 hbi (by omega)
  have hb1 : evalBody F e (.ifx (.bin "<" (.bin "+" (.bin "/" (.bin "*" (.num (5 : Nat)) (.name "a1")) (.num (8 : Nat))) (.num (1 : Nat))) (.num (32 : Nat)))
      (.index (.name "a0") (.bin "+" (.bin "/" (.bin "*" (.num (5 : Nat)) (.name "a1")) (.num (8 : Nat))) (.num (1 : Nat)))) (.num (0 : Nat))) =
      some (.int (if (5 * i) / 8 + 1 < 32 then d.getD ((5 * i) / 8 + 1) 0 else 0 : Nat)) := by
    by_cases hlt : (5 * i) / 8 + 1 < 32
    · simp only [hlt, ↓reduceIte]
      exact eb_ite_true (by simpa [hlt] using eb_lt (eb_add hbi (eb_num 1)) (eb_num 32))
        (eb_idx ha0 (eb_add hbi (eb_num 1)) (by omega))
    · simp only [hlt, ↓reduceIte]
      exact eb_ite_false (by simpa [hlt] using eb_lt (eb_add hbi (eb_num 1)) (eb_num 32)) (eb_num 0)
  have hpair := eb_add (eb_mul hb0 (eb_num 256)) hb1
  have hidx := eb_call (f := "f6")
    (val := .int (b32Idx (d.getD (5 * i / 8) 0 * 256 + if 5 * i / 8 + 1 < 32 then d.getD (5 * i / 8 + 1) 0 else 0) (5 * i % 8)))
    (by decide) (eb_cons hpair (eb_cons hbo eb_nil))
    (by simp only [F, ext, onNat, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte])
  change evalBody F e d_f5.body = some (.int (b32Char d i))
  unfold d_f5 b32Char
  dsimp only
  by_cases h26 : b32Idx (d.getD (5 * i / 8) 0 * 256 + if 5 * i / 8 + 1 < 32 then d.getD (5 * i / 8 + 1) 0 else 0) (5 * i % 8) < 26
  · simp only [h26, ↓reduceIte]
    have hlt := eb_lt hidx (eb_num 26)
    rw [decide_eq_true h26] at hlt
    exact eb_ite_true hlt (eb_mod (eb_add (eb_num 97) hidx) (eb_num 256) (by decide))
  · simp only [h26, ↓reduceIte]
    have hlt := eb_lt hidx (eb_num 26)
    rw [decide_eq_false h26] at hlt
    exact eb_ite_false hlt (eb_mod (eb_add (eb_num 24) hidx) (eb_num 256) (by decide))

theorem f4_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {d want : List Nat} {i : Nat} (hdlen : d.length = 32) (hwlen : want.length = 52) (hi : i < 52)
    (hargs : Values ds env args [.bytes d, .bytes want, .int i]) :
    Value ds env (.call "f4" args) (.int (b32CharEq d want i)) := by
  have hd := sh.find d_f4 (by simp [expectedDefs])
  refine (Value.call (f := "f4") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let F : Oracle := ext emptyOracle "f5" fun vs =>
    match vs with
    | [v0, v1] => onBytes v0 fun d' => onNat v1 fun i' =>
        if d'.length = 32 ∧ i' < 52 then some (.int (b32Char d' i')) else none
    | _ => none
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
    match vs with
    | [v0, v1] =>
      obtain ⟨d', rfl, h1⟩ := onBytes_elim h
      obtain ⟨i', rfl, h2⟩ := onNat_elim h1
      split at h2
      · rename_i hok; injection h2 with hv; subst hv; exact f5_gives sh hok.1 hok.2 hargs'
      · simp at h2
    | [] | [_] | _ :: _ :: _ :: _ => simp at h
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .bytes d), ("a1", .bytes want), ("a2", .int i)]
  have ha0 : evalBody F e (.name "a0") = some (.bytes d) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.bytes want) := rfl
  have ha2 : evalBody F e (.name "a2") = some (.int i) := rfl
  have hch := eb_call (f := "f5") (val := .int (b32Char d i)) (by decide)
    (eb_cons ha0 (eb_cons ha2 eb_nil))
    (by simp only [F, ext, onBytes, onNat, Val.bytes, valToNatBytes_bytes, Option.bind_some,
      Int.natCast_nonneg, Int.toNat_natCast, hdlen, hi, and_self, ↓reduceIte])
  have hw := eb_idx ha1 ha2 (by omega)
  change evalBody F e d_f4.body = some (.int (b32CharEq d want i))
  unfold d_f4 b32CharEq
  by_cases heq : b32Char d i = want.getD i 0
  · simp only [heq, ↓reduceIte]
    have hcond := eb_eq hch hw; rw [decide_eq_true heq] at hcond
    exact eb_ite_true hcond (eb_num 1)
  · simp only [heq, ↓reduceIte]
    have hcond := eb_eq hch hw; rw [decide_eq_false heq] at hcond
    exact eb_ite_false hcond (eb_num 0)

theorem f3_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {d want : List Nat} {off : Nat} (hdlen : d.length = 32) (hwlen : want.length = 52) (hoff : off + 3 < 52)
    (hargs : Values ds env args [.bytes d, .bytes want, .int off]) :
    Value ds env (.call "f3" args) (.int (b32Chunk4 d want off)) := by
  have hd := sh.find d_f3 (by simp [expectedDefs])
  refine (Value.call (f := "f3") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let F : Oracle := ext emptyOracle "f4" fun vs =>
    match vs with
    | [v0, v1, v2] => onBytes v0 fun d' => onBytes v1 fun w' => onNat v2 fun i' =>
        if d'.length = 32 ∧ w'.length = 52 ∧ i' < 52 then some (.int (b32CharEq d' w' i')) else none
    | _ => none
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
    match vs with
    | [v0, v1, v2] =>
      obtain ⟨d', rfl, h1⟩ := onBytes_elim h
      obtain ⟨w', rfl, h2⟩ := onBytes_elim h1
      obtain ⟨i', rfl, h3⟩ := onNat_elim h2
      split at h3
      · rename_i hok; injection h3 with hv; subst hv
        exact f4_gives sh hok.1 hok.2.1 hok.2.2 hargs'
      · simp at h3
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .bytes d), ("a1", .bytes want), ("a2", .int off)]
  have ha0 : evalBody F e (.name "a0") = some (.bytes d) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.bytes want) := rfl
  have ha2 : evalBody F e (.name "a2") = some (.int off) := rfl
  have hc (k : Nat) (hk : off + k < 52) (ex : SExpr) (hex : evalBody F e ex = some (.int (off + k : Nat))) :
      evalBody F e (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons ex .nil)))) (.num (1 : Nat))) =
      some (.bool (decide (b32CharEq d want (off + k) = 1))) :=
    eb_eq (eb_call (f := "f4") (val := .int (b32CharEq d want (off + k))) (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons hex eb_nil)))
      (by simp only [F, ext, onBytes, onNat, Val.bytes, valToNatBytes_bytes, Option.bind_some,
        Int.natCast_nonneg, Int.toNat_natCast, hdlen, hwlen, hk, and_self, ↓reduceIte])) (eb_num 1)
  have h0 := hc 0 (by omega) (.name "a2") (by simpa using ha2)
  have h1 := hc 1 (by omega) (.bin "+" (.name "a2") (.num (1 : Nat))) (eb_add ha2 (eb_num 1))
  have h2 := hc 2 (by omega) (.bin "+" (.name "a2") (.num (2 : Nat))) (eb_add ha2 (eb_num 2))
  have h3 := hc 3 (by omega) (.bin "+" (.name "a2") (.num (3 : Nat))) (eb_add ha2 (eb_num 3))
  have hand := eb_and (eb_and (eb_and h0 h1) h2) h3
  change evalBody F e d_f3.body = some (.int (b32Chunk4 d want off))
  unfold d_f3 b32Chunk4
  by_cases hok : b32CharEq d want off = 1 ∧ b32CharEq d want (off + 1) = 1 ∧
      b32CharEq d want (off + 2) = 1 ∧ b32CharEq d want (off + 3) = 1
  · simp only [hok]
    have ht : (((decide (b32CharEq d want (off + 0) = 1) && decide (b32CharEq d want (off + 1) = 1)) &&
        decide (b32CharEq d want (off + 2) = 1)) && decide (b32CharEq d want (off + 3) = 1)) = true := by
      simp [hok]
    rw [ht] at hand
    exact eb_ite_true hand (eb_num 1)
  · simp only [hok, ↓reduceIte]
    have hf : (((decide (b32CharEq d want (off + 0) = 1) && decide (b32CharEq d want (off + 1) = 1)) &&
        decide (b32CharEq d want (off + 2) = 1)) && decide (b32CharEq d want (off + 3) = 1)) = false := by
      cases h0' : decide (b32CharEq d want off = 1)
      · simp
      · cases h1' : decide (b32CharEq d want (off + 1) = 1)
        · simp
        · cases h2' : decide (b32CharEq d want (off + 2) = 1)
          · simp
          · cases h3' : decide (b32CharEq d want (off + 3) = 1)
            · simp
            · exact absurd ⟨of_decide_eq_true h0', of_decide_eq_true h1',
                of_decide_eq_true h2', of_decide_eq_true h3'⟩ hok
    exact eb_ite_false (by rw [hf] at hand; exact hand) (eb_num 0)

theorem f2_gives {ds : List Def} (sh : Shape ds) {d want : List Nat}
    (hdlen : d.length = 32) (hwlen : want.length = 52) :
    ∀ (k : Nat), k ≤ 13 → ∀ {env : List (String × Val)} {args : SExpr},
      Values ds env args [.bytes d, .bytes want, .int k] →
      Value ds env (.call "f2" args) (.int (b32ChunksOk d want k))
  | 0, _, env, args, hargs => by
    have hd := sh.find d_f2 (by simp [expectedDefs])
    refine (Value.call (f := "f2") (by decide) (by decide) hd rfl hargs _).mpr ?_
    apply evalBody_sound (emptyOracle_ok ds)
    let e : List (String × Val) := [("a0", .bytes d), ("a1", .bytes want), ("a2", .int 0)]
    have ha2 : evalBody emptyOracle e (.name "a2") = some (.int 0) := rfl
    change evalBody emptyOracle e d_f2.body = some (.int 1)
    unfold d_f2
    exact eb_ite_true (by simpa using eb_eq ha2 (eb_num 0)) (eb_num 1)
  | k + 1, hk, env, args, hargs => by
    have hd := sh.find d_f2 (by simp [expectedDefs])
    refine (Value.call (f := "f2") (by decide) (by decide) hd rfl hargs _).mpr ?_
    let F1 : Oracle := ext emptyOracle "f3" fun vs =>
      match vs with
      | [v0, v1, v2] => onBytes v0 fun d' => onBytes v1 fun w' => onNat v2 fun off =>
          if d'.length = 32 ∧ w'.length = 52 ∧ off + 3 < 52 then some (.int (b32Chunk4 d' w' off)) else none
      | _ => none
    let F : Oracle := ext F1 "f2" fun vs =>
      match vs with
      | [v0, v1, v2] => onBytes v0 fun d' => onBytes v1 fun w' => onNat v2 fun k' =>
          if d' = d ∧ w' = want ∧ k' = k then some (.int (b32ChunksOk d want k)) else none
      | _ => none
    have hF1 : OracleOk ds F1 := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2] =>
        obtain ⟨d', rfl, h1⟩ := onBytes_elim h
        obtain ⟨w', rfl, h2⟩ := onBytes_elim h1
        obtain ⟨off, rfl, h3⟩ := onNat_elim h2
        split at h3
        · rename_i hok; injection h3 with hv; subst hv; exact f3_gives sh hok.1 hok.2.1 hok.2.2 hargs'
        · simp at h3
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h
    have hF : OracleOk ds F := ext_ok hF1 fun vs val h env' args' hargs' => by
      match vs with
      | [v0, v1, v2] =>
        obtain ⟨d', rfl, h1⟩ := onBytes_elim h
        obtain ⟨w', rfl, h2⟩ := onBytes_elim h1
        obtain ⟨k', rfl, h3⟩ := onNat_elim h2
        split at h3
        · rename_i hok; rcases hok with ⟨rfl, rfl, hkk⟩; rw [hkk] at hargs'
          injection h3 with hv; subst hv; exact f2_gives sh hdlen hwlen k (by omega) hargs'
        · simp at h3
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h
    apply evalBody_sound hF
    let e : List (String × Val) := [("a0", .bytes d), ("a1", .bytes want), ("a2", .int (k + 1 : Nat))]
    have ha0 : evalBody F e (.name "a0") = some (.bytes d) := rfl
    have ha1 : evalBody F e (.name "a1") = some (.bytes want) := rfl
    have ha2 : evalBody F e (.name "a2") = some (.int (k + 1 : Nat)) := rfl
    have hsub : evalBody F e (.bin "-" (.name "a2") (.num (1 : Nat))) = some (.int k) := by
      simpa using eb_sub ha2 (eb_num 1) (by omega)
    have hoff : evalBody F e (.bin "*" (.num (4 : Nat)) (.bin "-" (.name "a2") (.num (1 : Nat)))) = some (.int (4 * k : Nat)) :=
      eb_mul (eb_num 4) hsub
    have hc4 := eb_call (f := "f3") (val := .int (b32Chunk4 d want (4 * k))) (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons hoff eb_nil)))
      (by simp only [F, F1, ext, onBytes, onNat, Val.bytes, valToNatBytes_bytes, Option.bind_some,
        Int.natCast_nonneg, Int.toNat_natCast, hdlen, hwlen, show 4 * k + 3 < 52 by omega,
        show ("f3" ≠ "f2") by decide, and_self, ↓reduceIte])
    have hrec := eb_call (f := "f2") (val := .int (b32ChunksOk d want k)) (by decide)
      (eb_cons ha0 (eb_cons ha1 (eb_cons hsub eb_nil)))
      (by simp only [F, ext, onBytes, onNat, Val.bytes, valToNatBytes_bytes, Option.bind_some,
        Int.natCast_nonneg, Int.toNat_natCast, and_self, ↓reduceIte])
    change evalBody F e d_f2.body = some (.int (b32ChunksOk d want (k + 1)))
    unfold d_f2 b32ChunksOk
    refine eb_ite_false (by simpa using eb_eq ha2 (eb_num 0)) ?_
    by_cases h1 : b32Chunk4 d want (4 * k) = 1
    · simp only [h1, ↓reduceIte]; exact eb_ite_true (by simpa [h1] using eb_eq hc4 (eb_num 1)) hrec
    · simp only [h1, ↓reduceIte]; exact eb_ite_false (by simpa [h1] using eb_eq hc4 (eb_num 1)) (eb_num 0)

theorem f1_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {args : SExpr}
    {elfHdr d want : List Nat} {j : Nat}
    (helen : elfHdr.length = 24) (hdlen : d.length = 32) (hwlen : want.length = 52)
    (hargs : Values ds env args [.bytes elfHdr, .bytes d, .bytes want, .int j]) :
    Value ds env (.call "f1" args) (.int (verdictByte elfHdr d want j)) := by
  have hd := sh.find d_f1 (by simp [expectedDefs])
  refine (Value.call (f := "f1") (by decide) (by decide) hd rfl hargs _).mpr ?_
  let F : Oracle := ext emptyOracle "f2" fun vs =>
    match vs with
    | [v0, v1, v2] => onBytes v0 fun d' => onBytes v1 fun w' => onNat v2 fun k =>
        if d'.length = 32 ∧ w'.length = 52 ∧ k ≤ 13 then some (.int (b32ChunksOk d' w' k)) else none
    | _ => none
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val h env' args' hargs' => by
    match vs with
    | [v0, v1, v2] =>
      obtain ⟨d', rfl, h1⟩ := onBytes_elim h
      obtain ⟨w', rfl, h2⟩ := onBytes_elim h1
      obtain ⟨k, rfl, h3⟩ := onNat_elim h2
      split at h3
      · rename_i hok; injection h3 with hv; subst hv; exact f2_gives sh hok.1 hok.2.1 k hok.2.2 hargs'
      · simp at h3
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .bytes elfHdr), ("a1", .bytes d), ("a2", .bytes want), ("a3", .int j)]
  have ha0 : evalBody F e (.name "a0") = some (.bytes elfHdr) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.bytes d) := rfl
  have ha2 : evalBody F e (.name "a2") = some (.bytes want) := rfl
  have ha3 : evalBody F e (.name "a3") = some (.int j) := rfl
  have he0 := eb_idx ha0 (eb_num 0) (by omega)
  have hf2 := eb_call (f := "f2") (val := .int (b32ChunksOk d want 13)) (by decide)
    (eb_cons ha1 (eb_cons ha2 (eb_cons (eb_num 13) eb_nil)))
    (by simp only [F, ext, onBytes, onNat, Val.bytes, valToNatBytes_bytes, Option.bind_some,
      Int.natCast_nonneg, Int.toNat_natCast, hdlen, hwlen, show (13 : Nat) ≤ 13 by decide,
      and_self, ↓reduceIte])
  have hand := eb_and (eb_eq he0 (eb_num 1)) (eb_eq hf2 (eb_num 1))
  change evalBody F e d_f1.body = some (.int (verdictByte elfHdr d want j))
  unfold d_f1 verdictByte
  by_cases hj1 : j = 1
  · subst hj1; exact eb_ite_true (by simpa using eb_eq ha3 (eb_num 1)) (eb_num 10)
  · simp only [hj1, ↓reduceIte]; refine eb_ite_false (by simpa [hj1] using eb_eq ha3 (eb_num 1)) ?_
    by_cases hok : elfHdr.getD 0 0 = 1 ∧ b32ChunksOk d want 13 = 1
    · simp only [hok]
      rw [decide_eq_true hok.1, decide_eq_true hok.2] at hand
      exact eb_ite_true hand (eb_num 49)
    · simp only [hok, ↓reduceIte]
      have hf : (decide (elfHdr.getD 0 0 = 1) && decide (b32ChunksOk d want 13 = 1)) = false := by
        cases h0' : decide (elfHdr.getD 0 0 = 1)
        · simp
        · cases h1' : decide (b32ChunksOk d want 13 = 1)
          · simp
          · exact absurd ⟨of_decide_eq_true h0', of_decide_eq_true h1'⟩ hok
      exact eb_ite_false (by rw [hf] at hand; exact hand) (eb_num 48)

/-- Top-level bridge for `b32_verdict.ode`: `f0(elfHdr, d, want)` evaluates to
`Val.bytes (verdictLine elfHdr d want)`. -/
theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)}
    {elfHdr d want : List Nat}
    (helen : elfHdr.length = 24) (hdlen : d.length = 32) (hwlen : want.length = 52)
    (he : Value ds env (.name "a1") (.bytes elfHdr))
    (hdv : Value ds env (.name "a2") (.bytes d))
    (hw : Value ds env (.name "a3") (.bytes want)) :
    Value ds env (.call "f0" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") .nil))))
      (.bytes (verdictLine elfHdr d want)) := by
  have hd := sh.find d_f0 (by simp [expectedDefs])
  have hargs : Values ds env (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") .nil)))
      [.bytes elfHdr, .bytes d, .bytes want] := .cons he (.cons hdv (.cons hw .nil))
  refine (Value.call (f := "f0") (by decide) (by decide) hd rfl hargs _).mpr ?_
  unfold d_f0 verdictLine
  have hbody := value_each_bytes (ds := ds)
    (env := [("a0", .bytes elfHdr), ("a1", .bytes d), ("a2", .bytes want)])
    (e := .call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") .nil)))))
    (x := "v0") 2 (fun j => verdictByte elfHdr d want j) (fun j _ => by
      refine f1_gives sh helen hdlen hwlen (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
  simpa [List.range, List.range.loop] using hbody

end GateB32Bridge
