import Arith256Bridge2

/-!
# Canonical Contract-Equation Bridge, Part 3 (`f53 .. f0` and `f0_gives`)

Proves `call_*` theorems for the remaining 24 canonical definitions of
`carol_arith256_verify.acc` and delivers `f0_gives`:
`Value ds [("stdin", Val.bytes s)] (.call "f0" (.cons (.name "stdin") .nil)) (Val.bytes (execOut s))`.
-/

namespace Arith256Bridge
open Ode Arith256Eval Arith256Defs Arith256Spec Arith256Math

private theorem ext_b6n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c d e f, Decidable (P s a b c d e f)]
    (hc : ∀ s a b c d e f, P s a b c d e f → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c, .int d, .int e, .int f] →
      Value expectedDefs env (.call nm args) (.int (g s a b c d e f))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c =>
        onNat v4 fun d => onNat v5 fun e => onNat v6 fun f =>
          if P s a b c d e f then some (.int (g s a b c d e f)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3
    obtain ⟨d, rfl, h5⟩ := onNat_elim h4; obtain ⟨e, rfl, h6⟩ := onNat_elim h5
    obtain ⟨f, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hp; injection h7 with hv; subst hv; exact hc s a b c d e f hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

private theorem ext_b7n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c d e f x, Decidable (P s a b c d e f x)]
    (hc : ∀ s a b c d e f x, P s a b c d e f x → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c, .int d, .int e, .int f, .int x] →
      Value expectedDefs env (.call nm args) (.int (g s a b c d e f x))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5, v6, v7] =>
        onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c =>
        onNat v4 fun d => onNat v5 fun e => onNat v6 fun f => onNat v7 fun x =>
          if P s a b c d e f x then some (.int (g s a b c d e f x)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3
    obtain ⟨d, rfl, h5⟩ := onNat_elim h4; obtain ⟨e, rfl, h6⟩ := onNat_elim h5
    obtain ⟨f, rfl, h7⟩ := onNat_elim h6; obtain ⟨x, rfl, h8⟩ := onNat_elim h7
    split at h8
    · rename_i hp; injection h8 with hv; subst hv; exact hc s a b c d e f x hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

private theorem ext_b8n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c d e f x y, Decidable (P s a b c d e f x y)]
    (hc : ∀ s a b c d e f x y, P s a b c d e f x y → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c, .int d, .int e, .int f, .int x, .int y] →
      Value expectedDefs env (.call nm args) (.int (g s a b c d e f x y))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
        onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c =>
        onNat v4 fun d => onNat v5 fun e => onNat v6 fun f => onNat v7 fun x => onNat v8 fun y =>
          if P s a b c d e f x y then some (.int (g s a b c d e f x y)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3
    obtain ⟨d, rfl, h5⟩ := onNat_elim h4; obtain ⟨e, rfl, h6⟩ := onNat_elim h5
    obtain ⟨f, rfl, h7⟩ := onNat_elim h6; obtain ⟨x, rfl, h8⟩ := onNat_elim h7
    obtain ⟨y, rfl, h9⟩ := onNat_elim h8
    split at h9
    · rename_i hp; injection h9 with hv; subst hv; exact hc s a b c d e f x y hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    contradiction

private theorem ext_b9n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c d e f x y z, Decidable (P s a b c d e f x y z)]
    (hc : ∀ s a b c d e f x y z, P s a b c d e f x y z → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c, .int d, .int e, .int f, .int x, .int y, .int z] →
      Value expectedDefs env (.call nm args) (.int (g s a b c d e f x y z))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
        onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c =>
        onNat v4 fun d => onNat v5 fun e => onNat v6 fun f => onNat v7 fun x => onNat v8 fun y => onNat v9 fun z =>
          if P s a b c d e f x y z then some (.int (g s a b c d e f x y z)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3
    obtain ⟨d, rfl, h5⟩ := onNat_elim h4; obtain ⟨e, rfl, h6⟩ := onNat_elim h5
    obtain ⟨f, rfl, h7⟩ := onNat_elim h6; obtain ⟨x, rfl, h8⟩ := onNat_elim h7
    obtain ⟨y, rfl, h9⟩ := onNat_elim h8; obtain ⟨z, rfl, h10⟩ := onNat_elim h9
    split at h10
    · rename_i hp; injection h10 with hv; subst hv; exact hc s a b c d e f x y z hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

/-! ## Hex/signed row parsers & sparse `evalRowH` (`f53..f48, f24, f54, f23, f21, f18`) -/

theorem call_f53 (b : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int b]) :
    Value expectedDefs env (.call "f53" args) (.int (Arith256Spec.hexDigit b)) := by
  refine stepCall d_f53 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f53, List.zip, argsOf]; unfold Arith256Spec.hexDigit; eb

theorem call_f52 (s : List Nat) (p ed ah al h : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int ah, .int al, .int h] →
      Value expectedDefs env (.call "f52" args) (.int (hex254Half s p ed ah al h)) := by
  induction hd : ed - p generalizing p ah al with
  | zero =>
    intro env args hargs
    refine stepCall d_f52 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f52, List.zip, argsOf]; rw [hex254Half.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _; exfalso; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_1n (emptyOracle_ok expectedDefs) "f53" Arith256Spec.hexDigit (fun b => call_f53 b)
    let F := ext_b5n F1 "f52" hex254Half (fun s' p' e' _ _ h' => s' = s ∧ p' = p + 1 ∧ e' = ed ∧ h' = h)
      (fun s' p' e' ah' al' h' hp => by rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact ih (p + 1) ah' al' (by omega))
    refine stepCall d_f52 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f52, List.zip, argsOf]; rw [hex254Half.eq_def]; dsimp only; eb_body

theorem call_f51 (s : List Nat) (p ed h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int h]) :
    Value expectedDefs env (.call "f51" args) (.int (parseRmagH s p ed h)) := by
  let F1 := ext_b5n (emptyOracle_ok expectedDefs) "f52" hex254Half (fun _ _ _ _ _ _ => True)
    (fun s' a b c d e _ => call_f52 s' a b c d e)
  let F := ext_b5n F1 "f17" dec254Half (fun _ _ _ _ _ _ => True)
    (fun s' a b c d e _ => call_f17 s' a b c d e)
  refine stepCall d_f51 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f51, List.zip, argsOf]; unfold parseRmagH; eb_body

theorem call_f50 (s : List Nat) (p ed h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int h]) :
    Value expectedDefs env (.call "f50" args) (.int (parseS254H s p ed h)) := by
  let F1 := ext_b3n (emptyOracle_ok expectedDefs) "f51" parseRmagH (fun _ _ _ _ => True)
    (fun s' a b c _ => call_f51 s' a b c)
  let F := ext_4n F1 "f29" biasS254H (fun _ _ l' _ => l' ≤ P128)
    (fun n' mh' ml' h' hl => call_f29 n' mh' ml' h' hl)
  refine stepCall d_f50 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f50, List.zip, argsOf]; unfold parseS254H
  have hl1 : parseRmagH s (p + 1) ed 0 ≤ P128 := Nat.le_of_lt (parseRmagH_lo_lt s (p + 1) ed)
  have hl0 : parseRmagH s p ed 0 ≤ P128 := Nat.le_of_lt (parseRmagH_lo_lt s p ed)
  eb_body

theorem call_f49 (s : List Nat) (p cend col h : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int cend, .int col, .int h] →
      Value expectedDefs env (.call "f49" args) (.int (sparseColValH s p cend col h)) := by
  induction hd : cend - p using Nat.strongRecOn generalizing p with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
    let F3 := ext_bnn F2 "f22" findColon (fun _ _ _ => True) (fun s' a b _ => call_f22 s' a b)
    let F4 := ext_b3n F3 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a b l _ => call_f11 s' a b l)
    let F5 := ext_b3n F4 "f50" parseS254H (fun _ _ _ _ => True) (fun s' a b h' _ => call_f50 s' a b h')
    let F := ext_b4n F5 "f49" sparseColValH
      (fun s' p' e' c' h' => s' = s ∧ e' = cend ∧ c' = col ∧ h' = h ∧ e' - p' < d)
      (fun s' p' e' c' h' hp => by rcases hp with ⟨rfl, rfl, rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' rfl)
    refine stepCall d_f49 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f49, List.zip, argsOf]; rw [sparseColValH.eq_def]; dsimp only; eb_body

theorem call_f48 (s : List Nat) (p cend isConst col h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int cend, .int isConst, .int col, .int h]) :
    Value expectedDefs env (.call "f48" args) (.int (sparseRowValH s p cend isConst col h)) := by
  let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
  let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
  let F3 := ext_b3n F2 "f50" parseS254H (fun _ _ _ _ => True) (fun s' a b h' _ => call_f50 s' a b h')
  let F := ext_b4n F3 "f49" sparseColValH (fun _ _ _ _ _ => True) (fun s' a b c h' _ => call_f49 s' a b c h')
  refine stepCall d_f48 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f48, List.zip, argsOf]; unfold sparseRowValH; dsimp only; eb_body

theorem call_f24 (s : List Nat) (dictStart ql qend nr isConst col rowIdx h : Nat) :
    ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int dictStart, .int ql, .int qend, .int nr, .int isConst, .int col, .int rowIdx, .int h] →
      Value expectedDefs env (.call "f24" args) (.int (evalRowH s dictStart ql qend nr isConst col rowIdx h)) := by
  induction rowIdx using Nat.strongRecOn generalizing h with
  | ind r ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F2 := ext_bnn F1 "f8" findQPipe (fun _ _ _ => True) (fun s' a b _ => call_f8 s' a b)
    let F3 := ext_b3n F2 "f19" qIdAt (fun _ _ _ _ => True) (fun s' a b c _ => call_f19 s' a b c)
    let F4 := ext_b3n F3 "f20" nthDLine (fun _ _ _ _ => True) (fun s' a b c _ => call_f20 s' a b c)
    let F5 := ext_bn F4 "f3" lineCend (fun _ _ => True) (fun s' a _ => call_f3 s' a)
    let F6 := ext_b5n F5 "f48" sparseRowValH (fun _ _ _ _ _ _ => True) (fun s' a b c d e _ => call_f48 s' a b c d e)
    let F7 := ext_b5n F6 "f25" qStepIdx (fun _ _ _ _ _ _ => True) (fun s' a b c d e _ => call_f25 s' a b c d e)
    let F8 := ext_b5n F7 "f27" qStepCoefH (fun _ _ _ _ _ _ => True) (fun s' a b c d e _ => call_f27 s' a b c d e)
    let F9 := ext_5n F8 "f28" s254MulH (fun _ a1 _ x1 _ => a1 < P128 ∧ x1 < P128)
      (fun a0 a1 x0 x1 h' hp => call_f28 a0 a1 x0 x1 h' hp.1 hp.2)
    let F10 := ext_5n F9 "f33" s254AddH (fun _ _ _ _ _ => True) (fun a b c d e _ => call_f33 a b c d e)
    let F11 := ext_6n F10 "f36" s254DivH (fun _ x1 _ d1 _ _ => x1 < P128 ∧ d1 ≤ P128)
      (fun a b c d e f hp => call_f36 a b c d e f hp.1 hp.2)
    let F := ext_b8n F11 "f24" evalRowH
      (fun s' ds' ql' qe' nr' ic' c' r' _ =>
        s' = s ∧ [ds', ql', qe', nr', ic', c'] = [dictStart, ql, qend, nr, isConst, col] ∧ r' < r)
      (fun s' ds' ql' qe' nr' ic' c' r' h' hp => by
        rcases hp with ⟨rfl, hl, hlt⟩
        simp only [List.cons.injEq, and_true] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ih r' hlt h')
    refine stepCall d_f24 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f24, List.zip, argsOf]; rw [evalRowH.eq_def]; dsimp only
    apply eb_let; (focus eb)
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
    apply eb_let; (focus eb)
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
    apply eb_ite_nat'; (focus eb)
    · intro _; eb_body
    intro hrge
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro hlt_ij
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    have hal1 := qStepCoefH_lo_lt s ql qend (r - nr) 1
    have hbl3 := qStepCoefH_lo_lt s ql qend (r - nr) 3
    have hdl4 : qStepCoefH s ql qend (r - nr) 4 0 ≤ P128 := Nat.le_of_lt (qStepCoefH_lo_lt s ql qend (r - nr) 4)
    have hxl := (evalRowH_bounds s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 0)).2
    have hyl := (evalRowH_bounds s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 1)).2
    have hsl := s254Add_lo_lt
      (s254MulH (qStepCoefH s ql qend (r - nr) 1 1) (qStepCoefH s ql qend (r - nr) 1 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 0) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 0) 0) 1)
      (s254MulH (qStepCoefH s ql qend (r - nr) 1 1) (qStepCoefH s ql qend (r - nr) 1 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 0) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 0) 0) 0)
      (s254MulH (qStepCoefH s ql qend (r - nr) 3 1) (qStepCoefH s ql qend (r - nr) 3 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 1) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 1) 0) 1)
      (s254MulH (qStepCoefH s ql qend (r - nr) 3 1) (qStepCoefH s ql qend (r - nr) 3 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 1) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (r - nr) 1) 0) 0)
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons eb_num_1 eb_nil))))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hal1, hxl⟩ h]
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons eb_num_0 eb_nil))))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hal1, hxl⟩ h]
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons eb_num_1 eb_nil))))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hbl3, hyl⟩ h]
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons eb_num_0 eb_nil))))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hbl3, hyl⟩ h]
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    dsimp only [c, argsOf]; apply eb_call (by decide)
    · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) eb_nil)))))
    · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hsl, hdl4⟩ h]

theorem call_f54 (s : List Nat) (ql qend nr target fromIdx total : Nat) (hge : nr ≤ fromIdx) :
    ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int ql, .int qend, .int nr, .int target, .int fromIdx, .int total] →
      Value expectedDefs env (.call "f54" args) (.int (rowUsedAfter s ql qend nr target fromIdx total)) := by
  induction hd : total - fromIdx generalizing fromIdx with
  | zero =>
    intro env args hargs
    refine stepCall d_f54 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f54, List.zip, argsOf]; rw [rowUsedAfter.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _; exfalso; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_b5n (emptyOracle_ok expectedDefs) "f25" qStepIdx (fun _ _ _ _ _ _ => True)
      (fun s' a b c d e _ => call_f25 s' a b c d e)
    let F := ext_b6n F1 "f54" rowUsedAfter
      (fun s' ql' qe' nr' t' f' tot' =>
        s' = s ∧ [ql', qe', nr', t', f', tot'] = [ql, qend, nr, target, fromIdx + 1, total])
      (fun s' ql' qe' nr' t' f' tot' hp => by
        rcases hp with ⟨rfl, hl⟩
        simp only [List.cons.injEq, and_true] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ih (fromIdx + 1) (by omega) (by omega))
    refine stepCall d_f54 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f54, List.zip, argsOf]; rw [rowUsedAfter.eq_def]; dsimp only; eb_body

theorem call_f23 (s : List Nat) (dictStart ql qend nr isConst col idx total : Nat)
    (hidx : idx + 1 ≥ total ∨ nr ≤ idx) :
    ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int dictStart, .int ql, .int qend, .int nr, .int isConst, .int col, .int idx, .int total] →
      Value expectedDefs env (.call "f23" args) (.int (checkQColRows s dictStart ql qend nr isConst col idx total)) := by
  induction hd : total - idx generalizing idx with
  | zero =>
    intro env args hargs
    refine stepCall d_f23 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f23, List.zip, argsOf]; rw [checkQColRows.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _; exfalso; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_b8n (emptyOracle_ok expectedDefs) "f24" evalRowH (fun _ _ _ _ _ _ _ _ _ => True)
      (fun s' a b c d e f x y _ => call_f24 s' a b c d e f x y)
    let F2 := ext_b6n F1 "f54" rowUsedAfter (fun _ _ _ nr' _ f' _ => nr' ≤ f')
      (fun s' a b c d e f hle => call_f54 s' a b c d e f hle)
    let F := ext_b8n F2 "f23" checkQColRows
      (fun s' ds' ql' qe' nr' ic' c' i' tot' =>
        s' = s ∧ [ds', ql', qe', nr', ic', c', i', tot'] = [dictStart, ql, qend, nr, isConst, col, idx + 1, total] ∧ (i' + 1 ≥ tot' ∨ nr' ≤ i'))
      (fun s' ds' ql' qe' nr' ic' c' i' tot' hp => by
        rcases hp with ⟨rfl, hl, hok⟩
        simp only [List.cons.injEq, and_true] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ih (idx + 1) hok (by omega))
    refine stepCall d_f23 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f23, List.zip, argsOf]; rw [checkQColRows.eq_def]; dsimp only
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
    apply eb_ite_nat'; (focus eb)
    · intro _
      apply eb_let; (focus eb)
      apply eb_let; (focus eb)
      apply eb_ite_nat'; (focus eb)
      · intro _
        apply eb_ite_nat'
        · exact eb_and (eb_or (eb_gt (eb_name rfl) eb_num_0) (fun _ => eb_gt (eb_name rfl) eb_num_0))
            (fun _ => eb_lt (eb_name rfl) eb_num_B126)
        · intro _; exact eb_num_1
        · intro _; exact eb_num_0
      · intro _
        apply eb_ite_nat'
        · exact eb_and (eb_eq (eb_name rfl) eb_num_B126) (fun _ => eb_eq (eb_name rfl) eb_num_0)
        · intro _; exact eb_num_1
        · intro _; exact eb_num_0
    · intro _; eb_body

theorem call_f21 (s : List Nat) (dictStart ql qend nr firstRow total p dce : Nat)
    (hfr : firstRow + 1 ≥ total ∨ nr ≤ firstRow) :
    ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int dictStart, .int ql, .int qend, .int nr, .int firstRow, .int total, .int p, .int dce] →
      Value expectedDefs env (.call "f21" args) (.int (checkQDictRowCols s dictStart ql qend nr firstRow total p dce)) := by
  induction hd : dce - p using Nat.strongRecOn generalizing p with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
    let F3 := ext_bnn F2 "f22" findColon (fun _ _ _ => True) (fun s' a b _ => call_f22 s' a b)
    let F4 := ext_b3n F3 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a b l _ => call_f11 s' a b l)
    let F5 := ext_b8n F4 "f23" checkQColRows (fun _ _ _ _ nr' _ _ i' tot' => i' + 1 ≥ tot' ∨ nr' ≤ i')
      (fun s' a b c d e f x y hok => call_f23 s' a b c d e f x y hok)
    let F := ext_b8n F5 "f21" checkQDictRowCols
      (fun s' ds' ql' qe' nr' fr' tot' p' e' =>
        s' = s ∧ [ds', ql', qe', nr', fr', tot', e'] = [dictStart, ql, qend, nr, firstRow, total, dce] ∧ e' - p' < d)
      (fun s' ds' ql' qe' nr' fr' tot' p' e' hp => by
        rcases hp with ⟨rfl, hl, hlt⟩
        simp only [List.cons.injEq, and_true] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ih (e' - p') hlt p' rfl)
    refine stepCall d_f21 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f21, List.zip, argsOf]; rw [checkQDictRowCols.eq_def]; dsimp only; eb_body

theorem call_f18 (s : List Nat) (dictStart ql qend idsStart pipe nr firstRow total k : Nat)
    (hfr : firstRow + 1 ≥ total ∨ nr ≤ firstRow) :
    ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int dictStart, .int ql, .int qend, .int idsStart, .int pipe, .int nr, .int firstRow, .int total, .int k] →
      Value expectedDefs env (.call "f18" args) (.int (checkQAllCols s dictStart ql qend idsStart pipe nr firstRow total k)) := by
  induction hd : nr - k generalizing k with
  | zero =>
    intro env args hargs
    refine stepCall d_f18 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f18, List.zip, argsOf]; rw [checkQAllCols.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _; exfalso; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_b3n (emptyOracle_ok expectedDefs) "f19" qIdAt (fun _ _ _ _ => True) (fun s' a b c _ => call_f19 s' a b c)
    let F2 := ext_b3n F1 "f20" nthDLine (fun _ _ _ _ => True) (fun s' a b c _ => call_f20 s' a b c)
    let F3 := ext_bn F2 "f3" lineCend (fun _ _ => True) (fun s' a _ => call_f3 s' a)
    let F4 := ext_bnn F3 "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F5 := ext_bnn F4 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
    let F6 := ext_b8n F5 "f21" checkQDictRowCols (fun _ _ _ _ nr' fr' tot' _ _ => fr' + 1 ≥ tot' ∨ nr' ≤ fr')
      (fun s' a b c d e f x y hok => call_f21 s' a b c d e f x y hok)
    let F := ext_b9n F6 "f18" checkQAllCols
      (fun s' ds' ql' qe' is' pp' nr' fr' tot' k' =>
        s' = s ∧ [ds', ql', qe', is', pp', nr', fr', tot', k'] = [dictStart, ql, qend, idsStart, pipe, nr, firstRow, total, k + 1])
      (fun s' ds' ql' qe' is' pp' nr' fr' tot' k' hp => by
        rcases hp with ⟨rfl, hl⟩
        simp only [List.cons.injEq, and_true] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ih (k + 1) (by omega))
    refine stepCall d_f18 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f18, List.zip, argsOf]; rw [checkQAllCols.eq_def]; dsimp only; eb_body

/-! ## Equality, premise check, `q` check, line validators & top-level stream (`f59..f0`) -/

theorem call_f59 (s : List Nat) (p1 e1 p2 e2 : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p1, .int e1, .int p2, .int e2]) :
    Value expectedDefs env (.call "f59" args) (.int (s254TokEq s p1 e1 p2 e2)) := by
  let F := ext_b3n (emptyOracle_ok expectedDefs) "f50" parseS254H (fun _ _ _ _ => True) (fun s' a b h' _ => call_f50 s' a b h')
  refine stepCall d_f59 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f59, List.zip, argsOf]; unfold s254TokEq; eb_body

theorem call_f58 (s : List Nat) (p1 e1 p2 e2 : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p1, .int e1, .int p2, .int e2] →
      Value expectedDefs env (.call "f58" args) (.int (sparsePairsEq s p1 e1 p2 e2)) := by
  induction hd : e1 - p1 using Nat.strongRecOn generalizing p1 p2 with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
    let F3 := ext_bnn F2 "f22" findColon (fun _ _ _ => True) (fun s' a b _ => call_f22 s' a b)
    let F4 := ext_b3n F3 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a b l _ => call_f11 s' a b l)
    let F5 := ext_b4n F4 "f59" s254TokEq (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f59 s' a b c d)
    let F := ext_b4n F5 "f58" sparsePairsEq
      (fun s' a1 b1 _ b2 => s' = s ∧ b1 = e1 ∧ b2 = e2 ∧ b1 - a1 < d)
      (fun s' a1 b1 a2 b2 hp => by rcases hp with ⟨rfl, rfl, rfl, hlt⟩; exact ih (b1 - a1) hlt a1 a2 rfl)
    refine stepCall d_f58 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f58, List.zip, argsOf]; rw [sparsePairsEq.eq_def]; dsimp only; eb_body

theorem call_f57 (s : List Nat) (p1 e1 p2 e2 : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p1, .int e1, .int p2, .int e2]) :
    Value expectedDefs env (.call "f57" args) (.int (sparseRowsEq s p1 e1 p2 e2)) := by
  let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
  let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
  let F3 := ext_b4n F2 "f59" s254TokEq (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f59 s' a b c d)
  let F := ext_b4n F3 "f58" sparsePairsEq (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f58 s' a b c d)
  refine stepCall d_f57 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f57, List.zip, argsOf]; unfold sparseRowsEq; dsimp only; eb_body

theorem call_f56 (s : List Nat) (p lim rp rce : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int lim, .int rp, .int rce] →
      Value expectedDefs env (.call "f56" args) (.int (rowInGiven s p lim rp rce)) := by
  induction hd : lim - p using Nat.strongRecOn generalizing p with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bn (emptyOracle_ok expectedDefs) "f3" lineCend (fun _ _ => True) (fun s' a _ => call_f3 s' a)
    let F2 := ext_bn F1 "f5" lineNext (fun _ _ => True) (fun s' a _ => call_f5 s' a)
    let F3 := ext_bnn F2 "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F4 := ext_b4n F3 "f57" sparseRowsEq (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f57 s' a b c d)
    let F := ext_b4n F4 "f56" rowInGiven
      (fun s' p' l' rp' rce' => s' = s ∧ l' = lim ∧ rp' = rp ∧ rce' = rce ∧ l' - p' < d)
      (fun s' p' l' rp' rce' hp => by rcases hp with ⟨rfl, rfl, rfl, rfl, hlt⟩; exact ih (l' - p') hlt p' rfl)
    refine stepCall d_f56 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f56, List.zip, argsOf]; rw [rowInGiven.eq_def]; dsimp only; eb_body

theorem call_f55 (s : List Nat) (dictStart gStart ql idsStart pipe nr k : Nat) :
    ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int dictStart, .int gStart, .int ql, .int idsStart, .int pipe, .int nr, .int k] →
      Value expectedDefs env (.call "f55" args) (.int (checkQPremises s dictStart gStart ql idsStart pipe nr k)) := by
  induction hd : nr - k generalizing k with
  | zero =>
    intro env args hargs
    refine stepCall d_f55 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f55, List.zip, argsOf]; rw [checkQPremises.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _; exfalso; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_b3n (emptyOracle_ok expectedDefs) "f19" qIdAt (fun _ _ _ _ => True) (fun s' a b c _ => call_f19 s' a b c)
    let F2 := ext_b3n F1 "f20" nthDLine (fun _ _ _ _ => True) (fun s' a b c _ => call_f20 s' a b c)
    let F3 := ext_bn F2 "f3" lineCend (fun _ _ => True) (fun s' a _ => call_f3 s' a)
    let F4 := ext_b4n F3 "f56" rowInGiven (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f56 s' a b c d)
    let F := ext_b7n F4 "f55" checkQPremises
      (fun s' ds' gs' ql' is' pp' nr' k' =>
        s' = s ∧ [ds', gs', ql', is', pp', nr', k'] = [dictStart, gStart, ql, idsStart, pipe, nr, k + 1])
      (fun s' ds' gs' ql' is' pp' nr' k' hp => by
        rcases hp with ⟨rfl, hl⟩
        simp only [List.cons.injEq, and_true] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ih (k + 1) (by omega))
    refine stepCall d_f55 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f55, List.zip, argsOf]; rw [checkQPremises.eq_def]; dsimp only; eb_body

theorem call_f7 (s : List Nat) (dictStart gStart ql qend nDict : Nat) (hqend : qend ≤ s.length)
    (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int dictStart, .int gStart, .int ql, .int qend, .int nDict]) :
    Value expectedDefs env (.call "f7" args) (.int (checkQLine s dictStart gStart ql qend nDict)) := by
  let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
  let F2 := ext_bnn F1 "f8" findQPipe (fun _ _ _ => True) (fun s' a b _ => call_f8 s' a b)
  let F3 := ext_b4n F2 "f10" countQIds (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f10 s' a b c d)
  let F4 := ext_b4n F3 "f14" countQSteps (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f14 s' a b c d)
  let F5 := ext_b7n F4 "f55" checkQPremises (fun _ _ _ _ _ _ _ _ => True) (fun s' a b c d e f x _ => call_f55 s' a b c d e f x)
  let F6 := ext_b8n F5 "f23" checkQColRows (fun _ _ _ _ nr' _ _ i' tot' => i' + 1 ≥ tot' ∨ nr' ≤ i')
    (fun s' a b c d e f x y hok => call_f23 s' a b c d e f x y hok)
  let F := ext_b9n F6 "f18" checkQAllCols (fun _ _ _ _ _ _ nr' fr' tot' _ => fr' + 1 ≥ tot' ∨ nr' ≤ fr')
    (fun s' a b c d e f x y z hok => call_f18 s' a b c d e f x y z hok)
  refine stepCall d_f7 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f7, List.zip, argsOf]; unfold checkQLine; dsimp only
  apply eb_let; (focus eb)
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
  apply eb_let; (focus eb)
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
  apply eb_let; (focus eb)
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro hnr0
  let a := skipSp s ql qend
  let pipe := findQPipe s (a + 1) qend
  let nr := countQIds s (a + 1) pipe nDict 0
  let ns := if pipe ≥ qend then nr - 1 else countQSteps s (pipe + 1) qend nr 0
  let fr := if ns = 0 then 0 else nr
  apply eb_let (v := .int (ns : Nat)); (focus (dsimp only [ns, nr, pipe, a]; eb))
  apply eb_let (v := .int (fr : Nat)); (focus (dsimp only [fr, ns, nr, pipe, a]; eb))
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro hns0
  have hfr_ok : fr + 1 ≥ nr + ns ∨ nr ≤ fr := by
    dsimp only [fr, ns, nr, pipe, a] at hns0 ⊢
    by_cases hpipe : findQPipe s (skipSp s ql qend + 1) qend ≥ qend
    · simp only [hpipe, ↓reduceIte]
      by_cases hnr1 : countQIds s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) nDict 0 - 1 = 0
      · left; simp only [hnr1, ↓reduceIte]; omega
      · right; simp only [hnr1, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hpipe, ↓reduceIte] at hns0 ⊢
      have hne : ¬ countQSteps s (findQPipe s (skipSp s ql qend + 1) qend + 1) qend
          (countQIds s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) nDict 0) 0 = 0 := by omega
      right; simp only [hne, ↓reduceIte]; exact Nat.le_refl _
  dsimp only [fr, ns, nr, pipe, a] at hfr_ok
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
  apply eb_ite_nat'
  · apply eb_eq
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl)
          (eb_cons (eb_name rfl) (eb_cons eb_num_1 (eb_cons eb_num_0 (eb_cons (eb_name rfl)
            (eb_cons (eb_add (eb_name rfl) (eb_name rfl)) eb_nil))))))))
      · simp only [ext, onBytes_eq, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd hfr_ok h]
    · exact eb_num_0
  · intro _; exact eb_num_0
  intro _
  dsimp only [c, argsOf]; apply eb_call (by decide)
  · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl)
      (eb_cons (eb_add (eb_name rfl) eb_num_1) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl)
        (eb_cons (eb_name rfl) (eb_cons (eb_add (eb_name rfl) (eb_name rfl)) (eb_cons eb_num_0 eb_nil)))))))))
  · simp only [ext, onBytes_eq, onNat_eq, eq_self, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd hfr_ok h]

theorem call_f61 (s : List Nat) (p cend hasPrev prevCol : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int cend, .int hasPrev, .int prevCol] →
      Value expectedDefs env (.call "f61" args) (.int (sparsePairsOk s p cend hasPrev prevCol)) := by
  induction hd : cend - p using Nat.strongRecOn generalizing p hasPrev prevCol with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
    let F3 := ext_bnn F2 "f22" findColon (fun _ _ _ => True) (fun s' a b _ => call_f22 s' a b)
    let F4 := ext_b3n F3 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a b l _ => call_f11 s' a b l)
    let F5 := ext_b3n F4 "f50" parseS254H (fun _ _ _ _ => True) (fun s' a b h' _ => call_f50 s' a b h')
    let F := ext_b4n F5 "f61" sparsePairsOk (fun s' p' e' _ _ => s' = s ∧ e' = cend ∧ e' - p' < d)
      (fun s' p' e' hp' pc' hp => by rcases hp with ⟨rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' hp' pc' rfl)
    refine stepCall d_f61 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f61, List.zip, argsOf]; rw [sparsePairsOk.eq_def]; dsimp only; eb_body

theorem call_f60 (s : List Nat) (p cend tag : Nat) (hcend : cend ≤ s.length)
    (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int cend, .int tag]) :
    Value expectedDefs env (.call "f60" args) (.int (sparseRowOk s p cend tag)) := by
  let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
  let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a b _ => call_f9 s' a b)
  let F3 := ext_b3n F2 "f50" parseS254H (fun _ _ _ _ => True) (fun s' a b h' _ => call_f50 s' a b h')
  let F := ext_b4n F3 "f61" sparsePairsOk (fun _ _ _ _ _ => True) (fun s' a b c d _ => call_f61 s' a b c d)
  refine stepCall d_f60 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f60, List.zip, argsOf]; unfold sparseRowOk; dsimp only; eb_body

theorem call_f62 (s : List Nat) (p cend : Nat) (hcend : cend ≤ s.length)
    (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int cend]) :
    Value expectedDefs env (.call "f62" args) (.int (isSepLine s p cend)) := by
  let F := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
  refine stepCall d_f62 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f62, List.zip, argsOf]; unfold isSepLine; dsimp only; eb_body

theorem call_f63 (s : List Nat) (p cend : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int cend] →
      Value expectedDefs env (.call "f63" args) (.int (lineAsciiOk s p cend)) := by
  induction hd : cend - p generalizing p with
  | zero =>
    intro env args hargs
    refine stepCall d_f63 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f63, List.zip, argsOf]; rw [lineAsciiOk.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _; exfalso; omega
  | succ d ih =>
    intro env args hargs
    let F := ext_bnn (emptyOracle_ok expectedDefs) "f63" lineAsciiOk (fun s' p' e' => s' = s ∧ p' = p + 1 ∧ e' = cend)
      (fun s' p' e' hp => by rcases hp with ⟨rfl, rfl, rfl⟩; exact ih (p + 1) (by omega))
    refine stepCall d_f63 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f63, List.zip, argsOf]; rw [lineAsciiOk.eq_def]; eb

theorem call_f2 (s : List Nat) (p dictStart gStart nDict seenQ : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int dictStart, .int gStart, .int nDict, .int seenQ] →
      Value expectedDefs env (.call "f2" args) (.int (streamLoop s p dictStart gStart nDict seenQ)) := by
  induction hd : s.length - p using Nat.strongRecOn generalizing p dictStart gStart nDict seenQ with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bn (emptyOracle_ok expectedDefs) "f3" lineCend (fun _ _ => True) (fun s' a _ => call_f3 s' a)
    let F2 := ext_bn F1 "f5" lineNext (fun _ _ => True) (fun s' a _ => call_f5 s' a)
    let F3 := ext_bnn F2 "f63" lineAsciiOk (fun _ _ _ => True) (fun s' a b _ => call_f63 s' a b)
    let F4 := ext_bnn F3 "f6" skipSp (fun _ _ _ => True) (fun s' a b _ => call_f6 s' a b)
    let F5 := ext_bnn F4 "f62" isSepLine (fun s' _ ce' => ce' ≤ s'.length) (fun s' a b hle => call_f62 s' a b hle)
    let F6 := ext_b3n F5 "f60" sparseRowOk (fun s' _ ce' _ => ce' ≤ s'.length) (fun s' a b t hle => call_f60 s' a b t hle)
    let F7 := ext_b5n F6 "f7" checkQLine (fun s' _ _ _ qe' _ => qe' ≤ s'.length) (fun s' a b c d e hle => call_f7 s' a b c d e hle)
    let F := ext_b5n F7 "f2" streamLoop (fun s' p' _ _ _ _ => s' = s ∧ s'.length - p' < d)
      (fun s' p' ds' gs' nd' sq' hp => by rcases hp with ⟨rfl, hlt⟩; exact ih (s'.length - p') hlt p' ds' gs' nd' sq' rfl)
    refine stepCall d_f2 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f2, List.zip, argsOf]; rw [streamLoop.eq_def]; dsimp only; eb_body

theorem call_f1 (s : List Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s]) :
    Value expectedDefs env (.call "f1" args) (.int (streamOk s)) := by
  let F := ext_b5n (emptyOracle_ok expectedDefs) "f2" streamLoop (fun _ _ _ _ _ _ => True)
    (fun s' a b c d e _ => call_f2 s' a b c d e)
  refine stepCall d_f1 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f1, List.zip, argsOf]; unfold streamOk; eb

theorem f0_gives {ds : List Def} (hsh : Shape ds) (s : List Nat) :
    Value ds [("stdin", Val.bytes s)] (.call "f0" (.cons (.name "stdin") .nil)) (Val.bytes (execOut s)) := by
  rw [hsh]
  have hargs : Values expectedDefs [("stdin", Val.bytes s)] (.cons (.name "stdin") .nil) [Val.bytes s] :=
    evalBodyArgs_sound (emptyOracle_ok expectedDefs) (eb_cons (eb_name rfl) eb_nil)
  refine (Value.call (f := "f0") (d := d_f0) (by decide) (by decide) (by decide) rfl hargs _).mpr ?_
  dsimp only [d_f0, List.zip, List.zipWith, argsOf, execOut]
  refine val_each_one ?_
  have h1 := evalBodyArgs_sound (emptyOracle_ok expectedDefs)
    (env := [("v0", .int 0), ("a0", Val.bytes s)]) (args := .cons (.name "a0") .nil) (eb_cons (eb_name rfl) eb_nil)
  exact call_f1 s [("v0", .int 0), ("a0", Val.bytes s)] (.cons (.name "a0") .nil) h1

end Arith256Bridge
