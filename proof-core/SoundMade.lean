import SoundState
/-!
# Lists made thing by thing

A definition whose body is `[b for x in 0..n]`, or the bytes of such numbers, gives a list of which each element can be spoken of
by itself. Here: that the list has a value exactly where all its elements have one, and what its bytes then are.
-/
namespace Ode
open Arithmetic

/-! ## A number and its bytes -/

theorem load_add (mem : Nat → Byte) : ∀ (m a n : Nat), load mem a (m + n) = load mem a m + 256 ^ m * load mem (a + m) n
  | 0, a, n => by simp [load]
  | m + 1, a, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [load]
    rw [load_add mem m (a + 1) n, show a + 1 + m = a + (m + 1) by omega, Nat.mul_add, Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc]

/-- Bytes that are those of a number, the lowest first, are the number without what lies above them. -/
theorem load_bytes (mem : Nat → Byte) : ∀ (n a x : Nat), (∀ k, k < n → (mem (a + k)).val = x / 256 ^ k % 256) → load mem a n = x % 256 ^ n
  | 0, _, _, _ => by simp [load, Nat.mod_one]
  | n + 1, a, x, h => by
    have h0 := h 0 (Nat.succ_pos _)
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    have ih := load_bytes mem n (a + 1) (x / 256) fun k hk => by
      have := h (k + 1) (by omega)
      rw [show a + 1 + k = a + (k + 1) by omega, this, Nat.div_div_eq_div_mul, Nat.pow_succ']
    simp only [load]
    rw [ih, h0, Nat.pow_succ', Nat.mod_mul]

/-- Where each thing of a list made thing by thing has a value, the list has: those values in order. -/
theorem evalEach_of {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (g : Nat → Val) :
    ∀ (n start : Nat), (∀ j, start ≤ j → j < start + n → Value defs ((x, .int (j : Int)) :: env) b (g j)) →
      ∃ fuel, evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) b) n (start : Int) = some ((List.range' start n).map g)
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, start, h => by
    obtain ⟨f1, h1⟩ := h start (Nat.le_refl _) (by omega)
    obtain ⟨f2, h2⟩ := evalEach_of g n (start + 1) (fun j lo hj => h j (by omega) (by omega))
    refine ⟨max f1 f2, ?_⟩
    simp only [evalEach]
    rw [evalSpec_mono defs f1 h1 _ (Nat.le_max_left _ _)]
    have h2' := evalEach_mono (ev' := fun i => evalSpec defs (max f1 f2) ((x, .int i) :: env) b)
      (fun i v hv => evalSpec_mono defs f2 hv _ (Nat.le_max_right _ _)) n _ h2
    have e : ((start + 1 : Nat) : Int) = (start : Int) + 1 := by omega
    rw [e] at h2'
    rw [h2']
    rfl

/-- The list `[b for x in 0..hi]` has a value where each of its things has: the list of those. -/
theorem Value.each_of {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (g : Nat → Val) (hi : Nat)
    (h : ∀ j, j < hi → Value defs ((x, .int (j : Int)) :: env) b (g j)) :
    Value defs env (.each b x (.num 0) (.num (hi : Int))) (.list ((List.range hi).map g)) := by
  obtain ⟨f, hf⟩ := evalEach_of (defs := defs) (env := env) (x := x) (b := b) g hi 0 (fun j _ hj => h j (by omega))
  have key : ∀ g, 1 ≤ g → evalSpec defs (g + 1) env (.each b x (.num 0) (.num (hi : Int))) =
      (evalEach (fun i => evalSpec defs g ((x, .int i) :: env) b) hi 0).map .list := by
    intro g hg
    have n0 : evalSpec defs g env (.num 0) = some (.int 0) := evalSpec_mono defs 1 (by simp [evalSpec]) g hg
    have nh : evalSpec defs g env (.num (hi : Int)) = some (.int (hi : Int)) := evalSpec_mono defs 1 (by simp [evalSpec]) g hg
    simp only [evalSpec, n0, nh, Int.sub_zero, Int.toNat_natCast]
  refine ⟨f + 1 + 1, ?_⟩
  have hf' := evalEach_mono (ev' := fun i => evalSpec defs (f + 1) ((x, .int i) :: env) b)
    (fun i v hv => evalSpec_mono defs f hv _ (Nat.le_succ _)) hi _ hf
  rw [key (f + 1) (by omega)]
  have z : ((0 : Nat) : Int) = 0 := rfl
  rw [z] at hf'
  rw [hf', List.range_eq_range']; rfl

theorem Value.each_bytes {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (m : Nat → Nat) (hi : Nat)
    (h : ∀ j, j < hi → Value defs ((x, .int (j : Int)) :: env) b (.int (m j))) :
    Value defs env (.each b x (.num 0) (.num (hi : Int))) (.bytes ((List.range hi).map m)) := by
  have := Value.each_of (fun j => .int (m j)) hi h
  simpa [Val.bytes, List.map_map, Function.comp_def] using this

/-- `number.of(b >> 0)` has a value only where `b` is a word, and it is that word's number. -/
theorem Value.of_number {defs : List Def} {env : List (String × Val)} {b : SExpr} {v : Int}
    (h : Value defs env (.call "number.of" (.cons (.bin ">>" b (.num 0)) .nil)) (.int v)) : ∃ w : Nat, v = w ∧ Value defs env b (.word w) := by
  have own1 : own.contains "number.of" = true := by decide
  have len1 : ("number.of" == "len") = false := by decide
  obtain ⟨g, h⟩ := h
  cases g with
  | zero => simp [evalSpec] at h
  | succ g =>
  simp only [evalSpec, evalList] at h
  cases hx : evalSpec defs g env (.bin ">>" b (.num 0)) with
  | none => simp [hx] at h
  | some z =>
  simp only [hx, own1, len1, Bool.false_eq_true, if_false, if_true] at h
  cases g with
  | zero => simp [evalSpec] at hx
  | succ g =>
  simp only [evalSpec] at hx
  cases hb : evalSpec defs g env b with
  | none => simp [hb] at hx
  | some y =>
  cases g with
  | zero => simp [evalSpec] at hb
  | succ g =>
  have h0 : evalSpec defs (g + 1) env (.num 0) = some (.int 0) := rfl
  simp only [hb, h0] at hx
  have t1 : (">>" == ">>>") = false := by decide
  cases y with
  | word w =>
    simp only [binop, t1, beq_self_eq_true, Bool.false_eq_true, if_false, if_true] at hx
    rw [if_pos ⟨Int.le_refl _, by decide⟩] at hx
    have t2 : ("number.of" == "word") = false := by decide
    simp only [Int.toNat_zero, Nat.shiftRight_zero, Option.some.injEq] at hx
    subst hx
    simp only [builtin, t2, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, Option.some.injEq, Val.int.injEq] at h
    exact ⟨w, h.symm, g + 1, hb⟩
  | int n => simp [binop] at hx
  | _ => simp [binop] at hx

/-- The parts of a definition that makes a list of numbers thing by thing. -/
theorem eachOfStrided_spec {ctx : Ctx} {f : String} {n : Nat} {params : List String} {x : String} {b : SExpr} {hi eb : Nat}
    (h : eachOfStrided ctx f n false = some (params, x, b, hi, eb)) :
    native f = false ∧ (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧
    ∃ d, findDef ctx.defs f = some d ∧ d.params = params ∧ d.params.length = n ∧
      ((eb = 1 ∧ d.body = .each b x (.num 0) (.num (hi : Int))) ∨
       d.body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil))) := by
  unfold eachOfStrided at h
  split at h
  next => cases h
  next hc =>
    cases hd : findDef ctx.defs f with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split at h
      next => cases h
      next hlen =>
        have hlen' : d.params.length = n := by simpa using hlen
        split at h
        · next hw _ => cases hw
        · next b' x' hi' _ hbody =>
          split at h
          · next hge =>
            injection h with h
            injection h with h1 h; injection h with h2 h; injection h with h3 h; injection h with h4 h5
            subst h1 h2 h3 h4 h5
            exact ⟨by simpa using hc, Or.inl rfl, d, rfl, rfl, hlen', Or.inl ⟨rfl, by rw [hbody, Int.toNat_of_nonneg hge]⟩⟩
          · cases h
        · next ebi b' x' hi' _ hbody =>
          split at h
          · next hcond =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨hebi, hge⟩ := hcond
            injection h with h
            injection h with h1 h; injection h with h2 h; injection h with h3 h; injection h with h4 h5
            subst h1 h2 h3 h4 h5
            have heb : ebi.toNat = 1 ∨ ebi.toNat = 2 ∨ ebi.toNat = 4 ∨ ebi.toNat = 8 := by omega
            have hebi_eq : (ebi.toNat : Int) = ebi := by omega
            exact ⟨by simpa using hc, heb, d, rfl, rfl, hlen', Or.inr (by rw [hbody, hebi_eq, Int.toNat_of_nonneg hge])⟩
          · cases h
        · cases h

/-- And of words, whose bytes are meant. -/
theorem eachOfStrided_words {ctx : Ctx} {f : String} {n : Nat} {params : List String} {x : String} {b : SExpr} {hi eb : Nat}
    (h : eachOfStrided ctx f n true = some (params, x, b, hi, eb)) :
    eb = 4 ∧ ∃ d b0, findDef ctx.defs f = some d ∧ d.params = params ∧ d.params.length = n ∧ d.body = .each b0 x (.num 0) (.num (hi : Int)) ∧
      b = .call "number.of" (.cons (.bin ">>" b0 (.num 0)) .nil) := by
  unfold eachOfStrided at h
  split at h
  next => cases h
  next hc =>
    cases hd : findDef ctx.defs f with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split at h
      next => cases h
      next hlen =>
        have hlen' : d.params.length = n := by simpa using hlen
        split at h
        · next b' x' hi' _ hbody =>
          split at h
          · next hge =>
            injection h with h
            injection h with h1 h; injection h with h2 h; injection h with h3 h; injection h with h4 h5
            subst h1 h2 h3 h4 h5
            exact ⟨rfl, d, b', rfl, rfl, hlen', by rw [hbody, Int.toNat_of_nonneg hge], rfl⟩
          · cases h
        · next hw _ => cases hw
        · next hw _ => cases hw
        · cases h

theorem eachOfStrided_body_value {defs : List Def} {env : List (String × Val)} {d : Def} {x : String} {b : SExpr}
    {hi eb : Nat} (mem : Nat → Byte) (base : Nat)
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbody : (eb = 1 ∧ d.body = .each b x (.num 0) (.num (hi : Int))) ∨
             d.body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    (hpt : ∀ j : Nat, j < hi → Value defs ((x, .int j) :: env) b (.int (load mem (base + j * eb) eb))) :
    Value defs env d.body (.bytes ((List.range (hi * eb)).map fun j => (mem (base + j)).val)) := by
  rcases hbody with ⟨rfl, hbd⟩ | hbd
  · rw [hbd, Nat.mul_one]
    refine Value.each_bytes (fun j => (mem (base + j)).val) hi fun j hj => ?_
    have h := hpt j hj
    simpa [load] using h
  · rw [hbd]
    have heach : Value defs env (.each b x (.num 0) (.num (hi : Int)))
        (.list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))) := by
      simpa only [Val.bytes, List.map_map, Function.comp_def] using Value.each_bytes (fun j => load mem (base + j * eb) eb) hi hpt
    obtain ⟨f1, hf1⟩ := heach
    refine ⟨f1 + 2, ?_⟩
    have hown : own.contains "le_bytes" = true := by decide
    have hlen : ("le_bytes" == "len") = false := by decide
    have hbi : builtin "le_bytes" [.int (eb : Int), .list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))] =
        some (.bytes ((List.range (hi * eb)).map fun j => (mem (base + j)).val)) := by
      have heb_cond : (((eb : Int) == 1 || (eb : Int) == 2 || (eb : Int) == 4 || (eb : Int) == 8)) = true := by
        rcases heb with rfl | rfl | rfl | rfl <;> decide
      simp only [builtin, beq_self_eq_true, heb_cond, Bool.and_self, ↓reduceIte, Int.toNat_natCast]
      rw [ofIntsLE_load_range mem eb hi base]
      simp only [Option.map_some, Val.bytes, List.map_map, Function.comp_def]
    have hev1 : evalSpec defs (f1 + 1) env (.each b x (.num 0) (.num (hi : Int))) =
        some (.list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))) :=
      evalSpec_mono defs f1 hf1 (f1 + 1) (Nat.le_succ _)
    have hevL : evalList (evalSpec defs (f1 + 1) env) (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)) =
        some [.int (eb : Int), .list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))] := by
      unfold evalList
      rw [show evalSpec defs (f1 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) from rfl]
      unfold evalList
      rw [hev1]
      rfl
    show evalSpec defs (f1 + 2) env (.call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil))) = _
    unfold evalSpec
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, hevL, hown]
    exact hbi

/-- Extracting each element from a successful `evalEach` evaluation. -/
theorem evalEach_inv {ev : Int → Option Val} : ∀ (n : Nat) (start : Int) (xs : List Val),
    evalEach ev n start = some xs → ∃ (hlen : xs.length = n), ∀ k : Nat, (hk : k < n) → ev (start + k) = some (xs.get ⟨k, by omega⟩)
  | 0, _, xs, h => by
    simp only [evalEach, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, start, xs, h => by
    simp only [evalEach] at h
    cases hv : ev start with
    | none => simp only [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      cases hr : evalEach ev n (start + 1) with
      | none => simp only [hr] at h; cases h
      | some rest =>
        simp only [hr, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hrest⟩ := evalEach_inv n (start + 1) rest hr
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => simpa using hv
        | succ k' =>
          have e : start + ((k' + 1 : Nat) : Int) = (start + 1) + (k' : Int) := by omega
          rw [e]
          exact hrest k' (by omega)

theorem eachOfStrided_eval_inv {defs : List Def} {env : List (String × Val)} {d : Def}
    {x : String} {b : SExpr} {hi eb : Nat} (mem : Nat → Byte) (base : Nat)
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbody : (eb = 1 ∧ d.body = .each b x (.num 0) (.num (hi : Int))) ∨
             d.body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    (hv : Value defs env d.body (.list ((List.range (hi * eb)).map fun j => Val.int (mem (base + j))))) :
    ∀ k : Nat, k < hi → Value defs ((x, .int k) :: env) b (.int (load mem (base + k * eb) eb)) := by
  obtain ⟨fuel, hfev⟩ := hv
  rcases hbody with ⟨rfl, hbd⟩ | hbd
  · rw [hbd, Nat.mul_one] at hfev
    cases fuel with
    | zero => simp [evalSpec] at hfev
    | succ f1 =>
      simp only [evalSpec] at hfev
      have hz : evalSpec defs f1 env (.num 0) = some (.int 0) := by
        cases f1 with | zero => simp [evalSpec] at hfev | succ _ => simp [evalSpec]
      have hn : evalSpec defs f1 env (.num (hi : Int)) = some (.int (hi : Int)) := by
        cases f1 with | zero => simp [evalSpec] at hfev | succ _ => simp [evalSpec]
      rw [hz, hn] at hfev
      simp only [Int.sub_zero, Int.toNat_natCast] at hfev
      cases hev : evalEach (fun i => evalSpec defs f1 ((x, .int i) :: env) b) hi 0 with
      | none => simp only [hev] at hfev; cases hfev
      | some xs =>
        simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at hfev
        obtain ⟨hxlen, hxget⟩ := evalEach_inv hi 0 xs hev
        intro k hk
        have hxk := hxget k hk
        rw [Int.zero_add] at hxk
        have hxval : xs.get ⟨k, by omega⟩ = Val.int (mem (base + k)) := by
          have hget_eq : xs[k]'(by omega) = ((List.range hi).map fun j => Val.int (mem (base + j)))[k]'(by simp [hk]) := by
            simp only [hfev]
          simpa [List.getElem_map, List.getElem_range] using hget_eq
        rw [hxval] at hxk
        simp only [Nat.mul_one, load, Nat.mul_zero, Nat.add_zero]
        exact ⟨f1, hxk⟩
  · rw [hbd] at hfev
    cases fuel with
    | zero => simp [evalSpec] at hfev
    | succ f1 =>
      have hlen_ne : ("le_bytes" == "len") = false := by decide
      have hown_le : own.contains "le_bytes" = true := by decide
      simp only [evalSpec, hlen_ne, Bool.false_eq_true, ↓reduceIte, evalList] at hfev
      cases f1 with
      | zero => simp [evalSpec] at hfev
      | succ f2 =>
        have hnum : evalSpec defs (f2 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) := rfl
        rw [hnum] at hfev
        cases heachv : evalSpec defs (f2 + 1) env (.each b x (.num 0) (.num (hi : Int))) with
        | none => simp [heachv] at hfev
        | some evlist =>
          rw [heachv] at hfev
          simp only [hown_le, ↓reduceIte] at hfev
          cases evlist with
          | list xs =>
            simp only [builtin] at hfev
            split at hfev
            · simp only [Int.toNat_natCast] at hfev
              cases ho : ofIntsLE eb xs with
              | none => simp only [ho, Option.map_none] at hfev; cases hfev
              | some bs =>
                simp only [ho, Option.map_some, Option.some.injEq, Val.list.injEq] at hfev
                obtain ⟨ns, hxs, hns_lt, hbs_len, hbs_get⟩ := ofIntsLE_spec eb ho
                have hns_len : ns.length = hi := by
                  have hbl : bs.length = hi * eb := by
                    have := congrArg List.length hfev; simpa using this
                  have heb_pos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> omega
                  exact Nat.eq_of_mul_eq_mul_right heb_pos (hbs_len.symm.trans hbl)
                simp only [evalSpec] at heachv
                have hz : evalSpec defs f2 env (.num 0) = some (.int 0) := by
                  cases f2 with | zero => simp [evalSpec] at heachv | succ _ => simp [evalSpec]
                have hn : evalSpec defs f2 env (.num (hi : Int)) = some (.int (hi : Int)) := by
                  cases f2 with | zero => simp [evalSpec] at heachv | succ _ => simp [evalSpec]
                rw [hz, hn] at heachv
                simp only [Int.sub_zero, Int.toNat_natCast] at heachv
                cases hev : evalEach (fun i => evalSpec defs f2 ((x, .int i) :: env) b) hi 0 with
                | none => simp only [hev] at heachv; cases heachv
                | some xs' =>
                  simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at heachv
                  subst xs'
                  obtain ⟨hxlen, hxget⟩ := evalEach_inv hi 0 xs hev
                  intro k hk
                  have hxk := hxget k hk
                  rw [Int.zero_add] at hxk
                  have hk_ns : k < ns.length := hns_len ▸ hk
                  have hx_eq : xs.get ⟨k, by omega⟩ = Val.int (ns[k]'hk_ns) := by
                    show xs[k]'(by omega) = _
                    simp only [hxs, List.getElem_map]
                  have hns_eq : ns[k]'hk_ns = load mem (base + k * eb) eb := by
                    symm
                    apply load_of_bytesLE eb (base + k * eb) (ns[k]'hk_ns) mem (hns_lt _ (List.getElem_mem hk_ns))
                    intro bb hbb
                    have hb1 := hbs_get k hk_ns bb hbb
                    have hidx_lt : k * eb + bb < hi * eb := by
                      have := Nat.mul_le_mul_right eb (Nat.succ_le_of_lt hk)
                      rw [Nat.succ_mul] at this; omega
                    rw [hfev, List.getElem?_eq_getElem (by simp [hidx_lt]), List.getElem_map, List.getElem_range] at hb1
                    injection hb1 with hb1; injection hb1 with hb1
                    have haddr : base + (k * eb + bb) = base + k * eb + bb := by omega
                    rw [← haddr]; exact Int.ofNat.inj hb1
                  rw [hx_eq, hns_eq] at hxk
                  exact ⟨f2, hxk⟩
            · cases hfev
          | _ => simp [builtin] at hfev

theorem each_length {defs : List Def} {env : List (String × Val)} {b : SExpr} {x : String} {hi fuel : Nat} {l : List Val}
    (h : evalSpec defs fuel env (.each b x (.num 0) (.num (hi : Int))) = some (.list l)) : l.length = hi := by
  cases fuel with
  | zero => simp [evalSpec] at h
  | succ f =>
    simp only [evalSpec] at h
    have hz : evalSpec defs f env (.num 0) = some (.int 0) := by cases f with | zero => simp [evalSpec] at h | succ _ => simp [evalSpec]
    have hn : evalSpec defs f env (.num (hi : Int)) = some (.int (hi : Int)) := by cases f with | zero => simp [evalSpec] at h | succ _ => simp [evalSpec]
    rw [hz, hn] at h
    simp only [Int.sub_zero, Int.toNat_natCast] at h
    cases hev : evalEach (fun i => evalSpec defs f ((x, .int i) :: env) b) hi 0 with
    | none => simp only [hev] at h; cases h
    | some xs =>
      simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at h
      rw [← h]; exact (evalEach_inv hi 0 xs hev).1

/-- A list made thing by thing has as many bytes as its definition says. -/
theorem eachOfStrided_length {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr} {hi eb : Nat}
    (hbody : (eb = 1 ∧ body = .each b x (.num 0) (.num (hi : Int))) ∨
             body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    {l : List Val} (hv : Value defs env body (.list l)) : l.length = hi * eb := by
  obtain ⟨fuel, h⟩ := hv
  rcases hbody with ⟨rfl, hb⟩ | hb
  · rw [hb] at h; rw [each_length h, Nat.mul_one]
  · rw [hb] at h
    cases fuel with
    | zero => simp [evalSpec] at h
    | succ f1 =>
      have hlen_ne : ("le_bytes" == "len") = false := by decide
      have hown_le : own.contains "le_bytes" = true := by decide
      simp only [evalSpec, hlen_ne, Bool.false_eq_true, ↓reduceIte, evalList] at h
      cases f1 with
      | zero => simp [evalSpec] at h
      | succ f2 =>
        have hnum : evalSpec defs (f2 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) := rfl
        rw [hnum] at h
        cases heach : evalSpec defs (f2 + 1) env (.each b x (.num 0) (.num (hi : Int))) with
        | none => simp [heach] at h
        | some v =>
          rw [heach] at h
          simp only [hown_le, ↓reduceIte] at h
          cases v with
          | list xs =>
            simp only [builtin] at h
            split at h
            · simp only [Int.toNat_natCast] at h
              cases ho : ofIntsLE eb xs with
              | none => simp only [ho, Option.map_none] at h; cases h
              | some bs =>
                simp only [ho, Option.map_some, Option.some.injEq, Val.list.injEq] at h
                obtain ⟨ns, hxs, _, hbs, _⟩ := ofIntsLE_spec eb ho
                have := each_length heach
                rw [hxs, List.length_map] at this
                rw [← h, hbs, this]
            · cases h
          | _ => simp [builtin] at h

/-- The bytes of a list of numbers, the lowest first. -/
def bytesOf (val : Nat → Nat) (eb : Nat) : Nat → Byte := fun k => ⟨val (k / eb) / 256 ^ (k % eb) % 256, Nat.mod_lt _ (by decide)⟩

theorem load_bytesOf {val : Nat → Nat} {eb : Nat} (pos : 0 < eb) (j : Nat) (small : val j < 256 ^ eb) : load (bytesOf val eb) (0 + j * eb) eb = val j := by
  rw [load_bytes (bytesOf val eb) eb _ (val j) fun k hk => ?_, Nat.mod_eq_of_lt small]
  show val ((0 + j * eb + k) / eb) / 256 ^ ((0 + j * eb + k) % eb) % 256 = _
  rw [Nat.zero_add, Nat.mul_comm j eb, Nat.mul_add_div pos, Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

variable {ctx : Ctx} {s0 : State}

theorem eachOfStrided_eb {f : String} {n : Nat} {words : Bool} {params : List String} {x : String} {b : SExpr} {hi eb : Nat}
    (h : eachOfStrided ctx f n words = some (params, x, b, hi, eb)) : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8 := by
  cases words with
  | false => exact (eachOfStrided_spec h).2.1
  | true => exact Or.inr (Or.inr (Or.inl (eachOfStrided_words h).1))

theorem eachOfStrided_pos {f : String} {n : Nat} {words : Bool} {params : List String} {x : String} {b : SExpr} {hi eb : Nat}
    (h : eachOfStrided ctx f n words = some (params, x, b, hi, eb)) : 0 < eb := by
  have := eachOfStrided_eb h; omega

/-- A list of which every element has a value has one itself: the bytes of those. -/
theorem made_whole {ρ : Nat → Int} {f : String} {args : List SVal} {params : List String} {x : String} {b : SExpr} {n eb : Nat}
    (he : eachOfStrided ctx f args.length false = some (params, x, b, n, eb)) (va : ∀ v ∈ args, v.valid ctx s0 ρ)
    (all : ∀ j, j < n → ∃ v, v < 256 ^ eb ∧ ElemAt ctx s0 ρ params x b args j v) :
    (SVal.mutCall (n * eb) f args).valid ctx s0 ρ ∧ ∀ bs, semv ctx s0 ρ (.mutCall (n * eb) f args) = .bytes bs →
      bs.length = n * eb ∧ ∀ j r v, j < n → r < eb → ElemAt ctx s0 ρ params x b args j v → bs[eb * j + r]? = some (v / 256 ^ r % 256) := by
  have pos := eachOfStrided_pos he
  obtain ⟨_, heb, d, hd, hp, hlen, hbody⟩ := eachOfStrided_spec he
  let val : Nat → Nat := fun j => if h : j < n then Classical.choose (all j h) else 0
  have hval : ∀ j, j < n → val j < 256 ^ eb ∧ ElemAt ctx s0 ρ params x b args j (val j) := fun j hj => by
    have := Classical.choose_spec (all j hj); simp only [val, dif_pos hj]; exact this
  have body := eachOfStrided_body_value (env := params.zip (args.map (semv ctx s0 ρ))) (d := d) (bytesOf val eb) 0 heb hbody fun j hj => by
    rw [load_bytesOf pos j (hval j hj).1]; exact (hval j hj).2
  rw [← hp] at body
  refine ⟨?_, fun bs hs => ?_⟩
  · simp only [SVal.valid, hd]
    refine ⟨SVal.validList_iff.mpr va, hlen, _, ?_, ?_, by rw [semvList_eq]; exact body⟩
    · rw [List.length_map, List.length_range]
    · intro c hc; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact (bytesOf val eb _).isLt
  · simp only [semv, semvList_eq, mutCallBytes_eq hd body] at hs
    have := Val.bytes_inj hs; subst this
    refine ⟨by rw [List.length_map, List.length_range], fun j r v hj hr hv => ?_⟩
    have lt : eb * j + r < n * eb := by
      have : eb * (j + 1) ≤ eb * n := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ, Nat.mul_comm eb n] at this; omega
    have same : val j = v := by have := Value.unique (hval j hj).2 hv; injection this with this; exact Int.ofNat.inj this
    rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, Nat.zero_add]
    show some (val ((eb * j + r) / eb) / 256 ^ ((eb * j + r) % eb) % 256) = _
    rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, same]

/-- The other way round: where the list has a value, each element has one, and the list's bytes are those of its elements. -/
theorem made_parts {ρ : Nat → Int} {f : String} {args : List SVal} {params : List String} {x : String} {b : SExpr} {n eb len : Nat}
    (he : eachOfStrided ctx f args.length false = some (params, x, b, n, eb)) (v : (SVal.mutCall len f args).valid ctx s0 ρ) :
    len = n * eb ∧ ∀ j, j < n → ∃ v, v < 256 ^ eb ∧ ElemAt ctx s0 ρ params x b args j v := by
  obtain ⟨_, heb, d, hd, hp, _, hbody⟩ := eachOfStrided_spec he
  simp only [SVal.valid, hd] at v
  obtain ⟨_, _, bs, hlen, small, body⟩ := v
  have hl : len = n * eb := by rw [← hlen, ← eachOfStrided_length hbody body, List.length_map]
  let mem : Nat → Byte := fun k => if h : k < bs.length then ⟨bs[k], small _ (List.getElem_mem h)⟩ else 0
  have same : Val.bytes bs = .list ((List.range (n * eb)).map fun j => Val.int (mem (0 + j))) := by
    unfold Val.bytes; congr 1
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range, hlen, hl]
    · intro k h1 h2
      have h1 : k < bs.length := by simpa using h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, Nat.zero_add]
      simp only [mem, dif_pos h1]
  rw [same, semvList_eq, hp] at body
  exact ⟨hl, fun j hj => ⟨_, load_lt_pow256 mem eb _, eachOfStrided_eval_inv mem 0 heb hbody body j hj⟩⟩

/-- The values that a piece says: they are values of the contract, and what the piece says of a byte is so of it by them. -/
theorem Piece.values_sound {facts : List Row} {p : Piece} {v : SVal} {st : Row} (m : (v, st) ∈ p.values facts) {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ)
    (good : p.good ctx s0 ρ) :
    p.says ≠ [] ∧ v.valid ctx s0 ρ ∧ (∀ {n t}, p.wf n t → v.bounded n ∧ bounded n st) ∧
      ∀ {T : List Node} {lo x : Int} {c : Nat}, (∀ y ∈ p.says, y.so ctx s0 ρ T lo x c) → (Says.value v st).so ctx s0 ρ T lo x c := by
  obtain ⟨y, my, hy⟩ := List.mem_filterMap.mp m
  cases y with
  | num _ | words _ => cases hy
  | value v' st' =>
    injection hy with hy; injection hy with h1 h2; subst h1 h2
    exact ⟨List.ne_nil_of_mem my, good _ my, fun w => w.says _ my, fun so => so _ my⟩
  | made len f args words st' =>
    cases words with
    | true => cases hy
    | false =>
    dsimp only at hy
    split at hy
    · next hc =>
      injection hy with hy; injection hy with h1 h2; subst h1 h2
      have c1 := atOnce_sound (Bool.and_eq_true .. ▸ hc).1 hf; have c2 := atOnce_sound (Bool.and_eq_true .. ▸ hc).2 hf
      rw [ev_sub] at c1 c2; rw [ev_add, ev_const] at c2
      obtain ⟨va, params, x, b, n, eb, he, rfl, elems⟩ := good _ my
      have pos := eachOfStrided_pos he
      have all : ∀ j, j < n → ∃ v, v < 256 ^ eb ∧ ElemAt ctx s0 ρ params x b args j v := fun j hj => elems j hj ⟨0, pos, by omega, by
        have : eb * (j + 1) ≤ eb * n := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ, Nat.mul_comm eb n] at this; omega⟩
      obtain ⟨valid, bytes⟩ := made_whole he va all
      refine ⟨List.ne_nil_of_mem my, valid, fun w => ⟨SVal.boundedList_iff.mpr (w.says _ my).1, (w.says _ my).2⟩, fun {T lo x c} so bs hs k hk c' hc' => ?_⟩
      obtain ⟨hlen, bytes⟩ := bytes bs hs
      have lt : k < n * eb := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hc').1
      have hj : k / eb < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt)
      have hr := Nat.mod_lt k pos
      have hd := Nat.div_add_mod k eb
      obtain ⟨v, _, hv⟩ := all _ hj
      have b1 := bytes _ _ v hj hr hv
      rw [hd, hc'] at b1; injection b1 with b1
      rw [b1]
      exact so _ my params _ b n eb he _ _ v hj hr (by rw [hd]; omega) hv
    · cases hy

/-- The lists that a piece says: each of its elements that has a byte in the piece has a value, and the bytes there are those of it. -/
theorem Piece.lists_sound {p : Piece} {len : Nat} {f : String} {args : List SVal} {words : Bool} {st : Row} (m : (len, f, args, words, st) ∈ p.lists) {ρ : Nat → Int}
    (good : p.good ctx s0 ρ) :
    p.says ≠ [] ∧ (∀ v ∈ args, v.valid ctx s0 ρ) ∧ (∀ {n t}, p.wf n t → (∀ v ∈ args, v.bounded n) ∧ bounded n st) ∧
      ∀ {params x b n eb}, eachOfStrided ctx f args.length words = some (params, x, b, n, eb) → ∀ j : Nat, j < n →
        (∃ r : Nat, r < eb ∧ ev ρ p.lo ≤ ev ρ st + (eb * j + r : Nat) ∧ ev ρ st + (eb * j + r : Nat) < ev ρ p.hi) →
        ∃ v : Nat, v < 256 ^ eb ∧ ElemAt ctx s0 ρ params x b args j v ∧
          ∀ {T : List Node} {lo z : Int} {c r : Nat}, r < eb → z = ev ρ st + (eb * j + r : Nat) → (∀ y ∈ p.says, y.so ctx s0 ρ T lo z c) → c = v / 256 ^ r % 256 := by
  obtain ⟨y, my, hy⟩ := List.mem_filterMap.mp m
  cases y with
  | num _ | words _ => cases hy
  | made len' f' args' words' st' =>
    injection hy with hy; injection hy with h1 hy; injection hy with h2 hy; injection hy with h3 hy; injection hy with h4 h5; subst h1 h2 h3 h4 h5
    obtain ⟨va, params', x', b', n', eb', he', _, elems⟩ := good _ my
    refine ⟨List.ne_nil_of_mem my, va, fun w => w.says _ my, fun {params x b n eb} he j hj hr => ?_⟩
    rw [he] at he'; injection he' with he'; injection he' with e1 he'; injection he' with e2 he'; injection he' with e3 he'; injection he' with e4 e5
    subst e1 e2 e3 e4 e5
    obtain ⟨v, small, hv⟩ := elems j hj hr
    exact ⟨v, small, hv, fun hr hz so => so _ my _ _ _ _ _ he j _ v hj hr hz hv⟩
  | value v' st' =>
    cases v' with
    | mutCall len' f' args' =>
      injection hy with hy; injection hy with h1 hy; injection hy with h2 hy; injection hy with h3 hy; injection hy with h4 h5; subst h1 h2 h3 h4 h5
      have valid := good _ my
      have valid' := valid
      simp only [Says.good, SVal.valid] at valid'
      have va := SVal.validList_iff.mp valid'.1
      refine ⟨List.ne_nil_of_mem my, va, fun w => ⟨SVal.boundedList_iff.mp (w.says _ my).1, (w.says _ my).2⟩, fun {params x b n eb} he j hj _ => ?_⟩
      obtain ⟨rfl, all⟩ := made_parts he valid
      obtain ⟨v, small, hv⟩ := all j hj
      obtain ⟨_, bytes⟩ := made_whole he va all
      refine ⟨v, small, hv, fun {T lo z c r} hr hz so => ?_⟩
      obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes (mv := .mutCall (n * eb) f' args') rfl valid
      exact so _ my bs hs _ (by rw [hz]; omega) _ ((bytes bs hs).2 j r v hj hr hv)
    | _ => cases hy

end Ode
