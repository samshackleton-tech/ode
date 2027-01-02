import SoundAccord1Args
import SoundObject
/-!
# A procedure that keeps the restated contract keeps the contract of Accord 1

`restates_kept`: where `restates` says yes, whoever keeps the one keeps the other.
-/
namespace Accord

open Ode (State Contract SExpr Def)
open Same

section
variable {p : Procedure} {defs : List Definition} {olds : List Def} {c : Contract} {names : List (String × Means)} {ms : List Arg}

/-- What a yes of `restates` has found. -/
structure Restated (p : Procedure) (defs : List Definition) (olds : List Def) (c : Contract) (names : List (String × Means)) (ms : List Arg) : Prop where
  passed : Passed p c c.arm64 names ms
  kinds : p.takes.all Kind.passed = true
  free : ∀ x ∈ c.args.map (·.1), x ≠ "result" ∧ c.result ≠ some x
  places : c.places = []
  args : c.customArgs = none
  ret : c.customRet = none
  keeps : c.customKeeps = none
  keepsVec : c.customKeepsVec = none
  bits : c.stackBits = none
  stack : ∃ n, p.stack.const = some n ∧ c.stack ≤ n
  asks : ∀ s ∈ c.asks, asked defs olds 64 (atCall p names) c s = true
  aligns : ∀ x a, (x, a) ∈ c.aligns → ∃ e, names.lookup x = some (.array e a)
  disjoint : ∀ x y g, (x, y, g) ∈ c.disjoint → g = 1 ∧ x ≠ y ∧ ∃ k w j u, names.lookup x = some (.array (.old k) w) ∧ names.lookup y = some (.array (.old j) u) ∧ (p.mayChange.contains k || p.mayChange.contains j) = true ∧ ∀ any, ¬ p.mayShare k j any
  shared : ∀ k j any, p.mayShare k j any → k ∈ p.mayChange → p.mayChange.contains j = false ∧
    ∃ x w y u, (x, y, any) ∈ c.shared ∧ names.lookup x = some (.array (.old k) w) ∧ names.lookup y = some (.array (.old j) u)
  reveals : ∀ shown, p.mayReveal = some shown → reveals defs olds 64 (atCall p names) c shown = true
  there : resultThere p c = true
  ensures : ∀ e ∈ p.ensures, follows p defs olds 64 c 8 (atReturn p names) (e.unchanged (changed p)) = true

theorem restated (h : restates p defs olds c = true) : ∃ names ms, Restated p defs olds c names ms := by
  unfold restates at h
  dsimp only at h
  split at h
  · cases h
  · rename_i names hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h18⟩, h15⟩, h16⟩, h17⟩ := h
    have array {x : String} {k : Nat} (h : (match names.lookup x with | some (.array (.old k) _) => some k | _ => none) = some k) : ∃ w, names.lookup x = some (.array (.old k) w) := by
      split at h
      · rename_i k w e; cases h; exact ⟨w, e⟩
      · cases h
    obtain ⟨there, hp⟩ := Option.isSome_iff_exists.mp h2
    have regs : c.argRegs = argRegs c.arm64 := by unfold Contract.argRegs argRegs; rw [h6]; cases c.arm64 <;> rfl
    obtain ⟨ms, rfl, kinds, given, all, hn, fits⟩ := sameArgs_args hs hp
    refine ⟨names, ms, ?_⟩
    exact {
      passed := ⟨hp, kinds, by rw [regs]; exact given, by rw [regs]; exact all, h3, hn, fun {k m} h => fits (m, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using h))⟩
      kinds := by simpa only [List.all_eq_true] using h1
      free := fun x hx => by
        obtain ⟨⟨y, K⟩, hm, rfl⟩ := List.mem_map.mp hx
        have := List.any_eq_false.mp h4 _ hm
        simpa using this
      places := h5, args := h6, ret := h7, keeps := h8, keepsVec := h9, bits := h10
      stack := by obtain ⟨n, hn, h⟩ := any_some h11; exact ⟨n, hn, by simpa using h⟩
      asks := h12
      aligns := fun x a hm => by
        have := h13 _ hm
        dsimp only at this
        split at this
        · rename_i e w hx; cases eq_of_beq this; exact ⟨e, hx⟩
        · cases this
      disjoint := fun x y g hm => by
        have := h14 _ hm
        simp only [beq_iff_eq, bne_iff_ne, ne_eq] at this
        obtain ⟨⟨hg, hne⟩, h⟩ := this
        refine ⟨hg, hne, ?_⟩
        split at h
        · rename_i a b ha hb
          obtain ⟨w, ha⟩ := array ha
          obtain ⟨u, hb⟩ := array hb
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact ⟨a, w, b, u, ha, hb, h.1, fun _ m => m.elim (fun m => by have := List.any_eq_false.mp h.2 _ m; simp at this) fun m => by have := List.any_eq_false.mp h.2 _ m; simp at this⟩
        · cases h
      shared := fun k j any m ch => by
        have one : ∀ {k' j'}, (k', j', any) ∈ p.shared → (k' = k ∧ j' = j ∨ k' = j ∧ j' = k) →
            p.mayChange.contains j = false ∧ ∃ x w y u, (x, y, any) ∈ c.shared ∧ names.lookup x = some (.array (.old k) w) ∧ names.lookup y = some (.array (.old j) u) := fun {k' j'} m e => by
          obtain ⟨⟨x, y, any'⟩, hxy, h⟩ := List.any_eq_true.mp (h18 _ m)
          dsimp only at h
          have ea := (Bool.and_eq_true_iff.mp h).1
          replace h := (Bool.and_eq_true_iff.mp h).2
          cases beq_iff_eq.mp ea
          split at h
          · rename_i a b ha hb
            obtain ⟨w, ha⟩ := array ha
            obtain ⟨u, hb⟩ := array hb
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
            obtain ⟨⟨h1, h2⟩, h3⟩ := h
            have ch : p.mayChange.contains k = true := by simpa using ch
            have : a = k ∧ b = j := by
              rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · rw [ch] at h2; cases h2
              · rw [ch] at h2; cases h2
              · exact ⟨rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := this
            exact ⟨h2, x, w, y, u, hxy, ha, hb⟩
          · cases h
        rcases m with m | m
        · exact one m (Or.inl ⟨rfl, rfl⟩)
        · exact one m (Or.inr ⟨rfl, rfl⟩)
      reveals := fun shown hs => by rw [hs] at h15; exact h15
      there := h16, ensures := h17 }

/-! ## The calling convention -/

theorem Restated.argRegs (T : Restated p defs olds c names ms) : c.argRegs = argRegs c.arm64 := by
  unfold Contract.argRegs Accord.argRegs; rw [T.args]; cases c.arm64 <;> rfl
theorem Restated.retReg (T : Restated p defs olds c names ms) : c.retReg = retReg := by unfold Contract.retReg; rw [T.ret]; rfl
theorem slot_eq : c.slot = slot c.arm64 := rfl
theorem backTo_eq (s : State) : c.backTo s = caller c.arm64 s := rfl
theorem Restated.stackAt (T : Restated p defs olds c names ms) (s : State) : c.stackAt s = c.stack := by unfold Contract.stackAt; rw [T.bits]; rfl

theorem Restated.kept (T : Restated p defs olds c names ms) {r : Nat} (h : r ∈ kept c.arm64) : r ∈ c.keeps := by
  have zero : r ≠ 0 := by intro e; subst e; revert h; cases c.arm64 <;> decide
  have raw : r ∈ (if c.arm64 then Ode.calleeSavedArm else Ode.calleeSavedX86) := by
    unfold Accord.kept at h; cases ha : c.arm64 <;> rw [ha] at h <;> exact h
  unfold Contract.keeps
  rw [T.keeps, T.retReg]
  dsimp only
  split
  · exact List.mem_filter.mpr ⟨raw, by simpa [Accord.retReg] using zero⟩
  · exact raw

theorem Restated.keptVec (T : Restated p defs olds c names ms) {r : Nat} (h : r ∈ keptVec c.arm64) : r ∈ c.keepsVec := by
  unfold Contract.keepsVec
  rw [T.keepsVec]
  unfold Accord.keptVec at h
  cases ha : c.arm64 <;> rw [ha] at h
  · simp at h
  · exact h

/-! ## Memory -/

/-- Each array that the restated contract gives the function is that of a parameter: it may be changed there where it may be changed here, and it is the same one in memory. -/
theorem Restated.run (T : Restated p defs olds c names ms) {a : Ode.Run} (h : a ∈ c.runs) :
    ∃ (k : Nat) (m : Arg) (n : Option Nat) (el : Kind), ms[k]? = some m ∧ m.name = a.name ∧ (∃ K, ((m.name, K), a.base) ∈ m.given) ∧ a.mode = use p k ∧
      m.place.1 = .list n el ∧ counted p k el = true ∧ (∀ s, p.array c.arm64 s k = some (s.reg a.base, a.len.val s)) ∧
      ∀ s mem, valueAt s mem m.place = some (.list (((numbers mem (s.reg a.base) (a.len.val s / el.bytes) el.bytes).map el.read).map .int)) ∧ a.len.val s / el.bytes * el.bytes = a.len.val s := by
  have P := T.passed
  obtain ⟨x, r, md, l⟩ := a
  obtain ⟨e, hm, hl⟩ := Ode.mem_runsIn h
  obtain ⟨k, m, hk, he⟩ := P.of_zip hm
  dsimp only at he hl ⊢
  have fits := P.fits hk
  cases m with
  | slice x' len md' el r' rl =>
    simp only [Arg.given, List.mem_cons, Prod.mk.injEq, Ode.Kind.array.injEq, List.not_mem_nil, or_false, reduceCtorEq, and_false, false_and] at he
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
    have hr : c.regOf len = some rl := Ode.regOfIn_of_mem P.once (P.zipped hk (e := ((len, .number), rl)) (by simp [Arg.given]))
    cases hl.symm.trans (Ode.len_given hr)
    refine ⟨k, _, none, el, hk, rfl, ⟨_, List.mem_cons_self⟩, fits.2, rfl, fits.1, fun s => ?_, fun s mem => ?_⟩
    · rw [P.array s hk]; simp [span, Arg.place, Ode.RegionLen.val]
    · have q : s.reg rl * el.bytes / el.bytes = s.reg rl := Nat.mul_div_cancel _ (counted_bytes fits.1)
      exact ⟨by rw [valueAt_slice, Ode.RegionLen.val, q], by rw [Ode.RegionLen.val, q]⟩
  | fixed x' md' n el r' =>
    simp only [Arg.given, List.mem_cons, Prod.mk.injEq, Ode.Kind.array.injEq, List.not_mem_nil, or_false] at he
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
    cases hl
    have q : n * el.bytes / el.bytes = n := Nat.mul_div_cancel _ (counted_bytes fits.1)
    refine ⟨k, _, some n, el, hk, rfl, ⟨_, List.mem_cons_self⟩, fits.2.2, rfl, fits.1, fun s => ?_, fun s mem => ⟨?_, by rw [Ode.RegionLen.val, q]⟩⟩
    · rw [P.array s hk]; simp [span, Arg.place, Ode.RegionLen.val]
    · rw [valueAt_fixed, Ode.RegionLen.val, q]
  | _ => simp [Arg.given] at he

/-- An array that may change, and another that may have bytes in common with it: they may there too. -/
theorem Restated.mayShare (T : Restated p defs olds c names ms) {k j : Nat} {any : Bool} (may : p.mayShare k j any) (ch : k ∈ p.mayChange) {mk mj : Arg} (hk : ms[k]? = some mk) (hj : ms[j]? = some mj)
    {r : Nat} (at_ : ∃ K, ((mj.name, K), r) ∈ mj.given) : c.mayShare mk.name r any = true := by
  have P := T.passed
  obtain ⟨_, x, w, y, u, hm, hx, hy⟩ := T.shared k j any may ch
  obtain ⟨_, _, hk', rfl, e, _⟩ := P.named hx
  cases e; cases hk.symm.trans hk'
  obtain ⟨_, _, hj', rfl, e, _⟩ := P.named hy
  cases e; cases hj.symm.trans hj'
  obtain ⟨K, at_⟩ := at_
  have : c.regOf mj.name = some r := Ode.regOfIn_of_mem P.once (P.zipped hj at_)
  exact List.any_eq_true.mpr ⟨_, hm, by simp [this]⟩

/-- The restated contract lets the function read and write only what the contract of Accord 1 does. -/
theorem Restated.perm (T : Restated p defs olds c names ms) {s : State} {n : Nat} (le : c.stack ≤ n) :
    (∀ a, (c.perm s).read a = true → p.mayRead c.arm64 n s a) ∧ ∀ a, (c.perm s).write a = true → p.mayWrite c.arm64 n s a := by
  have frame : ∀ {a}, c.inFrame s a = true → inStack n s a := fun {a} h => by
    simp only [Contract.inFrame, T.stackAt, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold inStack; omega
  constructor
  · intro a h
    simp only [Contract.perm, Contract.inInout, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with ((h | h) | ⟨⟨r, l⟩, hm, h⟩) | ⟨⟨x, r, m⟩, hm, h⟩
    · exact .inl (frame h)
    · exact .inr (.inl h)
    · obtain ⟨_, hm⟩ := Ode.mem_regionsOf.mp hm
      obtain ⟨k, _, _, _, _, _, _, _, _, _, arr, _⟩ := T.run hm
      exact .inr (.inr ⟨k, _, _, arr s, by simpa using h⟩)
    · obtain ⟨k, _, _, _, _, _, _, _, _, _, arr, _⟩ := T.run (Ode.mem_inoutsOf.mp hm)
      exact .inr (.inr ⟨k, _, _, arr s, by simpa using h⟩)
  · intro a h
    simp only [Contract.perm, Contract.inOut, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨⟨x, r, m⟩, hm, h⟩
    · exact .inl (frame h)
    · obtain ⟨_, ne, hm⟩ := Ode.mem_outsOf.mp hm
      obtain ⟨k, _, _, _, _, _, _, ch, _, _, arr, _⟩ := T.run hm
      exact .inr ⟨k, use_write (fun e => ne (ch.trans e)), _, _, arr s, by simpa using h⟩

/-! ## What the caller owes -/

/-- The values that are passed. -/
theorem Passed.before {arm : Bool} (P : Passed p c arm names ms) {s : State} {E : Env} (h : p.before arm s = some E) :
    ∃ vs, (ms.map Arg.place).mapM (valueAt s s.mem) = some vs ∧ E = { params := vs, old := vs, names := p.names } := by
  unfold Procedure.before at h
  rw [P.there] at h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨vs, hv, rfl⟩ := h
  exact ⟨vs, hv, rfl⟩

/-- An array is in memory, and no byte of it on the stack or in the address to return to. -/
theorem Called.lies {arm : Bool} {entry : Nat} {code : Nat → Prop} {s : State} {E : Env} {n : Nat} (C : p.Called defs arm entry code s E n) {k : Nat} {l : Option Nat} {el : Kind} {b m st : Nat}
    (ht : p.takes[k]? = some (Kind.list l el)) (h : p.array arm s k = some (b, m)) (le : st ≤ n) :
    b + m ≤ 2 ^ 64 ∧ b % el.bytes = 0 ∧ Ode.Apart b m (s.reg Ode.RSP - st) (st + slot arm) := by
  obtain ⟨h1, _, h2, h3⟩ := C.arrays k l el b m ht h
  have := C.stack.1
  exact ⟨h1, h2, by unfold Ode.Apart; omega⟩

/-- What compares two numbers of which that is so can be asserted. -/
theorem comparison_makes {olds : List Def} {env : List (String × Ode.Val)} {s a b : SExpr} {o : Op} {n m : Int} (h : comparison s = some (o, a, b)) (ha : Ode.Value olds env a (.int n)) (hb : Ode.Value olds env b (.int m))
    (e : o.apply (.int n) (.int m) = some (.bool true)) : Ode.Asserts olds env s := by
  obtain ⟨o', x, y, rfl, c⟩ := comparison_cases h
  clear h
  rcases c with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq, Val.int.injEq, ne_eq] at e <;>
    simp only [Ode.Asserts, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨n, m, ha, hb, by simpa [Ode.binop] using e⟩
  · exact ⟨n, m, ha, hb, by simpa [Ode.binop] using e⟩
  · exact ⟨m, n, hb, ha, by simpa [Ode.binop] using e⟩
  · exact ⟨m, n, hb, ha, by simpa [Ode.binop] using e⟩
  · subst e; exact ⟨_, ha, hb⟩
  · exact ⟨n, m, ha, hb, by simpa [Ode.binop] using e⟩

theorem Has.or_true_inv {E : Env} {a b : Expr} (h : Has defs E (.op .or a b) (.bool true)) : Has defs E a (.bool true) ∨ Has defs E b (.bool true) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  unfold either at hn
  split at hn
  · exact .inl ⟨n, by assumption⟩
  · exact .inr ⟨n, by assumption⟩
  · cases hn
  · cases hn

/-- One of the cases of a test is there, and what it says is true. -/
theorem cases_of {E : Env} : ∀ {e : Expr} {yes : Bool}, Has defs E e (.bool yes) → ∃ A ∈ e.cases yes, ∀ g ∈ A, Has defs E g (.bool true) := by
  have both {l m : List (List Expr)} (ha : ∃ A ∈ l, ∀ g ∈ A, Has defs E g (.bool true)) (hb : ∃ A ∈ m, ∀ g ∈ A, Has defs E g (.bool true)) : ∃ A ∈ joined l m, ∀ g ∈ A, Has defs E g (.bool true) := by
    obtain ⟨A, ma, ha⟩ := ha; obtain ⟨B, mb, hb⟩ := hb
    exact ⟨A ++ B, mem_joined ma mb, fun g m => (List.mem_append.mp m).elim (ha g) (hb g)⟩
  have one {l m : List (List Expr)} (h : (∃ A ∈ l, ∀ g ∈ A, Has defs E g (.bool true)) ∨ ∃ A ∈ m, ∀ g ∈ A, Has defs E g (.bool true)) : ∃ A ∈ l ++ m, ∀ g ∈ A, Has defs E g (.bool true) := by
    rcases h with ⟨A, m, h⟩ | ⟨A, m, h⟩
    · exact ⟨A, List.mem_append.mpr (.inl m), h⟩
    · exact ⟨A, List.mem_append.mpr (.inr m), h⟩
  intro e yes
  fun_induction Expr.cases yes e with
  | case1 yes a ih => intro h; obtain ⟨b, e, h'⟩ := h.not_inv; cases e; exact ih (by simpa using h')
  | case2 a b iha ihb => intro h; obtain ⟨h1, h2⟩ := h.and_inv; exact both (iha h1) (ihb h2)
  | case3 yes a b hy iha ihb => intro h; cases Bool.eq_false_iff.mpr hy; exact one (h.and_false_inv.imp iha ihb)
  | case4 a b iha ihb => intro h; exact one (h.or_true_inv.imp iha ihb)
  | case5 yes a b hy iha ihb => intro h; cases Bool.eq_false_iff.mpr hy; obtain ⟨h1, h2⟩ := h.or_inv; exact both (iha h1) (ihb h2)
  | case6 yes c a b ic1 iha ic2 ihb =>
    intro h
    obtain ⟨t, hc, h⟩ := h.ite_inv
    cases t
    · exact one (.inr (both (ic2 hc) (ihb (by simpa using h))))
    · exact one (.inl (both (ic1 hc) (iha (by simpa using h))))
  | case7 yes e => intro h; exact ⟨_, List.mem_singleton.mpr rfl, known_right h⟩

/-- What is owed there is so, where this is true. (`hasValue` knows no definition, so it is so whatever `all` the definitions are.) -/
theorem owes_right {arm : Bool} (P : Passed p c arm names ms) {K : Known} {E : Env} {s : State} (rel : Related K defs E (c.env s)) {fuel : Nat} {off : Expr → SExpr → Option Int} (O : Shift defs E olds (c.env s) off)
    {e : Expr} (g : Has defs E e (.bool true)) {t : SExpr} (h : owes fuel off K c e t = true) {all : List Def} : Ode.Asserts all (c.env s) t := by
  unfold owes at h
  replace h := Bool.or_eq_true_iff.mp h
  rcases h with h | h
  · -- a comparison
    split at h
    · rename_i o x y o' a b hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, ha⟩, hb⟩, h⟩ := h
      obtain ⟨n, _, hn⟩ := P.hasValue s ha; obtain ⟨m, _, hm⟩ := P.hasValue s hb
      have back (plain : o ≠ .and ∧ o ≠ .or) : o.apply (.int n) (.int m) = some (.bool true) := by
        obtain ⟨u, v, hu, hv, e⟩ := g.op_inv plain.1 plain.2
        obtain ⟨_, _, d, e1, e2, hn', hm'⟩ := level_right rel O h (hn _) (hm _)
        cases e1; cases e2
        cases hu.unique hn'; cases hv.unique hm'
        have e := apply_less (c := -d) e
        rwa [show n - d - -d = n by omega, show m - d - -d = m by omega] at e
      have plain_ {s' : SExpr} (hs : comparison s' = some (o, a, b)) : Ode.Asserts all (c.env s) s' := by
        refine comparison_makes hs (hn _) (hm _) (back ?_)
        obtain ⟨_, _, _, _, c⟩ := comparison_cases hs
        rcases c with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
      unfold compares at hs
      split at hs
      · split at hs
        · rename_i c
          cases hs
          simp only [Bool.and_eq_true, beq_iff_eq] at c
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := c
          have ne : n ≠ m := by simpa [Op.apply] using back (by decide)
          have less {n m : Int} {a b : SExpr} (hn : Ode.Value all (c.env s) a (.int n)) (hm : Ode.Value all (c.env s) b (.int m)) (lt : n < m) : Ode.Asserts all (c.env s) (.bin "<" a b) := comparison_makes (o := .lt) (by simp [comparison]) hn hm (by simpa [Op.apply] using lt)
          simp only [Ode.Asserts, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
          rcases Int.lt_or_gt_of_ne ne with lt | lt
          · exact .inl (by simpa [Ode.Asserts] using less (hn _) (hm _) lt)
          · exact .inr (by simpa [Ode.Asserts] using less (hm _) (hn _) lt)
        · exact plain_ hs
      · exact plain_ hs
    · cases h
  · -- a flag
    split at h
    · rename_i o a n
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, n0⟩, h⟩ := h
      obtain ⟨m, _, hm⟩ := P.hasValue s ha
      have makes {k : Int} (e : m = k) (may : told.may o true k n = true) : Ode.Asserts all (c.env s) (.bin o a (.num n)) := by
        subst e
        unfold told.may at may
        split at may
        · rename_i r hr
          cases eq_of_beq may
          have no : (o == "&&") = false ∧ (o == "||") = false := by
            refine ⟨Bool.eq_false_iff.mpr fun e => ?_, Bool.eq_false_iff.mpr fun e => ?_⟩ <;> cases eq_of_beq e <;> simp [Ode.binop] at hr
          refine asserts_make no.1 no.2 ?_
          by_cases eq : o = "=="
          · subst eq
            have : m = n := by simpa [Ode.binop] using hr
            subst this; exact .inl ⟨rfl, _, hm _, Ode.Value.num n0⟩
          · exact .inr ⟨by simpa using eq, _, _, hm _, Ode.Value.num n0, hr⟩
        · cases may
      replace h := Bool.or_eq_true_iff.mp h
      rcases h with h | h
      · obtain ⟨hf, may⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨⟨b, has, only⟩, _⟩ := isFlag_right (olds := olds) rel hf
        cases g.unique has
        exact makes (by simpa using only _ (hm _)) may
      · split at h
        · obtain ⟨hf, may⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨⟨b, has, only⟩, _⟩ := isFlag_right (olds := olds) rel hf
          obtain ⟨b', e, g⟩ := g.not_inv
          cases g.unique has
          cases b <;> cases e
          exact makes (by simpa using only _ (hm _)) may
        · cases h
    · cases h

theorem owed_right {arm : Bool} (P : Passed p c arm names ms) {K : Known} {E : Env} {s : State} (rel : Related K defs E (c.env s)) {fuel : Nat} {off : Expr → SExpr → Option Int} (O : Shift defs E olds (c.env s) off)
    {A : List Expr} (g : ∀ e ∈ A, Has defs E e (.bool true)) {all : List Def} : ∀ {t : SExpr}, owed fuel off K c A t = true → Ode.Asserts all (c.env s) t := by
  intro t
  induction t with
  | bin o a b iha ihb =>
    intro h
    simp only [owed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨⟨rfl, h1⟩, h2⟩) | ⟨rfl, h⟩
    · obtain ⟨e, he, h⟩ := List.any_eq_true.mp h; exact owes_right P rel O (g e he) h
    · simpa [Ode.Asserts] using And.intro (iha h1) (ihb h2)
    · simpa [Ode.Asserts] using h.imp iha ihb
  | _ => intro h; simp [owed] at h

/-- **Whoever sees to what the contract of Accord 1 asks, sees to what the restated contract asks.** -/
theorem Restated.pre (T : Restated p defs olds c names ms) {world : List Ode.Program} {q : Ode.Program} (fits : q.fits) {s : State} {E : Env} {n : Nat}
    (C : p.Called defs c.arm64 q.base (Ode.InCode world) s E n) : c.stack ≤ n ∧ c.pre q s ∧ c.clear world s := by
  have P := T.passed
  obtain ⟨n', hn, le⟩ := T.stack
  have le : c.stack ≤ n := by
    have := C.budget.unique (Expr.const_has hn); cases this; exact le
  have hst := C.stack
  refine ⟨le, ⟨C.here, C.registers, by rw [T.stackAt]; omega, by rw [slot_eq]; exact hst.2.1, fits, fun r l h => ?_, fun x r m h => ?_, ?_, ?_, fun x al h pos r hr => ?_,
    fun x y g h _ bx lx by_ ly hx hy i hi j hj => ?_, fun e he => ?_⟩, fun a ha => ?_⟩
  · -- what it is given to read
    obtain ⟨_, h⟩ := Ode.mem_regionsOf.mp h
    obtain ⟨k, m, n', w, hk, _, _, _, kd, _, arr, _⟩ := T.run h
    obtain ⟨h1, _, h3⟩ := Called.lies C ((P.kind hk).trans (congrArg some kd)) (arr s) le
    exact ⟨h1, by rw [T.stackAt]; exact h3⟩
  · -- and to write
    obtain ⟨_, no, h⟩ := Ode.mem_outsOf.mp h
    obtain ⟨k, mk, n', w, hk, name, _, ch, kd, _, arr, _⟩ := T.run h
    have ch := use_write (fun e => no (ch.trans e))
    obtain ⟨h1, _, h3⟩ := Called.lies C ((P.kind hk).trans (congrArg some kd)) (arr s) le
    refine ⟨h1, by rw [T.stackAt]; exact h3, fun r' l h' => ?_⟩
    obtain ⟨_, h'⟩ := Ode.mem_regionsOf.mp h'
    obtain ⟨j, mj, _, _, hj, _, at_, un, _, _, arr', _⟩ := T.run h'
    have un := use_read un.symm
    have ne : j ≠ k := fun e => by subst e; have : p.mayChange.contains j = true := by simpa using ch
                                   rw [un] at this; cases this
    by_cases common : ∃ a, (s.reg r ≤ a ∧ a < s.reg r + m.val s) ∧ s.reg r' ≤ a ∧ a < s.reg r' + l.val s
    · -- they have a byte in common, so they may overlap, or are the same array
      obtain ⟨a, h1, h2⟩ := common
      have there : ∀ {any}, p.mayShare k j any → c.mayShare x r' any = true := fun may => by have := T.mayShare may ch hk hj at_; rwa [name] at this
      rcases C.apart k ch j ne a ⟨_, _, arr s, h1⟩ ⟨_, _, arr' s, h2⟩ with may | ⟨may, one⟩
      · exact Or.inr (Or.inl (there may))
      · rw [arr s, arr' s] at one
        injection one with one; injection one with e1 e2
        exact Or.inr (Or.inr ⟨there may, e1, e2⟩)
    · exact Or.inl (Ode.apart_of_bytes fun a h1 h2 h => common ⟨a, ⟨h1, h2⟩, h⟩)
  · refine Ode.outs_pairwise P.once fun a ha b hb ne => ?_
    obtain ⟨x, r, m⟩ := a; obtain ⟨y, r', m'⟩ := b
    obtain ⟨_, no, ha⟩ := Ode.mem_outsOf.mp ha
    obtain ⟨_, no', hb⟩ := Ode.mem_outsOf.mp hb
    obtain ⟨k, _, _, _, hk, nx, _, ch, _, _, arr, _⟩ := T.run ha
    obtain ⟨j, _, _, _, hj, ny, _, ch', _, _, arr', _⟩ := T.run hb
    have ch := use_write (fun e => no (ch.trans e)); have ch' := use_write (fun e => no' (ch'.trans e))
    have other : j ≠ k := fun e => by subst e; rw [hk] at hj; cases hj; exact ne (nx.symm.trans ny)
    exact Ode.apart_of_bytes fun a h1 h2 h => by
      have := (C.apart k ch j other a ⟨_, _, arr s, h1, h2⟩ ⟨_, _, arr' s, h⟩).elim (fun may => (T.shared k j _ may ch).1) fun may => (T.shared k j _ may.1 ch).1
      rw [show p.mayChange.contains j = true by simpa using ch'] at this; cases this
  · have := hst.2.2
    unfold slot at this
    cases ha : c.arm64 <;> rw [ha] at this <;> simp at this ⊢ <;> omega
  · -- alignment
    obtain ⟨e, hx⟩ := T.aligns x al h
    obtain ⟨k, m, hm, rfl, _, l, _, kd, rfl, _⟩ := P.named hx
    have at_ {r' : Nat} {K : Ode.Kind} (he : ((m.name, K), r') ∈ m.given) : r = r' := by
      have := Ode.regOfIn_of_mem P.once (P.zipped hm he)
      exact Option.some.inj (hr.symm.trans this)
    cases m with
    | slice _ _ _ _ _ _ | fixed _ _ _ _ _ =>
      cases kd
      cases at_ List.mem_cons_self
      exact (C.arrays k _ _ _ _ (P.kind hm) (by rw [P.array s hm]; rfl)).2.2.1
    | _ => cases kd
  · -- arrays that have to be apart
    obtain ⟨rfl, ne, kx, wx, ky, wy, namedx, namedy, one, never⟩ := T.disjoint x y g h
    have arr : ∀ {z : String} {bz lz : Nat}, c.bufSpan s z = some (bz, lz) → ∃ (k : Nat) (m : Arg), ms[k]? = some m ∧ m.name = z ∧ p.array c.arm64 s k = some (bz, lz) := fun {z bz lz} hz => by
      obtain ⟨a, hm, rfl, rfl, rfl⟩ := Ode.Contract.bufSpan_run hz
      obtain ⟨k, m, _, _, hk, name, _, _, _, _, arr, _⟩ := T.run hm
      exact ⟨k, m, hk, name, arr s⟩
    have index : ∀ {z : String} {k j w : Nat} {m : Arg}, ms[k]? = some m → m.name = z → names.lookup z = some (.array (.old j) w) → j = k := fun {z k j w m} hk hn hj => by
      obtain ⟨j', m', hm', hn', e, _⟩ := P.named hj
      cases e
      obtain ⟨K, r, h⟩ := m.name_given
      obtain ⟨K', r', h'⟩ := m'.name_given
      exact P.one hm' hk h' (by rw [hn', ← hn]; exact h)
    obtain ⟨k, m, hk, nx, ax⟩ := arr hx
    obtain ⟨k', m', hk', ny, ay⟩ := arr hy
    have other : k ≠ k' := fun e => by subst e; cases hk.symm.trans hk'; exact ne (nx.symm.trans ny)
    rw [Nat.div_one, Nat.div_one]
    intro e
    have inx : p.holds c.arm64 s k (bx + i) := ⟨_, _, ax, by omega, by omega⟩
    have iny : p.holds c.arm64 s k' (bx + i) := ⟨_, _, ay, by omega, by omega⟩
    cases index hk nx namedx; cases index hk' ny namedy
    rcases Bool.or_eq_true_iff.mp one with ch | ch
    · exact (C.apart _ (by simpa using ch) _ (Ne.symm other) _ inx iny).elim (never _) fun may => never _ may.1
    · exact (C.apart _ (by simpa using ch) _ other _ iny inx).elim (fun may => never _ may.symm) fun may => never _ may.1.symm
  · -- what it asks of the numbers
    obtain ⟨vs, was, env⟩ := P.before C.values
    have rel : Related (atCall p names) defs _ (c.env s) := P.atCall (r := none) C.registers was (fun _ h => h) (by rw [← env]; exact C.requires)
    have h := T.asks e he
    unfold asked at h
    replace h := Bool.or_eq_true_iff.mp h
    rcases h with h | h
    · -- a flag is 0 or 1
      split at h
      · rename_i o o' x m n
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hf⟩ := h
        split at hf
        · rename_i f hx
          obtain ⟨v, there, n, rfl, le, _⟩ := rel.names hx
          have val : Ode.Value c.defs (c.env s) (.bin "%" (.name x) (.num 256)) (.int ((n : Int) % 256)) :=
            Ode.Value.bin (Ode.Value.name there) (Ode.Value.num (by decide)) (by simp [Ode.binop])
          exact ⟨_, 1, val, Ode.Value.num (by decide), by simp [Ode.binop]; omega⟩
        · cases hf
      · -- an array has at most 2^63 - 1 bytes
        rename_i o x n
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · rename_i k d hx
          split at h
          · rename_i el hk
            have most : ((2 ^ 63 : Nat) : Int) ≤ n * el.bytes := of_decide_eq_true h
            obtain ⟨j, a, ha, hm⟩ := P.name hx
            cases a <;> simp only [Arg.means, List.mem_cons, Prod.mk.injEq, Means.value.injEq, Expr.len.injEq, Expr.old.injEq, reduceCtorEq, and_false, List.not_mem_nil, or_false, false_or] at hm
            · rename_i y l md el r rl
              obtain ⟨rfl, rfl, _⟩ := hm
              cases hk.symm.trans (P.kind ha)
              have less := (C.arrays k _ _ _ _ (P.kind ha) (by rw [P.array s ha]; rfl)).2.1
              have look : (c.env s).lookup x = some (.int (s.reg rl)) := Ode.envIn_lookup (k := .number) P.once (P.zipped ha (by simp [Arg.given])) rfl
              have less : (s.reg rl : Int) * (el.bytes : Int) < n * (el.bytes : Int) := Int.lt_of_lt_of_le (by exact_mod_cast less) most
              have less := Int.lt_of_mul_lt_mul_right less (Int.natCast_nonneg _)
              exact ⟨_, n, Ode.Value.name look, Ode.Value.num (Int.le_trans (Int.natCast_nonneg _) (Int.le_of_lt less)), by simpa [Ode.binop] using less⟩
            · split at hm <;> simp at hm
          · cases h
        · cases h
      · cases h
    · -- what the contract requires
      obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
      obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨A, mA, hA⟩ := cases_of (rel.given hg).2
      exact owed_right (off := offset defs olds 64 (atCall p names)) P rel (offset_right rel 64) hA (List.all_eq_true.mp h A mA)
  · -- no instruction is where the function may write
    obtain ⟨no, back⟩ := C.code a ha
    have w := (T.perm (s := s) le).2 a
    have : (c.perm s).write a = false := by
      cases h : (c.perm s).write a with | false => rfl | true => exact absurd (w h) no
    simp only [Contract.perm, Bool.or_eq_false_iff] at this
    exact ⟨this.1, this.2, back⟩

/-! ## The return -/

/-- The function has returned to its caller, and memory that it may not write is as it was. -/
theorem Restated.returned (T : Restated p defs olds c names ms) {s s' : State} {n : Nat} (le : c.stack ≤ n) (post : c.post olds s s') : p.Returned c.arm64 n s s' := by
  obtain ⟨h1, h2, h3, h4, _, _, _, h8, _, _⟩ := post
  refine ⟨h1, h2, fun r hr => h3 r (T.kept hr), fun r hr lane _ => by rw [h8 r (T.keptVec hr)], fun a ha => ?_⟩
  have : (c.perm s).write a = false := by
    cases h : (c.perm s).write a with | false => rfl | true => exact absurd ((T.perm le).2 a h) ha
  simp only [Contract.perm, Bool.or_eq_false_iff] at this
  exact h4 a this.1 this.2

theorem numbers_same {mem mem' : Nat → Ode.Byte} {b n w : Nat} (h : ∀ a, b ≤ a → a < b + n * w → mem a = mem' a) : numbers mem b n w = numbers mem' b n w := by
  apply List.map_congr_left
  intro i hi
  have : i < n := List.mem_range.mp hi
  have le : i * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w this
  exact Ode.load_same _ _ _ _ fun x h1 h2 => h x (by omega) (by omega)

/-- A parameter that may not be changed is at the return what it was. -/
theorem Restated.asItWas (T : Restated p defs olds c names ms) {world : List Ode.Program} {entry : Nat} {s s' : State} {E : Env} {n : Nat} (C : p.Called defs c.arm64 entry (Ode.InCode world) s E n)
    (R : p.Returned c.arm64 n s s') {k : Nat} {m : Arg} (hk : ms[k]? = some m) (un : (changed p).contains k = false) : valueAt s s'.mem m.place = valueAt s s.mem m.place := by
  have P := T.passed
  have un : k ∉ changed p := fun h => by rw [List.contains_iff_mem.mpr h] at un; cases un
  have un1 : k ∉ p.mayChange := fun h => un (List.mem_append_left _ h)
  have un2 : ∀ j any, ¬ p.mayShare j k any := fun j _ h => un (List.mem_append_right _ (h.elim (fun h => List.mem_flatMap.mpr ⟨_, h, by simp⟩) fun h => List.mem_flatMap.mpr ⟨_, h, by simp⟩))
  -- no byte of it is where the function may write
  have mem {b l : Nat} (arr : p.array c.arm64 s k = some (b, l)) {n' : Option Nat} {el : Kind} (kd : m.place.1 = .list n' el) : ∀ a, b ≤ a → a < b + l → s'.mem a = s.mem a := fun a h1 h2 => by
    refine R.2.2.2.2 a fun h => ?_
    rcases h with h | ⟨j, hj, h⟩
    · obtain ⟨_, _, h3⟩ := Called.lies C ((P.kind hk).trans (congrArg some kd)) arr (Nat.le_refl n)
      unfold inStack at h; unfold Ode.Apart at h3; have := C.stack.1; omega
    · exact (C.apart j hj k (fun e => un1 (e ▸ hj)) a h ⟨_, _, arr, h1, h2⟩).elim (un2 j _) fun may => un2 j _ may.1
  cases m with
  | slice x l md el r rl =>
    rw [valueAt_slice, valueAt_slice, numbers_same fun a h1 h2 => mem (by rw [P.array s hk]; rfl) rfl a h1 h2]
  | fixed x md n' w r => rw [valueAt_fixed, valueAt_fixed, numbers_same fun a h1 h2 => mem (by rw [P.array s hk]; rfl) rfl a h1 h2]
  | _ => rfl

/-! ## The promises -/

/-- The names of what is promised: of what was passed, and of the result. -/
theorem Restated.look (T : Restated p defs olds c names ms) (s s' : State) {x : String} (h : x ∈ c.args.map (·.1)) {v : Ode.Val} (there : (c.env s).lookup x = some v) :
    (c.postEnv s s').lookup x = some v ∧ (c.envAfter s s').lookup x = some v := by
  obtain ⟨h1, h2⟩ := T.free x h
  have n1 : (x == "result") = false := by simpa using h1
  have pl : c.atPlaces s s' = [] := by unfold Contract.atPlaces; rw [T.places]; rfl
  constructor
  · unfold Contract.postEnv Contract.withResult
    rw [pl, List.nil_append]
    have base : (if c.givesNumber then ("result", Ode.Val.int (s'.reg c.retReg)) :: c.env s else c.env s).lookup x = some v := by
      split
      · simp only [List.lookup_cons, n1]; exact there
      · exact there
    dsimp only
    split
    · rename_i name hn
      have n2 : (x == name) = false := by simpa using fun e : x = name => h2 (by rw [hn, e])
      split
      · exact base
      · simp only [List.lookup_cons, n2]; exact base
    · exact base
  · unfold Contract.envAfter
    split
    · rename_i name hn
      have n2 : (x == name) = false := by simpa using fun e : x = name => h2 (by rw [hn, e])
      simp only [List.lookup_cons, n2]; exact there
    · exact there

/-- The number in the register of the result has each name that `resultNames` gives it. -/
theorem result_look {s s' : State} {x : String} {m : Means} {k : Option Kind} (h : (resultNames c k).lookup x = some m) : (c.postEnv s s').lookup x = some (.int (s'.reg c.retReg)) := by
  have named : c.result = some x ∨ c.result = none ∧ c.returns.isSome = true ∧ x = "result" := by
    have key {y : String} (hy : c.result.or (if c.returns.isSome then some "result" else none) = some y) (e : x = y) : c.result = some x ∨ c.result = none ∧ c.returns.isSome = true ∧ x = "result" := by
      cases hr : c.result with
      | some z => rw [hr] at hy; cases hy; exact .inl (by rw [e])
      | none =>
        rw [hr] at hy
        simp only [Option.none_or] at hy
        split at hy <;> cases hy
        exact .inr ⟨rfl, by assumption, e⟩
    have := lookup_mem h
    unfold resultNames at this
    split at this
    · rename_i hy; cases List.mem_singleton.mp this; exact key hy rfl
    · rename_i hy; cases List.mem_singleton.mp this; exact key hy rfl
    · rename_i hy; cases List.mem_singleton.mp this; exact key hy rfl
    · cases this
  clear h
  unfold Contract.postEnv Contract.withResult
  rcases named with h | ⟨h, hr, rfl⟩
  · have g : c.givesNumber = true := by simp [Contract.givesNumber, h]
    simp only [h, g, ite_true]
    split
    · rename_i e; simp [List.lookup_cons, e]
    · simp
  · have g : c.givesNumber = true := by simp [Contract.givesNumber, hr]
    simp only [h, g, ite_true]
    simp

/-- What is promised of the lowest 32 bits of `up` more than the result. -/
theorem below_right {s s' : State} {up n : Nat} (post : c.post olds s s') (h : resultThere.below p c up n = true) : (s'.reg c.retReg + up) % 2 ^ 64 % 2 ^ 32 < n := by
  have back : s'.reg c.retReg < 2 ^ 64 := post.2.2.2.2.2.1 _
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  have h' := post.2.2.2.2.2.2.2.2.2 f hf
  have look {x : String} (h : resultThere.isResult p c x = true) : (c.postEnv s s').lookup x = some (.int (s'.reg c.retReg)) := by
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h; exact result_look hm
  split at h
  · rename_i o o' e m k
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, he⟩ := h
    obtain ⟨u, v, hu, hv, lt⟩ : ∃ u v : Int, Ode.Value olds (c.postEnv s s') (.bin "%" e (.num word32)) (.int u) ∧ Ode.Value olds (c.postEnv s s') (.num n) (.int v) ∧ u < v := by
      simpa [Ode.Asserts, Ode.binop] using h'
    cases (Is.num hv).1
    obtain ⟨y, z, hy, hz, e1⟩ := Is.bin hu
    cases (Is.num hz).1
    split at he
    · obtain ⟨rfl, hx⟩ := by simpa using he
      cases (Is.name hy).symm.trans (look hx)
      obtain ⟨_, e1⟩ := binop_mod e1
      cases e1
      unfold word32 at lt; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨rfl, rfl⟩, hx⟩ := he
      obtain ⟨y', z', hy', hz', e2⟩ := Is.bin hy
      cases (Is.num hz').1
      cases (Is.name hy').symm.trans (look hx)
      cases binop_wrap e2
      obtain ⟨_, e1⟩ := binop_mod e1
      cases e1
      unfold word32 at lt; omega
    · cases he
  · cases h

/-- A number of 32 bits that is one of fewer, with a sign. -/
theorem signed_fits {w n : Nat} (h0 : 0 < w) (h4 : w < 4) (h : (n + 256 ^ w / 2) % 2 ^ 64 % 2 ^ 32 < 256 ^ w) : (Kind.signed w).has (.int (signedOf 4 (n % 256 ^ 4))) = true := by
  have : w = 1 ∨ w = 2 ∨ w = 3 := by omega
  unfold Kind.has signedOf
  rcases this with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at h ⊢ <;> split <;> simp <;> omega

/-- Where the restated contract is kept there is a result, and its names stand for it. -/
theorem Restated.result (T : Restated p defs olds c names ms) {s s' : State} (post : c.post olds s s') : ∃ r, p.returned s' = some r ∧ (∀ {κ}, p.returns = some κ → ∃ v, r = some v ∧ κ.has v = true) ∧
    (∀ {w : Nat}, p.returns = some (Kind.unsigned w) → r = some (.int (s'.reg c.retReg % 256 ^ max w 4 : Nat))) ∧
    (∀ {w : Nat}, p.returns = some (Kind.signed w) → r = some (.int (signedOf (max w 4) (s'.reg c.retReg % 256 ^ max w 4)))) ∧
    (p.returns = some Kind.bool → s'.reg c.retReg % 2 ^ 32 ≤ 1 ∧ r = some (.bool (decide (s'.reg c.retReg % 2 ^ 32 = 1)))) := by
  have h := T.there
  unfold resultThere at h
  unfold Procedure.returned
  rw [← T.retReg]
  generalize hn : s'.reg c.retReg = n
  have below {up m : Nat} (h : resultThere.below p c up m = true) : (n + up) % 2 ^ 64 % 2 ^ 32 < m := hn ▸ below_right post h
  have back : n < 2 ^ 64 := hn ▸ post.2.2.2.2.2.1 _
  split at h
  · rename_i e; rw [e]; exact ⟨_, rfl, by simp, by simp, by simp, by simp⟩
  · rename_i w e; rw [e]
    have has : (Kind.unsigned w).has (.int (n % 256 ^ max w 4 : Nat)) = true := by
      have lt : n % 256 ^ max w 4 < 256 ^ w := by
        rcases Nat.lt_or_ge w 4 with l | g
        · rw [Nat.max_eq_right (Nat.le_of_lt l)]
          have := below (by simpa [Nat.not_le.mpr l] using h)
          have e4 : 256 ^ 4 = 2 ^ 32 := by decide
          rw [e4]; omega
        · rw [Nat.max_eq_left g]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      have lt := Int.ofNat_lt.mpr lt
      rw [Int.natCast_pow] at lt
      exact unsigned_has (Int.natCast_nonneg _) lt
    refine ⟨some (.int (n % 256 ^ max w 4 : Nat)), by simp only [Kind.ofResult, Kind.ofRegister, Option.filter_some, has, ite_true, Option.map_some], fun h => by cases h; exact ⟨_, rfl, has⟩, fun h => by cases h; rfl, by simp, by simp⟩
  · rename_i w e; rw [e]
    have has : (Kind.signed w).has (.int (signedOf (max w 4) (n % 256 ^ max w 4))) = true := by
      rcases Nat.lt_or_ge w 4 with l | g
      · rw [Nat.max_eq_right (Nat.le_of_lt l)]
        have h : 0 < w ∧ resultThere.below p c (256 ^ w / 2) (256 ^ w) = true := by simpa [Nat.not_le.mpr l] using h
        exact signed_fits h.1 l (below h.2)
      · rw [Nat.max_eq_left g]; exact signed_has (Nat.lt_of_lt_of_le (by decide) g) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    refine ⟨some (.int (signedOf (max w 4) (n % 256 ^ max w 4))), by simp only [Kind.ofResult, Kind.ofRegister, Option.filter_some, has, ite_true, Option.map_some], fun h => by cases h; exact ⟨_, rfl, has⟩, by simp, fun h => by cases h; rfl, by simp⟩
  · rename_i e; rw [e]
    have low : n % 2 ^ 32 ≤ 1 := by have := below h; omega
    refine ⟨some (.bool (decide (n % 2 ^ 32 = 1))), ?_, fun h => by cases h; exact ⟨_, rfl, by unfold Kind.has; rfl⟩, by simp, by simp, fun _ => ⟨low, rfl⟩⟩
    have : n % 2 ^ 32 = 0 ∨ n % 2 ^ 32 = 1 := by omega
    rcases this with e | e <;> simp only [Kind.ofResult, e] <;> rfl
  · cases h

/-- What a clause says that the result is, it is where that has the value of the result. -/
theorem given_right {E : Env} {v : Val} (hr : Has defs E .result v) : ∀ {e y : Expr}, follows.given e = some y → Has defs E y v → Has defs E e (.bool true) := by
  intro e
  induction e with
  | op o a b _ _ =>
    intro y h hy
    cases o <;> simp only [follows.given, reduceCtorEq] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact hr.op hy (by simp [Op.apply])
    · split at h
      · rename_i e; cases h; rw [eq_of_beq e]; exact hy.op hr (by simp [Op.apply])
      · cases h
  | ite t a b _ iha ihb =>
    intro y h hy
    simp only [follows.given] at h
    split at h
    · rename_i x z hx hz
      cases h
      obtain ⟨tv, ht, hy⟩ := hy.ite_inv
      cases tv
      · exact ht.ite (by simpa using ihb hz (by simpa using hy))
      · exact ht.ite (by simpa using iha hx (by simpa using hy))
    · cases h
  | _ => intro y h; simp [follows.given] at h

/-- What is in a list that is made one by one. -/
theorem Has.each_inv {E : Env} {l body : Expr} {xs ys : List Val} (hl : Has defs E l (.list xs)) (h : Has defs E (.through .list l body) (.list ys)) :
    Each (fun x y => Has defs { E with vars := E.vars ++ [x] } body y) xs ys := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i l' hl'
    cases hl.unique ⟨n, hl'⟩
    clear hl hl'
    simp only [Through.apply, List.mapM_map] at hn
    obtain ⟨zs, hz, e⟩ := Option.map_eq_some_iff.mp hn
    cases e
    clear hn
    induction xs generalizing ys with
    | nil => cases hz; exact .nil
    | cons x xs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
      obtain ⟨y, hy, ys, hys, e⟩ := hz
      cases e
      exact .cons ⟨n, hy⟩ (ih hys)
  · cases hn

theorem Each.get {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Each R as bs → ∀ {i : Nat} {a : α}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h t, i, a, hi => by
    cases i with
    | zero => cases hi; exact ⟨_, rfl, h⟩
    | succ i => exact t.get (by simpa using hi)

/-! ### What is known in a part of a promise -/

/-- `K` is so of the setting `E`, which is that of the promises, `E1`, but for its variables. An array has the name there that the argument has. -/
structure Inside (defs : List Definition) (c : Contract) (names : List (String × Means)) (s : State) (E1 : Env) (K : Known) (E : Env) : Prop where
  known : ∀ env : List (String × Ode.Val), (∀ x v, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v) → Related K defs E env
  alike : Alike 0 E1 E
  arrays : ∀ {x e w}, K.names.lookup x = some (.array e w) → names.lookup x = some (.array e w)
  self : K.self = none

section
variable {s : State} {E1 E : Env} {K : Known}

theorem Inside.when (I : Inside defs c names s E1 K E) {t : Expr} {b : Bool} (h : Has defs E t (.bool b)) : Inside defs c names s E1 (K.and (t.known b)) E :=
  ⟨fun env look => (I.known env look).and fun g m _ => known_right h g m, I.alike, I.arrays, I.self⟩

theorem Inside.closed (I : Inside defs c names s E1 K E) : Inside defs c names s E1 K.closed { E with vars := [] } :=
  ⟨fun env look => (I.known env look).closed, ⟨I.alike.params, I.alike.old, I.alike.result, I.alike.names, fun k h => by omega⟩, fun {x e w} h => (by
    have h : (K.names.map fun (x, m) => (x, if m.fixed 0 then m else .other)).lookup x = some (.array e w) := h
    rw [lookup_map (f := fun m : Means => if m.fixed 0 then m else .other)] at h
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.mp h
    split at e
    · exact I.arrays (e ▸ hm)
    · cases e), I.self⟩

/-- With one variable more, which is a number of `lo ..< hi`. -/
theorem Inside.opened (I : Inside defs c names s E1 K E) {lo hi : Expr} {a b j : Int} (flo : lo.fixed K.vars = true) (fhi : hi.fixed K.vars = true) (fx : K.names.all (·.2.fixed K.vars) = true)
    (ha : Has defs E lo (.int a)) (hb : Has defs E hi (.int b)) (h1 : a ≤ j) (h2 : j < b) : Inside defs c names s E1 (K.opened lo hi) { E with vars := E.vars ++ [.int j] } := by
  refine ⟨fun env look => ?_, ⟨I.alike.params, I.alike.old, I.alike.result, I.alike.names, fun k h => by omega⟩, I.arrays, I.self⟩
  have R := I.known env look
  have A := Alike.more E (.int j)
  rw [R.vars] at A
  have var : Has defs { E with vars := E.vars ++ [.int j] } (.var K.vars) (.int j) := Has.var (by rw [← R.vars]; simp)
  refine (R.var (.int j) (ns := K.names) (env' := env) fun {y m} h => ?_).and fun e m _ => ?_
  · obtain ⟨u, hu, st⟩ := R.names h; exact ⟨u, hu, A.stands (List.all_eq_true.mp fx _ (lookup_mem h)) st⟩
  · rcases List.mem_cons.mp m with rfl | m
    · exact (A.to flo _ ha).op var (by simpa [Op.apply] using h1)
    · rw [List.mem_singleton.mp m]; exact var.op (A.to fhi _ hb) (by simpa [Op.apply] using h2)

end

/-- **Every promise of the contract of Accord 1 holds**, where those of the restated contract do. -/
theorem Restated.ensured (T : Restated p defs olds c names ms) {world : List Ode.Program} {entry : Nat} {s s' : State} {E : Env} {n : Nat}
    (C : p.Called defs c.arm64 entry (Ode.InCode world) s E n) (post : c.post olds s s') (R : p.Returned c.arm64 n s s') : p.Ensured defs c.arm64 s s' := by
  have P := T.passed
  obtain ⟨vs, was, env⟩ := P.before C.values
  obtain ⟨vs', is⟩ := mapM_some (f := valueAt s s'.mem) (l := ms.map Arg.place) fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact valueAt_isSome (mapM_all was _ (List.mem_map_of_mem hm))
  have back : s'.reg c.retReg < 256 ^ 8 := post.2.2.2.2.2.1 _
  obtain ⟨res, hres, kinds, number, signed, truth⟩ := T.result post
  have val (k : Nat) : vs'[k]? = (ms[k]?).bind (fun m => valueAt s s'.mem m.place) ∧ vs[k]? = (ms[k]?).bind fun m => valueAt s s.mem m.place := by
    rw [mapM_get is, mapM_get was, List.getElem?_map]; cases ms[k]? <;> exact ⟨rfl, rfl⟩
  refine ⟨{ params := vs', old := vs, result := res, names := p.names }, by unfold Procedure.after; rw [P.there]; simp [is, was, hres], fun e he => ?_⟩
  have un : ({ params := vs', old := vs, result := res, names := p.names } : Env).Kept (changed p) := by
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · show vs'[k]? = vs[k]?
      rw [(val k).1, (val k).2]
      cases hm : ms[k]? with | none => rfl | some m => simp only [Option.bind_some]; exact T.asItWas C R hm hk
    · show (vs'[k]?).bind size = (vs[k]?).bind size
      rw [(val k).1, (val k).2]
      cases ms[k]? with
      | none => rfl
      | some m => cases m <;> simp [valueAt_slice, valueAt_fixed, size, numbers] <;> rfl
  refine (unchanged_has un).mp ?_
  have h := T.ensures e he
  generalize e.unchanged (changed p) = e at h
  let E1 : Env := Env.unchanged (changed p) { params := vs', old := vs, result := res, names := p.names }
  have req := C.requires
  rw [env] at req
  have start : Inside defs c names s E1 (atReturn p names) E1 :=
    ⟨fun env look => P.atReturn C.registers was is (fun {x v} => look x v) kinds req, ⟨rfl, rfl, rfl, rfl, fun k h => by omega⟩, fun h => h, rfl⟩
  -- with the names of the result
  have withResult {K : Known} {E : Env} (I : Inside defs c names s E1 K E) : Related { K with names := resultNames c p.returns ++ K.names } defs E (c.postEnv s s') := by
    have base := I.known (c.postEnv s s') fun x v hx hv => (T.look s s' hx hv).1
    have result {v : Val} (h : res = some v) : Has defs E .result v := Has.result (I.alike.result.trans h)
    refine base.rename fun {x m} h => ?_
    rw [List.lookup_append] at h
    cases hr : (resultNames c p.returns).lookup x with
    | none => rw [hr] at h; exact base.names h
    | some m' =>
      rw [hr] at h; cases h
      refine ⟨_, result_look hr, ?_⟩
      have mem := lookup_mem hr
      unfold resultNames at mem
      split at mem
      · rename_i w _ hk _
        cases List.mem_singleton.mp mem
        have has := result (number hk)
        by_cases w8 : w = 8
        · subst w8; rw [show max 8 4 = 8 from rfl, Nat.mod_eq_of_lt back] at has; exact ⟨_, rfl, by rw [Int.sub_zero]; exact has⟩
        · rw [ite_eq_right (by simpa using w8)]; exact ⟨_, rfl, has⟩
      · rename_i hk _
        cases List.mem_singleton.mp mem
        exact ⟨_, rfl, result (signed hk)⟩
      · rename_i hk _
        cases List.mem_singleton.mp mem
        have low := (truth hk).1
        have same : s'.reg c.retReg % 256 = s'.reg c.retReg % 2 ^ 32 := by omega
        exact ⟨_, rfl, by omega, by rw [same]; exact result (truth hk).2⟩
      · cases mem
  -- an array that an `ensures` speaks of is that of a parameter: what it holds
  have array {K : Known} {E : Env} (I : Inside defs c names s E1 K E) {x : String} {k w r : Nat} {m : Ode.RegionLen} (hrun : K.names.lookup x = some (.array (.old k) w)) (hout : (x, r, m) ∈ c.outs) :
      0 < w ∧ Has defs E (.param k) (.list ((numbers s'.mem (s.reg r) (m.val s / w) w).map fun (n : Nat) => .int n)) ∧
        ∀ {n u : Nat}, p.takes[k]? = some (.list (some n) (.unsigned u)) → u = w ∧ 0 < n ∧ m.val s / w = n := by
    obtain ⟨_, ne, hout⟩ := Ode.mem_outsOf.mp hout
    obtain ⟨j, mj, _, _, hj, nj, ⟨_, gj⟩, ch, kj, cj, arr, now⟩ := T.run hout
    obtain ⟨_, rfl⟩ := counted_unsigned cj (by rw [← ch]; exact ne)
    have w0 := counted_bytes cj
    obtain ⟨_, m', hm', hn', e, l, _, kd, rfl, _⟩ := P.named (I.arrays hrun)
    cases e
    obtain ⟨_, r', hg⟩ := m'.name_given
    have same : j = k := P.one hj hm' gj (by rw [nj, ← hn']; exact hg)
    subst same
    cases hj.symm.trans hm'
    cases kj.symm.trans kd
    dsimp only at arr now
    refine ⟨w0, Has.param ?_, fun {n u} ht => ?_⟩
    · rw [I.alike.params]; show vs'[j]? = _; rw [(val j).1, hj]; exact (now s s'.mem).1.trans (by rw [List.map_map]; rfl)
    · have kd := Option.some.inj ((P.kind hj).symm.trans ht)
      have at_ := (arr s).symm.trans (P.array s hj)
      cases mj with
      | fixed _ _ n1 w1 r1 =>
        cases kd; cases kj
        have at_ : some (s.reg r, m.val s) = some (s.reg r1, _ * _) := at_
        injection at_ with at_; injection at_ with _ size
        exact ⟨rfl, (P.fits hj).2.1, by rw [size]; exact Nat.mul_div_cancel _ w0⟩
      | _ => cases kd
  have after {x : String} {v : Ode.Val} (hx : x ∈ c.args.map (·.1)) (hv : (c.env s).lookup x = some v) : (c.envAfter s s').lookup x = some v := (T.look s s' hx hv).2
  -- an array that may change, as one value
  have written {K : Known} {E : Env} (I : Inside defs c names s E1 K E) {x y : Expr} (h : follows.written p defs olds 64 c K x y = true) : ∃ u, Has defs E x u ∧ Has defs E y u := by
    unfold follows.written at h
    split at h
    · split at h
      · rename_i k _ n w ht
        obtain ⟨en, hen, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hrun, hlo⟩, _⟩, hb⟩ := h
        obtain ⟨r, m, a, b, l, hout, vlo, _, value, _, _, _, there⟩ := post.2.2.2.2.2.2.1 en hen
        rw [hlo] at vlo; cases (Is.num vlo).1
        obtain ⟨w0, has, fixed⟩ := array I hrun hout
        obtain ⟨_, n0, e⟩ := fixed ht
        obtain ⟨ds, hds, dlen, stands⟩ := bytes_right I.self hb (I.known (c.envAfter s s') fun _ _ => after) n0 w0 value
        have loaded : numbers s'.mem (s.reg r) n w = ds := by
          refine List.ext_getElem (by simp [numbers, dlen]) fun i h1 h2 => ?_
          simp only [numbers, List.getElem_map, List.getElem_range]
          exact stands.load (fun k h => by have := there k h; simpa using this) i h2
        rw [e, loaded] at has
        exact ⟨_, has, hds⟩
      · cases h
    · cases h
  -- and one element of it
  have placed {K : Known} {E : Env} (I : Inside defs c names s E1 K E) {x y : Expr} (h : follows.element p defs olds 64 c K x y = true) : ∃ u, Has defs E x u ∧ Has defs E y u := by
    unfold follows.element at h
    split at h
    · split at h
      · rename_i k t _ _ w ht
        obtain ⟨en, hen, h⟩ := List.any_eq_true.mp h
        obtain ⟨hrun, h⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨⟨v, b, lo, hi⟩, hth, h⟩ := any_some h
        obtain ⟨inside, h⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨r, m, a, _, l, hout, vlo, _, value, a0, len, top, there⟩ := post.2.2.2.2.2.2.1 en hen
        obtain ⟨w0, has, _⟩ := array I (eq_of_beq hrun) hout
        have R := I.known (c.envAfter s s') fun _ _ => after
        obtain ⟨L, H, L0, hL, hH, all⟩ := things_right hth vlo a0 value there
        obtain ⟨j, hj, h1, h2⟩ := between_right R inside hL hH
        obtain ⟨i, rfl⟩ : ∃ i : Nat, j = i := ⟨j.toNat, by omega⟩
        obtain ⟨room, is⟩ := all i h1 h2
        have R' : Related { K with names := (v, .value t 0) :: K.names } defs E ((v, .int (i : Int)) :: c.envAfter s s') :=
          R.name (v := .int (i : Int)) (by simp) ⟨_, rfl, by rw [Int.sub_zero]; exact hj⟩ fun y u ne h => by simp only [List.lookup_cons, ne]; exact h
        obtain ⟨n, e, hy⟩ := givesWord_right (K := { K with names := (v, .value t 0) :: K.names }) I.self R' h is
        cases e
        have lt : i < m.val s / w := show i + 1 ≤ _ from (Nat.le_div_iff_mul_le w0).mpr (by omega)
        exact ⟨_, has.index hj (by simp [element, numbers, lt]), hy⟩
      · cases h
    · cases h
  have main : ∀ (depth : Nat) {K : Known} {E : Env} {e : Expr}, Inside defs c names s E1 K E → follows p defs olds 64 c depth K e = true → True' defs E e := by
    intro depth
    induction depth with
    | zero => intro K E e _ h; simp [follows] at h
    | succ depth ih =>
      intro K E e I h
      have R := I.known (c.env s) fun _ _ _ h => h
      have settled {t : Expr} (h : (sure 64 K t == some .truth) = true) : ∃ b, Has defs E t (.bool b) := sure_right R (eq_of_beq h)
      have numbered {t : Expr} (h : (sure 64 K t == some .number) = true) : ∃ n : Int, Has defs E t (.int n) := sure_right R (eq_of_beq h)
      -- an array stays as long as it was
      have long {a : Expr} : To defs E E (length a) (.len a) := by
        intro v h
        cases a with
        | param k =>
          obtain ⟨n, hn⟩ := h
          have K1 : E.Kept (changed p) := by unfold Env.Kept; rw [I.alike.params, I.alike.old]; exact un
          exact ⟨n, by rw [← K1.len]; exact hn⟩
        | _ => exact h
      have every {a b body : Expr} (e : To defs E E a b) (h : True' defs E (.through .all (.op .range (.num 0) a) body)) : True' defs E (.through .all (.op .range (.num 0) b) body) := by
        obtain ⟨l, hl, all⟩ := h.all_inv
        exact Has.all (To.op (fun _ h => h) e _ hl) all
      have equal {x y : Expr} (h : follows.equal p defs olds 64 c (follows p defs olds 64 c depth) K x y = true) : ∃ u, Has defs E x u ∧ Has defs E y u := by
        unfold follows.equal at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · exact written I h
          · exact placed I h
        · split at h
          · -- an `if`, by its two sides
            rename_i t a b _
            obtain ⟨tv, ht, h⟩ := (ih I h).ite_inv
            have side {z : Expr} (h : True' defs E (.op .eq x z)) (hz : ∀ {u}, Has defs E z u → Has defs E (.ite t a b) u) : ∃ u, Has defs E x u ∧ Has defs E (.ite t a b) u := by
              obtain ⟨u, v, hu, hv, e⟩ := h.op_inv (by decide) (by decide)
              have same : u = v := by simpa [Op.apply] using e
              subst same
              exact ⟨u, hu, hz hv⟩
            cases tv
            · exact side (z := b) h fun h => ht.ite h
            · exact side (z := a) h fun h => ht.ite h
          · -- a list that is made one by one
            rename_i lo hi body _
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨isx, rfl⟩, h1⟩, h2⟩ := h
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp isx
            obtain ⟨xs, hx, _⟩ := R.array hn
            obtain ⟨u, v, hu, hv, e⟩ := (ih I h1).op_inv (by decide) (by decide)
            cases hx.len.unique (long _ hu)
            have same : Val.int (xs.map Val.int).length = v := by simpa [Op.apply] using e
            subst same
            obtain ⟨l, hl, all⟩ := (ih I h2).all_inv
            have range := (Has.num 0).op hv (o := .range) rfl
            cases hl.unique range
            refine ⟨_, hx, Has.each range (Each.of_get (by simp) fun i h1 h2 => ?_)⟩
            obtain ⟨u, v, hu, hv, e⟩ := (all _ (List.getElem_mem h1)).op_inv (by decide) (by decide)
            have same : u = v := by simpa [Op.apply] using e
            subst same
            obtain ⟨l', k, hl', hk, el⟩ := hu.index_inv
            have A := (Alike.none E (E.vars ++ [((List.range (((xs.map Val.int).length : Int) - 0).toNat).map fun (k : Nat) => Val.int (0 + k))[i]])).back.to (array_closed isx) _ hl'
            cases hx.unique A
            have hk := hk.var_inv
            rw [← R.vars] at hk
            have hk : Val.int (0 + (i : Int)) = k := by simpa using hk
            subst hk
            have el : (xs.map Val.int)[i]? = some u := by simpa [element] using el
            rw [List.getElem?_eq_getElem h2] at el
            cases el
            exact hv
          · -- two arrays
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨isx, isy⟩, h1⟩, h2⟩ := h
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp isx
            obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp isy
            have h1 := To.op (o := .eq) long long _ (ih I h1)
            have h2 := every long (ih I h2)
            have both : Has defs E (.op .eq x y) (.bool true) := arrays_right R hn hm (by dsimp only; split; exact h2; exact h1.and_ fun _ => h2)
            obtain ⟨u, v, hu, hv, e⟩ := both.op_inv (by decide) (by decide)
            have same : u = v := by simpa [Op.apply] using e
            subst same
            exact ⟨u, hu, hv⟩
      unfold follows at h
      dsimp only at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · exact promised_right (withResult I) h post.2.2.2.2.2.2.2.2.2
          · -- the number that is returned
            obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨k, hk, same⟩ := any_some hk
            cases Kind.same_eq same
            obtain ⟨y, hy, h⟩ := any_some h
            obtain ⟨g, hg, h⟩ := any_some h
            have has := Has.result (defs := defs) (E := E) (I.alike.result.trans (number hk))
            rw [show max 8 4 = 8 from rfl, Nat.mod_eq_of_lt back] at has
            obtain ⟨_, e1, hn⟩ := gives_right R h (post.2.2.2.2.1 g hg)
            cases e1
            exact given_right has hy hn
        · exact (R.given (List.contains_iff_mem.mp h)).2
      · split at h
        · cases h; exact Has.truth _
        · -- an `if`, by its two sides
          rename_i t a b _
          rcases Bool.or_eq_true_iff.mp h with h | h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨tv, ht, ha⟩ := (ih I h.1.2).ite_inv
            obtain ⟨tv', ht', hb⟩ := (ih I h.2).ite_inv
            cases ht.unique ht'
            cases tv
            · exact ht.ite (by simpa using hb)
            · exact ht.ite (by simpa using ha)
          · simp only [Bool.and_eq_true] at h
            obtain ⟨tv, ht⟩ := settled h.1.1
            cases tv
            · exact ht.ite (show Has defs E b _ from ih (I.when ht) h.2)
            · exact ht.ite (show Has defs E a _ from ih (I.when ht) h.1.2)
        · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          exact (ih I h1).and_ fun _ => ih I h2
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨v, hv⟩ := settled ha
            cases v
            · exact .or_true (.inr (ih (I.when hv) hb))
            · exact .or_true (.inl hv)
          · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨v, hv⟩ := settled ha
            cases v
            · exact .or_true (.inl (ih (I.when hv) hb))
            · exact .or_true (.inr hv)
        · obtain ⟨x, hx, h⟩ := any_some h
          exact Has.here (by rw [R.here]; exact hx) (ih I.closed h)
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · obtain ⟨u, h1, h2⟩ := equal h; exact h1.op h2 (by simp [Op.apply])
            · obtain ⟨u, h1, h2⟩ := equal h; exact h2.op h1 (by simp [Op.apply])
          · obtain ⟨e, there⟩ := Bool.and_eq_true_iff.mp h
            cases eq_of_beq e
            obtain ⟨what, hw⟩ := Option.isSome_iff_exists.mp there
            have := sure_right R hw
            cases what
            · obtain ⟨n, hn⟩ := this; exact hn.op hn (by simp [Op.apply])
            · obtain ⟨n, hn⟩ := this; exact hn.op hn (by simp [Op.apply])
        · -- each of some numbers
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨flo, fhi⟩, slo⟩, shi⟩, fx⟩, h⟩ := h
          obtain ⟨a, ha⟩ := numbered slo
          obtain ⟨b, hb⟩ := numbered shi
          refine Has.all (ha.op hb (o := .range) rfl) fun v hv => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
          have := List.mem_range.mp hi
          exact ih (I.opened flo fhi fx ha hb (by omega) (by omega)) h
        · obtain ⟨isa, h⟩ := Bool.and_eq_true_iff.mp h
          refine at_right (array_closed isa) ?_
          rw [R.vars]
          exact every long (ih I h)
        · cases h
  exact main 8 start h

/-! ## The timing rule -/

/-- Memory that gives the same numbers is the same. -/
theorem bytes_same {mem mem' : Nat → Ode.Byte} {b n w : Nat} (w0 : 0 < w) (h : numbers mem b n w = numbers mem' b n w) {k : Nat} (hk : k < n * w) : mem (b + k) = mem' (b + k) := by
  have lt : k / w < n := (Nat.div_lt_iff_lt_mul w0).mpr hk
  have word : Ode.load mem (b + k / w * w) w = Ode.load mem' (b + k / w * w) w := by
    have := congrArg (fun l => l[k / w]?) h
    simpa [numbers, lt] using this
  have at_ : b + k / w * w + k % w = b + k := by have := Nat.div_add_mod k w; rw [Nat.mul_comm] at this; omega
  have o := Nat.mod_lt k w0
  apply Fin.ext
  rw [← at_, ← Ode.load_byteAt_gen w _ _ mem o, ← Ode.load_byteAt_gen w _ _ mem' o, word]

/-- **Two calls that are alike in what the contract of Accord 1 lets show are alike in what the restated contract lets show.** -/
theorem Restated.alike (T : Restated p defs olds c names ms) {world : List Ode.Program} {entry : Nat} {a b a' b' : State} {Ea Eb : Env} {n m : Nat} {shown : List Expr}
    (Ca : p.Called defs c.arm64 entry (Ode.InCode world) a Ea n) (Cb : p.Called defs c.arm64 entry (Ode.InCode world) b Eb m) (hs : p.mayReveal = some shown)
    (resa : ∃ r, p.returned a' = some r) (resb : ∃ r, p.returned b' = some r) (trace : a.trace = b.trace) (sp : a.reg Ode.RSP = b.reg Ode.RSP) (back : caller c.arm64 a = caller c.arm64 b) (arrays : ∀ k, p.array c.arm64 a k = p.array c.arm64 b k)
    (values : ∀ e ∈ shown, ∀ Ea Eb, p.seen c.arm64 a a' = some Ea → p.seen c.arm64 b b' = some Eb → ∀ v, Has defs Ea e v ↔ Has defs Eb e v) : c.traceAgree olds a b := by
  have P := T.passed
  obtain ⟨va, wa, ea⟩ := P.before Ca.values
  obtain ⟨vb, wb, eb⟩ := P.before Cb.values
  obtain ⟨ra, hra⟩ := resa; obtain ⟨rb, hrb⟩ := resb
  have sa : p.seen c.arm64 a a' = some { params := va, old := va, result := ra, names := p.names } := by unfold Procedure.seen; rw [Ca.values, ea]; simp [hra]
  have sb : p.seen c.arm64 b b' = some { params := vb, old := vb, result := rb, names := p.names } := by unfold Procedure.seen; rw [Cb.values, eb]; simp [hrb]
  have same : ∀ e ∈ shown, ∀ v, Has defs { params := va, old := va, result := ra, names := p.names } e v ↔ Has defs { params := vb, old := vb, result := rb, names := p.names } e v := fun e he => values e he _ _ sa sb
  have rev := T.reveals shown hs
  unfold Same.reveals at rev
  simp only [Bool.and_eq_true, List.all_eq_true] at rev
  obtain ⟨open_, exprs⟩ := rev
  -- a parameter that is not hidden there is named here, and has one value in both calls
  have one {k : Nat} {x : Arg} (hk : ms[k]? = some x) (hid : c.hidden.contains x.name = false) :
      valueAt a a.mem x.place = valueAt b b.mem x.place ∧ ((∃ l el, x.place.1 = .list l el) ∨ x.place.1 = .unsigned 8) := by
    have mem {y : String} {m : Means} (h : (y, m) ∈ x.means k) : (y, m) ∈ names := by
      rw [P.names_eq]; exact List.mem_flatMap.mpr ⟨(x, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk), h⟩
    have : shown.contains (.param k) = true ∧ ((∃ l el, x.place.1 = .list l el) ∨ x.place.1 = .unsigned 8) := by
      cases x with
      | slice y l md el r rl => have := open_ _ (mem (y := y) (m := .array (.old k) el.bytes) (by simp [Arg.means])); simp only [Arg.name] at hid; rw [hid] at this; exact ⟨this, .inl ⟨_, _, rfl⟩⟩
      | fixed y md n w r => have := open_ _ (mem (y := y) (by simp [Arg.means]; rfl)); simp only [Arg.name] at hid; rw [hid] at this; exact ⟨this, .inl ⟨_, _, rfl⟩⟩
      | number y w r =>
        have := open_ _ (mem (y := y) (by simp [Arg.means]; rfl))
        simp only [Arg.name] at hid
        rw [hid] at this
        by_cases w8 : w = 8
        · subst w8; exact ⟨this, .inr rfl⟩
        · simp [w8] at this
      | signed y w r | flag y r => have := open_ _ (mem (y := y) (by simp [Arg.means]; rfl)); simp only [Arg.name] at hid; rw [hid] at this; cases this
    obtain ⟨hs, kd⟩ := this
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mapM_all wa _ (List.mem_map_of_mem (List.mem_of_getElem? hk)))
    have h1 : va[k]? = some v := by rw [mapM_get wa, List.getElem?_map, hk]; exact hv
    have h2 := (same _ (by simpa using hs) v).mp (Has.param h1)
    have h2 : vb[k]? = some v := by
      obtain ⟨g, hg⟩ := h2
      cases g with | zero => simp [eval] at hg | succ g => simpa only [eval] using hg
    have h3 : valueAt b b.mem x.place = some v := by rw [mapM_get wb, List.getElem?_map, hk] at h2; exact h2
    exact ⟨hv.trans h3.symm, kd⟩
  refine ⟨Ca.here.trans Cb.here.symm, trace, sp, back, fun r hr => ?_, fun r l h hid => ?_, fun x r n h hid k hk => ?_, fun e he => ?_⟩
  · -- the registers that are not hidden
    rcases List.mem_cons.mp hr with rfl | hr
    · exact sp
    · obtain ⟨x, K, hz, hid⟩ := Ode.mem_of_cleanIn hr
      obtain ⟨k, y, hk, he⟩ := P.of_zip hz
      have arr := arrays k
      rw [P.array a hk, P.array b hk] at arr
      have plain {x' : String} {w r' : Nat} (hx : y.name = x') (he : ((x, K), r) = ((x', .number), r')) (reg : ((x', .number), r') ∈ y.given) (no : ∀ z l md el r1 rl, y ≠ .slice z l md el r1 rl) : c.hidden.contains y.name = false := by
        cases he
        have := hid rfl
        cases hh : c.hidden.contains y.name with
        | false => rfl
        | true =>
          refine absurd ⟨by rw [← hx]; exact hh, ?_⟩ this
          unfold Contract.isRegionLen
          rw [List.any_eq_false]
          intro ⟨z, K'⟩ hm
          split
          · rename_i z' md l _ e
            cases e
            intro e
            cases eq_of_beq e
            obtain ⟨r2, hr2⟩ := P.of_args hm
            obtain ⟨j, y', hj, he'⟩ := P.of_zip hr2
            cases y' with
            | slice x2 l2 md2 w2 r3 rl2 =>
              simp only [Arg.given, List.mem_cons, Prod.mk.injEq, Ode.Kind.array.injEq, Ode.Extent.given.injEq, List.not_mem_nil, or_false, reduceCtorEq, and_false, false_and] at he'
              obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := he'
              have : j = k := P.one hj hk (x := x) (K := .number) (r := rl2) (by simp [Arg.given]) reg
              subst this
              cases hk.symm.trans hj
              exact no _ _ _ _ _ _ rfl
            | _ => simp [Arg.given] at he'
          · simp
      cases y with
      | slice x' l' md el r' rl =>
        simp only [span, Arg.place, Option.some.injEq, Prod.mk.injEq] at arr
        simp only [Arg.given, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact arr.1
        · exact Nat.eq_of_mul_eq_mul_right (counted_bytes (P.fits hk).1) arr.2
      | fixed x' ch n' w r' =>
        simp only [span, Arg.place, Option.some.injEq, Prod.mk.injEq] at arr
        simp only [Arg.given, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
        rw [he.2]; exact arr.1
      | number x' w r' =>
        have he' := List.mem_singleton.mp he
        have hid := plain (w := w) rfl he' List.mem_cons_self (by intros; simp)
        obtain ⟨v, kd⟩ := one hk hid
        rcases kd with ⟨_, _, kd⟩ | kd
        · cases kd
        · cases kd
          rw [valueAt_number, valueAt_number] at v
          cases he'
          have v := Int.ofNat_inj.mp (Val.int.inj (Option.some.inj v))
          rwa [Nat.mod_eq_of_lt (Ca.registers _), Nat.mod_eq_of_lt (Cb.registers _)] at v
      | signed x' _ r' | flag x' r' =>
        have he' := List.mem_singleton.mp he
        obtain ⟨_, kd⟩ := one hk (plain (w := 0) rfl he' List.mem_cons_self (by intros; simp))
        rcases kd with ⟨_, _, kd⟩ | kd <;> cases kd
  · -- arrays that are only read
    obtain ⟨_, h⟩ := Ode.mem_regionsOf.mp h
    obtain ⟨k, x, _, w, hk, _, ⟨K, hg⟩, _, _, w0, arr, val⟩ := T.run h
    dsimp only at hg arr val
    have := arrays k
    rw [arr a, arr b] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    have hid : c.hidden.contains x.name = false := by
      cases hh : c.hidden.contains x.name with
      | false => rfl
      | true =>
        refine absurd hid ?_
        have : c.hiddenAt r = true := List.any_eq_true.mpr ⟨x.name, by simpa using hh, by
          have : c.regOf x.name = some r := Ode.regOfIn_of_mem P.once (P.zipped hk hg)
          rw [this]; simp⟩
        rw [this]; simp
    have v := (one hk hid).1
    rw [(val a a.mem).1, (val b b.mem).1, ← h1, ← h2] at v
    have v := read_same w0 load_small load_small (Val.list.inj (Option.some.inj v))
    exact ⟨h2, fun i hi => by rw [← h1]; exact bytes_same (counted_bytes w0) v (by rw [(val a a.mem).2]; exact hi)⟩
  · -- arrays that are changed
    obtain ⟨k', x', _, w, hk', nx, _, _, _, w0, arr, val⟩ := T.run (Ode.mem_inoutsOf.mp h)
    dsimp only at nx arr val
    have := arrays k'
    rw [arr a, arr b] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    have v := (one hk' (show c.hidden.contains x'.name = false by rw [nx]; simpa using hid)).1
    rw [(val a a.mem).1, (val b b.mem).1, ← h1, ← h2] at v
    have v := read_same w0 load_small load_small (Val.list.inj (Option.some.inj v))
    rw [← h1]; exact bytes_same (counted_bytes w0) v (by rw [(val a a.mem).2]; exact hk)
  · -- what is computed
    have h := exprs e he
    obtain ⟨hv, h⟩ := h
    obtain ⟨e0, he0, h⟩ := List.any_eq_true.mp h
    have reqa := Ca.requires; have reqb := Cb.requires
    rw [ea] at reqa; rw [eb] at reqb
    have rela : Related (atCall p names) defs (Env.unchanged [] { params := va, old := va, result := ra, names := p.names }) (c.env a) := P.atCall Ca.registers wa (fun _ h => h) reqa
    have relb : Related (atCall p names) defs (Env.unchanged [] { params := vb, old := vb, result := rb, names := p.names }) (c.env b) := P.atCall Cb.registers wb (fun _ h => h) reqb
    obtain ⟨n, _, hn⟩ := P.hasValue a hv; obtain ⟨m, _, hm⟩ := P.hasValue b hv
    have as_ {vs : List Val} {r : Option Val} {v : Val} : Has defs (Env.unchanged [] { params := vs, old := vs, result := r, names := p.names }) (e0.unchanged []) v ↔
        Has defs { params := vs, old := vs, result := r, names := p.names } e0 v := unchanged_has same_kept
    suffices e : n = m by
      subst e
      exact fun v => ⟨fun i => by rw [← (hn olds).unique i]; exact hm olds, fun i => by rw [← (hm olds).unique i]; exact hn olds⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · -- a number
      obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨_, e1, h1⟩ := offset_right rela 64 h (hn olds)
      obtain ⟨_, e2, h2⟩ := offset_right relb 64 h (hm olds)
      cases e1; cases e2
      have := Val.int.inj (((same e0 he0 _).mp (as_.mp h1)).unique (as_.mp h2))
      omega
    · -- a flag
      obtain ⟨⟨ta, h1, e1⟩, _⟩ := isFlag_right (olds := olds) rela h
      obtain ⟨⟨tb, h2, e2⟩, _⟩ := isFlag_right (olds := olds) relb h
      cases ((same e0 he0 _).mp (as_.mp h1)).unique (as_.mp h2)
      exact Ode.Val.int.inj ((e1 _ (hn olds)).trans (e2 _ (hm olds)).symm)

/-- **Whoever keeps the restated contract keeps the contract of Accord 1**, where `restates` says yes. -/
theorem restates_kept (yes : restates p defs olds c = true) {world : List Ode.Program} {q : Ode.Program} (fits : q.fits) (meets : Ode.Meets world c olds q)
    (trace : Ode.TraceOk world c olds q) : p.Kept defs c.arm64 world q := by
  obtain ⟨names, ms, T⟩ := restated yes
  refine ⟨⟨T.kinds, by rw [T.passed.there]; rfl⟩, fun s E n C => ?_, fun a Ea n b Eb m Ca Cb a' b' ra rb shown hs tr sp back arrays values => ?_⟩
  · obtain ⟨le, pre, clear⟩ := T.pre fits C
    have perm := T.perm (s := s) le
    exact ⟨c.perm s, perm.1, perm.2, Ode.SoundFn.RunsPlain.weaken (meets s clear pre) fun s' post => ⟨T.returned le post, T.ensured C post (T.returned le post)⟩⟩
  · obtain ⟨_, prea, cleara⟩ := T.pre fits Ca
    obtain ⟨_, preb, clearb⟩ := T.pre fits Cb
    have there {s s' : State} (clear : c.clear world s) (pre : c.pre q s) (ends : Ode.EndsP world q s.plain s') : ∃ r, p.returned s' = some r := by
      obtain ⟨t, post, rfl⟩ := Ode.runsPlain_endsP (meets s clear pre) ends
      obtain ⟨r, h, _⟩ := T.result post
      exact ⟨r, h⟩
    exact (trace a b cleara prea clearb preb (T.alike Ca Cb hs (there cleara prea ra) (there clearb preb rb) tr sp back arrays values) a' b' ra rb).1

end
end Accord
