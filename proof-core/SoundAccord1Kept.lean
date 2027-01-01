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
variable {p : Procedure} {defs : List Definition} {olds : List Def} {c : Contract} {names lens : List (String × Nat)} {ms : List Arg}

/-- The names of the restated contract, as `restates` knows them. -/
def known (p : Procedure) (c : Contract) (names lens : List (String × Nat)) : Known := { takes := p.takes, names := names, lens := lens, old := true, result := c.result }

/-- What a yes of `restates` has found. -/
structure Restated (p : Procedure) (defs : List Definition) (olds : List Def) (c : Contract) (names lens : List (String × Nat)) (ms : List Arg) : Prop where
  passed : Passed p c c.arm64 names lens ms
  kinds : p.takes.all Kind.passed = true
  free : ∀ x ∈ c.args.map (·.1), x ≠ "result" ∧ c.result ≠ some x
  places : c.places = []
  args : c.customArgs = none
  ret : c.customRet = none
  keeps : c.customKeeps = none
  keepsVec : c.customKeepsVec = none
  bits : c.stackBits = none
  stack : ∃ n, p.stack.const = some n ∧ c.stack ≤ n
  requires : p.requires = []
  names_ : p.names = []
  asks : ∀ s ∈ c.asks, asksFlag p names s = true
  aligns : ∀ x a, (x, a) ∈ c.aligns → ∃ k l, names.lookup x = some k ∧ p.takes[k]? = some (Kind.list l (.unsigned a))
  disjoint : ∀ x y g, (x, y, g) ∈ c.disjoint → g = 1 ∧ x ≠ y ∧ ((∃ k, names.lookup x = some k ∧ p.mayChange.contains k = true) ∨ ∃ k, names.lookup y = some k ∧ p.mayChange.contains k = true)
  reveals : ∀ shown, p.mayReveal = some shown → reveals p defs 64 (known p c names lens) c shown = true
  returns : (p.returns = none ∧ c.result = none) ∨ (p.returns = some (.unsigned 8) ∧ ∃ x, c.result = some x)
  ensures : ∀ e ∈ p.ensures, follows p defs olds 64 (known p c names lens) c e = true

theorem restated (h : restates p defs olds c = true) : ∃ names lens ms, Restated p defs olds c names lens ms := by
  unfold restates at h
  dsimp only at h
  split at h
  · cases h
  · rename_i names lens hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩ := h
    obtain ⟨there, hp⟩ := Option.isSome_iff_exists.mp h2
    have regs : c.argRegs = argRegs c.arm64 := by unfold Contract.argRegs argRegs; rw [h6]; cases c.arm64 <;> rfl
    obtain ⟨ms, rfl, kinds, given, all, hn, hl, fits⟩ := sameArgs_args hs hp
    refine ⟨names, lens, ms, ?_⟩
    exact {
      passed := ⟨hp, kinds, by rw [regs]; exact given, by rw [regs]; exact all, h3, hn, hl, fun {k m} h => fits (m, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using h))⟩
      kinds := by simpa only [List.all_eq_true] using h1
      free := fun x hx => by
        obtain ⟨⟨y, K⟩, hm, rfl⟩ := List.mem_map.mp hx
        have := List.any_eq_false.mp h4 _ hm
        simpa using this
      places := h5, args := h6, ret := h7, keeps := h8, keepsVec := h9, bits := h10
      stack := by obtain ⟨n, hn, h⟩ := any_some h11; exact ⟨n, hn, by simpa using h⟩
      requires := h12, names_ := h13, asks := h14
      aligns := fun x a hm => by
        obtain ⟨k, hk, h⟩ := any_some (h15 _ hm)
        dsimp only at h
        split at h
        · rename_i l w ht; cases eq_of_beq h; exact ⟨k, l, hk, ht⟩
        · cases h
      disjoint := fun x y g hm => by
        have := h16 _ hm
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at this
        obtain ⟨⟨⟨hg, hne⟩, _⟩, h⟩ := this
        exact ⟨hg, hne, h.imp any_some any_some⟩
      reveals := fun shown hs => by rw [hs] at h17; exact h17
      returns := by
        split at h18
        · rename_i e; exact .inl ⟨e, by simpa using h18⟩
        · rename_i e; simp only [Bool.and_eq_true] at h18; exact .inr ⟨e, Option.isSome_iff_exists.mp h18.1⟩
        · cases h18
      ensures := h19 }

/-! ## The calling convention -/

theorem Restated.argRegs (T : Restated p defs olds c names lens ms) : c.argRegs = argRegs c.arm64 := by
  unfold Contract.argRegs Accord.argRegs; rw [T.args]; cases c.arm64 <;> rfl
theorem Restated.retReg (T : Restated p defs olds c names lens ms) : c.retReg = retReg := by unfold Contract.retReg; rw [T.ret]; rfl
theorem slot_eq : c.slot = slot c.arm64 := rfl
theorem backTo_eq (s : State) : c.backTo s = caller c.arm64 s := rfl
theorem Restated.stackAt (T : Restated p defs olds c names lens ms) (s : State) : c.stackAt s = c.stack := by unfold Contract.stackAt; rw [T.bits]; rfl

theorem Restated.kept (T : Restated p defs olds c names lens ms) {r : Nat} (h : r ∈ kept c.arm64) : r ∈ c.keeps := by
  have zero : r ≠ 0 := by intro e; subst e; revert h; cases c.arm64 <;> decide
  have raw : r ∈ (if c.arm64 then Ode.calleeSavedArm else Ode.calleeSavedX86) := by
    unfold Accord.kept at h; cases ha : c.arm64 <;> rw [ha] at h <;> exact h
  unfold Contract.keeps
  rw [T.keeps, T.retReg]
  dsimp only
  split
  · exact List.mem_filter.mpr ⟨raw, by simpa [Accord.retReg] using zero⟩
  · exact raw

theorem Restated.keptVec (T : Restated p defs olds c names lens ms) {r : Nat} (h : r ∈ keptVec c.arm64) : r ∈ c.keepsVec := by
  unfold Contract.keepsVec
  rw [T.keepsVec]
  unfold Accord.keptVec at h
  cases ha : c.arm64 <;> rw [ha] at h
  · simp at h
  · exact h

/-! ## Memory -/

theorem apart_of_bytes {b n d m : Nat} (h : ∀ a, b ≤ a → a < b + n → ¬ (d ≤ a ∧ a < d + m)) : Ode.Apart b n d m := by
  unfold Ode.Apart
  rcases Nat.eq_zero_or_pos n with e | n0
  · exact .inl e
  rcases Nat.eq_zero_or_pos m with e | m0
  · exact .inr (.inl e)
  have := h (max b d)
  omega

/-- A run that the function is given to read is an array that may not be changed. -/
theorem Restated.region (T : Restated p defs olds c names lens ms) {r : Nat} {l : Ode.RegionLen} (h : (r, l) ∈ c.regions) :
    ∃ (k : Nat) (m : Arg), ms[k]? = some m ∧ (∃ K, ((m.name, K), r) ∈ m.given) ∧ p.mayChange.contains k = false ∧ (∀ s, p.array c.arm64 s k = some (s.reg r, l.val s)) ∧
      ∃ n w, m.place.1 = .list n (.unsigned w) ∧ 0 < w ∧ ∀ s, valueAt s s.mem m.place = some (.list ((numbers s.mem (s.reg r) (l.val s / w) w).map fun (n : Nat) => .int n)) ∧ l.val s / w * w = l.val s := by
  have P := T.passed
  rcases Ode.mem_of_regionsIn h with ⟨x, len, lr, m, hl, rfl⟩ | ⟨x, n, m, rfl⟩
  · obtain ⟨k, a, hk, he⟩ := P.of_zip m
    cases a with
    | slice x' l' r' rl =>
      simp only [Arg.given, List.mem_cons, Prod.mk.injEq, Ode.Kind.bytes.injEq, List.not_mem_nil, or_false, reduceCtorEq, and_false, false_and] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      have hl' : c.regOf len = some rl := Ode.regOfIn_of_mem P.once (P.zipped hk (e := ((len, .number), rl)) (by simp [Arg.given]))
      cases hl.symm.trans hl'
      refine ⟨k, _, hk, ⟨_, List.mem_cons_self⟩, P.fits hk, fun s => ?_, none, 1, rfl, by decide, fun s => ⟨?_, by simp⟩⟩
      · rw [P.array s hk]; simp [span, Arg.place, Kind.bytes, Ode.RegionLen.val]
      · rw [valueAt_slice]; simp [Ode.RegionLen.val]
    | fixed x' ch n w r' => cases ch <;> simp [Arg.given] at he
    | _ => simp [Arg.given] at he
  · obtain ⟨k, a, hk, he⟩ := P.of_zip m
    cases a with
    | fixed x' ch n' w r' =>
      have fits := P.fits hk
      cases ch with
      | true => simp [Arg.given] at he
      | false =>
        simp only [Arg.given, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq, Ode.Kind.bytesConst.injEq, List.not_mem_nil, or_false] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        have q : n' * w / w = n' := Nat.mul_div_cancel _ fits.1
        refine ⟨k, _, hk, ⟨_, List.mem_cons_self⟩, fits.2.2, fun s => ?_, some n', w, rfl, fits.1, fun s => ⟨?_, by rw [Ode.RegionLen.val, q]⟩⟩
        · rw [P.array s hk]; simp [span, Arg.place, Kind.bytes, Ode.RegionLen.val]
        · rw [valueAt_fixed, Ode.RegionLen.val, q]
    | _ => simp [Arg.given] at he

/-- And one that it is given to write is an array that may be changed. -/
theorem Restated.run (T : Restated p defs olds c names lens ms) {x : String} {r n : Nat} (h : ((x, Ode.Kind.out n), r) ∈ c.args.zip c.argRegs ∨ ((x, Ode.Kind.inout n), r) ∈ c.args.zip c.argRegs)
    : ∃ (k n' w : Nat), ms[k]? = some (.fixed x true n' w r) ∧ n = n' * w ∧ 0 < w ∧ 0 < n' ∧ (∀ s, p.array c.arm64 s k = some (s.reg r, n)) ∧ k ∈ p.mayChange := by
  have P := T.passed
  have : ∃ (k n' w : Nat), ms[k]? = some (.fixed x true n' w r) ∧ n = n' * w := by
    rcases h with h | h <;> obtain ⟨k, a, hk, he⟩ := P.of_zip h <;> cases a with
    | fixed x' ch n' w r' => cases ch <;> simp [Arg.given] at he <;> (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he; exact ⟨k, n', w, hk, rfl⟩)
    | _ => simp [Arg.given] at he
  obtain ⟨k, n', w, hk, rfl⟩ := this
  have fits := P.fits hk
  exact ⟨k, n', w, hk, rfl, fits.1, fits.2.1, fun s => by rw [P.array s hk]; rfl, by simpa using fits.2.2⟩

/-- The restated contract lets the function read and write only what the contract of Accord 1 does. -/
theorem Restated.perm (T : Restated p defs olds c names lens ms) {s : State} {n : Nat} (le : c.stack ≤ n) :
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
    · obtain ⟨k, _, _, _, _, arr, _⟩ := T.region hm
      exact .inr (.inr ⟨k, _, _, arr s, by simpa using h⟩)
    · obtain ⟨k, _, _, _, _, _, _, arr, _⟩ := T.run (.inr (Ode.mem_of_inoutsIn hm))
      exact .inr (.inr ⟨k, _, _, arr s, by simpa using h⟩)
  · intro a h
    simp only [Contract.perm, Contract.inOut, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨⟨x, r, m⟩, hm, h⟩
    · exact .inl (frame h)
    · obtain ⟨k, _, _, _, _, _, _, arr, ch⟩ := T.run (Ode.mem_of_outsIn hm)
      exact .inr ⟨k, ch, _, _, arr s, by simpa using h⟩

/-! ## What the caller owes -/

/-- The values that are passed. -/
theorem Passed.before {arm : Bool} (P : Passed p c arm names lens ms) {s : State} {E : Env} (h : p.before arm s = some E) :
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
  obtain ⟨h1, h2, h3⟩ := C.arrays k l el b m ht h
  have := C.stack.1
  exact ⟨h1, h2, by unfold Ode.Apart; omega⟩

/-- **Whoever sees to what the contract of Accord 1 asks, sees to what the restated contract asks.** -/
theorem Restated.pre (T : Restated p defs olds c names lens ms) {world : List Ode.Program} {q : Ode.Program} (fits : q.fits) {s : State} {E : Env} {n : Nat}
    (C : p.Called defs c.arm64 q.base (Ode.InCode world) s E n) : c.stack ≤ n ∧ c.pre q s ∧ c.clear world s := by
  have P := T.passed
  obtain ⟨n', hn, le⟩ := T.stack
  have le : c.stack ≤ n := by
    have := C.budget.unique (Expr.const_has hn); cases this; exact le
  have hst := C.stack
  refine ⟨le, ⟨C.here, C.registers, by rw [T.stackAt]; omega, by rw [slot_eq]; exact hst.2.1, fits, fun r l h => ?_, fun x r m h => ?_, ?_, ?_, fun x al h pos r hr => ?_,
    fun x y g h _ bx lx by_ ly hx hy i hi j hj => ?_, fun e he => ?_⟩, fun a ha => ?_⟩
  · -- what it is given to read
    obtain ⟨k, m, hk, _, _, arr, n', w, kd, _⟩ := T.region h
    obtain ⟨h1, _, h3⟩ := Called.lies C ((P.kind hk).trans (congrArg some kd)) (arr s) le
    exact ⟨h1, by rw [T.stackAt]; exact h3⟩
  · -- and to write
    obtain ⟨k, n', w, hk, rfl, _, _, arr, ch⟩ := T.run (Ode.mem_of_outsIn h)
    obtain ⟨h1, _, h3⟩ := Called.lies C (P.kind hk) (arr s) le
    refine ⟨h1, by rw [T.stackAt]; exact h3, fun r' l h' => apart_of_bytes fun a h1 h2 => ?_⟩
    obtain ⟨j, _, _, _, un, arr', _⟩ := T.region h'
    have ne : j ≠ k := fun e => by subst e; have : p.mayChange.contains j = true := by simpa using ch
                                   rw [un] at this; cases this
    exact fun h => C.apart k ch j ne a ⟨_, _, arr s, h1, h2⟩ ⟨_, _, arr' s, h⟩
  · refine Ode.outsIn_pairwise P.once fun a ha b hb ne => ?_
    obtain ⟨x, r, m⟩ := a; obtain ⟨y, r', m'⟩ := b
    obtain ⟨k, _, _, hk, _, _, _, arr, ch⟩ := T.run (Ode.mem_of_outsIn ha)
    obtain ⟨j, _, _, hj, _, _, _, arr', _⟩ := T.run (Ode.mem_of_outsIn hb)
    have other : j ≠ k := fun e => by subst e; rw [hk] at hj; cases hj; exact ne rfl
    exact apart_of_bytes fun a h1 h2 h => C.apart k ch j other a ⟨_, _, arr s, h1, h2⟩ ⟨_, _, arr' s, h⟩
  · have := hst.2.2
    unfold slot at this
    cases ha : c.arm64 <;> rw [ha] at this <;> simp at this ⊢ <;> omega
  · -- alignment
    obtain ⟨k, l, hx, ht⟩ := T.aligns x al h
    obtain ⟨m, hm, hn⟩ := P.name hx
    have kd := (P.kind hm).symm.trans ht
    have at_ {r' : Nat} {K : Ode.Kind} (he : ((x, K), r') ∈ m.given) : r = r' := by
      have := Ode.regOfIn_of_mem P.once (P.zipped hm he)
      exact Option.some.inj (hr.symm.trans this)
    cases m with
    | slice x' l' r' rl =>
      cases kd
      have hn : x' = x := hn
      subst hn
      cases at_ List.mem_cons_self
      exact Nat.mod_one _
    | fixed x' ch n' w' r' =>
      cases kd
      have hn : x' = x := hn
      subst hn
      cases at_ List.mem_cons_self
      exact (C.arrays k _ _ _ _ ht (by rw [P.array s hm]; rfl)).2.1
    | _ => cases kd
  · -- arrays that have to be apart
    obtain ⟨rfl, ne, one⟩ := T.disjoint x y g h
    have arr : ∀ {z : String} {bz lz : Nat}, c.bufSpan s z = some (bz, lz) → ∃ (k : Nat) (m : Arg), ms[k]? = some m ∧ m.name = z ∧ p.array c.arm64 s k = some (bz, lz) := fun {z bz lz} hz => by
      obtain ⟨K, r, hm, rfl, h⟩ := Ode.mem_of_bufSpanIn hz
      obtain ⟨k, m, hk, he⟩ := P.of_zip hm
      rcases h with ⟨len, l, rfl, hl, rfl⟩ | rfl | h
      · cases m with
        | slice x' l' r' rl =>
          simp only [Arg.given, List.mem_cons, Prod.mk.injEq, Ode.Kind.bytes.injEq, List.not_mem_nil, or_false, reduceCtorEq, and_false, false_and] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          have hl' : c.regOf len = some rl := Ode.regOfIn_of_mem P.once (P.zipped hk (e := ((len, .number), rl)) (by simp [Arg.given]))
          cases hl.symm.trans hl'
          exact ⟨k, _, hk, rfl, by rw [P.array s hk]; simp [span, Arg.place, Kind.bytes]⟩
        | fixed x' ch n w r' => cases ch <;> simp [Arg.given] at he
        | _ => simp [Arg.given] at he
      · cases m with
        | fixed x' ch n w r' =>
          cases ch with
          | true => simp [Arg.given] at he
          | false => simp [Arg.given] at he; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he; exact ⟨k, _, hk, rfl, by rw [P.array s hk]; rfl⟩
        | _ => simp [Arg.given] at he
      · have h : K = .out lz ∨ K = .inout lz := h
        obtain ⟨k', _, _, hk', _, _, _, arr, _⟩ := T.run (x := z) (r := r) (n := lz) (by rcases h with rfl | rfl <;> simp [hm])
        exact ⟨k', _, hk', rfl, arr s⟩
    have index : ∀ {z : String} {k j : Nat} {m : Arg}, ms[k]? = some m → m.name = z → names.lookup z = some j → j = k := fun {z k j m} hk hn hj => by
      obtain ⟨m', hm', hn'⟩ := P.name hj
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
    rcases one with ⟨j, hj, ch⟩ | ⟨j, hj, ch⟩
    · cases index hk nx hj; exact C.apart k (by simpa using ch) k' (Ne.symm other) _ inx iny
    · cases index hk' ny hj; exact C.apart k' (by simpa using ch) k other _ iny inx
  · -- a flag is 0 or 1
    have := T.asks e he
    unfold asksFlag at this
    split at this
    · rename_i o o' x m n
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hf⟩ := this
      obtain ⟨k, hx, hk⟩ := any_some hf
      obtain ⟨a, ha, hn⟩ := P.name hx
      have kd := (P.kind ha).symm.trans (isKind_eq hk)
      cases a with
      | flag x' r =>
        have hn : x' = x := hn
        subst hn
        obtain ⟨vs, olds, _⟩ := P.before C.values
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mapM_all olds _ (List.mem_map_of_mem (List.mem_of_getElem? ha)))
        have small := (valueAt_flag hv).2
        have look : (c.env s).lookup x' = some (.int (s.reg r)) := Ode.envIn_lookup P.once (P.zipped ha (e := ((x', .number), r)) (by simp [Arg.given])) rfl
        have val : Ode.Value c.defs (c.env s) (.bin "%" (.name x') (.num 256)) (.int ((s.reg r : Int) % 256)) :=
          Ode.Value.bin (Ode.Value.name look) (Ode.Value.num (by decide)) (by simp [Ode.binop])
        exact ⟨_, 1, val, Ode.Value.num (by decide), by simp [Ode.binop]; omega⟩
      | _ => cases kd
    · cases this
  · -- no instruction is where the function may write
    obtain ⟨no, back⟩ := C.code a ha
    have w := (T.perm (s := s) le).2 a
    have : (c.perm s).write a = false := by
      cases h : (c.perm s).write a with | false => rfl | true => exact absurd (w h) no
    simp only [Contract.perm, Bool.or_eq_false_iff] at this
    exact ⟨this.1, this.2, back⟩

/-! ## The return -/

/-- The function has returned to its caller, and memory that it may not write is as it was. -/
theorem Restated.returned (T : Restated p defs olds c names lens ms) {s s' : State} {n : Nat} (le : c.stack ≤ n) (post : c.post olds s s') : p.Returned c.arm64 n s s' := by
  obtain ⟨h1, h2, h3, h4, _, _, _, h8, _, _⟩ := post
  refine ⟨h1, h2, fun r hr => h3 r (T.kept hr), fun r hr lane _ => by rw [h8 r (T.keptVec hr)], fun a ha => ?_⟩
  have : (c.perm s).write a = false := by
    cases h : (c.perm s).write a with | false => rfl | true => exact absurd ((T.perm le).2 a h) ha
  simp only [Contract.perm, Bool.or_eq_false_iff] at this
  exact h4 a this.1 this.2

/-- An expression in which what does not change is written as what it was is what it is. -/
theorem unchanged_eval {ch : List Nat} : ∀ (n : Nat) (E : Env) (e : Expr), (∀ k, ch.contains k = false → E.params[k]? = E.old[k]?) → eval defs n E (e.unchanged ch) = eval defs n E e
  | 0, _, _, _ => rfl
  | n + 1, E, e, h => by
    have ih (e : Expr) := unchanged_eval n E e h
    cases e with
    | param k =>
      unfold Expr.unchanged
      split
      · rfl
      · rename_i c; simp only [eval]; exact (h k (by simpa using c)).symm
    | op o a b => cases o <;> simp only [Expr.unchanged, eval, ih]
    | through w l body =>
      simp only [Expr.unchanged, eval, ih]
      have inside (v : Val) : eval defs n { E with vars := E.vars ++ [v] } (body.unchanged ch) = eval defs n { E with vars := E.vars ++ [v] } body := unchanged_eval n _ body h
      simp only [inside]
    | _ => simp only [Expr.unchanged, eval, ih]

theorem unchanged_has {ch : List Nat} {E : Env} {e : Expr} {v : Val} (h : ∀ k, ch.contains k = false → E.params[k]? = E.old[k]?) : Has defs E (e.unchanged ch) v ↔ Has defs E e v := by
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by rw [unchanged_eval n E e h] at *; exact hn⟩

theorem numbers_same {mem mem' : Nat → Ode.Byte} {b n w : Nat} (h : ∀ a, b ≤ a → a < b + n * w → mem a = mem' a) : numbers mem b n w = numbers mem' b n w := by
  apply List.map_congr_left
  intro i hi
  have : i < n := List.mem_range.mp hi
  have le : i * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w this
  exact Ode.load_same _ _ _ _ fun x h1 h2 => h x (by omega) (by omega)

/-- A parameter that may not be changed is at the return what it was. -/
theorem Restated.same (T : Restated p defs olds c names lens ms) {world : List Ode.Program} {entry : Nat} {s s' : State} {E : Env} {n : Nat} (C : p.Called defs c.arm64 entry (Ode.InCode world) s E n)
    (R : p.Returned c.arm64 n s s') {k : Nat} {m : Arg} (hk : ms[k]? = some m) (un : p.mayChange.contains k = false) : valueAt s s'.mem m.place = valueAt s s.mem m.place := by
  have P := T.passed
  -- no byte of it is where the function may write
  have mem {b l : Nat} (arr : p.array c.arm64 s k = some (b, l)) {n' : Option Nat} {w : Nat} (kd : m.place.1 = .list n' (.unsigned w)) : ∀ a, b ≤ a → a < b + l → s'.mem a = s.mem a := fun a h1 h2 => by
    refine R.2.2.2.2 a fun h => ?_
    rcases h with h | ⟨j, hj, h⟩
    · obtain ⟨_, _, h3⟩ := Called.lies C ((P.kind hk).trans (congrArg some kd)) arr (Nat.le_refl n)
      unfold inStack at h; unfold Ode.Apart at h3; have := C.stack.1; omega
    · exact C.apart j hj k (fun e => by subst e; rw [show p.mayChange.contains k = true by simpa using hj] at un; cases un) a h ⟨_, _, arr, h1, h2⟩
  cases m with
  | slice x l r rl =>
    rw [valueAt_slice, valueAt_slice, numbers_same fun a h1 h2 => mem (by rw [P.array s hk]; rfl) rfl a h1 (by simpa [Kind.bytes] using h2)]
  | fixed x ch n' w r => rw [valueAt_fixed, valueAt_fixed, numbers_same fun a h1 h2 => mem (by rw [P.array s hk]; rfl) rfl a h1 h2]
  | _ => rfl

/-! ## The promises -/

/-- The names of what is promised: of what was passed, and of the result. -/
theorem Restated.look (T : Restated p defs olds c names lens ms) (s s' : State) {x : String} (h : x ∈ c.args.map (·.1)) {v : Ode.Val} (there : (c.env s).lookup x = some v) :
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

theorem result_look {s s' : State} {x : String} (h : c.result = some x) :
    (c.postEnv s s').lookup x = some (.int (s'.reg c.retReg)) ∧ (c.envAfter s s').lookup x = some (.int (s'.reg c.retReg)) := by
  constructor
  · unfold Contract.postEnv Contract.withResult
    have g : c.givesNumber = true := by simp [Contract.givesNumber, h]
    simp only [h, g, ite_true]
    split
    · rename_i e; simp [List.lookup_cons, e]
    · simp
  · simp [Contract.envAfter, h]

/-- **Every promise of the contract of Accord 1 holds**, where those of the restated contract do. -/
theorem Restated.ensured (T : Restated p defs olds c names lens ms) {world : List Ode.Program} {entry : Nat} {s s' : State} {E : Env} {n : Nat}
    (C : p.Called defs c.arm64 entry (Ode.InCode world) s E n) (post : c.post olds s s') (R : p.Returned c.arm64 n s s') : p.Ensured defs c.arm64 s s' := by
  have P := T.passed
  obtain ⟨vs, was, _⟩ := P.before C.values
  obtain ⟨vs', is⟩ := mapM_some (f := valueAt s s'.mem) (l := ms.map Arg.place) fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact valueAt_isSome (mapM_all was _ (List.mem_map_of_mem hm))
  have back : s'.reg Accord.retReg < 256 ^ 8 := post.2.2.2.2.2.1 0
  obtain ⟨res, hres, named, some_⟩ : ∃ res, p.returned s' = some res ∧ (∀ x, c.result = some x → res = some (.int (s'.reg c.retReg))) ∧ (p.returns.isSome = true → ∃ i : Int, res = some (.int i)) := by
    rw [T.retReg]
    rcases T.returns with ⟨h, h'⟩ | ⟨h, x, h'⟩
    · exact ⟨none, by unfold Procedure.returned; rw [h], by simp [h'], by simp [h]⟩
    · refine ⟨some (.int (s'.reg Accord.retReg)), ?_, fun _ _ => rfl, fun _ => ⟨_, rfl⟩⟩
      unfold Procedure.returned
      rw [h]
      simp only [Kind.ofRegister, Nat.mod_eq_of_lt back, Option.map_some]
  have val (k : Nat) : vs'[k]? = (ms[k]?).bind (fun m => valueAt s s'.mem m.place) ∧ vs[k]? = (ms[k]?).bind fun m => valueAt s s.mem m.place := by
    rw [mapM_get is, mapM_get was, List.getElem?_map]; cases ms[k]? <;> exact ⟨rfl, rfl⟩
  refine ⟨{ params := vs', old := vs, result := res }, by unfold Procedure.after; rw [P.there]; simp [is, was, hres, T.names_], fun e he => ?_⟩
  have un : ∀ k, p.mayChange.contains k = false → vs'[k]? = vs[k]? := fun k hk => by
    rw [(val k).1, (val k).2]
    cases hm : ms[k]? with | none => rfl | some m => simp only [Option.bind_some]; exact T.same C R hm hk
  have there : There p.takes p.returns.isSome { params := vs', old := vs, result := res } := by
    refine ⟨fun {k w} h => ?_, fun {k l el} h => ?_, some_⟩
    · obtain ⟨m, hm, kd⟩ := P.at_ h
      rw [(val k).1, (val k).2, hm]
      cases m with
      | number x w r => exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | _ => cases kd
    · obtain ⟨m, hm, kd⟩ := P.at_ h
      rw [(val k).1, (val k).2, hm]
      cases m with
      | slice x l r rl => exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | fixed x ch n w r => exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | _ => cases kd
  have h := T.ensures e he
  unfold follows at h
  replace h := Bool.or_eq_true_iff.mp h
  rcases h with h | h
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
    have rel : Related (known p c names lens) defs { params := vs', old := vs, result := res } (c.postEnv s s') :=
      P.related C.registers was is (fun hx hv => (T.look s s' hx hv).1) fun hx => ⟨_, (result_look hx).1, named _ hx⟩
    exact (unchanged_has un).mp (promise_right rel rfl rfl there h (post.2.2.2.2.2.2.2.2.2 f hf))
  · split at h
    · rename_i k x
      simp only [Bool.and_eq_true] at h
      obtain ⟨_, h⟩ := h
      split at h
      · rename_i n' w ht
        obtain ⟨en, hen, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hrun, hlo⟩, hhi⟩, hb⟩ := h
        obtain ⟨r, m, a, b, l, hout, vlo, vhi, value, _, len, _, there⟩ := post.2.2.2.2.2.2.1 en hen
        rw [hlo] at vlo; rw [hhi] at vhi
        cases (Is.num vlo).1; cases (Is.num vhi).1
        -- the run is this parameter
        obtain ⟨j, n1, w1, hj, rfl, w0, n0, _, _⟩ := T.run (Ode.mem_of_outsIn hout)
        obtain ⟨m', hm', hn'⟩ := P.name hrun
        obtain ⟨K, r', hg⟩ := m'.name_given
        have same : j = k := P.one hj hm' List.mem_cons_self (by rw [hn'] at hg; exact hg)
        subst same
        cases hj.symm.trans hm'
        cases (P.kind hj).symm.trans ht
        have rel : Related (known p c names lens) defs { params := vs', old := vs, result := res } (c.envAfter s s') :=
          P.related C.registers was is (fun hx hv => (T.look s s' hx hv).2) fun hx => ⟨_, (result_look hx).2, named _ hx⟩
        obtain ⟨ds, hds, dlen, stands⟩ := bytes_right hb rel rfl n0 value
        have loaded : numbers s'.mem (s.reg r) n' w = ds := by
          refine List.ext_getElem (by simp [numbers, dlen]) fun i h1 h2 => ?_
          simp only [numbers, List.getElem_map, List.getElem_range]
          exact stands.load (fun k h => by have := there k h; simpa using this) i h2
        have param : Has defs { params := vs', old := vs, result := res } (.param j) (.list (ds.map fun (n : Nat) => .int n)) :=
          Has.param (by rw [(val j).1, hj]; simp only [Option.bind_some]; rw [valueAt_fixed, loaded])
        exact param.op ((unchanged_has un).mp hds) (by simp [Op.apply])
      · cases h
    · cases h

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

/-- What the trace may depend on there has a value. -/
theorem Passed.hasValue {arm : Bool} (P : Passed p c arm names lens ms) (s : State) : ∀ {e : SExpr}, hasValue c e = true → ∃ n : Int, Ode.Value olds (c.env s) e (.int n)
  | .name x, h => by
    replace h := List.any_eq_true.mp h
    obtain ⟨⟨y, K⟩, hm, h⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · obtain ⟨r, hr⟩ := P.of_args hm
      exact ⟨s.reg r, Ode.Value.name (Ode.envIn_lookup P.once hr rfl)⟩
    · cases h
  | .bin o a (.num m), h => by
    simp only [Same.hasValue, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, pos⟩, h⟩ := h
    obtain ⟨n, hn⟩ := P.hasValue s h
    exact ⟨n % m, Ode.Value.bin hn (Ode.Value.num (Int.le_of_lt pos)) (by simp [Ode.binop, pos])⟩
  | .num _, h | .bin _ _ (.name _), h | .bin _ _ (.bin ..), h | .bin _ _ (.ifx ..), h | .bin _ _ (.index ..), h | .bin _ _ (.call ..), h | .bin _ _ (.list _), h | .bin _ _ .nil, h
  | .bin _ _ (.cons ..), h | .bin _ _ (.letx ..), h | .bin _ _ (.each ..), h | .bin _ _ (.slice ..), h | .bin _ _ (.withx ..), h
  | .ifx .., h | .index .., h | .call .., h | .list _, h | .nil, h | .cons .., h | .letx .., h | .each .., h | .slice .., h | .withx .., h => by simp [Same.hasValue] at h

/-- **Two calls that are alike in what the contract of Accord 1 lets show are alike in what the restated contract lets show.** -/
theorem Restated.alike (T : Restated p defs olds c names lens ms) {world : List Ode.Program} {entry : Nat} {a b a' b' : State} {Ea Eb : Env} {n m : Nat} {shown : List Expr}
    (Ca : p.Called defs c.arm64 entry (Ode.InCode world) a Ea n) (Cb : p.Called defs c.arm64 entry (Ode.InCode world) b Eb m) (hs : p.mayReveal = some shown)
    (trace : a.trace = b.trace) (sp : a.reg Ode.RSP = b.reg Ode.RSP) (back : caller c.arm64 a = caller c.arm64 b) (arrays : ∀ k, p.array c.arm64 a k = p.array c.arm64 b k)
    (values : ∀ e ∈ shown, ∀ Ea Eb, p.seen c.arm64 a a' = some Ea → p.seen c.arm64 b b' = some Eb → ∀ v, Has defs Ea e v ↔ Has defs Eb e v) : c.traceAgree olds a b := by
  have P := T.passed
  obtain ⟨va, wa, ea⟩ := P.before Ca.values
  obtain ⟨vb, wb, eb⟩ := P.before Cb.values
  have result (s' : State) : ∃ r, p.returned s' = some r := by
    unfold Procedure.returned
    rcases T.returns with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact ⟨_, rfl⟩
  obtain ⟨ra, hra⟩ := result a'; obtain ⟨rb, hrb⟩ := result b'
  have sa : p.seen c.arm64 a a' = some { params := va, old := va, result := ra } := by unfold Procedure.seen; rw [Ca.values, ea]; simp [hra, T.names_]
  have sb : p.seen c.arm64 b b' = some { params := vb, old := vb, result := rb } := by unfold Procedure.seen; rw [Cb.values, eb]; simp [hrb, T.names_]
  have same : ∀ e ∈ shown, ∀ v, Has defs { params := va, old := va, result := ra } e v ↔ Has defs { params := vb, old := vb, result := rb } e v := fun e he => values e he _ _ sa sb
  have rev := T.reveals shown hs
  unfold Same.reveals at rev
  simp only [Bool.and_eq_true, List.all_eq_true] at rev
  obtain ⟨open_, exprs⟩ := rev
  -- a parameter that is not hidden there is named here, and has one value in both calls
  have one {k : Nat} {x : Arg} (hk : ms[k]? = some x) (hid : c.hidden.contains x.name = false) :
      valueAt a a.mem x.place = valueAt b b.mem x.place ∧ ((∃ l el, x.place.1 = .list l el) ∨ x.place.1 = .unsigned 8) := by
    have hm : (x.name, k) ∈ (known p c names lens).names := by
      show _ ∈ names
      rw [P.names_eq]; exact List.mem_map.mpr ⟨(x, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk), rfl⟩
    have := open_ _ hm
    simp only [hid, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨hs, kd⟩ := this
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mapM_all wa _ (List.mem_map_of_mem (List.mem_of_getElem? hk)))
    have h1 : va[k]? = some v := by rw [mapM_get wa, List.getElem?_map, hk]; exact hv
    have h2 := (same _ (by simpa using hs) v).mp (Has.param h1)
    have h2 : vb[k]? = some v := by
      obtain ⟨g, hg⟩ := h2
      cases g with | zero => simp [eval] at hg | succ g => simpa only [eval] using hg
    have h3 : valueAt b b.mem x.place = some v := by rw [mapM_get wb, List.getElem?_map, hk] at h2; exact h2
    refine ⟨hv.trans h3.symm, kd.imp (fun h => ?_) fun h => ?_⟩
    · unfold Procedure.takesArray at h
      rw [P.kind hk] at h
      split at h
      · rename_i l el e; exact ⟨l, el, Option.some.inj e⟩
      · cases h
    · have := isKind_eq h; rw [P.kind hk] at this; exact Option.some.inj this
  refine ⟨Ca.here.trans Cb.here.symm, trace, sp, back, fun r hr => ?_, fun r l h hid => ?_, fun x r n h hid k hk => ?_, fun e he => ?_⟩
  · -- the registers that are not hidden
    rcases List.mem_cons.mp hr with rfl | hr
    · exact sp
    · obtain ⟨x, K, hz, hid⟩ := Ode.mem_of_cleanIn hr
      obtain ⟨k, y, hk, he⟩ := P.of_zip hz
      have arr := arrays k
      rw [P.array a hk, P.array b hk] at arr
      have plain {x' : String} {w r' : Nat} (hx : y.name = x') (he : ((x, K), r) = ((x', .number), r')) (reg : ((x', .number), r') ∈ y.given) (no : ∀ z l r1 rl, y ≠ .slice z l r1 rl) : c.hidden.contains y.name = false := by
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
          · rename_i z' l e
            cases e
            intro e
            cases eq_of_beq e
            obtain ⟨r2, hr2⟩ := P.of_args hm
            obtain ⟨j, y', hj, he'⟩ := P.of_zip hr2
            cases y' with
            | slice x2 l2 r3 rl2 =>
              simp only [Arg.given, List.mem_cons, Prod.mk.injEq, Ode.Kind.bytes.injEq, List.not_mem_nil, or_false, reduceCtorEq, and_false, false_and] at he'
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he'
              have : j = k := P.one hj hk (x := x) (K := .number) (r := rl2) (by simp [Arg.given]) reg
              subst this
              cases hk.symm.trans hj
              exact no _ _ _ _ rfl
            | fixed x2 ch n w r => cases ch <;> simp [Arg.given] at he'
            | _ => simp [Arg.given] at he'
          · simp
      cases y with
      | slice x' l' r' rl =>
        simp only [span, Arg.place, Kind.bytes, Nat.mul_one, Option.some.injEq, Prod.mk.injEq] at arr
        simp only [Arg.given, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact arr.1
        · exact arr.2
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
      | flag x' r' =>
        have he' := List.mem_singleton.mp he
        obtain ⟨_, kd⟩ := one hk (plain (w := 0) rfl he' List.mem_cons_self (by intros; simp))
        rcases kd with ⟨_, _, kd⟩ | kd <;> cases kd
  · -- arrays that are only read
    obtain ⟨k, x, hk, ⟨K, hg⟩, _, arr, n', w, _, w0, val⟩ := T.region h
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
    rw [(val a).1, (val b).1, ← h1, ← h2] at v
    have v := (List.map_inj_right (fun a b h => Int.ofNat_inj.mp (Val.int.inj h))).mp (Val.list.inj (Option.some.inj v))
    exact ⟨h2, fun i hi => by rw [← h1]; exact bytes_same w0 v (by rw [(val a).2]; exact hi)⟩
  · -- arrays that are changed
    obtain ⟨k', n', w, hk', rfl, w0, _, arr, _⟩ := T.run (.inr (Ode.mem_of_inoutsIn h))
    have := arrays k'
    rw [arr a, arr b] at this
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    have v := (one hk' (show c.hidden.contains x = false by simpa using hid)).1
    rw [valueAt_fixed, valueAt_fixed, ← this] at v
    have v := (List.map_inj_right (fun a b h => Int.ofNat_inj.mp (Val.int.inj h))).mp (Val.list.inj (Option.some.inj v))
    rw [← this]; exact bytes_same w0 v hk
  · -- what is computed
    have h := exprs e he
    obtain ⟨hv, h⟩ := h
    obtain ⟨e0, he0, h⟩ := List.any_eq_true.mp h
    have rel {s : State} {vs : List Val} {r : Option Val} (reg : ∀ r, s.reg r < 2 ^ 64) (was : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) :
        Related { known p c names lens with result := none } defs { params := vs, old := vs, result := r } (c.env s) :=
      P.related reg was was (fun _ h => h) (by intro x h; cases h)
    have dir {s t : State} {vs vt : List Val} {rs rt : Option Val} (Rs : Related { known p c names lens with result := none } defs { params := vs, old := vs, result := rs } (c.env s))
        (Rt : Related { known p c names lens with result := none } defs { params := vt, old := vt, result := rt } (c.env t))
        (to : ∀ v, Has defs { params := vs, old := vs, result := rs } e0 v → Has defs { params := vt, old := vt, result := rt } e0 v) (v : Ode.Val) (i : Ode.Value olds (c.env s) e v) : Ode.Value olds (c.env t) e v := by
      obtain ⟨n, rfl, hn⟩ := number_right Rs 64 h i
      have hn := to _ ((unchanged_has fun _ _ => rfl).mp hn)
      obtain ⟨m, hm⟩ := P.hasValue (olds := olds) t hv
      obtain ⟨m', e1, hm'⟩ := number_right Rt 64 h hm
      cases e1
      cases hn.unique ((unchanged_has fun _ _ => rfl).mp hm')
      exact hm
    exact fun v => ⟨dir (rel Ca.registers wa) (rel Cb.registers wb) (fun v => (same e0 he0 v).mp) v, dir (rel Cb.registers wb) (rel Ca.registers wa) (fun v => (same e0 he0 v).mpr) v⟩

/-- **Whoever keeps the restated contract keeps the contract of Accord 1**, where `restates` says yes. -/
theorem restates_kept (yes : restates p defs olds c = true) {world : List Ode.Program} {q : Ode.Program} (fits : q.fits) (meets : Ode.Meets world c olds q)
    (trace : Ode.TraceOk world c olds q) : p.Kept defs c.arm64 world q := by
  obtain ⟨names, lens, ms, T⟩ := restated yes
  refine ⟨⟨T.kinds, by rw [T.passed.there]; rfl⟩, fun s E n C => ?_, fun a Ea n b Eb m Ca Cb a' b' ra rb shown hs tr sp back arrays values => ?_⟩
  · obtain ⟨le, pre, clear⟩ := T.pre fits C
    have perm := T.perm (s := s) le
    exact ⟨c.perm s, perm.1, perm.2, Ode.SoundFn.RunsPlain.weaken (meets s clear pre) fun s' post => ⟨T.returned le post, T.ensured C post (T.returned le post)⟩⟩
  · obtain ⟨_, prea, cleara⟩ := T.pre fits Ca
    obtain ⟨_, preb, clearb⟩ := T.pre fits Cb
    exact (trace a b cleara prea clearb preb (T.alike Ca Cb hs tr sp back arrays values) a' b' ra rb).1

end
end Accord
