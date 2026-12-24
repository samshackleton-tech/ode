import Contracts
/-!
# What a verdict says of the processor

`Code`: the program whose instructions are the operations of E. `meets`: if `Keeps E`, then this program meets the contract, in the sense of `proof-core/Contract.lean`.
-/

namespace OdeVerify

open Ode (State Instr Program Perm Contract Def Piece SExpr Val Value RunsPlain Loaded Meets execAll)

/-- `p` is the function that the operations of E stand for: operation k is its instruction at byte `at' k`. -/
structure Code (E : Fn) (arm : Bool) (p : Program) (at' : Nat → Nat) (callee : String) : Prop where
  mach : E.mach = machine arm
  first : at' 0 = 0
  ins : ∀ pc, pc < E.n → ∃ i, p.fetch (p.base + at' pc) = some i ∧ i.next = at' (pc + 1) ∧ Is arm at' callee i.bind (E.op pc) (E.x pc) (E.y pc) (E.z pc) i.effect
  past : ∀ pc, pc < E.n → E.op pc = 20 → E.z pc = pc + 1

/-- What the table t says is returned, for the arguments in s. -/
def worth (arm : Bool) (t : List Nat) (s : State) : Nat :=
  if words.at t 3 = 0 then words.at t 4 % 1099511627776 else s.reg (num arm (param (machine arm) (words.at t 4 % 4)))

/-- The expression e says of the result what the table t says. -/
def Promises (arm : Bool) (t : List Nat) (e : SExpr) (defs : List Def) : Prop := ∀ s, Value defs ((asContract arm t e).env s) e (.int (worth arm t s))

/-- The function called, and that it keeps its contract. -/
structure Callee (E : Fn) (arm : Bool) (world : List Program) (pieces : List Piece) (defs : List Def) (callee : String) (q : Program) (e : SExpr) : Prop where
  found : Ode.findProgram world callee = some q
  fits : q.fits
  table : Plain E.cal
  says : Promises arm E.cal e defs
  meets : Meets world pieces (asContract arm E.cal e) defs q
  small : stack1 E.cal < 1099511627776

section
variable {arm : Bool} {t : List Nat} {e : SExpr}

theorem keeps_is : (asContract arm t e).keeps = if arm then Ode.calleeSavedArm else Ode.calleeSavedX86 := by cases arm <;> rfl
theorem keepsVec_is : (asContract arm t e).keepsVec = if arm then Ode.calleeSavedVecArm else [] := by cases arm <;> rfl
theorem stackAt_is (s : State) : (asContract arm t e).stackAt s = stack1 t - 1 := rfl
theorem slot_is : (asContract arm t e).slot = if arm then 0 else 8 := rfl

/-- What `Back` says at a return is what the contract promises. -/
theorem post_of {E : Fn} {defs : List Def} {base N pc : Nat} {at' : Nat → Nat} {s0 s s' : State} {m : M} (hm : E.mach = machine arm) (T : Plain E.own) (V : Promises arm E.own e defs) (hN : N = stack1 E.own - 1)
    {old : M} {top : Nat} (R : Rep arm base at' s0 N pc m s) (rg : InRange E.mach E.own (view arm N top 32 none old s0)) (B : Back E (view arm N top 32 none old s0) m) (fit : s0.reg 4 + (if arm then 0 else 8) < W64)
    (rip : s'.rip = (if arm then s.reg 30 else Ode.load s.mem (s0.reg 4) 8)) (sp : s'.reg 4 = s0.reg 4 + (if arm then 0 else 8)) (reg : ∀ r, r ≠ 4 → s'.reg r = s.reg r) (mem : s'.mem = s.mem) (vec : s'.vec = s.vec) :
    (asContract arm E.own e).post defs s0 s' := by
  have g : ∀ r, r < 32 → num arm r ≠ 4 → cfg_verify.is_kept E.mach r = 1 → s.reg (num arm r) = s0.reg (num arm r) := fun r h1 h2 h3 => by
    rw [R.reg r h1 h2, B.kept r h1 h3]; exact ite_eq_right h2
  have g0 : num arm 0 = 0 := by cases arm <;> rfl
  have r0 : s'.reg 0 = worth arm E.own s0 := by
    rw [reg 0 (by decide)]
    have := R.reg 0 (by decide) (by rw [g0]; decide)
    rw [g0] at this
    rw [this, B.result]; unfold Result worth
    split
    · rfl
    · rw [hm]; exact ite_eq_right (param_free (Nat.mod_lt _ (by decide)))
  refine ⟨?_, by rw [slot_is]; exact sp, fun r hr => ?_, fun a h1 h2 => ?_, fun e' he => ?_, fun r => ?_, ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, fun r hr => ?_, ?_, (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
  · rw [rip]; unfold Contract.backTo
    show _ = if arm then s0.reg 30 else Ode.load s0.mem (s0.reg 4) 8
    cases arm
    · exact Ode.load_congr _ _ _ _ fun x h1 _ => R.mem x (.inr h1)
    · exact g 30 (by decide) (by decide) (by rw [hm]; decide)
  · rw [keeps_is] at hr
    cases arm
    · have h : r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by simpa [Ode.calleeSavedX86] using hr
      have h4 : r ≠ 4 := by omega
      rw [reg r h4]
      exact g r (by omega) h4 (by rw [hm]; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    · have h : 19 ≤ r ∧ r ≤ 29 := by
        have h : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by simpa [Ode.calleeSavedArm] using hr
        omega
      have e := num_same (arm := true) (r := r) (by omega) (by omega)
      have := g r (by omega) (by rw [e]; omega) (by rw [hm]; unfold cfg_verify.is_kept machine; rw [ite_eq_right (by decide), ite_eq_left ⟨h.1, by omega⟩])
      rw [reg r (by omega)]; rwa [e] at this
  · rw [mem]
    refine R.mem a ?_
    have h : ¬(s0.reg 4 - N ≤ a ∧ a < s0.reg 4) := by
      intro ⟨c1, c2⟩
      have : (asContract arm E.own e).inFrame s0 a = true := by
        unfold Contract.inFrame; rw [stackAt_is, ← hN]; simp [show Ode.RSP = 4 from rfl, c1, c2]
      rw [h1] at this; cases this
    omega
  · cases he
    show Value defs _ _ (.int (s'.reg 0 : Int)); rw [r0]; exact V s0
  · by_cases h : r = 4
    · rw [h, sp]; exact fit
    · rw [reg r h]; exact R.small r
  · rw [keepsVec_is] at hr
    cases arm
    · cases hr
    · have h : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by simpa [Ode.calleeSavedVecArm] using hr
      rw [vec]; exact R.vec rfl r (by omega) (by omega)
  · show ((if words.at E.own 9 = 0 then {} else ⟨words.at E.own 10, some (words.at E.own 11 + 1)⟩ : Ode.ResultRange)).contains (s'.reg 0)
    rw [r0]
    by_cases h9 : words.at E.own 9 = 0
    · rw [ite_eq_left h9]; exact Ode.ResultRange.full _
    · rw [ite_eq_right h9]
      suffices h : words.at E.own 10 ≤ worth arm E.own s0 ∧ worth arm E.own s0 ≤ words.at E.own 11 from ⟨h.1, fun n hn => by cases hn; exact Nat.lt_succ_of_le h.2⟩
      unfold worth
      split
      next h3 => exact T.number h9 h3
      next h3 =>
        have hk : words.at E.own 4 % 4 < 4 := Nat.mod_lt _ (by decide)
        obtain ⟨a, b, c⟩ := T.param h9 h3
        have d := rg _ hk a
        rw [hm, show (view arm N top 32 none old s0).g (param (machine arm) (words.at E.own 4 % 4)) = s0.reg (num arm (param (machine arm) (words.at E.own 4 % 4))) from ite_eq_right (param_free hk)] at d
        exact ⟨Nat.le_trans b d.1, Nat.le_trans d.2 c⟩

/-! ## A call -/

/-- `sc`: the state in which the function called begins, `s` being that at the call. -/
structure Entered (arm : Bool) (next : Nat) (q : Program) (s sc : State) : Prop where
  rip : sc.rip = q.base
  sp : sc.reg 4 = s.reg 4 - (if arm then 0 else 8)
  link : arm = true → sc.reg 30 = next
  back : arm = false → Ode.load sc.mem (sc.reg 4) 8 = next
  reg : ∀ r, r ≠ 4 → (arm = true → r ≠ 30) → sc.reg r = s.reg r
  small : ∀ r, sc.reg r < W64
  mem : ∀ a, a + (if arm then 0 else 8) < s.reg 4 ∨ s.reg 4 ≤ a → sc.mem a = s.mem a
  vec : sc.vec = s.vec
  data : sc.data = s.data
  trace : sc.trace = s.trace ++ (s.rip, 0) :: (if arm then [] else [(s.reg 4 - 8, 8)])

theorem Entered.of_call {at' : Nat → Nat} {callee : String} {x y z : Nat} (p q : Program) (i : Instr) (s : State) (I : Is arm at' callee i.bind 23 x y z i.effect) (small : ∀ r, s.reg r < W64) (room : arm = false → 8 ≤ s.reg 4)
    (fit : p.base + i.next < W64) : Ode.callTarget i = some callee ∧ Ode.callLink i = (if arm then some 30 else none) ∧ Entered arm (p.base + i.next) q s (Ode.afterCall p q i s) := by
  generalize he : i.effect = eff at I
  cases I with
  | bin hf => omega
  | binI hf => omega
  | call ha hb =>
    have hl : Ode.callLink i = none := by unfold Ode.callLink; rw [he]
    refine ⟨by unfold Ode.callTarget; rw [he]; exact hb, by rw [hl, ha]; rfl, ?_⟩
    have room := room ha
    rw [Ode.afterCall_stack hl]
    constructor
    · rfl
    · rw [ha]; rfl
    · intro h; rw [ha] at h; cases h
    · intro _; exact Ode.load_store_same _ _ _ _ fit
    · intro r h _; exact ite_eq_right h
    · intro r; show (if r = Ode.RSP then s.reg Ode.RSP - 8 else s.reg r) < W64
      split
      · have := small 4; show s.reg 4 - 8 < W64; omega
      · exact small r
    · intro a h; rw [ha] at h; exact Ode.store_other _ _ _ _ _ (by show a < s.reg 4 - 8 ∨ s.reg 4 - 8 + 8 ≤ a; simp only [Bool.false_eq_true, ↓reduceIte] at h; omega)
    · rfl
    · rfl
    · rw [ha]; rfl
  | callLink ha hb =>
    have h30 : Ode.regIndex "x30" = some 30 := by decide
    have hl : Ode.callLink i = some 30 := by unfold Ode.callLink; rw [he]; exact h30
    refine ⟨by unfold Ode.callTarget; rw [he]; exact hb, by rw [hl, ha]; rfl, ?_⟩
    rw [Ode.afterCall_link hl]
    constructor
    · rfl
    · rw [ha]; rfl
    · intro _; exact Nat.mod_eq_of_lt (by rw [M64_is]; exact fit)
    · intro h; rw [ha] at h; cases h
    · intro r _ h; exact ite_eq_right (h ha)
    · intro r; show (if r = 30 then (p.base + i.next) % Ode.M64 else s.reg r) < W64
      split
      · rw [M64_is]; exact Nat.mod_lt _ (by decide)
      · exact small r
    · intro a _; rfl
    · rfl
    · rfl
    · rw [ha]; rfl

/-- The function's frame and the address to return to, which nothing of the program lies in. -/
def Apart (world : List Program) (pieces : List Piece) (s0 : State) (N slot : Nat) : Prop := ∀ a, Ode.Fixed world pieces s0 a → ¬(s0.reg 4 ≤ a + N ∧ a < s0.reg 4 + slot)

theorem apart_of {world : List Program} {pieces : List Piece} {s0 : State} (h : (asContract arm t e).clear world pieces s0) : Apart world pieces s0 (stack1 t - 1) (if arm then 0 else 8) := by
  intro a fa ⟨h1, h2⟩
  obtain ⟨c1, -, c3⟩ := h a fa
  rcases Nat.lt_or_ge a (s0.reg 4) with h | h
  · have : (asContract arm t e).inFrame s0 a = true := by
      unfold Contract.inFrame; rw [stackAt_is]; simp only [show Ode.RSP = 4 from rfl, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [c1] at this; cases this
  · exact c3 ⟨h, h2⟩

theorem clear_of {world : List Program} {pieces : List Piece} {s0 : State} (T : Plain t) (h : Apart world pieces s0 (stack1 t - 1) (if arm then 0 else 8)) (room : stack1 t - 1 ≤ s0.reg 4) :
    (asContract arm t e).clear world pieces s0 := by
  intro a fa
  have h := h a fa
  refine ⟨?_, ?_, fun ⟨c1, c2⟩ => h ⟨Nat.le_trans c1 (Nat.le_add_right _ _), c2⟩⟩
  · unfold Contract.inFrame; rw [stackAt_is]
    cases c : (decide (s0.reg Ode.RSP - (stack1 t - 1) ≤ a) && decide (a < s0.reg Ode.RSP))
    · rfl
    · simp only [show Ode.RSP = 4 from rfl, Bool.and_eq_true, decide_eq_true_eq] at c; exact absurd ⟨by omega, by omega⟩ h
  · unfold Contract.inOut; rw [(no_runs T).2.1]; rfl

/-- The conditions of `odeverify` for a contract of numbers alone. -/
theorem pre_of {p : Program} {s : State} (T : Plain t) (rip : s.rip = p.base) (small : ∀ r, s.reg r < W64) (room : stack1 t - 1 ≤ s.reg 4) (fit : s.reg 4 + (if arm then 0 else 8) < W64) (fits : p.fits)
    (al : s.reg 4 % (if arm then 16 else 8) = 0)
    (rg : ∀ k, k < 4 → words.at t (12 + 4 * k + 1) ≠ 0 → words.at t (12 + 4 * k + 2) % 1099511627776 ≤ s.reg (num arm (param (machine arm) k)) ∧
      s.reg (num arm (param (machine arm) k)) ≤ words.at t (12 + 4 * k + 3) % 1099511627776) : (asContract arm t e).pre p s := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := no_runs (arm := arm) (e := e) T
  refine ⟨rip, small, room, fit, fits, (fun r l h => by rw [n1] at h; cases h), (fun x r n h => by rw [n2] at h; cases h), by rw [n2]; exact List.Pairwise.nil, (fun x r n h => by rw [n3] at h; cases h),
    fun x b h r hr => ?_, fun x k h r hr => ?_, al, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  · obtain ⟨k, hk, hf, hg⟩ := of_params h
    cases hg
    rw [regOf_called T hk] at hr; cases hr
    exact Nat.lt_succ_of_le (rg k (Nat.lt_of_lt_of_le hk T.few) (by simpa using hf)).2
  · obtain ⟨j, hj, hf, hg⟩ := of_params h
    cases hg
    rw [regOf_called T hj] at hr; cases hr
    simp only [Bool.and_eq_true, bne_iff_ne] at hf
    exact (rg j (Nat.lt_of_lt_of_le hj T.few) hf.1).1

/-! ## The run -/

/-- What holds at a function's entry, for as long as it runs: `s0` is the state there. -/
structure Began (arm : Bool) (t : List Nat) (e : SExpr) (world : List Program) (pieces : List Piece) (p : Program) (s0 : State) : Prop where
  table : Plain t
  room : stack1 t - 1 ≤ s0.reg 4
  fit : s0.reg 4 + (if arm then 0 else 8) < W64
  even : s0.reg 4 % (if arm then 16 else 8) = 0
  fits : p.fits
  loaded : Loaded pieces s0
  apart : Apart world pieces s0 (stack1 t - 1) (if arm then 0 else 8)

variable {E : Fn} {callee : String} {world : List Program} {pieces : List Piece} {defs defs' : List Def} {p q : Program} {at' : Nat → Nat} {s0 s : State} {m : M} {pc : Nat} {e' : SExpr}

theorem Loaded.keep {pieces : List Piece} {s s' : State} (h : Loaded pieces s) (hd : s'.data = s.data) (hm : ∀ a, Ode.inPieces pieces s a = true → s'.mem a = s.mem a) : Loaded pieces s' := by
  intro k pc hk
  obtain ⟨h1, h2, h3⟩ := h k pc hk
  rw [hd]
  refine ⟨h1, h2, fun j hj => ?_⟩
  rw [hm _ (Ode.inPieces_iff.mpr ⟨k, pc, hk, Nat.le_add_right _ _, by omega⟩)]; exact h3 j hj

/-- The function called begins as its contract asks. -/
theorem callee_begins (B : Began arm E.own e world pieces p s0) (C : Callee E arm world pieces defs' callee q e') (hm : E.mach = machine arm)
    (R : Rep arm p.base at' s0 (stack1 E.own - 1) pc m s) (rg : InRange E.mach E.cal m) (st : 8 * (32 - m.sp) + cfg_verify.link_bytes E.mach + stack1 E.cal % 1099511627776 ≤ stack1 E.own)
    {next : Nat} {sc : State} (I : Entered arm next q s sc) :
    Loaded pieces sc ∧ (asContract arm E.cal e').clear world pieces sc ∧ (asContract arm E.cal e').pre q sc ∧
      s0.reg 4 + (stack1 E.cal - 1) ≤ sc.reg 4 + (stack1 E.own - 1) ∧ sc.reg 4 + (if arm then 0 else 8) = s.reg 4 ∧ s.reg 4 ≤ s0.reg 4 := by
  have hs := C.table.stack; have hs' := C.small; have ho := B.table.stack
  have sp := R.sp; have us := R.used; have tp := R.top; have room := B.room
  rw [Nat.mod_eq_of_lt hs'] at st
  have lk : cfg_verify.link_bytes E.mach = (if arm then 0 else 8) := by rw [hm]; cases arm <;> decide
  rw [lk] at st
  have i4 := I.sp
  have low : s0.reg 4 + (stack1 E.cal - 1) ≤ sc.reg 4 + (stack1 E.own - 1) := by rw [i4]; cases arm <;> simp only [Bool.false_eq_true, ↓reduceIte] at st ⊢ <;> omega
  have up : sc.reg 4 + (if arm then 0 else 8) = s.reg 4 := by rw [i4]; cases arm <;> simp only [Bool.false_eq_true, ↓reduceIte] at st ⊢ <;> omega
  have dt : sc.data = s0.data := I.data.trans R.data
  have ip : ∀ a, Ode.inPieces pieces sc a = Ode.inPieces pieces s0 a := Ode.inPieces_data dt
  refine ⟨Loaded.keep B.loaded dt fun a ha => ?_, ?_, ?_, low, up, by omega⟩
  · have h := B.apart a (.inl ha)
    rw [I.mem a (by cases arm <;> simp only [Bool.false_eq_true, ↓reduceIte] at h st ⊢ <;> omega), R.mem a (by omega)]
  · refine clear_of C.table (fun a fa ⟨h1, h2⟩ => ?_) (by omega)
    refine B.apart a ?_ ⟨by omega, by rw [up] at h2; omega⟩
    rcases fa with h | h
    · exact .inl (by rw [← ip]; exact h)
    · exact .inr h
  · have ev := B.even; have re := R.even
    refine pre_of C.table I.rip I.small (by omega) (by rw [up]; exact R.small 4) C.fits ?_ fun k hk hr => ?_
    · cases arm
      · simp only [Bool.false_eq_true, ↓reduceIte] at ev up ⊢; omega
      · simp only [↓reduceIte] at ev up ⊢; have := re rfl; omega
    · have f := param_free (arm := arm) hk
      have f30 : arm = true → num arm (param (machine arm) k) ≠ 30 := by
        intro ha; subst ha
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have lt : param (machine arm) k < 32 := arg_reg_lt _ hk
      rw [I.reg _ f f30, R.reg _ lt f]
      have := rg k hk hr
      rw [hm] at this; exact this

/-- The function called has returned as its contract says, and this one goes on. -/
theorem Callee.returns (C : Callee E arm world pieces defs' callee q e') (hm : E.mach = machine arm)
    (R : Rep arm p.base at' s0 (stack1 E.own - 1) pc m s) {sc s1 s2 : State} (I : Entered arm (p.base + at' (pc + 1)) q s sc)
    (low : s0.reg 4 + (stack1 E.cal - 1) ≤ sc.reg 4 + (stack1 E.own - 1)) (up : sc.reg 4 + (if arm then 0 else 8) = s.reg 4) (le : s.reg 4 ≤ s0.reg 4)
    (P : (asContract arm E.cal e').post defs' sc s1) (hd : s1.data = sc.data) (reg : s2.reg = s1.reg) (mem : s2.mem = s1.mem) (vec : s2.vec = s1.vec) (data : s2.data = s1.data) (rip : s2.rip = s1.rip) :
    ∃ m1, Called E m m1 ∧ m1.sp = m.sp ∧ Rep arm p.base at' s0 (stack1 E.own - 1) (pc + 1) m1 s2 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, p8, -, -, -⟩ := P
  have sp := R.sp; have tp := R.top; have us := R.used
  rw [slot_is] at p2
  have h4 : s1.reg 4 = s.reg 4 := by rw [← up]; exact p2
  have out : ∀ a, a + (stack1 E.cal - 1) < sc.reg 4 ∨ sc.reg 4 ≤ a → s1.mem a = sc.mem a := fun a h => by
    refine p4 a ?_ (by unfold Contract.inOut; rw [(no_runs C.table).2.1]; rfl)
    unfold Contract.inFrame; rw [stackAt_is]
    cases c : (decide (sc.reg Ode.RSP - (stack1 E.cal - 1) ≤ a) && decide (a < sc.reg Ode.RSP))
    · rfl
    · simp only [show Ode.RSP = 4 from rfl, Bool.and_eq_true, decide_eq_true_eq] at c; omega
  have above : ∀ a, s.reg 4 ≤ a → s1.mem a = s.mem a := fun a h => by rw [out a (.inr (by omega)), I.mem a (.inr h)]
  have ld : ∀ i, m.sp ≤ i → i < 32 → 8 * (32 - i) ≤ stack1 E.own - 1 → Ode.load s1.mem (s0.reg 4 - 8 * (32 - i)) 8 = m.sl i := fun i h1 h2 h3 => by
    rw [← R.slot i h2 h3]; exact Ode.load_congr _ _ _ _ fun a ha _ => above a (by omega)
  have g0 : num arm 0 = 0 := by cases arm <;> rfl
  refine ⟨view arm (stack1 E.own - 1) (s0.reg 4) m.sp none m s1, ⟨rfl, fun i hi => ?_, fun r hr ho => ?_, ?_, fun r => ?_, fun i => ?_⟩, rfl, ?_⟩
  · show (if i < 32 ∧ _ then _ else _) = _
    split
    next h => exact ld i hi h.1 h.2
    next h => rfl
  · show (if num arm r = 4 then m.g r else s1.reg (num arm r)) = m.g r
    split
    · rfl
    next h =>
      cases arm
      · have hr' : r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
          have h : r ≠ 4 := h
          rw [hm] at ho; unfold cfg_verify.outlives_call machine at ho
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          split at ho
          · omega
          · cases ho
        have hk : r ∈ (asContract false E.cal e').keeps := by rw [keeps_is]; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        show s1.reg r = m.g r
        rw [p3 r hk, I.reg r h (fun h => by cases h)]; exact R.reg r hr h
      · have hr' : 19 ≤ r ∧ r ≤ 29 := by
          rw [hm] at ho; unfold cfg_verify.outlives_call machine at ho
          rw [ite_eq_right (by decide)] at ho
          split at ho
          · assumption
          · cases ho
        have hk : r ∈ (asContract true E.cal e').keeps := by
          rw [keeps_is]; show r ∈ Ode.calleeSavedArm; simp only [Ode.calleeSavedArm, List.mem_cons, List.not_mem_nil, or_false]; omega
        have e := num_same (arm := true) (r := r) (by omega) (by omega)
        have := R.reg r hr h
        rw [e] at this ⊢
        rw [p3 r hk, I.reg r (by omega) (fun _ => by omega)]; exact this
  · show (if num arm 0 = 4 then m.g 0 else s1.reg (num arm 0)) = _
    rw [g0, ite_eq_right (by decide)]
    have v := (p5 e' rfl).unique (C.says sc)
    have v : s1.reg 0 = worth arm E.cal sc := by injection v with v; exact Int.ofNat.inj v
    rw [v]; unfold worth Result
    split
    · rfl
    · have hk : words.at E.cal 4 % 4 < 4 := Nat.mod_lt _ (by decide)
      have f := param_free (arm := arm) hk
      have f30 : arm = true → num arm (param (machine arm) (words.at E.cal 4 % 4)) ≠ 30 := by
        intro ha; subst ha
        generalize words.at E.cal 4 % 4 = k at hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have lt : param (machine arm) (words.at E.cal 4 % 4) < 32 := arg_reg_lt _ hk
      rw [I.reg _ f f30, R.reg _ lt f, hm]
  · show (if num arm r = 4 then m.g r else s1.reg (num arm r)) < W64
    split
    · exact R.tame.1 r
    · exact p6 _
  · show (if i < 32 ∧ _ then _ else _) < W64
    split
    · exact load_lt8 _ _
    · exact R.tame.2 i
  · refine ⟨?_, fun r hr h => by rw [reg]; exact (ite_eq_right h).symm, by rw [reg, h4]; exact sp, tp, us, R.even, fun i h1 h2 => by rw [mem]; exact (ite_eq_left ⟨h1, h2⟩).symm, (fun _ _ h => by cases h), fun r => by rw [reg]; exact p6 r,
      ⟨fun r => ?_, fun i => ?_⟩, fun a h => ?_, fun ha r h1 h2 => ?_, by rw [data, hd, I.data, R.data]⟩
    · rw [rip, p1]; unfold Contract.backTo
      show (if arm then sc.reg 30 else Ode.load sc.mem (sc.reg 4) 8) = _
      cases arm
      · exact I.back rfl
      · exact I.link rfl
    · show (if num arm r = 4 then m.g r else s1.reg (num arm r)) < W64
      split
      · exact R.tame.1 r
      · exact p6 _
    · show (if i < 32 ∧ _ then _ else _) < W64
      split
      · exact load_lt8 _ _
      · exact R.tame.2 i
    · rw [mem, out a (by omega), I.mem a (by cases arm <;> simp only [Bool.false_eq_true, ↓reduceIte] at up ⊢ <;> omega)]; exact R.mem a h
    · subst ha
      have hk : r ∈ (asContract true E.cal e').keepsVec := by
        rw [keepsVec_is]; show r ∈ Ode.calleeSavedVecArm; simp only [Ode.calleeSavedVecArm, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [vec, p8 r hk, I.vec]; exact R.vec rfl r h1 h2

theorem in_frame {s : State} {a : Nat} : (asContract arm t e).inFrame s a = true ↔ s.reg 4 ≤ a + (stack1 t - 1) ∧ a < s.reg 4 := by
  unfold Contract.inFrame; rw [stackAt_is]; simp only [show Ode.RSP = 4 from rfl, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Its own stack, and the address to return to. -/
theorem own_stack : Mine ((asContract arm t e).perm pieces s0) s0 (stack1 t - 1) := fun a h1 h2 => by
  constructor <;> simp [Contract.perm, in_frame.mpr ⟨h1, h2⟩]
theorem own_slot : ∀ a, s0.reg 4 ≤ a → a < s0.reg 4 + (if arm then 0 else 8) → ((asContract arm t e).perm pieces s0).read a = true := fun a h1 h2 => by
  have h : (decide (s0.reg 4 ≤ a) && decide (a < s0.reg 4 + (asContract arm t e).slot)) = true := by rw [slot_is]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
  show ((((asContract arm t e).inFrame s0 a || (decide (s0.reg 4 ≤ a) && decide (a < s0.reg 4 + (asContract arm t e).slot))) || _) || _ || _) = true
  rw [h]; simp

theorem fits_at {rip : Nat} {i : Instr} (hf : p.fits) (h : p.fetch rip = some i) : p.base + i.next < W64 := by
  unfold Program.fetch at h
  split at h
  · cases h
  · have := hf (rip - p.base, i) (Ode.lookup_mem h); rw [M64_is] at this; exact this

/-- What the function called may touch, this one may. -/
theorem callee_perm (T : Plain E.cal) {sc : State} (hd : sc.data = s0.data) (low : s0.reg 4 + (stack1 E.cal - 1) ≤ sc.reg 4 + (stack1 E.own - 1)) (up : sc.reg 4 + (if arm then 0 else 8) ≤ s0.reg 4) :
    (∀ a, ((asContract arm E.cal e').perm pieces sc).read a = true → ((asContract arm E.own e).perm pieces s0).read a = true) ∧
      ∀ a, ((asContract arm E.cal e').perm pieces sc).write a = true → ((asContract arm E.own e).perm pieces s0).write a = true := by
  obtain ⟨n1, n2, n3, n4, -⟩ := no_runs (arm := arm) (e := e') T
  have mine : ∀ a, sc.reg 4 ≤ a + (stack1 E.cal - 1) → a < sc.reg 4 + (if arm then 0 else 8) → (asContract arm E.own e).inFrame s0 a = true := fun a h1 h2 => in_frame.mpr ⟨by omega, by omega⟩
  constructor
  · intro a h
    simp only [Contract.perm, Contract.inFixed, n1, n3, n4, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · have := in_frame.mp h; simp [Contract.perm, mine a (by omega) (by omega)]
    · have h2 : a < sc.reg 4 + (if arm then 0 else 8) := by rw [← slot_is (arm := arm) (t := E.cal) (e := e')]; exact h.2
      simp [Contract.perm, mine a (Nat.le_trans h.1 (Nat.le_add_right _ _)) h2]
    · rw [Ode.inPieces_data hd] at h; exact Ode.perm_read_pieces h
  · intro a h
    simp only [Contract.perm, Contract.inOut, n2, List.any_nil, Bool.or_false] at h
    have := in_frame.mp h; simp [Contract.perm, mine a (by omega) (by omega)]

/-- **Where the code keeps its contract in the sense of `Meaning.lean`, the processor's runs do as `odeverify`'s contract says.** -/
theorem runs (K : Code E arm p at' callee) (B : Began arm E.own e world pieces p s0) (V : Promises arm E.own e defs) (C : (∃ pc, pc < E.n ∧ E.op pc = 23) → ∃ q defs' e', Callee E arm world pieces defs' callee q e')
    {old : M} (rg : InRange E.mach E.own (view arm (stack1 E.own - 1) (s0.reg 4) 32 none old s0)) {pc : Nat} {m : M} (S : Safe E (Back E (view arm (stack1 E.own - 1) (s0.reg 4) 32 none old s0)) pc m) :
    ∀ s, Rep arm p.base at' s0 (stack1 E.own - 1) pc m s → RunsPlain world ((asContract arm E.own e).perm pieces s0) p ((asContract arm E.own e).post defs s0) s := by
  have mine : Mine ((asContract arm E.own e).perm pieces s0) s0 (stack1 E.own - 1) := own_stack
  have fit := B.fit
  have top : s0.reg 4 < W64 := by omega
  have al : arm = true → s0.reg 4 % 16 = 0 := fun h => by have := B.even; rw [h] at this; exact this
  induction S with
  | back hpc hop q =>
    rename_i pc m
    intro s R
    obtain ⟨i, hf, hn, I⟩ := K.ins pc hpc
    rw [hop] at I
    have ex := fun u => sim_ret p i u (own_slot (t := E.own) (e := e) (pieces := pieces)) fit R q.sp I
    refine RunsPlain.step _ p _ s i (by rw [R.rip]; exact hf) (fun u h => ?_) (fun u s' h => ?_) (fun u s' h => ?_)
    · obtain ⟨s1, h1, -⟩ := ex u; rw [h] at h1; cases h1
    · obtain ⟨s1, h1, -⟩ := ex u; rw [h] at h1; cases h1
    · obtain ⟨s1, h1, a1, a2, a3, a4, a5, -, -⟩ := ex u
      rw [h] at h1; cases h1
      exact post_of K.mach B.table V rfl R rg q fit a1 a2 a3 a4 a5
  | on hpc hop can next ih =>
    rename_i pc m
    intro s R
    obtain ⟨i, hf, hn, I⟩ := K.ins pc hpc
    have hf : p.fetch s.rip = some i := by rw [R.rip]; exact hf
    -- an instruction of this function itself: it does what the operation does
    have own : ∀ {t pc' m'}, Goes E pc m t pc' m' → (∀ u, ∃ s', Ode.exec ((asContract arm E.own e).perm pieces s0) p i u s = some (.next s') ∧ Rep arm p.base at' s0 (stack1 E.own - 1) pc' m' s') →
        RunsPlain world ((asContract arm E.own e).perm pieces s0) p ((asContract arm E.own e).post defs s0) s := fun g ex => by
      refine RunsPlain.step _ p _ s i hf (fun u h => ?_) (fun u s' h => ?_) (fun u s' h => ?_)
      · obtain ⟨s1, h1, -⟩ := ex u; rw [h] at h1; cases h1
      · obtain ⟨s1, h1, R'⟩ := ex u; rw [h] at h1; cases h1; exact ih _ _ _ g s' R'
      · obtain ⟨s1, h1, -⟩ := ex u; rw [h] at h1; cases h1
    unfold Can at can
    split at can
    next h20 =>
      cases hfl : m.fl with
      | none => exact absurd hfl can
      | some f =>
        refine own (.branch h20 hfl) fun u => ?_
        rw [h20] at I
        obtain ⟨s1, h1, R1, -⟩ := sim_branch p rfl i u R hn (K.past pc hpc h20) I hfl
        exact ⟨s1, h1, R1⟩
    next h20 =>
    split at can
    next h22 =>
      refine own (.jump h22) fun u => ?_
      rw [h22] at I
      obtain ⟨s1, h1, R1, -⟩ := sim_jump p rfl i u R I
      exact ⟨s1, h1, R1⟩
    next h22 =>
    split at can
    next h23 =>
      obtain ⟨q, defs', e', D⟩ := C ⟨pc, hpc, h23⟩
      obtain ⟨rg, st⟩ := can
      rw [h23] at I
      have hs := D.table.stack; have sp := R.sp; have us := R.used; have room := B.room
      have lk : cfg_verify.link_bytes E.mach = (if arm then 0 else 8) := by rw [K.mach]; cases arm <;> decide
      have room8 : arm = false → 8 ≤ s.reg 4 ∧ s0.reg 4 + 8 ≤ s.reg 4 + (stack1 E.own - 1) := fun h => by
        have st := st; rw [lk, h, Nat.mod_eq_of_lt D.small] at st; simp only [Bool.false_eq_true, ↓reduceIte] at st; omega
      obtain ⟨hc, hl, I⟩ := Entered.of_call p q i s I R.small (fun h => (room8 h).1) (fits_at B.fits hf)
      rw [hn] at I
      obtain ⟨sc, hsc⟩ : ∃ sc, sc = Ode.afterCall p q i s := ⟨_, rfl⟩
      rw [← hsc] at I
      obtain ⟨l1, l2, l3, low, up, le⟩ := callee_begins B D K.mach R rg st I
      obtain ⟨rd, wr⟩ := callee_perm (arm := arm) (e := e) (e' := e') (pieces := pieces) D.table (I.data.trans R.data) low (by omega)
      have M := Ode.runsPlain_data (D.meets sc l1 l2 l3)
      refine RunsPlain.call _ p _ s i callee q _ _ (asContract arm E.cal e').keeps hf hc D.found (fun h => ?_) rd wr (by rw [← hsc]; exact M) (fun s' h r hr => ?_) (fun s' h => ?_)
      · have ha : arm = false := by rw [hl] at h; cases arm; rfl; cases h
        have := room8 ha
        exact ⟨this.1, Ode.allowed_of _ _ _ fun a h1 h2 => (mine a (by have : s.reg 4 - 8 ≤ a := h1; omega) (by have : a < s.reg 4 - 8 + 8 := h2; omega)).2⟩
      · rw [h.1.2.2.1 r hr]
        have hr' : r ≠ 4 ∧ (arm = true → r ≠ 30) := by
          rw [keeps_is] at hr
          cases arm
          · have h : r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by simpa [Ode.calleeSavedX86] using hr
            exact ⟨by omega, fun h => by cases h⟩
          · have h : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by simpa [Ode.calleeSavedArm] using hr
            exact ⟨by omega, fun _ => by omega⟩
        exact I.reg r hr'.1 hr'.2
      · obtain ⟨m1, cd, -, R1⟩ := D.returns K.mach R I low up le h.1 h.2 (s2 := Ode.backFrom (asContract arm E.cal e').keeps s s') rfl rfl rfl rfl rfl
        exact ih _ _ _ (.call h23 cd) _ R1
    next h23 =>
      obtain ⟨m', h1, h2⟩ := can
      refine own (.plain h1) fun u => ?_
      obtain ⟨s1, h3, R1, -⟩ := sim_plain p rfl i u mine B.room top al R hn I h1 (by omega)
      exact ⟨s1, h3, R1⟩

/-- A state of which nothing is asked. -/
def blank : M := ⟨fun _ => 0, 0, fun _ => 0, none⟩
theorem blank_small : (∀ r, blank.g r < W64) ∧ ∀ i, blank.sl i < W64 := ⟨fun _ => (by decide : 0 < W64), fun _ => (by decide : 0 < W64)⟩

/-- The state at the entry, on both sides. -/
theorem rep_entry {base N : Nat} (h0 : at' 0 = 0) (rip : s0.rip = base) (small : ∀ r, s0.reg r < W64) {m : M} (tame : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64) (hm : m = view arm N (s0.reg 4) 32 none blank s0) :
    Rep arm base at' s0 N 0 m s0 := by
  subst hm
  exact ⟨by rw [rip, h0]; rfl, fun r _ h => (ite_eq_right h).symm, rfl, Nat.le_refl _, Nat.zero_le _, fun _ => (by decide : 32 % 2 = 0), fun i h1 h2 => (ite_eq_left ⟨h1, h2⟩).symm, (fun _ _ h => by cases h), small, tame,
    fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

/-- Where `odeverify`'s conditions hold, both machines are at the entry. -/
theorem begins (K : Code E arm p at' callee) (T : Plain E.own) (ld : Loaded pieces s0) (cl : (asContract arm E.own e).clear world pieces s0) (pre : (asContract arm E.own e).pre p s0) :
    Began arm E.own e world pieces p s0 ∧ Entry E (view arm (stack1 E.own - 1) (s0.reg 4) 32 none blank s0) ∧
      Rep arm p.base at' s0 (stack1 E.own - 1) 0 (view arm (stack1 E.own - 1) (s0.reg 4) 32 none blank s0) s0 := by
  obtain ⟨rip, small, room, fit, fits, -, -, -, -, hb, hl, al, -⟩ := pre
  have al : s0.reg 4 % (if arm then 16 else 8) = 0 := al
  have en := entry_of (E := E) K.mach T small hb hl (stack1 E.own - 1) (s0.reg 4) blank blank_small
  exact ⟨⟨T, room, by rw [slot_is] at fit; rw [M64_is] at fit; exact fit, al, fits, ld, apart_of cl⟩, en, rep_entry K.first rip small en.small rfl⟩

/-- **What `Keeps` says is what `odeverify` means by meeting a contract.** -/
theorem meets (k : Keeps E) (K : Code E arm p at' callee) (T : Plain E.own) (V : Promises arm E.own e defs) (C : (∃ pc, pc < E.n ∧ E.op pc = 23) → ∃ q defs' e', Callee E arm world pieces defs' callee q e') :
    Meets world pieces (asContract arm E.own e) defs p := by
  intro s0 ld cl pre
  obtain ⟨B, en, R⟩ := begins K T ld cl pre
  exact runs K B V C en.args (k.1 _ en) s0 R

end

end OdeVerify
