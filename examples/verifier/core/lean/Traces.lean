import Meets
import SoundTrace
/-!
# What can be observed

`Both`: a run on both machines at once. Two of them that show the same events of `Meaning.lean`, from states that agree in the stack pointer and in
the trace so far, show the same on the processor: the function called sees to its own part, since it is given the same numbers where they may show.
-/

namespace OdeVerify

open Ode (State Instr Program Perm Contract Def Piece SExpr Val Value RunsPlain Loaded Meets TraceOk EndsP)

/-- A run on both machines at once, from operation pc in the states m and s to the return, in the state z. -/
inductive Both (E : Fn) (arm : Bool) (p q : Program) (at' : Nat → Nat) (world : List Program) (pieces : List Piece) (e' : SExpr) (s0 : State) : Nat → M → State → List Ev → State → Prop where
  | back {pc : Nat} {m : M} {s z : State} : E.op pc = 18 → Rep arm p.base at' s0 (stack1 E.own - 1) pc m s → z.trace = s.trace ++ (p.base + at' pc, 0) :: (if arm then [] else [(s0.reg 4, 8)]) →
      Both E arm p q at' world pieces e' s0 pc m s [.at pc] z
  | on {pc pc' : Nat} {m m' : M} {s s' z : State} {t t' : List Ev} : E.op pc ≠ 18 → E.op pc ≠ 23 → Rep arm p.base at' s0 (stack1 E.own - 1) pc m s → Goes E pc m t pc' m' →
      s'.trace = s.trace ++ t.flatMap (seen p.base at' (s0.reg 4)) → Both E arm p q at' world pieces e' s0 pc' m' s' t' z → Both E arm p q at' world pieces e' s0 pc m s (t ++ t') z
  | call {pc : Nat} {m m' : M} {s sc s1 s' z : State} {t' : List Ev} : pc < E.n → E.op pc = 23 → Rep arm p.base at' s0 (stack1 E.own - 1) pc m s → Called E m m' → Entered arm (p.base + at' (pc + 1)) q s sc →
      Loaded pieces sc → (asContract arm E.cal e').clear world pieces sc → (asContract arm E.cal e').pre q sc → EndsP world q sc.plain s1 → s'.trace = s1.trace →
      Both E arm p q at' world pieces e' s0 (pc + 1) m' s' t' z → Both E arm p q at' world pieces e' s0 pc m s ([.at pc, .call (shown E.mach E.cal m)] ++ t') z

section
variable {arm : Bool} {t : List Nat} {e e' : SExpr} {E : Fn} {callee : String} {world : List Program} {pieces : List Piece} {defs defs' : List Def} {p q : Program} {at' : Nat → Nat} {s0 s : State} {m : M} {pc : Nat}

/-- What an instruction does, on the machine without marks. -/
theorem plain_exec {perm : Perm} {i : Instr} {u : Nat → Nat} {o : Ode.Outcome} (h : Ode.exec perm p i u s = some o) : Ode.execP Perm.all p i u s.plain = some o.plain := by
  rw [Ode.exec_plain, Ode.exec_all h]; rfl

theorem same_instr {i i2 : Instr} (h : p.fetch s.rip = some i) (h2 : p.fetch s.plain.rip = some i2) : i2 = i := by
  rw [show s.plain.rip = s.rip from rfl, h] at h2; exact (Option.some.inj h2).symm

/-- A run that ends, from an instruction that goes on; from a return; from a call. -/
theorem ends_next {perm : Perm} {i : Instr} {P : State → Prop} (hf : p.fetch s.rip = some i) (ex : ∀ u, ∃ s', Ode.exec perm p i u s = some (.next s') ∧ P s') {z : State} (R : EndsP world p s.plain z) :
    ∃ s', P s' ∧ EndsP world p s'.plain z := by
  cases R with
  | ret _ _ i2 u s' hf2 hx =>
    cases same_instr hf hf2
    obtain ⟨s1, h1, -⟩ := ex u; rw [plain_exec h1] at hx; cases hx
  | step _ _ i2 u s1 _ hf2 hx R1 =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, h2⟩ := ex u; rw [plain_exec h1] at hx; cases hx; exact ⟨s2, h2, R1⟩
  | call _ _ i2 name q2 s1 _ hf2 hc =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, -⟩ := ex fun _ => 0; rw [Ode.exec_call hc] at h1; cases h1
  | tail _ _ i2 name q2 _ hf2 ht =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, -⟩ := ex fun _ => 0; rw [Ode.exec_tail ht] at h1; cases h1

theorem ends_ret {perm : Perm} {i : Instr} {P : State → Prop} (hf : p.fetch s.rip = some i) (ex : ∀ u, ∃ s', Ode.exec perm p i u s = some (.returned s') ∧ P s') {z : State} (R : EndsP world p s.plain z) :
    ∃ s', P s' ∧ z = s'.plain := by
  cases R with
  | ret _ _ i2 u s' hf2 hx =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, h2⟩ := ex u; rw [plain_exec h1] at hx; cases hx; exact ⟨s2, h2, rfl⟩
  | step _ _ i2 u s1 _ hf2 hx R1 =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, -⟩ := ex u; rw [plain_exec h1] at hx; cases hx
  | call _ _ i2 name q2 s1 _ hf2 hc =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, -⟩ := ex fun _ => 0; rw [Ode.exec_call hc] at h1; cases h1
  | tail _ _ i2 name q2 _ hf2 ht =>
    cases same_instr hf hf2
    obtain ⟨s2, h1, -⟩ := ex fun _ => 0; rw [Ode.exec_tail ht] at h1; cases h1

theorem ends_call {i : Instr} {name : String} (hf : p.fetch s.rip = some i) (hc : Ode.callTarget i = some name) (hw : Ode.findProgram world name = some q) {z : State} (R : EndsP world p s.plain z) :
    ∃ s1, EndsP world q (Ode.afterCall p q i s).plain s1 ∧ EndsP world p s1 z := by
  have no : ∀ u, Ode.execP Perm.all p i u s.plain = none := fun u => by rw [Ode.exec_plain, Ode.exec_call hc]; rfl
  cases R with
  | ret _ _ i2 u s' hf2 hx => cases same_instr hf hf2; rw [no u] at hx; cases hx
  | step _ _ i2 u s1 _ hf2 hx _ => cases same_instr hf hf2; rw [no u] at hx; cases hx
  | call _ _ i2 name2 q2 s1 _ hf2 hc2 hw2 R1 R2 =>
    cases same_instr hf hf2
    rw [hc] at hc2; cases hc2
    rw [hw] at hw2; cases hw2
    rw [Ode.afterCallP_plain] at R1; exact ⟨s1, R1, R2⟩
  | tail _ _ i2 name2 q2 _ hf2 ht =>
    cases same_instr hf hf2
    rw [Ode.tailTarget_not_call ht] at hc; cases hc

/-- Every run of the processor is one on both machines. -/
theorem both_of (K : Code E arm p at' callee) (B : Began arm E.own e world pieces p s0) (C : (∃ pc, pc < E.n ∧ E.op pc = 23) → Callee E arm world pieces defs' callee q e')
    {Q : M → Prop} (hQ : ∀ m, Q m → m.sp = 32) {pc : Nat} {m : M} (S : Safe E Q pc m) :
    ∀ s, Rep arm p.base at' s0 (stack1 E.own - 1) pc m s → ∀ z, EndsP world p s.plain z → ∃ t m', Both E arm p q at' world pieces e' s0 pc m s t z ∧ Run E pc m t m' := by
  have mine : Mine ((asContract arm E.own e).perm pieces s0) s0 (stack1 E.own - 1) := own_stack
  have fit := B.fit
  have top : s0.reg 4 < W64 := by omega
  have al : arm = true → s0.reg 4 % 16 = 0 := fun h => by have := B.even; rw [h] at this; exact this
  induction S with
  | back hpc hop q =>
    rename_i pc m
    intro s R z Z
    obtain ⟨i, hf, hn, I⟩ := K.ins pc hpc
    rw [hop] at I
    obtain ⟨s1, h1, rfl⟩ := ends_ret (P := fun s' => s'.trace = s.trace ++ (p.base + at' pc, 0) :: (if arm then [] else [(s0.reg 4, 8)])) (by rw [R.rip]; exact hf)
      (fun u => by obtain ⟨s1, h1, -, -, -, -, -, -, h2⟩ := sim_ret p i u (own_slot (t := E.own) (e := e) (pieces := pieces)) fit R (hQ m q) I; exact ⟨s1, h1, h2⟩) Z
    exact ⟨_, m, .back hop R h1, .back hop⟩
  | on hpc hop can next ih =>
    rename_i pc m
    intro s R z Z
    obtain ⟨i, hf, hn, I⟩ := K.ins pc hpc
    have hf : p.fetch s.rip = some i := by rw [R.rip]; exact hf
    have own : ∀ {t pc' m'}, E.op pc ≠ 23 → Goes E pc m t pc' m' → (∀ u, ∃ s', Ode.exec ((asContract arm E.own e).perm pieces s0) p i u s = some (.next s') ∧
        (Rep arm p.base at' s0 (stack1 E.own - 1) pc' m' s' ∧ s'.trace = s.trace ++ t.flatMap (seen p.base at' (s0.reg 4)))) →
        ∃ t m', Both E arm p q at' world pieces e' s0 pc m s t z ∧ Run E pc m t m' := fun h23 g ex => by
      obtain ⟨s1, ⟨R1, t1⟩, Z1⟩ := ends_next hf ex Z
      obtain ⟨t', m', b, r⟩ := ih _ _ _ g s1 R1 z Z1
      exact ⟨_, m', .on hop h23 R g t1 b, .on hop g r⟩
    unfold Can at can
    split at can
    next h20 =>
      cases hfl : m.fl with
      | none => exact absurd hfl can
      | some f =>
        refine own (by omega) (.branch h20 hfl) fun u => ?_
        rw [h20] at I
        exact sim_branch p rfl i u R hn (K.past pc hpc h20) I hfl
    next h20 =>
    split at can
    next h22 =>
      refine own (by omega) (.jump h22) fun u => ?_
      rw [h22] at I
      exact sim_jump p rfl i u R I
    next h22 =>
    split at can
    next h23 =>
      have D := C ⟨pc, hpc, h23⟩
      obtain ⟨rg, st⟩ := can
      rw [h23] at I
      have hs := D.table.stack; have sp := R.sp; have us := R.used; have room := B.room
      have lk : cfg_verify.link_bytes E.mach = (if arm then 0 else 8) := by rw [K.mach]; cases arm <;> decide
      have room8 : arm = false → 8 ≤ s.reg 4 := fun h => by
        have st := st; rw [lk, h, Nat.mod_eq_of_lt D.small] at st; simp only [Bool.false_eq_true, ↓reduceIte] at st; omega
      obtain ⟨hc, hl, I⟩ := Entered.of_call p q i s I R.small room8 (fits_at B.fits hf)
      rw [hn] at I
      obtain ⟨l1, l2, l3, low, up, le⟩ := callee_begins B D K.mach R rg st I
      obtain ⟨s1, Z1, Z2⟩ := ends_call hf hc D.found Z
      obtain ⟨s2, ⟨h1, h2⟩, rfl⟩ := Ode.runsPlain_endsP (Ode.runsPlain_data (D.meets _ l1 l2 l3)) Z1
      obtain ⟨m1, cd, -, R1⟩ := D.returns K.mach R I low up le h1 h2 (s2 := s2) rfl rfl rfl rfl rfl
      obtain ⟨t', m', b, r⟩ := ih _ _ _ (.call h23 cd) s2 R1 z Z2
      exact ⟨_, m', .call (s' := s2) hpc h23 R cd I l1 l2 l3 Z1 rfl b, .on hop (.call h23 cd) r⟩
    next h23 =>
      obtain ⟨m', h1, h2⟩ := can
      refine own h23 (.plain h1) fun u => ?_
      obtain ⟨s1, h3, R1, t1⟩ := sim_plain p rfl i u mine B.room top al R hn I h1 (by omega)
      exact ⟨s1, h3, R1, t1⟩

/-! ## Two runs -/

theorem Both.head {t : List Ev} {z : State} (b : Both E arm p q at' world pieces e' s0 pc m s t z) : ∃ r, t = .at pc :: r := by
  cases b with
  | back => exact ⟨_, rfl⟩
  | on _ _ _ g => cases g <;> exact ⟨_, rfl⟩
  | call => exact ⟨_, rfl⟩

theorem plain_op {op x y z : Nat} {m m1 : M} (h : plain op x y z m = some m1) : op = 1 ∨ op = 3 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨
    op = 24 ∨ op = 25 ∨ op = 26 ∨ op = 27 ∨ op = 28 ∨ op = 29 := by
  refine Decidable.byContradiction fun c => ?_
  simp only [not_or] at c
  obtain ⟨c1, c3, c6, c7, c8, c9, c10, c12, c13, c14, c15, c16, c17, c24, c25, c26, c27, c28, c29⟩ := c
  unfold plain at h
  simp only [c1, c3, c6, c7, c8, c9, c10, c12, c13, c14, c15, c16, c17, c24, c25, c26, c27, c28, c29, ↓reduceIte] at h
  cases h

/-- How far an operation moves the stack pointer depends on the operation alone; and so does how much it shows. -/
theorem plain_sp {op x y z : Nat} {m m' m1 m1' : M} (h : plain op x y z m = some m1) (h' : plain op x y z m' = some m1') (sp : m.sp = m'.sp) :
    m1.sp = m1'.sp ∧ (touched op y m).length = (touched op y m').length := by
  rcases plain_op h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [p1] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p3] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p6] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p7] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p8] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · have h : Option.map _ m.fl = _ := h; have h' : Option.map _ m'.fl = _ := h'
    obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.mp h; obtain ⟨f', -, rfl⟩ := Option.map_eq_some_iff.mp h'; exact ⟨sp, rfl⟩
  · rw [p10] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p12] at h h'; split at h <;> cases h; split at h' <;> cases h'; exact ⟨congrArg (· - 1) sp, rfl⟩
  · rw [p13] at h h'; split at h <;> cases h; split at h' <;> cases h'; exact ⟨congrArg (· + 1) sp, rfl⟩
  · rw [p14] at h h'; split at h <;> cases h; split at h' <;> cases h'; exact ⟨sp, rfl⟩
  · rw [p15] at h h'; split at h <;> cases h; split at h' <;> cases h'; exact ⟨sp, rfl⟩
  · rw [p16] at h h'; split at h <;> cases h; split at h' <;> cases h'; exact ⟨congrArg (· - x) sp, rfl⟩
  · rw [p17] at h h'; split at h <;> cases h; split at h' <;> cases h'; exact ⟨congrArg (· + x) sp, rfl⟩
  · rw [p24] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p25] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p26] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p27] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p28] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩
  · rw [p29] at h h'; cases h; cases h'; exact ⟨sp, rfl⟩

theorem Goes.same {t t' : List Ev} {pc1 pc1' : Nat} {m' m1 m1' : M} (h23 : E.op pc ≠ 23) (g : Goes E pc m t pc1 m1) (g' : Goes E pc m' t' pc1' m1') (sp : m.sp = m'.sp) : m1.sp = m1'.sp ∧ t.length = t'.length := by
  cases g with
  | plain h =>
    cases g' with
    | plain h' => obtain ⟨a, b⟩ := plain_sp h h' sp; exact ⟨a, by simp [b]⟩
    | branch h20 => rw [h20] at h; cases h
    | jump h22 => rw [h22] at h; cases h
    | call h => exact absurd h h23
  | branch h20 =>
    cases g' with
    | plain h' => rw [h20] at h'; cases h'
    | branch => exact ⟨sp, rfl⟩
    | jump h22 => omega
    | call h => exact absurd h h23
  | jump h22 =>
    cases g' with
    | plain h' => rw [h22] at h'; cases h'
    | branch h20 => omega
    | jump => exact ⟨sp, rfl⟩
    | call h => exact absurd h h23
  | call h => exact absurd h h23

theorem mem_cleanIn {c : Contract} : ∀ {args : List (String × Ode.Kind)} {regs : List Nat} {r : Nat}, r ∈ Ode.cleanIn c args regs → (∀ a ∈ args, a.2 = .number) →
    ∃ (j : Nat) (x : String), args[j]? = some (x, .number) ∧ regs[j]? = some r ∧ (c.hidden.contains x && !c.isRegionLen x) = false
  | [], _, _, h, _ => by cases h
  | (_, _) :: _, [], _, h, _ => by simp [Ode.cleanIn] at h
  | (x, k) :: args, r0 :: regs, r, h, hk => by
    have k0 : k = .number := hk (x, k) (List.mem_cons_self ..)
    subst k0
    rw [Ode.cleanIn] at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · cases h
      next c1 => exact ⟨0, x, rfl, by rw [List.mem_singleton.mp h]; rfl, by simpa using c1⟩
    · obtain ⟨j, y, a, b, d⟩ := mem_cleanIn h fun a ha => hk a (List.mem_cons_of_mem _ ha)
      exact ⟨j + 1, y, a, b, d⟩

theorem cleanIn_mem {c : Contract} : ∀ {args : List (String × Ode.Kind)} {regs : List Nat} {r j : Nat} {x : String}, args[j]? = some (x, .number) → regs[j]? = some r →
    (c.hidden.contains x && !c.isRegionLen x) = false → (∀ a ∈ args, a.2 = .number) → r ∈ Ode.cleanIn c args regs
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | (_, _) :: _, [], _, _, _, _, h, _, _ => by simp at h
  | (y, k) :: args, r0 :: regs, r, 0, x, h1, h2, h3, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1; subst h2
    rw [Ode.cleanIn]; exact List.mem_append_left _ (by rw [ite_eq_right (by rw [h3]; decide)]; exact List.mem_singleton.mpr rfl)
  | (y, k) :: args, r0 :: regs, r, j + 1, x, h1, h2, h3, hk => by
    have k0 : k = .number := hk (y, k) (List.mem_cons_self ..)
    subst k0
    rw [Ode.cleanIn]; exact List.mem_append_right _ (cleanIn_mem (j := j) h1 h2 h3 fun a ha => hk a (List.mem_cons_of_mem _ ha))

theorem param_at (T : Plain t) {k : Nat} (hk : k < words.at t 6) : (asContract arm t e).argRegs[k]? = some (num arm (param (machine arm) k)) := by
  have few := T.few
  show (if arm then Ode.argRegsArm else Ode.argRegsX86)[k]? = _
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases arm <;> rcases this with rfl | rfl | rfl | rfl <;> decide

/-- A parameter that may show is in a register that may. -/
theorem clean_mem {t : List Nat} (T : Plain t) {k : Nat} (hk : k < words.at t 6) (hs : words.at t (12 + 4 * k) ≠ 0) : num arm (param (machine arm) k) ∈ (asContract arm t e).cleanAtEntry := by
  have few := T.few
  refine List.mem_cons_of_mem _ (cleanIn_mem (j := k) (x := called k) ?_ (param_at T hk) ?_ fun a ha => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha; rfl)
  · show ((List.range (words.at t 6)).map fun k => (called k, Ode.Kind.number))[k]? = _
    rw [List.getElem?_map, List.getElem?_range hk]; rfl
  · have : (asContract arm t e).hidden.contains (called k) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]; intro h
      obtain ⟨j, hj, hf, hg⟩ := of_params h
      have := called_inj (by omega) (by omega) hg; subst this
      simp at hf; exact hs hf
    rw [this]; rfl

/-- The registers that may show at the entry: the stack pointer, and those of the parameters that may. -/
theorem clean_is {t : List Nat} (T : Plain t) {r : Nat} (h : r ∈ (asContract arm t e).cleanAtEntry) : r = 4 ∨ ∃ k, k < words.at t 6 ∧ words.at t (12 + 4 * k) ≠ 0 ∧ r = num arm (param (machine arm) k) := by
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  refine .inr ?_
  have few := T.few
  have allnum : ∀ a ∈ (asContract arm t e).args, a.2 = .number := fun a ha => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha; rfl
  obtain ⟨k, x, h1, h2, h3⟩ := mem_cleanIn h allnum
  have h1 : ((List.range (words.at t 6)).map fun k => (called k, Ode.Kind.number))[k]? = some (x, .number) := h1
  have hk : k < words.at t 6 := by
    have := (List.getElem?_eq_some_iff.mp h1).1; rw [List.length_map, List.length_range] at this; exact this
  rw [List.getElem?_map, List.getElem?_range hk] at h1
  cases h1
  rw [param_at T hk] at h2; cases h2
  refine ⟨k, hk, fun z => ?_, rfl⟩
  have a : (asContract arm t e).hidden.contains (called k) = true := List.contains_iff_mem.mpr (to_params called hk (by simp [z]))
  have b : (asContract arm t e).isRegionLen (called k) = false := by
    unfold Contract.isRegionLen
    rw [List.any_eq_false]; intro a ha
    have := allnum a ha
    obtain ⟨n, k⟩ := a; subst this; simp
  rw [a, b] at h3; cases h3

/-- What the function called sees of its caller is the same in both runs, if what may show is. -/
theorem same_begin (T : Plain E.cal) (hm : E.mach = machine arm) {s0' s' sc sc' : State} {m' : M} {N next : Nat} (R : Rep arm p.base at' s0 N pc m s) (R' : Rep arm p.base at' s0' N pc m' s')
    (I : Entered arm next q s sc) (I' : Entered arm next q s' sc') (g : shown E.mach E.cal m = shown E.mach E.cal m') (sp : s.reg 4 = s'.reg 4) (data : s0.data = s0'.data) (tr : s.trace = s'.trace) :
    (asContract arm E.cal e').traceAgree defs' sc sc' := by
  obtain ⟨n1, n2, n3, n4, -⟩ := no_runs (arm := arm) (e := e') T
  have i4 : sc.reg 4 = sc'.reg 4 := by rw [I.sp, I'.sp, sp]
  refine ⟨I.rip.trans I'.rip.symm, by rw [I.data, I'.data, R.data, R'.data, data], by rw [I.trace, I'.trace, tr, R.rip, R'.rip, sp], i4, ?_, fun r h => ?_, (fun r l h => by rw [n1] at h; cases h),
    (fun x r n h => by rw [n3] at h; cases h), (fun x r n h => by rw [n4] at h; cases h), (fun _ h => by cases h)⟩
  · unfold Contract.backTo
    show (if arm then sc.reg 30 else Ode.load sc.mem (sc.reg 4) 8) = if arm then sc'.reg 30 else Ode.load sc'.mem (sc'.reg 4) 8
    cases arm
    · exact (I.back rfl).trans (I'.back rfl).symm
    · exact (I.link rfl).trans (I'.link rfl).symm
  · rcases clean_is T h with rfl | ⟨k, hk, hs, rfl⟩
    · exact i4
    · have few := T.few
      have hk : k < 4 := by omega
      have f := param_free (arm := arm) hk
      have f30 : arm = true → num arm (param (machine arm) k) ≠ 30 := by
        intro ha; subst ha
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have lt : param (machine arm) k < 16 := arg_reg_lt _ hk
      rw [I.reg _ f f30, I'.reg _ f f30, R.reg _ lt f, R'.reg _ lt f]
      have := congrArg (fun l => l[k]?) g
      unfold shown at this
      simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, hs, ↓reduceIte, Option.some.injEq] at this
      rw [hm] at this; exact this

/-- Two runs that show the same events show the same on the processor. -/
theorem both_same (hm : E.mach = machine arm) (T : (∃ pc, pc < E.n ∧ E.op pc = 23) → Plain E.cal ∧ TraceOk world pieces (asContract arm E.cal e') defs' q) {s0' : State} (top : s0.reg 4 = s0'.reg 4) (data : s0.data = s0'.data)
    {t : List Ev} {z : State} (b : Both E arm p q at' world pieces e' s0 pc m s t z) :
    ∀ {t' : List Ev} {m' : M} {s' z' : State}, Both E arm p q at' world pieces e' s0' pc m' s' t' z' → t = t' → m.sp = m'.sp → s.trace = s'.trace → z.trace = z'.trace := by
  induction b with
  | back h18 R tz =>
    intro t' m' s' z' b' e sp tr
    cases b' with
    | back _ _ tz' => rw [tz, tz', tr, top]
    | on h18' => exact absurd h18 h18'
    | call _ h23 => omega
  | on h18 h23 R g ts b1 ih =>
    intro t' m' s' z' b' e sp tr
    cases b' with
    | back h18' => exact absurd h18' h18
    | on _ _ R' g' ts' b1' =>
      obtain ⟨sp1, len⟩ := Goes.same h23 g g' sp
      obtain ⟨e1, e2⟩ := List.append_inj e len
      subst e1; subst e2
      obtain ⟨r, hr⟩ := b1.head
      obtain ⟨r', hr'⟩ := b1'.head
      rw [hr] at hr'; cases hr'
      exact ih b1' rfl sp1 (by rw [ts, ts', tr, top])
    | call _ h23' => exact absurd h23' h23
  | call hpc h23 R cd I l1 l2 l3 Z tr1 b1 ih =>
    intro t' m' s' z' b' e sp tr
    cases b' with
    | back h18' => omega
    | on _ h23' => exact absurd h23 h23'
    | call _ _ R' cd' I' l1' l2' l3' Z' tr1' b1' =>
      obtain ⟨e1, e2⟩ := List.append_inj e rfl
      have e1 := Ev.call.inj (List.cons.inj (List.cons.inj e1).2).1
      subst e2
      obtain ⟨Tc, To⟩ := T ⟨_, hpc, h23⟩
      have s4 := R.sp; have s4' := R'.sp
      have ag := same_begin (e' := e') (defs' := defs') Tc hm R R' I I' e1 (by omega) data tr
      have := (To _ _ l1 l2 l3 l1' l2' l3' ag _ _ Z Z').1
      exact ih b1' rfl (by rw [cd.sp, cd'.sp, sp]) (by rw [tr1, tr1', this])

/-- **What two runs show is the same, where all that may show in the trace is.** -/
theorem traces (k : Keeps E) (K : Code E arm p at' callee) (T : Plain E.own)
    (C : (∃ pc, pc < E.n ∧ E.op pc = 23) → Callee E arm world pieces defs' callee q e' ∧ TraceOk world pieces (asContract arm E.cal e') defs' q) :
    TraceOk world pieces (asContract arm E.own e) defs p := by
  intro a b la ca pa lb cb pb ta a' b' ea eb
  refine ⟨?_, fun h => by cases h⟩
  obtain ⟨Ba, na, ra⟩ := begins K T la ca pa
  obtain ⟨Bb, nb, rb⟩ := begins K T lb cb pb
  obtain ⟨t, m1, ba, r1⟩ := both_of K Ba (fun h => (C h).1) (fun m (h : Back E _ m) => h.sp) (k.1 _ na) a ra a' ea
  obtain ⟨t', m1', bb, r1'⟩ := both_of K Bb (fun h => (C h).1) (fun m (h : Back E _ m) => h.sp) (k.1 _ nb) b rb b' eb
  refine both_same K.mach (fun h => ⟨(C h).1.table, (C h).2⟩) ta.2.2.2.1 ta.2.1 ba bb (k.2 _ _ na nb ?_ _ _ _ _ r1 r1').1 rfl ta.2.2.1
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 4 := List.mem_range.mp hj
  split
  · rfl
  next hs =>
    have hn : j < words.at E.own 6 := Nat.lt_of_not_le fun h => hs (T.none j h hj).1
    have f := param_free (arm := arm) hj
    rw [K.mach]
    show (if num arm (param (machine arm) j) = 4 then _ else a.reg (num arm (param (machine arm) j))) = if num arm (param (machine arm) j) = 4 then _ else b.reg (num arm (param (machine arm) j))
    rw [ite_eq_right f, ite_eq_right f]; exact ta.2.2.2.2.2.1 _ (clean_mem T hn hs)

end

end OdeVerify
