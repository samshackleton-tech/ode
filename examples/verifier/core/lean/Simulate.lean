import Rows
/-!
# Operations and rows, side by side

`Rep`: how a state of the machine of `Meaning.lean` stands for one of the processor. Where an operation can be done, the row that it stands for runs, touches nothing but the function's own stack, and leads
to the state that the operation leads to; and what is seen of it is what `seen` says.
-/

namespace OdeVerify

open Ode (State Instr Program Perm Stmt Expr Bind execAll regOf noted setReg)

/-- The function was entered in the state s0, may use N bytes of stack, its code begins at `base`, and instruction k at byte `at' k` of it. It is at instruction pc now. -/
structure Rep (arm : Bool) (base : Nat) (at' : Nat → Nat) (s0 : State) (N pc : Nat) (m : M) (s : State) : Prop where
  rip : s.rip = base + at' pc
  reg : ∀ r, r < 16 → num arm r ≠ 4 → s.reg (num arm r) = m.g r
  sp : s.reg 4 + 8 * (32 - m.sp) = s0.reg 4
  top : m.sp ≤ 32
  used : 8 * (32 - m.sp) ≤ N
  even : arm = true → m.sp % 2 = 0
  slot : ∀ i, i < 32 → 8 * (32 - i) ≤ N → Ode.load s.mem (s0.reg 4 - 8 * (32 - i)) 8 = m.sl i
  flag : ∀ x y, m.fl = some (x, y) → s.zf = decide (x = y) ∧ s.cf = decide (x < y)
  small : ∀ r, s.reg r < W64
  tame : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64
  rest : arm = true → ∀ r, 19 ≤ r → r ≤ 29 → s.reg r = s0.reg r
  mem : ∀ a, a + N < s0.reg 4 ∨ s0.reg 4 ≤ a → s.mem a = s0.mem a
  vec : arm = true → ∀ r, 8 ≤ r → r ≤ 15 → s.vec r = s0.vec r
  data : s.data = s0.data

/-- What is seen of an operation, on the processor. -/
def seen (base : Nat) (at' : Nat → Nat) (top : Nat) : Ev → List (Nat × Nat)
  | .at pc => [(base + at' pc, 0)]
  | .slot i => [(top - 8 * (32 - i), 8)]
  | .call _ => []

section
variable {arm : Bool} {base N pc : Nat} {at' : Nat → Nat} {s0 s : State} {m : M} {perm : Perm} {b : Bind}

/-- The state between: the instruction's address has been seen, and the next one stands at `next`. -/
abbrev stepped (s : State) (rip : Nat) : State := { s with rip := rip, trace := s.trace ++ [(s.rip, 0)] }

theorem num_ne_rest {r : Nat} (hr : r < 16) (h4 : num arm r ≠ 4) : arm = true → ∀ k, 19 ≤ k → k ≤ 29 → k ≠ num arm r := by
  intro ha k h1 h2 e; subst ha; subst e
  unfold num at h1 h2; simp at h1 h2
  repeat' split at h1
  all_goals (repeat' split at h2) <;> omega

/-- A register is set; of the flags nothing is known any more, or they are as they were. -/
theorem Rep.set (R : Rep arm base at' s0 N pc m s) {x v : Nat} (hx : x < 16) (h4 : num arm x ≠ 4) (hv : v < W64) {fl : Option (Nat × Nat)} {s' : State}
    (reg : s'.reg = fun k => if k = num arm x then v else s.reg k) (mem : s'.mem = s.mem) (rip : s'.rip = base + at' (pc + 1)) (vec : s'.vec = s.vec) (data : s'.data = s.data)
    (flag : fl = none ∨ fl = m.fl ∧ s'.zf = s.zf ∧ s'.cf = s.cf) : Rep arm base at' s0 N (pc + 1) { m with g := upd m.g x v, fl := fl } s' := by
  refine ⟨rip, fun r hr h => ?_, ?_, R.top, R.used, R.even, fun i h1 h2 => by rw [mem]; exact R.slot i h1 h2, fun a c h => ?_, fun r => ?_, ⟨upd_lt R.tame.1 hv, R.tame.2⟩, fun ha r h1 h2 => ?_, fun a h => by rw [mem]; exact R.mem a h,
    fun ha r h1 h2 => by rw [vec]; exact R.vec ha r h1 h2, by rw [data]; exact R.data⟩
  · rw [reg]; dsimp only [upd]
    by_cases e : r = x
    · rw [ite_eq_left e, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_right (fun h => e (num_inj hr hx h))]; exact R.reg r hr h
  · rw [reg]; dsimp only; rw [ite_eq_right (Ne.symm h4)]; exact R.sp
  · rcases flag with f | ⟨f, z, c'⟩
    · rw [f] at h; cases h
    · rw [z, c']; exact R.flag a c (by rw [← f]; exact h)
  · rw [reg]; dsimp only; split
    · exact hv
    · exact R.small r
  · rw [reg]; dsimp only; rw [ite_eq_right (num_ne_rest hx h4 ha r h1 h2)]; exact R.rest ha r h1 h2

theorem mod_small {v : Nat} (h : v < W64) : v % Ode.M64 = v := by rw [M64_is]; exact Nat.mod_eq_of_lt h

/-- `D = e`, and what becomes of the flags: for an expression that touches no memory. -/
theorem sim_set (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {x v : Nat} {e : Expr} {t : List Stmt} (D : Reg arm i.bind "D" x) (hv : v < W64)
    (ef : i.effect = .set (n "D") e :: t) (ft : Flags t) (hu : Ode.isUnknown e = false) (q : ∀ s : State, Ode.touched i.bind s e = []) (ev : ∀ rip, Ode.value perm i.bind (stepped s rip) e = some v) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) { m with g := upd m.g x v, fl := if t = [] then m.fl else none } s' ∧
      s'.trace = s.trace ++ [(base + at' pc, 0)] := by
  rw [exec_eq, ef, run_set (.inl rfl) D.is hu (ev _)]
  rcases ft with f | f <;> subst f
  · refine ⟨_, rfl, R.set D.small D.free hv ?_ rfl (by rw [← hb, ← hn]; rfl) rfl rfl (.inr ⟨by simp, rfl, rfl⟩), ?_⟩
    · funext k; simp only [noted, setReg, mod_small hv]
    · simp [noted, setReg, Ode.observed, Ode.stmtParts, q, R.rip]
  · refine ⟨_, rfl, R.set D.small D.free hv ?_ rfl (by rw [← hb, ← hn]; rfl) rfl rfl (.inl (by simp)), ?_⟩
    · funext k; simp only [noted, setReg, mod_small hv]
    · simp [noted, setReg, Ode.observed, Ode.stmtParts, Ode.touched, q, R.rip]

end

/-! ## Registers and comparisons -/

section
variable {arm : Bool} {callee : String} {base N pc : Nat} {at' : Nat → Nat} {s0 s : State} {m m1 : M} {perm : Perm}

theorem Rep.forget (R : Rep arm base at' s0 N pc m s) : Rep arm base at' s0 N pc { m with fl := none } s := { R with flag := fun _ _ h => by cases h }

/-- What the prims say of numbers below 2^64. -/
theorem prim_bin {op : Nat} {f : String} (h : op = 6 ∧ f = "xor64" ∨ op = 7 ∧ f = "and64" ∨ op = 8 ∧ f = "or64" ∨ op = 27 ∧ f = "add64" ∨ op = 28 ∧ f = "sub64") {a c : Nat} (ha : a < W64) (hc : c < W64) :
    ∃ v, Ode.prim f [a, c] = some v ∧ v < W64 ∧
      v = (if op = 6 then a ^^^ c else if op = 7 then a &&& c else if op = 8 then a ||| c else if op = 27 then (a + c) % W64 else (a + W64 - c) % W64) := by
  have x := Nat.xor_lt_two_pow (n := 64) ha hc
  have y := Nat.and_lt_two_pow (n := 64) a hc
  have o := Nat.or_lt_two_pow (n := 64) ha hc
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, rfl, by rw [mod_small x]; exact x, by rw [mod_small x]; rfl⟩
  · exact ⟨_, rfl, by rw [mod_small y]; exact y, by rw [mod_small y]; rfl⟩
  · exact ⟨_, rfl, by rw [mod_small o]; exact o, by rw [mod_small o]; rfl⟩
  · exact ⟨_, rfl, by rw [M64_is]; exact Nat.mod_lt _ (by decide), by rw [M64_is]; rfl⟩
  · refine ⟨_, rfl, by rw [M64_is]; exact Nat.mod_lt _ (by decide), ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), M64_is, Nat.mod_eq_of_lt hc]; congr 1; omega

theorem flag_holds {k p q : Nat} {f : String} {s : State} (h : k = 1 ∧ f = "zf" ∨ k = 2 ∧ f = "nzf" ∨ k = 3 ∧ f = "cf" ∨ k = 4 ∧ f = "nhi" ∨ k = 5 ∧ f = "hi" ∨ k = 6 ∧ f = "ncf")
    (z : s.zf = decide (p = q)) (c : s.cf = decide (p < q)) : Ode.flagVal s f = some (if holds k p q then 1 else 0) ∧ Ode.isNumberLetter f = false := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨?_, by decide⟩
  · simp [Ode.flagVal, holds, z]
  · simp only [Ode.flagVal, holds, z]; by_cases e : p = q <;> simp [e]
  · simp [Ode.flagVal, holds, c]
  · simp only [Ode.flagVal, holds, z, c]
    by_cases e : p = q
    · subst e; simp
    · by_cases l : p < q
      · simp [e, l, Nat.le_of_lt l]
      · simp [e, l, show ¬ p ≤ q by omega]
  · simp only [Ode.flagVal, holds, z, c]
    by_cases e : p = q
    · subst e; simp
    · by_cases l : p < q
      · simp [e, l, show ¬ q < p by omega]
      · simp [e, l, show q < p by omega]
  · simp only [Ode.flagVal, holds, c]
    by_cases l : p < q
    · simp [l, show ¬ q ≤ p by omega]
    · simp [l, show q ≤ p by omega]

/-- The same, where nothing need be known of the flags. -/
theorem sim_set0 (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {x v : Nat} {e : Expr} {t : List Stmt} (D : Reg arm i.bind "D" x) (hv : v < W64)
    (ef : i.effect = .set (n "D") e :: t) (ft : Flags t) (hu : Ode.isUnknown e = false) (q : ∀ s : State, Ode.touched i.bind s e = []) (ev : ∀ rip, Ode.value perm i.bind (stepped s rip) e = some v) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) { m with g := upd m.g x v, fl := none } s' ∧ s'.trace = s.trace ++ [(base + at' pc, 0)] := by
  obtain ⟨s', e1, R', t'⟩ := sim_set p hb i u R hn D hv ef ft hu q ev
  exact ⟨s', e1, R'.forget, t'⟩

theorem value_two {b : Bind} {f : String} {k l : Expr} {v w : Nat} (h1 : Ode.memSize f = none) (h2 : (f == "data") = false) (hv : Ode.value perm b s k = some v) (hw : Ode.value perm b s l = some w) :
    Ode.value perm b s (.call f [k, l]) = Ode.prim f [v, w] := by simp [Ode.value, Ode.values, hv, hw, h1, h2]

theorem quiet_two {b : Bind} {f : String} {k l : String} (h : Ode.memWidth f = none) (s : State) : Ode.touched b s (.call f [n k, n l]) = [] := by
  simp [Ode.touched, Ode.touchedAll, h]

/-- The operations that set a register. -/
theorem sim_reg (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {op x y z : Nat} (I : Is arm at' callee i.bind op x y z i.effect)
    (h : op = 1 ∨ op = 3 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 25 ∨ op = 26 ∨ op = 27 ∨ op = 28) (e : plain op x y z m = some m1) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) m1 s' ∧ s'.trace = s.trace ++ [(base + at' pc, 0)] := by
  generalize he : i.effect = eff at I
  have lt : ∀ {r}, r < 16 → r % 16 = r := fun h => Nat.mod_eq_of_lt h
  cases I with
  | movI D Z =>
    rw [p1, lt D.small] at e; cases e
    exact sim_set p hb i u R hn D Z.small he (.inl rfl) rfl (fun _ => name_quiet _) fun _ => Z.value
  | mov D S =>
    rw [p3, lt D.small, lt S.small] at e; cases e
    exact sim_set p hb i u R hn D (by rw [← R.reg _ S.small S.free]; exact R.small _) he (.inl rfl) rfl (fun _ => name_quiet _) fun _ => by rw [S.value]; exact congrArg some (R.reg _ S.small S.free)
  | bin hf D K L ft =>
    have ha := R.small (num arm y); have hc := R.small (num arm z)
    rw [R.reg _ K.small K.free] at ha; rw [R.reg _ L.small L.free] at hc
    obtain ⟨v, pv, lv, ev⟩ := prim_bin hf ha hc
    have go := sim_set0 (perm := perm) p hb i u R hn D lv he ft rfl (fun s => quiet_two (by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide) s)
      fun rip => by
        rw [value_two (by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide) (by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide) K.value L.value]
        show Ode.prim _ [s.reg (num arm y), s.reg (num arm z)] = _
        rw [R.reg _ K.small K.free, R.reg _ L.small L.free]; exact pv
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [ite_eq_left rfl] at ev
      rw [p6, lt D.small, lt K.small, lt L.small] at e; cases e; rw [ev] at go; exact go
    · rw [ite_eq_right (by decide), ite_eq_left rfl] at ev
      rw [p7, lt D.small, lt K.small, lt L.small] at e; cases e; rw [ev] at go; exact go
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at ev
      rw [p8, lt D.small, lt K.small, lt L.small] at e; cases e; rw [ev] at go; exact go
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at ev
      rw [p27, lt D.small, lt K.small, lt L.small] at e; cases e; rw [ev] at go; exact go
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at ev
      rw [p28, lt D.small, lt K.small, lt L.small] at e; cases e; rw [ev] at go; exact go
  | binI hf D K Z ft =>
    have ha := R.small (num arm y)
    rw [R.reg _ K.small K.free] at ha
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨v, pv, lv, ev⟩ := prim_bin (op := 27) (f := "add64") (by simp) ha Z.small
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at ev
      have go := sim_set0 (perm := perm) p hb i u R hn D lv he ft rfl (fun s => quiet_two (by decide) s) fun rip => by
        rw [value_two (by decide) (by decide) K.value Z.value]
        show Ode.prim _ [s.reg (num arm y), z] = _
        rw [R.reg _ K.small K.free]; exact pv
      rw [p25, lt D.small, lt K.small] at e; cases e; rw [ev] at go; exact go
    · obtain ⟨v, pv, lv, ev⟩ := prim_bin (op := 28) (f := "sub64") (by simp) ha Z.small
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at ev
      have go := sim_set0 (perm := perm) p hb i u R hn D lv he ft rfl (fun s => quiet_two (by decide) s) fun rip => by
        rw [value_two (by decide) (by decide) K.value Z.value]
        show Ode.prim _ [s.reg (num arm y), z] = _
        rw [R.reg _ K.small K.free]; exact pv
      rw [p26, lt D.small, lt K.small] at e; cases e; rw [ev] at go; exact go
  | zero D hy ft =>
    rw [p6, lt D.small, lt hy, Nat.xor_self] at e; cases e
    exact sim_set0 p hb i u R hn D (by decide) he ft rfl (fun _ => by simp [Ode.touched]) fun _ => by simp [Ode.value]
  | @select _ _ _ l f hf D S L =>
    have hd := D.small; have hs := S.small; have hl := L.small
    cases ef : m.fl with
    | none => unfold plain at e; simp [ef] at e
    | some q =>
      obtain ⟨p1', q1'⟩ := q
      rw [p9 _ _ _ _ ef, lt hd, lt hs, lt hl] at e
      obtain ⟨z1, c1⟩ := R.flag _ _ ef
      obtain ⟨f1, f2⟩ := flag_holds hf z1 c1
      have vv : ∀ rip, Ode.value perm i.bind (stepped s rip) (.call "select" [n f, n "S", n l]) = some (if holds (z % 256) p1' q1' then m.g y else m.g (z / 256)) := fun rip => by
        have a1 : Ode.value perm i.bind (stepped s rip) (n f) = some (if holds (z % 256) p1' q1' then 1 else 0) := by
          have f1' : Ode.flagVal (stepped s rip) f = some (if holds (z % 256) p1' q1' then 1 else 0) := f1
          simp only [Ode.value, f2, f1']; rfl
        have a2 : Ode.value perm i.bind (stepped s rip) (n "S") = some (m.g y) := by rw [S.value]; exact congrArg some (R.reg _ hs S.free)
        have a3 : Ode.value perm i.bind (stepped s rip) (n l) = some (m.g (z / 256)) := by rw [L.value]; exact congrArg some (R.reg _ hl L.free)
        simp only [Ode.value, Ode.values] at a1 a2 a3 ⊢
        rw [a1, a2, a3]
        cases holds (z % 256) p1' q1' <;> simp [Ode.memSize, Ode.prim]
      have small : (if holds (z % 256) p1' q1' then m.g y else m.g (z / 256)) < W64 := by
        split
        · rw [← R.reg _ hs S.free]; exact R.small _
        · rw [← R.reg _ hl L.free]; exact R.small _
      have go := sim_set (perm := perm) p hb i u R hn D small he (.inl rfl) rfl (fun _ => by simp [Ode.touched, Ode.touchedAll, Ode.memWidth]) vv
      cases e
      rw [ite_eq_left rfl] at go; exact go
  | cmp => omega
  | cmpI => omega
  | push => omega
  | pop => omega
  | store => omega
  | load => omega
  | down => omega
  | up => omega
  | nop => omega
  | jump => omega
  | branch => omega
  | ret => omega
  | retLink => omega
  | call => omega
  | callLink => omega

theorem prim_below {a c : Nat} (ha : a < W64) (hc : c < W64) : Ode.prim "equal" [a, c] = some (if a = c then 1 else 0) ∧ Ode.prim "below" [a, c] = some (if a < c then 1 else 0) := by
  constructor <;> simp [Ode.prim, mod_small ha, mod_small hc]

theorem Rep.compared (R : Rep arm base at' s0 N pc m s) {v w : Nat} {s' : State} (reg : s'.reg = s.reg) (mem : s'.mem = s.mem) (rip : s'.rip = base + at' (pc + 1)) (vec : s'.vec = s.vec) (data : s'.data = s.data)
    (z : s'.zf = decide (v = w)) (c : s'.cf = decide (v < w)) : Rep arm base at' s0 N (pc + 1) { m with fl := some (v, w) } s' :=
  ⟨rip, fun r hr h => by rw [reg]; exact R.reg r hr h, by rw [reg]; exact R.sp, R.top, R.used, R.even, fun i h1 h2 => by rw [mem]; exact R.slot i h1 h2, fun a c' h => by cases h; exact ⟨z, c⟩,
    fun r => by rw [reg]; exact R.small r, R.tame, fun ha r h1 h2 => by rw [reg]; exact R.rest ha r h1 h2, fun a h => by rw [mem]; exact R.mem a h, fun ha r h1 h2 => by rw [vec]; exact R.vec ha r h1 h2, by rw [data]; exact R.data⟩

/-- The comparisons, and the operation that does nothing. -/
theorem sim_cmp (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {op x y z : Nat} (I : Is arm at' callee i.bind op x y z i.effect)
    (h : op = 10 ∨ op = 24 ∨ op = 29) (e : plain op x y z m = some m1) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) m1 s' ∧ s'.trace = s.trace ++ [(base + at' pc, 0)] := by
  generalize he : i.effect = eff at I
  have lt : ∀ {r}, r < 16 → r % 16 = r := fun h => Nat.mod_eq_of_lt h
  -- both comparisons, of a register with a number that the second operand is worth
  have cmp : ∀ {k l : String} {r w : Nat}, i.effect = [.set (n "zf") (.call "equal" [n k, n l]), .set (n "cf") (.call "below" [n k, n l])] → Reg arm i.bind k r → w < W64 →
      (∀ s' : State, s'.reg = s.reg → Ode.value perm i.bind s' (n l) = some w) →
      ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) { m with fl := some (m.g r, w) } s' ∧ s'.trace = s.trace ++ [(base + at' pc, 0)] := by
    intro k l r w he K hw vw
    have ha := R.small (num arm r)
    rw [R.reg _ K.small K.free] at ha
    obtain ⟨q1, q2⟩ := prim_below ha hw
    have k1 : ∀ s' : State, s'.reg = s.reg → Ode.value perm i.bind s' (n k) = some (m.g r) := fun s' hs => by rw [K.value, hs, R.reg _ K.small K.free]
    have v1 : ∀ s' : State, s'.reg = s.reg → Ode.value perm i.bind s' (.call "equal" [n k, n l]) = some (if m.g r = w then 1 else 0) := fun s' hs => by
      rw [value_two (by decide) (by decide) (k1 s' hs) (vw s' hs)]; exact q1
    have v2 : ∀ s' : State, s'.reg = s.reg → Ode.value perm i.bind s' (.call "below" [n k, n l]) = some (if m.g r < w then 1 else 0) := fun s' hs => by
      rw [value_two (by decide) (by decide) (k1 s' hs) (vw s' hs)]; exact q2
    rw [exec_eq, he, run_zf (s := stepped s (p.base + i.next)) rfl (v1 (stepped s (p.base + i.next)) rfl),
      run_cf (s := noted i.bind (stepped s (p.base + i.next)) (.set (n "zf") (.call "equal" [n k, n l])) { stepped s (p.base + i.next) with zf := (if m.g r = w then 1 else 0) != 0 }) rfl
        (v2 (noted i.bind (stepped s (p.base + i.next)) (.set (n "zf") (.call "equal" [n k, n l])) { stepped s (p.base + i.next) with zf := (if m.g r = w then 1 else 0) != 0 }) rfl)]
    refine ⟨_, rfl, R.compared rfl rfl (by rw [← hb, ← hn]; rfl) rfl rfl ?_ ?_, ?_⟩
    · show ((if m.g r = w then 1 else 0) != 0) = _; by_cases c : m.g r = w <;> simp [c]
    · show ((if m.g r < w then 1 else 0) != 0) = _; by_cases c : m.g r < w <;> simp [c]
    · simp [noted, Ode.observed, Ode.stmtParts, Ode.touched, Ode.touchedAll, Ode.memWidth, R.rip]
  cases I with
  | cmp K L =>
    rw [p10, lt K.small, lt L.small] at e; cases e
    exact cmp he K (by rw [← R.reg _ L.small L.free]; exact R.small _) fun s' hs => by rw [L.value, hs, R.reg _ L.small L.free]
  | cmpI K Z =>
    rw [p24, lt K.small] at e; cases e
    exact cmp he K Z.small fun s' hs => Z.value
  | nop =>
    rw [p29] at e; cases e
    rw [exec_eq, he]
    exact ⟨_, rfl, { R with rip := by rw [← hb, ← hn]; rfl }, by simp [noted, Ode.observed, Ode.stmtParts, R.rip]⟩
  | movI => omega
  | mov => omega
  | bin hf => omega
  | binI hf => omega
  | zero => omega
  | select => omega
  | push => omega
  | pop => omega
  | store => omega
  | load => omega
  | down => omega
  | up => omega
  | jump => omega
  | branch => omega
  | ret => omega
  | retLink => omega
  | call => omega
  | callLink => omega

end

/-! ## The stack -/

/-- The function's own stack may be read and written. -/
def Mine (perm : Perm) (s0 : State) (N : Nat) : Prop := ∀ a, s0.reg 4 ≤ a + N → a < s0.reg 4 → perm.read a = true ∧ perm.write a = true

/-- s1 is s with v in register r, and `w` seen. -/
structure Put (s s1 : State) (r v : Nat) (w : List (Nat × Nat)) : Prop where
  same : s1.reg r = v
  reg : ∀ k, k ≠ r → s1.reg k = s.reg k
  mem : s1.mem = s.mem
  rip : s1.rip = s.rip
  vec : s1.vec = s.vec
  data : s1.data = s.data
  zf : s1.zf = s.zf
  cf : s1.cf = s.cf
  trace : s1.trace = s.trace ++ w

/-- s1 is s with v in the eight bytes from a on, which is seen. -/
structure Stored (s s1 : State) (a v : Nat) : Prop where
  mem : s1.mem = Ode.store s.mem a v 8
  reg : s1.reg = s.reg
  rip : s1.rip = s.rip
  vec : s1.vec = s.vec
  data : s1.data = s.data
  zf : s1.zf = s.zf
  cf : s1.cf = s.cf
  trace : s1.trace = s.trace ++ [(a, 8)]

theorem Put.all {s s1 : State} {r v : Nat} {w : List (Nat × Nat)} (h : Put s s1 r v w) : s1.reg = fun k => if k = r then v else s.reg k := by
  funext k; by_cases c : k = r
  · rw [c, h.same, ite_eq_left rfl]
  · rw [h.reg k c, ite_eq_right c]

section
variable {arm : Bool} {callee : String} {base N pc pc' : Nat} {at' : Nat → Nat} {s0 s : State} {m m1 : M} {perm : Perm} {b : Bind}

theorem run_put {l : String} {r v : Nat} {e : Expr} {w : List (Nat × Nat)} (hl : l = "D" ∨ l = "P" ∨ l = "sp" ∨ l = "rsp") (hr : regOf b l = some r) (hu : Ode.isUnknown e = false)
    (hv : Ode.value perm b s e = some v) (small : v < W64) (q : Ode.touched b s e = w) :
    ∃ s1, Put s s1 r v w ∧ ∀ (base k : Nat) (u : Nat → Nat) (rest : List Stmt), execAll perm b base u k s (.set (n l) e :: rest) = execAll perm b base u (k + 1) s1 rest := by
  refine ⟨noted b s (.set (n l) e) (setReg s r v), ⟨?_, fun k hk => ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, fun base k u rest => run_set hl hr hu hv⟩
  · simp [noted, setReg, mod_small small]
  · simp [noted, setReg, hk]
  · show s.trace ++ Ode.observed b s (.set (n l) e) = _; rw [← q]; simp [Ode.observed, Ode.stmtParts]

theorem run_store {args : List Expr} {l : String} {v a : Nat} {vs : List Nat} (hv : Ode.value perm b s (n l) = some v) (ha : ∀ perm, Ode.values perm b s args = some vs) (hs : Ode.sumList vs % Ode.M64 = a)
    (hl : Ode.isUnknown (n l) = false) (w : Ode.allowed perm.write a 8 = true) (q : Ode.touchedAll b s args = []) :
    ∃ s1, Stored s s1 a v ∧ ∀ (base k : Nat) (u : Nat → Nat) (rest : List Stmt), execAll perm b base u k s (.set (.call "mem64" args) (n l) :: rest) = execAll perm b base u (k + 1) s1 rest := by
  refine ⟨noted b s (.set (.call "mem64" args) (n l)) { s with mem := Ode.store s.mem a v 8 }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, fun base k u rest => ?_⟩
  · subst hs; show s.trace ++ Ode.observed b s _ = _; simp [Ode.observed, Ode.stmtParts, Ode.touched, q, Ode.placeWidth, Ode.memSize, Ode.addrOf, ha]
  · subst hs; simp [execAll, Ode.execStmt, hl, hv, ha, Ode.memSize, w]

theorem value_load {args : List Expr} {a : Nat} {vs : List Nat} (ha : ∀ perm, Ode.values perm b s args = some vs) (hs : Ode.sumList vs % Ode.M64 = a) (w : Ode.allowed perm.read a 8 = true)
    (q : Ode.touchedAll b s args = []) : Ode.value perm b s (.call "mem64" args) = some (Ode.load s.mem a 8) ∧ Ode.touched b s (.call "mem64" args) = [(a, 8)] := by
  subst hs
  exact ⟨by simp [Ode.value, ha, Ode.memSize, w], by simp [Ode.touched, q, Ode.memWidth, Ode.addrOf, ha]⟩

/-- The stack pointer's word, on either machine. -/
theorem value_sp {l : String} (h : l = "D" ∨ l = "sp" ∨ l = "rsp") (r : regOf b l = some 4) : Ode.value perm b s (n l) = some (s.reg 4) := by
  rcases h with e | e | e <;> subst e <;> simp [Ode.value, Ode.isNumberLetter, Ode.flagVal, r]

theorem is_rsp : regOf b "rsp" = some 4 := by unfold regOf; rw [ite_eq_right (by decide)]; decide
theorem is_sp : regOf b "sp" = some 4 := by unfold regOf; rw [ite_eq_right (by decide)]; decide

/-- The address of a slot: on x86-64 where the stack pointer points; on AArch64 a number above it, and the stack pointer has to be a multiple of 16. -/
theorem values_rsp (perm : Perm) : Ode.values perm b s [n "rsp", .number 0] = some [s.reg 4, 0] := by
  have v := value_sp (perm := perm) (s := s) (.inr (.inr rfl)) (is_rsp (b := b))
  simp only [Ode.values, v]; rfl
theorem values_sp (Z : Num b "N" z) (al : s.reg 4 % 16 = 0) (perm : Perm) : Ode.values perm b s [.call "on16" [n "sp"], n "N"] = some [s.reg 4, z] := by
  have v := value_sp (perm := perm) (s := s) (.inr (.inl rfl)) (is_sp (b := b))
  have h : Ode.value perm b s (.call "on16" [n "sp"]) = some (s.reg 4) := by
    have e : Ode.value perm b s (.call "on16" [n "sp"]) = Ode.prim "on16" [s.reg 4] := by
      show (match Ode.values perm b s [n "sp"] with | none => none | some vs => _) = _
      simp only [Ode.values, v]; rfl
    rw [e]; simp [Ode.prim, al]
  simp only [Ode.values, h, Z.value]
theorem quiet_rsp : Ode.touchedAll b s [n "rsp", .number 0] = [] := by simp [Ode.touchedAll, Ode.touched]
theorem quiet_sp : Ode.touchedAll b s [.call "on16" [n "sp"], n "N"] = [] := by simp [Ode.touchedAll, Ode.touched, Ode.memWidth]

theorem allowed_slot (F : Mine perm s0 N) {a : Nat} (h1 : s0.reg 4 ≤ a + N) (h2 : a + 8 ≤ s0.reg 4) : Ode.allowed perm.read a 8 = true ∧ Ode.allowed perm.write a 8 = true :=
  ⟨Ode.allowed_of _ _ _ fun x _ _ => (F x (by omega) (by omega)).1, Ode.allowed_of _ _ _ fun x _ _ => (F x (by omega) (by omega)).2⟩

theorem sub_prim {a c : Nat} (ha : a < W64) (hc : c ≤ a) : Ode.prim "sub64" [a, c] = some (a - c) := by
  show some ((a + (Ode.M64 - c % Ode.M64)) % Ode.M64) = _
  rw [M64_is]; congr 1; omega
theorem add_prim {a c : Nat} (h : a + c < W64) : Ode.prim "add64" [a, c] = some (a + c) := by
  show some ((a + c) % Ode.M64) = _
  rw [M64_is]; congr 1; omega

theorem value_down {l : String} {k : Expr} {a c : Nat} (h : l = "D" ∨ l = "sp" ∨ l = "rsp") (r : regOf b l = some 4) (ha : s.reg 4 = a) (vk : Ode.value perm b s k = some c) (lt : a < W64) (le : c ≤ a) :
    Ode.value perm b s (.call "sub64" [n l, k]) = some (a - c) := by subst ha; rw [value_two (by decide) (by decide) (value_sp h r) vk]; exact sub_prim lt le
theorem value_up {l : String} {k : Expr} {a c : Nat} (h : l = "D" ∨ l = "sp" ∨ l = "rsp") (r : regOf b l = some 4) (ha : s.reg 4 = a) (vk : Ode.value perm b s k = some c) (lt : a + c < W64) :
    Ode.value perm b s (.call "add64" [n l, k]) = some (a + c) := by subst ha; rw [value_two (by decide) (by decide) (value_sp h r) vk]; exact add_prim lt
theorem quiet_down {l : String} {k : Expr} (h : Ode.touched b s k = []) : Ode.touched b s (.call "sub64" [n l, k]) = [] ∧ Ode.touched b s (.call "add64" [n l, k]) = [] := by
  constructor <;> simp [Ode.touched, Ode.touchedAll, Ode.memWidth, h]
theorem sum_two {a c d : Nat} (h : a + c = d) (lt : d < W64) : Ode.sumList [a, c] % Ode.M64 = d := by
  show (a + (c + 0)) % Ode.M64 = d; rw [Nat.add_zero, h]; exact mod_small lt

theorem value_number (c : Nat) : Ode.value perm b s (.number c) = some c := rfl
theorem quiet_number (c : Nat) : Ode.touched b s (.number c) = [] := by simp [Ode.touched]

theorem load_lt8 (mem : Nat → Ode.Byte) (a : Nat) : Ode.load mem a 8 < W64 := by
  have b : ∀ x, (mem x).val < 256 := fun x => (mem x).isLt
  simp only [Ode.load]
  have h0 := b a; have h1 := b (a + 1); have h2 := b (a + 1 + 1); have h3 := b (a + 1 + 1 + 1); have h4 := b (a + 1 + 1 + 1 + 1)
  have h5 := b (a + 1 + 1 + 1 + 1 + 1); have h6 := b (a + 1 + 1 + 1 + 1 + 1 + 1); have h7 := b (a + 1 + 1 + 1 + 1 + 1 + 1 + 1)
  omega

/-! ## What becomes of `Rep` -/

/-- The stack pointer has moved, and a slot may have got a new number. -/
theorem Rep.moved (R : Rep arm base at' s0 N pc m s) {k : Nat} {sl : Nat → Nat} (hk : k ≤ 32) (hu : 8 * (32 - k) ≤ N) (he : arm = true → k % 2 = 0) {s' : State} {fl : Option (Nat × Nat)}
    (ts : ∀ i, sl i < W64) (rip : s'.rip = base + at' pc') (reg : ∀ r, r ≠ 4 → s'.reg r = s.reg r) (sp : s'.reg 4 + 8 * (32 - k) = s0.reg 4) (hs : s0.reg 4 < W64)
    (slot : ∀ i, i < 32 → 8 * (32 - i) ≤ N → Ode.load s'.mem (s0.reg 4 - 8 * (32 - i)) 8 = sl i) (mem : ∀ a, a + N < s0.reg 4 ∨ s0.reg 4 ≤ a → s'.mem a = s.mem a)
    (vec : s'.vec = s.vec) (data : s'.data = s.data) (flag : fl = none ∨ fl = m.fl ∧ s'.zf = s.zf ∧ s'.cf = s.cf) : Rep arm base at' s0 N pc' { m with sp := k, sl := sl, fl := fl } s' := by
  refine ⟨rip, fun r hr h => by rw [reg _ h]; exact R.reg r hr h, sp, hk, hu, he, slot, fun a c h => ?_, fun r => ?_, ⟨R.tame.1, ts⟩, fun ha r h1 h2 => by rw [reg r (by omega)]; exact R.rest ha r h1 h2,
    fun a h => by rw [mem a h]; exact R.mem a h, fun ha r h1 h2 => by rw [vec]; exact R.vec ha r h1 h2, by rw [data]; exact R.data⟩
  · rcases flag with f | ⟨f, z, c'⟩
    · rw [f] at h; cases h
    · rw [z, c']; exact R.flag a c (by rw [← f]; exact h)
  · by_cases e : r = 4
    · subst e; omega
    · rw [reg r e]; exact R.small r

/-- What the row of an operation on the stack does. -/
theorem sim_stack (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (F : Mine perm s0 N) (room : N ≤ s0.reg 4) (top : s0.reg 4 < W64) (al : arm = true → s0.reg 4 % 16 = 0)
    (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {op x y z : Nat}
    (I : Is arm at' callee i.bind op x y z i.effect) (h : op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17) (e : plain op x y z m = some m1) (u1 : 8 * (32 - m1.sp) ≤ N) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) m1 s' ∧
      s'.trace = s.trace ++ (base + at' pc, 0) :: (touched op y m).flatMap (seen base at' (s0.reg 4)) := by
  generalize he : i.effect = eff at I
  have lt : ∀ {r}, r < 16 → r % 16 = r := fun h => Nat.mod_eq_of_lt h
  have sp := R.sp; have tp := R.top; have us := R.used; have sm := R.small 4
  have rp : ∀ {s1 : State}, s1.rip = (stepped s (p.base + i.next)).rip → s1.rip = base + at' (pc + 1) := fun h => by rw [h, ← hb, ← hn]
  have tr : ∀ {w : List (Nat × Nat)}, (stepped s (p.base + i.next)).trace ++ w = s.trace ++ (base + at' pc, 0) :: w := fun {w} => by
    show (s.trace ++ [(s.rip, 0)]) ++ w = _; rw [R.rip, List.append_assoc]; rfl
  rw [exec_eq, he]
  cases I with
  | push ha P =>
    rw [p12, lt P.small] at e
    split at e
    · cases e
    next h0 =>
      cases e
      dsimp only at u1
      obtain ⟨s1, P1, r1⟩ := run_put (perm := perm) (b := i.bind) (s := stepped s (p.base + i.next)) (.inr (.inr (.inr rfl))) is_rsp rfl
        (value_down (.inr (.inr rfl)) is_rsp (a := s.reg 4) rfl (value_number 8) sm (by omega)) (by omega) (quiet_down (quiet_number 8)).1
      have aw := allowed_slot F (a := s.reg 4 - 8) (by omega) (by omega)
      have vP : Ode.value perm i.bind s1 (n "P") = some (m.g x) := by rw [P.value, P1.reg _ P.free]; exact congrArg some (R.reg _ P.small P.free)
      obtain ⟨s2, S2, r2⟩ := run_store vP (fun pm => values_rsp pm) (sum_two (d := s.reg 4 - 8) (by rw [P1.same, Nat.add_zero]) (by omega)) rfl aw.2 quiet_rsp
      have small : m.g x < 256 ^ 8 := by rw [← R.reg _ P.small P.free]; exact R.small _
      refine ⟨s2, by rw [r1, r2]; rfl, R.moved (by omega) u1 (by simp [ha]) (upd_lt R.tame.2 (R.tame.1 _)) (rp (S2.rip.trans P1.rip)) (fun r hr => by rw [S2.reg]; exact P1.reg r hr) (by rw [S2.reg, P1.same]; omega) top
        (fun j h1 h2 => ?_) (fun a h => ?_) (S2.vec.trans P1.vec) (S2.data.trans P1.data) (.inr ⟨rfl, S2.zf.trans P1.zf, S2.cf.trans P1.cf⟩), ?_⟩
      · rw [S2.mem, P1.mem]; unfold upd; split
        next c => rw [show s0.reg 4 - 8 * (32 - j) = s.reg 4 - 8 by omega, Ode.load_store_same _ _ _ _ small]
        next c => rw [Ode.load_store_other _ _ _ _ _ _ (by omega)]; exact R.slot j h1 h2
      · rw [S2.mem, P1.mem, Ode.store_other _ _ _ _ _ (by omega)]
      · rw [S2.trace, P1.trace, List.append_nil, tr]; show _ = _ ++ _ :: [(s0.reg 4 - 8 * (32 - (m.sp - 1)), 8)]; rw [show s.reg 4 - 8 = s0.reg 4 - 8 * (32 - (m.sp - 1)) by omega]
  | pop ha P =>
    rw [p13, lt P.small] at e
    split at e
    next h0 =>
      cases e
      dsimp only at u1
      have aw := allowed_slot F (a := s.reg 4) (by omega) (by omega)
      have ld : Ode.load s.mem (s.reg 4) 8 = m.sl m.sp := by rw [← R.slot m.sp h0 us, show s0.reg 4 - 8 * (32 - m.sp) = s.reg 4 by omega]
      obtain ⟨v1, q1⟩ := value_load (perm := perm) (b := i.bind) (s := stepped s (p.base + i.next)) (fun pm => values_rsp pm) (sum_two (Nat.add_zero (s.reg 4)) sm) aw.1 quiet_rsp
      have small : m.sl m.sp < W64 := by rw [← ld]; exact load_lt8 _ _
      obtain ⟨s1, P1, r1⟩ := run_put (.inr (.inl rfl)) P.is rfl (v1.trans (congrArg some ld)) small q1
      have h4 : s1.reg 4 = s.reg 4 := P1.reg 4 (Ne.symm P.free)
      obtain ⟨s2, P2, r2⟩ := run_put (perm := perm) (b := i.bind) (s := s1) (.inr (.inr (.inr rfl))) is_rsp rfl (value_up (.inr (.inr rfl)) is_rsp h4 (value_number 8) (by omega)) (by omega) (quiet_down (quiet_number 8)).2
      have R1 := R.set (fl := m.fl) P.small P.free small P1.all P1.mem (rp P1.rip) P1.vec P1.data (.inr ⟨rfl, P1.zf, P1.cf⟩)
      refine ⟨s2, by rw [r1, r2]; rfl, R1.moved (by omega) u1 (by simp [ha]) R.tame.2 (P2.rip.trans (rp P1.rip)) P2.reg (by rw [P2.same]; omega) top
        (fun j h1 h2 => by rw [P2.mem, P1.mem]; exact R.slot j h1 h2) (fun a _ => by rw [P2.mem]) P2.vec P2.data (.inr ⟨rfl, P2.zf, P2.cf⟩), ?_⟩
      rw [P2.trace, List.append_nil, P1.trace, tr]; show _ = _ ++ _ :: [(s0.reg 4 - 8 * (32 - m.sp), 8)]; rw [show s0.reg 4 - 8 * (32 - m.sp) = s.reg 4 by omega]
    · cases e
  | store ha S Z =>
    rw [p14, lt S.small] at e
    split at e
    next h0 =>
      cases e
      have ev := R.even ha; have al := al ha
      have aw := allowed_slot F (a := s.reg 4 + 8 * y) (by omega) (by omega)
      have small : m.g x < 256 ^ 8 := by rw [← R.reg _ S.small S.free]; exact R.small _
      obtain ⟨s1, S1, r1⟩ := run_store (perm := perm) (b := i.bind) (s := stepped s (p.base + i.next)) (S.value.trans (congrArg some (R.reg _ S.small S.free)))
        (fun pm => values_sp (s := stepped s (p.base + i.next)) Z (show s.reg 4 % 16 = 0 by omega) pm) (sum_two (d := s.reg 4 + 8 * y) rfl (by omega)) rfl aw.2 quiet_sp
      refine ⟨s1, by rw [r1]; rfl, R.moved tp us R.even (upd_lt R.tame.2 (R.tame.1 _)) (rp S1.rip) (fun r _ => by rw [S1.reg]) (by rw [S1.reg]; exact sp) top (fun j h1 h2 => ?_) (fun a h => ?_) S1.vec S1.data (.inr ⟨rfl, S1.zf, S1.cf⟩), ?_⟩
      · rw [S1.mem]; unfold upd; split
        next c => rw [show s0.reg 4 - 8 * (32 - j) = s.reg 4 + 8 * y by omega, Ode.load_store_same _ _ _ _ small]
        next c => rw [Ode.load_store_other _ _ _ _ _ _ (by omega)]; exact R.slot j h1 h2
      · rw [S1.mem, Ode.store_other _ _ _ _ _ (by omega)]
      · rw [S1.trace, tr]; show _ = _ ++ _ :: [(s0.reg 4 - 8 * (32 - (m.sp + y)), 8)]; rw [show s0.reg 4 - 8 * (32 - (m.sp + y)) = s.reg 4 + 8 * y by omega]
    · cases e
  | load ha D Z =>
    rw [p15, lt D.small] at e
    split at e
    next h0 =>
      cases e
      have ev := R.even ha; have al := al ha
      have aw := allowed_slot F (a := s.reg 4 + 8 * y) (by omega) (by omega)
      have ld : Ode.load s.mem (s.reg 4 + 8 * y) 8 = m.sl (m.sp + y) := by rw [← R.slot (m.sp + y) h0 (by omega), show s0.reg 4 - 8 * (32 - (m.sp + y)) = s.reg 4 + 8 * y by omega]
      obtain ⟨v1, q1⟩ := value_load (perm := perm) (b := i.bind) (s := stepped s (p.base + i.next)) (fun pm => values_sp (s := stepped s (p.base + i.next)) Z (show s.reg 4 % 16 = 0 by omega) pm) (sum_two (d := s.reg 4 + 8 * y) rfl (by omega)) aw.1 quiet_sp
      have small : m.sl (m.sp + y) < W64 := by rw [← ld]; exact load_lt8 _ _
      obtain ⟨s1, P1, r1⟩ := run_put (.inl rfl) D.is rfl (v1.trans (congrArg some ld)) small q1
      refine ⟨s1, by rw [r1]; rfl, R.set (fl := m.fl) D.small D.free small P1.all P1.mem (rp P1.rip) P1.vec P1.data (.inr ⟨rfl, P1.zf, P1.cf⟩), ?_⟩
      rw [P1.trace, tr]; show _ = _ ++ _ :: [(s0.reg 4 - 8 * (32 - (m.sp + y)), 8)]; rw [show s0.reg 4 - 8 * (32 - (m.sp + y)) = s.reg 4 + 8 * y by omega]
    · cases e
  | down hl hr Z ev ft =>
    rw [p16] at e
    split at e
    next h0 =>
      cases e
      dsimp only at u1
      obtain ⟨s1, P1, r1⟩ := run_put (perm := perm) (b := i.bind) (s := stepped s (p.base + i.next)) (by rcases hl with h | h <;> simp [h]) hr rfl
        (value_down (by rcases hl with h | h <;> simp [h]) hr (a := s.reg 4) rfl Z.value sm (by omega)) (by omega) (quiet_down (name_quiet "I")).1
      obtain ⟨s2, r2, g2, m2, i2, v2, d2, t2⟩ := run_flags (perm := perm) (b := i.bind) ft (base := p.base) (k := 1) (u := u) s1
      refine ⟨s2, by rw [r1, r2], R.moved (by omega) u1 (fun ha => by have := R.even ha; have := ev ha; omega) R.tame.2 (i2.trans (rp P1.rip)) (fun r hr => by rw [g2]; exact P1.reg r hr) (by rw [g2, P1.same]; omega) top
        (fun j h1 h2 => by rw [m2, P1.mem]; exact R.slot j h1 h2) (fun a _ => by rw [m2, P1.mem]) (v2.trans P1.vec) (d2.trans P1.data) (.inl rfl), ?_⟩
      rw [t2, P1.trace, tr]; rfl
    · cases e
  | up hl hr Z ev ft =>
    rw [p17] at e
    split at e
    next h0 =>
      cases e
      dsimp only at u1
      obtain ⟨s1, P1, r1⟩ := run_put (perm := perm) (b := i.bind) (s := stepped s (p.base + i.next)) (by rcases hl with h | h <;> simp [h]) hr rfl
        (value_up (by rcases hl with h | h <;> simp [h]) hr (a := s.reg 4) rfl Z.value (by omega)) (by omega) (quiet_down (name_quiet "I")).2
      obtain ⟨s2, r2, g2, m2, i2, v2, d2, t2⟩ := run_flags (perm := perm) (b := i.bind) ft (base := p.base) (k := 1) (u := u) s1
      refine ⟨s2, by rw [r1, r2], R.moved (by omega) u1 (fun ha => by have := R.even ha; have := ev ha; omega) R.tame.2 (i2.trans (rp P1.rip)) (fun r hr => by rw [g2]; exact P1.reg r hr) (by rw [g2, P1.same]; omega) top
        (fun j h1 h2 => by rw [m2, P1.mem]; exact R.slot j h1 h2) (fun a _ => by rw [m2, P1.mem]) (v2.trans P1.vec) (d2.trans P1.data) (.inl rfl), ?_⟩
      rw [t2, P1.trace, tr]; rfl
    · cases e
  | movI => omega
  | mov => omega
  | bin hf => omega
  | binI hf => omega
  | zero => omega
  | select => omega
  | cmp => omega
  | cmpI => omega
  | nop => omega
  | jump => omega
  | branch => omega
  | ret => omega
  | retLink => omega
  | call => omega
  | callLink => omega

end

/-! ## Going on elsewhere, and back -/

section
variable {arm : Bool} {callee : String} {base N pc pc' : Nat} {at' : Nat → Nat} {s0 s : State} {m m1 : M} {perm : Perm} {b : Bind}

/-- Every operation that goes on to the next instruction, as its row does it. -/
theorem sim_plain (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (F : Mine perm s0 N) (room : N ≤ s0.reg 4) (top : s0.reg 4 < W64) (al : arm = true → s0.reg 4 % 16 = 0)
    (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {op x y z : Nat} (I : Is arm at' callee i.bind op x y z i.effect) (e : plain op x y z m = some m1) (u1 : 8 * (32 - m1.sp) ≤ N) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (pc + 1) m1 s' ∧
      s'.trace = s.trace ++ (base + at' pc, 0) :: (touched op y m).flatMap (seen base at' (s0.reg 4)) := by
  have regs := fun h => sim_reg (perm := perm) p hb i u R hn I h e
  have cmps := fun h => sim_cmp (perm := perm) p hb i u R hn I h e
  have stack := fun h => sim_stack p hb i u F room top al R hn I h e u1
  generalize i.effect = eff at I
  cases I with
  | movI => exact regs (by simp)
  | mov => exact regs (by simp)
  | bin hf => rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact regs (by simp)
  | binI hf => rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact regs (by simp)
  | zero => exact regs (by simp)
  | select => exact regs (by simp)
  | cmp => exact cmps (by simp)
  | cmpI => exact cmps (by simp)
  | nop => exact cmps (by simp)
  | push => exact stack (by simp)
  | pop => exact stack (by simp)
  | store => exact stack (by simp)
  | load => exact stack (by simp)
  | down => exact stack (by simp)
  | up => exact stack (by simp)
  | jump => cases e
  | branch => cases e
  | ret => cases e
  | retLink => cases e
  | call => cases e
  | callLink => cases e

/-- It goes on somewhere else, and nothing else has changed. -/
theorem Rep.goto (R : Rep arm base at' s0 N pc m s) {s' : State} (rip : s'.rip = base + at' pc') (reg : s'.reg = s.reg) (mem : s'.mem = s.mem) (vec : s'.vec = s.vec) (data : s'.data = s.data)
    (zf : s'.zf = s.zf) (cf : s'.cf = s.cf) : Rep arm base at' s0 N pc' m s' :=
  ⟨rip, fun r hr h => by rw [reg]; exact R.reg r hr h, by rw [reg]; exact R.sp, R.top, R.used, R.even, fun i h1 h2 => by rw [mem]; exact R.slot i h1 h2, fun a c h => by rw [zf, cf]; exact R.flag a c h,
    fun r => by rw [reg]; exact R.small r, R.tame, fun ha r h1 h2 => by rw [reg]; exact R.rest ha r h1 h2, fun a h => by rw [mem]; exact R.mem a h, fun ha r h1 h2 => by rw [vec]; exact R.vec ha r h1 h2, by rw [data]; exact R.data⟩

/-- After a jump, taken or not. -/
abbrev jumped (b : Bind) (s : State) (cond : Option (String × Bool)) (rip : Nat) : State := noted b s (.jump (n "I") cond) { s with rip := rip }

theorem run_jump {k t : Nat} {u : Nat → Nat} (cond : Option (String × Bool)) (hv : Ode.value perm b s (n "I") = some t) :
    execAll perm b base u k s [.jump (n "I") cond] =
      some (.next (jumped b s cond (if (match cond with | none => true | some (flag, want) => Ode.condFlag s flag == want) then base + t else s.rip))) := by
  rcases cond with _ | ⟨flag, want⟩
  · simp only [execAll, Ode.execStmt, hv]; rfl
  · simp only [execAll, Ode.execStmt, hv]
    by_cases c : (Ode.condFlag s flag == want) = true
    · rw [ite_eq_left c, ite_eq_left c]; rfl
    · rw [ite_eq_right c, ite_eq_right c]

theorem stepped_trace (R : Rep arm base at' s0 N pc m s) (rip : Nat) : (stepped s rip).trace = s.trace ++ [(base + at' pc, 0)] := by show s.trace ++ [(s.rip, 0)] = _; rw [R.rip]

theorem jumped_trace (cond : Option (String × Bool)) (rip : Nat) : (jumped b s cond rip).trace = s.trace := by
  show s.trace ++ Ode.observed b s _ = _; simp [Ode.observed, Ode.stmtParts]

theorem sim_jump (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (R : Rep arm base at' s0 N pc m s) {x y z : Nat} (I : Is arm at' callee i.bind 22 x y z i.effect) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N x m s' ∧ s'.trace = s.trace ++ [(base + at' pc, 0)] := by
  generalize he : i.effect = eff at I
  cases I with
  | jump Z =>
    exact ⟨jumped i.bind (stepped s (p.base + i.next)) none (p.base + at' x), by rw [exec_eq, he]; exact run_jump none Z.value, R.goto (by rw [← hb]; rfl) rfl rfl rfl rfl rfl rfl,
      (jumped_trace _ _).trans (stepped_trace R _)⟩
  | bin hf => omega
  | binI hf => omega

theorem flag_cond {k p q : Nat} {f : String} {want : Bool} {s : State} (h : k = 1 ∧ f = "zf" ∧ want = true ∨ k = 2 ∧ f = "zf" ∧ want = false ∨ k = 3 ∧ f = "cf" ∧ want = true ∨ k = 4 ∧ f = "hi" ∧ want = false ∨
      k = 5 ∧ f = "hi" ∧ want = true ∨ k = 6 ∧ f = "cf" ∧ want = false) (z : s.zf = decide (p = q)) (c : s.cf = decide (p < q)) : (Ode.condFlag s f == want) = holds k p q := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals rw [Bool.eq_iff_iff]
  all_goals simp [Ode.condFlag, holds, z, c]
  all_goals omega

theorem sim_branch (p : Program) (hb : p.base = base) (i : Instr) (u : Nat → Nat) (R : Rep arm base at' s0 N pc m s) (hn : i.next = at' (pc + 1)) {x y z : Nat} (hz : z = pc + 1)
    (I : Is arm at' callee i.bind 20 x y z i.effect) {f : Nat × Nat} (hf : m.fl = some f) :
    ∃ s', Ode.exec perm p i u s = some (.next s') ∧ Rep arm base at' s0 N (if holds x f.1 f.2 then y else z) m s' ∧ s'.trace = s.trace ++ [(base + at' pc, 0)] := by
  generalize he : i.effect = eff at I
  obtain ⟨z1, c1⟩ := R.flag f.1 f.2 hf
  cases I with
  | branch hc Z =>
    have hh := flag_cond (s := stepped s (p.base + i.next)) hc z1 c1
    refine ⟨jumped i.bind (stepped s (p.base + i.next)) _ (if holds x f.1 f.2 then p.base + at' y else p.base + i.next), by rw [exec_eq, he, run_jump _ Z.value, ← hh],
      R.goto ?_ rfl rfl rfl rfl rfl rfl, (jumped_trace _ _).trans (stepped_trace R _)⟩
    show (if holds x f.1 f.2 then p.base + at' y else p.base + i.next) = _
    rw [hb, hn, hz]; split <;> rfl
  | bin hf => omega
  | binI hf => omega

/-- A return: where it goes, and the stack pointer. -/
theorem sim_ret (p : Program) (i : Instr) (u : Nat → Nat) (F : ∀ a, s0.reg 4 ≤ a → a < s0.reg 4 + (if arm then 0 else 8) → perm.read a = true) (top : s0.reg 4 + (if arm then 0 else 8) < W64)
    (R : Rep arm base at' s0 N pc m s) (sp : m.sp = 32) {x y z : Nat} (I : Is arm at' callee i.bind 18 x y z i.effect) :
    ∃ s', Ode.exec perm p i u s = some (.returned s') ∧ s'.rip = (if arm then s.reg 30 else Ode.load s.mem (s0.reg 4) 8) ∧ s'.reg 4 = s0.reg 4 + (if arm then 0 else 8) ∧
      (∀ r, r ≠ 4 → s'.reg r = s.reg r) ∧ s'.mem = s.mem ∧ s'.vec = s.vec ∧ s'.data = s.data ∧ s'.trace = s.trace ++ (base + at' pc, 0) :: (if arm then [] else [(s0.reg 4, 8)]) := by
  generalize he : i.effect = eff at I
  have h4 := R.sp; rw [sp] at h4
  have h4 : s.reg 4 = s0.reg 4 := by omega
  cases I with
  | ret ha =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at F top ⊢
    have al : Ode.allowed perm.read (s.reg 4) 8 = true := Ode.allowed_of _ _ _ fun a h1 h2 => F a (by omega) (by omega)
    refine ⟨setReg { stepped s (p.base + i.next) with rip := Ode.load s.mem (s.reg 4) 8, trace := (stepped s (p.base + i.next)).trace ++ [(s.reg 4, 8)] } 4 (s.reg 4 + 8), ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · rw [exec_eq, he]; simp only [execAll]; exact ite_eq_left al
    · show Ode.load s.mem (s.reg 4) 8 = _; rw [h4]
    · show (s.reg 4 + 8) % Ode.M64 = _; rw [h4]; exact mod_small top
    · intro r hr; show (if r = 4 then _ else _) = _; rw [ite_eq_right hr]
    · show (s.trace ++ [(s.rip, 0)]) ++ [(s.reg 4, 8)] = _; rw [R.rip, h4, List.append_assoc]; rfl
  | retLink ha =>
    simp only [ha, ↓reduceIte] at F top ⊢
    refine ⟨{ stepped s (p.base + i.next) with rip := s.reg 30 }, ?_, rfl, h4, fun r _ => rfl, rfl, rfl, rfl, ?_⟩
    · rw [exec_eq, he]; simp only [execAll]; rw [show Ode.regIndex "x30" = some 30 by decide]; rfl
    · show s.trace ++ [(s.rip, 0)] = _; rw [R.rip]
  | bin hf => omega
  | binI hf => omega

end

end OdeVerify
