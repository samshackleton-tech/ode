import SoundState
/-!
# Why the verifier's yes is right, 3: an instruction on symbols and the instruction on the machine
-/
namespace Ode
open Arithmetic

/-- The number that `w` bytes of a run make is what is read there. -/
theorem digits_run (mem : Nat → Byte) (a n : Nat) : ∀ (w o : Nat), o + w ≤ n →
    digits ((List.range n).map fun k => Val.int (mem (a + k))) w o = some ((load mem (a + o) w : Nat) : Int)
  | 0, _, _ => rfl
  | w + 1, o, h => by
    rw [digits, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, digits_run mem a n w (o + 1) (by omega)]
    simp only [load, Nat.add_assoc, Int.natCast_add, Int.natCast_mul]; rfl

theorem lookup_semEnv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (x : String) : ∀ (env : List (String × SVal)),
    (semEnv ctx s0 ρ env).lookup x = (env.lookup x).map (semv ctx s0 ρ)
  | [] => rfl
  | (n, v) :: rest => by
    have ih := lookup_semEnv ctx s0 ρ x rest
    simp only [semEnv, List.map, List.lookup] at ih ⊢
    cases h : x == n with
    | true => rfl
    | false => exact ih

/-- Element `j` of such a list is the number that the array has there. -/
theorem Each.isOf_elem {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {l : Each} {v : SVal} (h : l.isOf v = true) {mem : Nat → Byte} {a n : Nat} (hv : semv ctx s0 ρ v = .bytes ((List.range n).map fun k => (mem (a + k)).val))
    {j : Nat} (fit : l.eb * j + l.eb ≤ n) : 0 < l.eb ∧ l.elem ctx s0 ρ j (load mem (a + l.eb * j) l.eb) := by
  have there {x : String} (h : (x != l.x && l.env.lookup x == some v) = true) :
      ((l.x, Val.int j) :: semEnv ctx s0 ρ l.env).lookup x = some (.list ((List.range n).map fun k => Val.int (mem (a + k)))) := by
    obtain ⟨ne, h⟩ := Bool.and_eq_true_iff.mp h
    rw [List.lookup_cons, beq_false_of_ne (by simpa using ne), lookup_semEnv, beq_iff_eq.mp h, Option.map_some, hv, Val.bytes, List.map_map]; rfl
  unfold Each.isOf at h
  dsimp only at h
  split at h
  · next x y hb =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨e1, rfl⟩, h⟩ := h
    have h := there (by simpa using h)
    rw [e1] at fit ⊢
    refine ⟨Nat.one_pos, 2, ?_⟩
    simp only [hb, evalSpec, h, List.lookup_cons, beq_self_eq_true, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    rw [List.getElem?_map, List.getElem?_range (by omega)]; simp [load]
  · next f x o k y hb =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨e1, pos⟩, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
    have h := there (by simpa using h)
    refine ⟨pos, 3, ?_⟩
    have known : f ≠ "len" ∧ own.contains f = true ∧ viewWidth f ≠ 0 := by
      have pos := pos; rw [← e1] at pos; unfold viewWidth at pos ⊢
      split at pos
      · next g => rw [beq_iff_eq.mp g]; decide
      · split at pos
        · next g => rw [beq_iff_eq.mp g]; decide
        · split at pos
          · next g => rw [beq_iff_eq.mp g]; decide
          · omega
    have prod : binop "*" (.int (l.eb : Int)) (.int (j : Int)) = some (.int ((l.eb * j : Nat) : Int)) := by rw [Int.natCast_mul]; rfl
    simp only [hb, evalSpec, evalList, h, List.lookup_cons, beq_self_eq_true, Int.natCast_nonneg, ↓reduceIte, prod, beq_false_of_ne known.1, known.2.1, Bool.false_eq_true]
    show builtin f [.list _, .int _] = _
    have : ¬ (viewWidth f = 0 ∨ ((l.eb * j : Nat) : Int) < 0) := by have := known.2.2; omega
    rw [builtin, if_neg this, e1, Int.toNat_natCast, digits_run mem a n l.eb (l.eb * j) fit, Option.map_some]
  · cases h

/-- What is said of it is so, and it is said that it is what it was: so it is. -/
theorem Says.entry_so {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {y : Says} {w b : Nat} {x : String} {len : RegionLen} (hw : ctx.contract.outs[w]? = some (x, b, len)) (room : len.val s0 ≤ M64)
    (h : y.entry w len = true) {lo : Int} {k c : Nat} (hk : k < len.val s0) (so : y.so ctx s0 ρ T lo k c) : c = (s0.mem (s0.reg b + k)).val := by
  have hv : semv ctx s0 ρ (.inRun w) = .bytes ((List.range (len.val s0)).map fun k => (s0.mem (s0.reg b + k)).val) := by simp only [semv, hw]
  unfold Says.entry at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact so _ hv k (by rw [ev_const]; omega) _ (by rw [List.getElem?_map, List.getElem?_range hk]; rfl)
  · next l _ _ =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨of_, rfl⟩, h⟩ := h
    have pos : 0 < l.eb := by
      rcases Nat.eq_zero_or_pos l.eb with e | e
      · unfold Each.isOf at of_; dsimp only at of_; split at of_ <;> simp [e] at of_
      · exact e
    have whole : len.val s0 % l.eb = 0 ∧ len.val s0 ≤ l.n * l.eb := by
      split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      · exact ⟨by rw [RegionLen.val, Nat.mul_mod, h.1, Nat.mul_zero, Nat.zero_mod], Nat.le_trans room h.2⟩
      · exact h
    have q := Nat.div_add_mod k l.eb; have r := Nat.mod_lt k pos
    have fit : l.eb * (k / l.eb) + l.eb ≤ len.val s0 := by
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero whole.1
      have : k / l.eb < m := Nat.div_lt_of_lt_mul (by omega)
      rw [hm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    have := so (k / l.eb) (k % l.eb) _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)) r (by rw [ev_const]; omega) (Each.isOf_elem of_ hv fit).2
    rw [this, load_byteAt_gen _ _ _ _ r, Nat.add_assoc, q]
  · cases h

/-- The newest piece with such a byte says that it is what it was at entry. -/
theorem asAtEntry_sound {facts : Facts} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) {w : Nat} {len : RegionLen} {lo hi : Row} {quiet : Bool} : ∀ {ps : List Piece},
    asAtEntry facts w len lo hi quiet ps = true → ∀ x : Int, 0 ≤ x → ev ρ lo ≤ x → x < ev ρ hi → x < ev ρ len.row →
      ∃ p, newest ρ (.out w) x ps = some p ∧ (∃ y ∈ p.says, y.entry w len = true) ∧ (quiet = true → p.quiet = true)
  | [], h, _, _, _, _, _ => by cases h
  | p :: older, h, x, h0, h1, h2, h3 => by
    unfold asAtEntry at h
    split at h
    · next hc =>
      have no : ¬ p.has ρ (.out w) x := by
        rcases Bool.or_eq_true_iff.mp hc with ne | ap
        · exact fun g => by rw [g.1] at ne; simp at ne
        · exact Piece.apart_sound ap hf h1 h2
      rw [newest_cons_not no]; exact asAtEntry_sound hf h x h0 h1 h2 h3
    · next hc =>
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at h hc
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h
      have a1 : ev ρ p.lo ≤ x := by
        rcases g3 with e | g3
        · rw [e, ev_const]; exact h0
        · have := atOnce_sound g3 hf; rw [ev_sub] at this; omega
      have a2 : x < ev ρ p.hi := by
        rcases g4 with e | g4
        · rw [e]; exact h3
        · have := atOnce_sound g4 hf; rw [ev_sub] at this; omega
      exact ⟨p, newest_cons_has ⟨hc.1, a1, a2⟩, g1, fun q => g2.resolve_right (by simp [q])⟩

/-- The setting of every lemma here: the verifier's `ctx` is of the program `p`, and `s0` is a state at the
function's entry of which the caller has seen to what the contract asks. -/
structure Setting (ctx : Ctx) (p : Program) (s0 : State) : Prop where
  code : p.code = ctx.code
  pre : ctx.contract.pre p s0
  quiet : ctx.contract.quietAt s0

namespace Setting
variable {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
include E
theorem rip : s0.rip = p.base := E.pre.1
theorem small (r : Nat) : s0.reg r < M64 := E.pre.2.1 r
theorem stackAt : ctx.contract.stackAt s0 ≤ s0.reg RSP := E.pre.2.2.1
theorem stack : ctx.contract.stack ≤ s0.reg RSP := Nat.le_trans (Contract.stack_le_stackAt _ _) E.stackAt
theorem above : s0.reg RSP + ctx.contract.slot < M64 := E.pre.2.2.2.1
theorem fits {o : Nat} {i : Instr} (h : (o, i) ∈ p.code) : p.base + i.next < M64 := E.pre.2.2.2.2.1 (o, i) h
/-- A run given to read: in memory, and with no byte in the frame or the address to return to. -/
theorem regionAt {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) :
    s0.reg r + l.val s0 ≤ M64 ∧ (l.val s0 = 0 ∨ ctx.contract.stackAt s0 + ctx.contract.slot = 0 ∨
      s0.reg r + l.val s0 ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) := by
  obtain ⟨h1, h2⟩ := E.pre.2.2.2.2.2.1 r l h
  have := E.stackAt
  unfold Apart at h2
  exact ⟨h1, by omega⟩
theorem region {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) :
    s0.reg r + l.val s0 ≤ M64 ∧ (l.val s0 = 0 ∨ ctx.contract.stack + ctx.contract.slot = 0 ∨
      s0.reg r + l.val s0 ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) := by
  obtain ⟨h1, h2⟩ := E.regionAt h
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact ⟨h1, by omega⟩
theorem byte {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) (k : Nat) (hk : k < l.val s0) : (s0.mem (s0.reg r + k)).val < 256 :=
  (s0.mem _).isLt
/-- A run given to write: in memory, and with no byte in the frame or the address to return to. -/
theorem outAt {x : String} {r : Nat} {n : RegionLen} (h : (x, r, n) ∈ ctx.contract.outs) :
    s0.reg r + n.val s0 ≤ M64 ∧ (n.val s0 = 0 ∨ ctx.contract.stackAt s0 + ctx.contract.slot = 0 ∨
      s0.reg r + n.val s0 ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) := by
  obtain ⟨h1, h2, _⟩ := E.pre.2.2.2.2.2.2.1 x r n h
  have := E.stackAt
  unfold Apart at h2
  exact ⟨h1, by omega⟩
/-- Any array that the function is given. -/
theorem runAt {a : Run} (h : a ∈ ctx.contract.runs) :
    s0.reg a.base + a.len.val s0 ≤ M64 ∧ (a.len.val s0 = 0 ∨ ctx.contract.stackAt s0 + ctx.contract.slot = 0 ∨
      s0.reg a.base + a.len.val s0 ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg a.base) := by
  obtain ⟨x, r, m, l⟩ := a
  cases m with
  | read => exact E.regionAt (mem_regionsOf.mpr ⟨x, h⟩)
  | out => exact E.outAt (mem_outsOf.mpr ⟨.out, by decide, h⟩)
  | inout => exact E.outAt (mem_outsOf.mpr ⟨.inout, by decide, h⟩)
theorem out {x : String} {r : Nat} {n : RegionLen} (h : (x, r, n) ∈ ctx.contract.outs) :
    s0.reg r + n.val s0 ≤ M64 ∧ (n.val s0 = 0 ∨ ctx.contract.stack + ctx.contract.slot = 0 ∨
      s0.reg r + n.val s0 ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) := by
  obtain ⟨h1, h2⟩ := E.outAt h
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact ⟨h1, by omega⟩
/-- A run given to write and one given to read: no byte in common, but where the contract says that they may have some. -/
theorem outRegion {x : String} {r : Nat} {n : RegionLen} (h : (x, r, n) ∈ ctx.contract.outs) {r' : Nat} {l : RegionLen} (h' : (r', l) ∈ ctx.contract.regions) :
    (n.val s0 = 0 ∨ l.val s0 = 0 ∨ s0.reg r + n.val s0 ≤ s0.reg r' ∨ s0.reg r' + l.val s0 ≤ s0.reg r) ∨
      ctx.contract.mayShare x r' true = true ∨ ctx.contract.mayShare x r' false = true ∧ s0.reg r = s0.reg r' ∧ n.val s0 = l.val s0 := (E.pre.2.2.2.2.2.2.1 x r n h).2.2 r' l h'
/-- Two runs given to write, not the same one, lie apart. -/
theorem outOut {i j : Nat} {x x' : String} {r r' : Nat} {n n' : RegionLen} (hi : ctx.contract.outs[i]? = some (x, r, n))
    (hj : ctx.contract.outs[j]? = some (x', r', n')) (ne : i ≠ j) :
    n.val s0 = 0 ∨ n'.val s0 = 0 ∨ s0.reg r + n.val s0 ≤ s0.reg r' ∨ s0.reg r' + n'.val s0 ≤ s0.reg r := by
  have P := List.pairwise_iff_getElem.mp E.pre.2.2.2.2.2.2.2.1
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := P i j li lj lt
    rw [ei, ej] at this
    exact this
  · have := P j i lj li gt
    rw [ei, ej] at this
    unfold Apart at this; omega
/-- An address in a run given to read is in no run given to write, but one of which the contract says that the two may have bytes in common: if only as one array, they are. -/
theorem region_out {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) {a : Nat} (h1 : s0.reg r ≤ a) (h2 : a < s0.reg r + l.val s0) :
    ctx.contract.inOut s0 a = false ∨ ∃ x r' n, (x, r', n) ∈ ctx.contract.outs ∧ (s0.reg r' ≤ a ∧ a < s0.reg r' + n.val s0) ∧
      (ctx.contract.mayShare x r true = true ∨ ctx.contract.mayShare x r false = true ∧ s0.reg r' = s0.reg r) := by
  unfold Contract.inOut
  cases hi : ctx.contract.outs.any fun (_, r, l) => s0.reg r ≤ a && a < s0.reg r + l.val s0 with
  | false => exact Or.inl rfl
  | true =>
    obtain ⟨⟨x, r', n⟩, hm, hc⟩ := List.any_eq_true.mp hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases E.outRegion hm h with no | g | ⟨g1, g2, _⟩
    · omega
    · exact Or.inr ⟨x, r', n, hm, hc, Or.inl g⟩
    · exact Or.inr ⟨x, r', n, hm, hc, Or.inr ⟨g1, g2⟩⟩
theorem share_none {x : String} {r : Nat} {any : Bool} (none_ : ctx.contract.shared = []) : ctx.contract.mayShare x r any ≠ true := fun h => by
  have _ := E; unfold Contract.mayShare at h; rw [none_] at h; cases h
/-- Where no two may have bytes in common, it is in none. -/
theorem region_notOut (none_ : ctx.contract.shared = []) {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) {a : Nat} (h1 : s0.reg r ≤ a) (h2 : a < s0.reg r + l.val s0) :
    ctx.contract.inOut s0 a = false := (E.region_out h h1 h2).resolve_right fun ⟨_, _, _, _, _, g⟩ => g.elim (E.share_none none_) fun g => E.share_none none_ g.1
theorem outRegion_none (none_ : ctx.contract.shared = []) {x : String} {r : Nat} {n : RegionLen} (h : (x, r, n) ∈ ctx.contract.outs) {r' : Nat} {l : RegionLen} (h' : (r', l) ∈ ctx.contract.regions) :
    n.val s0 = 0 ∨ l.val s0 = 0 ∨ s0.reg r + n.val s0 ≤ s0.reg r' ∨ s0.reg r' + l.val s0 ≤ s0.reg r :=
  (E.outRegion h h').resolve_right fun g => g.elim (E.share_none none_) fun g => E.share_none none_ g.1
theorem frame_notOutAt {a : Nat} (h1 : s0.reg RSP - ctx.contract.stackAt s0 ≤ a) (h2 : a < s0.reg RSP + ctx.contract.slot) :
    ctx.contract.inOut s0 a = false := by
  unfold Contract.inOut
  rw [List.any_eq_false]
  intro ⟨x, r', n⟩ hm
  have := (E.outAt hm).2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega
/-- An address of the frame, or of the address to return to, is in no run given to write. -/
theorem frame_notOut {a : Nat} (h1 : s0.reg RSP - ctx.contract.stack ≤ a) (h2 : a < s0.reg RSP + ctx.contract.slot) :
    ctx.contract.inOut s0 a = false := by
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact E.frame_notOutAt (by omega) h2
end Setting

/-- The register the verifier reads a name as: the register the machine reads it as, and one the function's
machine has. -/
theorem Ctx.regOf_some {ctx : Ctx} {bind : Bind} {n : String} {r : Nat} (h : ctx.regOf bind n = some r) :
    Ode.regOf bind n = some r ∧ r < ctx.nreg := by
  unfold Ctx.regOf at h
  cases hr : Ode.regOf bind n with
  | none => rw [hr] at h; cases h
  | some r' =>
    rw [hr] at h
    simp only [Option.filter] at h
    split at h
    next hlt => injection h with h; subst h; exact ⟨rfl, of_decide_eq_true hlt⟩
    next => cases h

theorem regOfIn_mem (name : String) : ∀ (args : List (String × Kind)) (regs : List Nat) (r : Nat),
    regOfIn name args regs = some r → r ∈ regs
  | [], _, _, h => by simp [regOfIn] at h
  | _ :: _, [], _, h => by simp [regOfIn] at h
  | (n, _) :: args, x :: regs, r, h => by
    simp only [regOfIn] at h
    split at h
    · injection h with h; subst h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (regOfIn_mem name args regs r h)

/-- A register an argument is in is a register of the function's machine. -/
theorem argRegs_lt {c : Contract} {r : Nat} (h : r ∈ c.argRegs) : r < c.regs := (argRegs_spec h).1

/-- The register that says how long an array is, is an argument's. -/
theorem lenOf_mem {c : Contract} {e : Extent} {lr w : Nat} (h : c.lenOf e = some (.reg lr w)) : lr ∈ c.argRegs := by
  cases e with
  | const _ => cases h
  | given len _ =>
    obtain ⟨_, hr, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact regOfIn_mem len c.args c.argRegs lr hr

theorem runs_reg_mem {c : Contract} {a : Run} {lr w : Nat} (h : a ∈ c.runs) (hr : a.len = .reg lr w) : lr ∈ c.argRegs := by
  obtain ⟨_, _, hl⟩ := mem_runsIn h; exact lenOf_mem (hr ▸ hl)

theorem runs_reg_lt {c : Contract} {a : Run} {lr w : Nat} (h : a ∈ c.runs) (hr : a.len = .reg lr w) : lr < c.regs := argRegs_lt (runs_reg_mem h hr)

theorem regions_lt {c : Contract} {b : Nat} {l : RegionLen} (h : (b, l) ∈ c.regions) :
    b < c.regs ∧ ∀ lr w, l = .reg lr w → lr < c.regs := by
  obtain ⟨_, m⟩ := mem_regionsOf.mp h
  exact ⟨argRegs_lt (runsIn_base m), fun lr _ hlr => runs_reg_lt m hlr⟩

theorem signed_ev (ρ : Nat → Int) (r : Row) : ev ρ (signed r) = ev ρ r ∨ ev ρ (signed r) = ev ρ r - 2 ^ 64 := by
  unfold signed
  split
  next k hk =>
    split
    · right; rw [ev_isConst hk]; simp
    · left; rfl
  next => left; rfl

theorem lookupSpan_spec {facts : Facts} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ)
    {src : SVal} {o : Row} {w : Nat} {l : List (Nat × SVal × Row × Nat)} {v : Nat} (h : lookupSpan facts src o w l = some v) :
    ∃ o', (v, src, o', w) ∈ l ∧ ev ρ o = ev ρ o' := by
  have find : ∀ {at_ : Row → Bool}, (∀ o', at_ o' = true → ev ρ o = ev ρ o') →
      (l.find? fun (_, src', o', w') => w' == w && at_ o' && src' == src).map Prod.fst = some v →
      ∃ o', (v, src, o', w) ∈ l ∧ ev ρ o = ev ρ o' := fun {at_} same h => by
    obtain ⟨⟨v', src', o', w'⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc := List.find?_some hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, ho⟩, rfl⟩ := hc
    exact ⟨o', List.mem_of_find?_eq_some hm, same o' ho⟩
  unfold lookupSpan at h
  dsimp only at h
  cases h1 : (l.find? fun (_, src', o', w') => w' == w && o' == o && src' == src).map Prod.fst with
  | some v1 =>
    rw [h1] at h; injection h with h; subst h
    exact find (at_ := (· == o)) (fun o' ho => by rw [beq_iff_eq.mp ho]) h1
  | none =>
    rw [h1] at h
    refine find (at_ := fun o' => !((Lin.isConst o).isSome && (Lin.isConst o').isSome) && plain facts (Lin.sub o o') && plain facts (Lin.sub o' o)) (fun o' ho => ?_) h
    obtain ⟨p, p2⟩ := Bool.and_eq_true_iff.mp ho
    have p1 := (Bool.and_eq_true_iff.mp p).2
    have e1 := plain_sound p1 ρ hf; have e2 := plain_sound p2 ρ hf
    simp only [ev_sub] at e1 e2; omega

theorem lookupSpanVar_mem {v : Nat} {src : SVal} {w : Nat} {o : Row} :
    ∀ {l : List (Nat × SVal × Row × Nat)}, lookupSpanVar v src w l = some o → (v, src, o, w) ∈ l
  | [], h => by simp [lookupSpanVar] at h
  | (v', src', o', w') :: rest, h => by
    unfold lookupSpanVar at h
    split at h
    next he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      injection h with h; subst h
      exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (lookupSpanVar_mem h)

theorem findSpanVar_mem {v : Nat} {src : SVal} {o : Row} {w : Nat} :
    ∀ {l : List (Nat × SVal × Row × Nat)}, findSpanVar v l = some (src, o, w) → (v, src, o, w) ∈ l
  | [], h => by simp [findSpanVar] at h
  | (v', src', o', w') :: rest, h => by
    unfold findSpanVar at h
    split at h
    next he =>
      simp only [beq_iff_eq] at he; subst he
      injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (findSpanVar_mem h)

/-- From one state of the verifier to a later one: the unknowns in use keep their values, and what the
later state holds is so; and the table of terms only grows. -/
structure Carried (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (ρ' : Nat → Int) (s' : Sym) (st' : State) : Prop where
  agree : Agree s.nvars ρ ρ'
  mono : s.nvars ≤ s'.nvars
  holds : Holds ctx s0 ρ' s' st'
  wf : WF ctx s'
  ext : Ext s.terms s'.terms

theorem Carried.here {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    Carried ctx s0 ρ s ρ s st := ⟨Agree.refl _ _, Nat.le_refl _, H, wf, Ext.refl _⟩

/-- A number is found and right: the state carries on, and the row is that number. -/
def Got (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) (x : Nat) (r : Row × Sym) : Prop :=
  ∃ ρ', Carried ctx s0 ρ s ρ' r.2 st ∧ bounded r.2.nvars r.1 ∧ ev ρ' r.1 = (x : Int)

theorem Carried.then {ctx : Ctx} {s0 : State} {ρ ρ1 ρ2 : Nat → Int} {s s1 s2 : Sym} {st1 st2 : State}
    (a : Carried ctx s0 ρ s ρ1 s1 st1) (b : Carried ctx s0 ρ1 s1 ρ2 s2 st2) : Carried ctx s0 ρ s ρ2 s2 st2 :=
  ⟨Agree.trans a.mono a.agree b.agree, Nat.le_trans a.mono b.mono, b.holds, b.wf, a.ext.trans b.ext⟩

theorem Carried.got {ctx : Ctx} {s0 : State} {ρ ρ1 : Nat → Int} {s s1 : Sym} {st : State} {x : Nat} {r : Row × Sym}
    (a : Carried ctx s0 ρ s ρ1 s1 st) (g : Got ctx s0 ρ1 s1 st x r) : Got ctx s0 ρ s st x r :=
  let ⟨ρ2, c, b, e⟩ := g; ⟨ρ2, a.then c, b, e⟩

/-- The unknowns with one more given a value. -/
def extend (ρ : Nat → Int) (n : Nat) (x : Int) : Nat → Int := fun k => if k = n then x else ρ k

theorem extend_new (ρ : Nat → Int) (n : Nat) (x : Int) : extend ρ n x n = x := by simp [extend]

theorem extend_agree (ρ : Nat → Int) (n : Nat) (x : Int) : Agree n ρ (extend ρ n x) := fun k hk => by
  show ρ k = if k = n then x else ρ k
  rw [if_neg (by omega)]

/-- More unknowns in use: what the state held stays so. -/
theorem Carried.unknowns {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State} {n : Nat} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ag : Agree s.nvars ρ ρ') (le : s.nvars ≤ n) :
    Carried ctx s0 ρ s ρ' { s with nvars := n } st := by
  have H' := H.agree wf ag
  refine ⟨ag, le, ?_, ?_, Ext.refl _⟩
  · exact {
      choices := H'.choices
      pieces := H'.pieces, vecIntact := H'.vecIntact, entry := H'.entry, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf
      spans := H'.spans, spec := H'.spec, mem := H'.mem, words := H'.words, facts := H'.facts, known := H'.known }
  · exact {
      choices := fun x m => (wf.choices x m).mono le
      pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _)
      spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩
      regs := Nat.le_trans wf.regs le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      facts := fun f m => bounded_mono le (wf.facts f m)
      known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m)
      words := wf.words.mono rfl rfl le }

/-- One more unknown, with facts of it and one thing known of it: what the state held stays so, where the
facts and the thing known are so of the value the unknown is given. -/
theorem Carried.fresh {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (x : Int) (rows : List Row) (k : Known)
    (hb : ∀ f ∈ rows, bounded (s.nvars + 1) f) (hk : k.wf (s.nvars + 1) s.terms.length)
    (hrows : ∀ f ∈ rows, f.holds (extend ρ s.nvars x)) (hknown : k.holds ctx s0 (extend ρ s.nvars x) s.terms) :
    Carried ctx s0 ρ s (extend ρ s.nvars x) { s with nvars := s.nvars + 1, known := k :: s.known, facts := rows ++ s.facts } st := by
  have ag := extend_agree ρ s.nvars x
  have H' := H.agree wf ag
  have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
  refine ⟨ag, le, ?_, ?_, Ext.refl _⟩
  · exact {
      choices := H'.choices
      pieces := H'.pieces
      vecIntact := H'.vecIntact
      entry := H'.entry, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, spans := H'.spans,
      spec := H'.spec, mem := H'.mem, words := H'.words,
      facts := fun f m => (Facts.mem_append.mp m).elim (hrows f) (H'.facts f),
      known := fun k' m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hknown
        · exact H'.known k' m }
  · exact {
      choices := fun x m => (wf.choices x m).mono le
      pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _)
      spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩
      regs := Nat.le_trans wf.regs le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      words := wf.words.mono rfl rfl le
      facts := fun f m => (Facts.mem_append.mp m).elim (hb f) (fun m => bounded_mono le (wf.facts f m))
      known := fun k' m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hk
        · exact Known.wf_mono le (Nat.le_refl _) (wf.known k' m) }

theorem carried_addFacts {ctx : Ctx} {s0 st : State} {ρ ρ' : Nat → Int} {s s1 : Sym}
    (c1 : Carried ctx s0 ρ s ρ' s1 st) {rows : List Row}
    (h1 : ∀ f ∈ rows, Row.holds ρ' f) (h2 : ∀ f ∈ rows, bounded s1.nvars f) :
    Carried ctx s0 ρ s ρ' { s1 with facts := rows ++ s1.facts } st := by
  refine ⟨c1.agree, c1.mono, ?_, ?_, c1.ext⟩
  · exact { c1.holds with facts := fun f m => (Facts.mem_append.mp m).elim (h1 f) (c1.holds.facts f) }
  · exact { c1.wf with
      words := c1.wf.words.mono rfl rfl (Nat.le_refl _),
      facts := fun f m => (Facts.mem_append.mp m).elim (h2 f) (c1.wf.facts f) }

theorem inWord32_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {v : Nat} :
    ∀ {ks : List Known}, (∀ k ∈ ks, k.holds ctx s0 ρ T) → inWord32 v ks = true → 0 ≤ ρ v ∧ ρ v < W32i
  | [], _, h => by simp [inWord32] at h
  | k :: rest, hk, h => by
    cases k with
    | word32 lo hi =>
      simp only [inWord32, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact hk (.word32 lo hi) (List.mem_cons_self ..) v h1 h2
      · exact inWord32_sound (fun k' m => hk k' (List.mem_cons_of_mem _ m)) h
    | bin _ _ _ _ | held _ _ _ | div _ _ _ | rotr _ _ _ | termVal _ _ =>
      simp only [inWord32] at h
      exact inWord32_sound (fun k' m => hk k' (List.mem_cons_of_mem _ m)) h

/-- That each word in a sum is one. -/
theorem Sym.wordBounds_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (b : bounded s.nvars r) : Carried ctx s0 ρ s ρ (s.wordBounds r) st := by
  have each {f : Row} (m : f ∈ (r.coeff.zipIdx.filterMap fun (c, v) =>
      if c != 0 && inWord32 v s.known && !(plain s.facts (Lin.var v) && plain s.facts (Lin.sub (Lin.const (W32i - 1)) (Lin.var v)))
      then some [Lin.var v, Lin.sub (Lin.const (W32i - 1)) (Lin.var v)] else none).flatten) :
      ∃ v, v < s.nvars ∧ (0 ≤ ρ v ∧ ρ v < W32i) ∧ (f = Lin.var v ∨ f = Lin.sub (Lin.const (W32i - 1)) (Lin.var v)) := by
    obtain ⟨two, m2, mf⟩ := List.mem_flatten.mp m
    obtain ⟨⟨c, v⟩, mz, e⟩ := List.mem_filterMap.mp m2
    dsimp only at e
    split at e
    · next h =>
      injection e with e; subst e
      simp only [Bool.and_eq_true] at h
      have hv := (List.mem_zipIdx mz).2.1
      exact ⟨v, Nat.lt_of_lt_of_le (by omega) b, inWord32_sound H.known h.1.2, by simpa using mf⟩
    · cases e
  refine carried_addFacts (Carried.here H wf) (fun f m => ?_) (fun f m => ?_)
  · obtain ⟨v, _, hv, rfl | rfl⟩ := each m
    · rw [holds_iff, ev_var]; exact hv.1
    · rw [holds_iff, ev_sub, ev_const, ev_var]; omega
  · obtain ⟨v, lt, _, rfl | rfl⟩ := each m
    · exact bounded_var lt
    · exact bounded_sub (bounded_const _ _) (bounded_var lt)

/-- Allocate one fresh width-`w` span unknown on snapshot source `src` at offset `o`. -/
private theorem freshSpan_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {src : SVal} {o : Row} {w n : Nat} {f : Nat → Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hbs : src.bounded s.nvars) (hbo : bounded s.nvars o)
    (hs : SpanSource ctx s0 ρ src n f) (ho0 : 0 ≤ ev ρ o) (holt : ev ρ o + (w : Int) ≤ (n : Int))
    (hw : validWidth w = true) :
    let s1 : Sym := { s with
      nvars := s.nvars + 1
      spans := (s.nvars, src, o, w) :: s.spans
      facts := [Lin.var s.nvars, Lin.sub (Lin.const (spanPow256 w - 1)) (Lin.var s.nvars)] ++ s.facts }
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ρ' s.nvars = (loadN f (ev ρ o).toNat w : Int) := by
  intro s1
  let val := loadN f (ev ρ o).toNat w
  let ρ' := extend ρ s.nvars (val : Int)
  have ag : Agree s.nvars ρ ρ' := extend_agree ρ s.nvars (val : Int)
  have H' := H.agree wf ag
  have eo : ev ρ' o = ev ρ o := (ev_agree hbo ag).symm
  have hnew : ρ' s.nvars = (val : Int) := extend_new ρ s.nvars (val : Int)
  have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
  have hlt : val < 256 ^ w := loadN_lt f (ev ρ o).toNat w fun j hj => hs.byte_lt (by omega)
  have hpow : spanPow256 w = ((256 ^ w : Nat) : Int) := spanPow256_eq hw
  refine ⟨ρ', ⟨ag, le, ?_, ?_, Ext.refl _⟩, hnew⟩
  · exact {
      choices := H'.choices
      pieces := H'.pieces, vecIntact := H'.vecIntact,
      entry := H'.entry, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf,
      spec := H'.spec, mem := H'.mem, words := H'.words, known := H'.known,
      facts := fun fl hf => by
        simp only [s1, Facts.mem_more, Facts.mem_none, List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · rw [holds_iff, ev_var, hnew]; exact Int.natCast_nonneg _
        · rw [holds_iff, ev_sub, ev_const, ev_var, hnew, hpow]; omega
        · exact H'.facts fl hf
      spans := fun v1 src1 o1 w1 hm => by
        simp only [s1, List.mem_cons] at hm
        rcases hm with heq | hm
        · injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
          subst h1 h2 h3 h4
          exact ⟨n, f, hs.agree hbs ag, by rw [eo]; exact ho0, by rw [eo]; exact holt, hw, by rw [hnew, eo]⟩
        · exact H'.spans v1 src1 o1 w1 hm }
  · exact {
      choices := fun x m => (wf.choices x m).mono le
      pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _)
      regs := Nat.le_trans wf.regs le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      spec := fun fl m => SFact.bounded_mono le (wf.spec fl m)
      words := wf.words.mono rfl rfl le
      known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m)
      facts := fun fl hf => by
        simp only [s1, Facts.mem_more, Facts.mem_none, List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · exact bounded_var (Nat.lt_succ_self _)
        · exact bounded_sub (bounded_const _ _) (bounded_var (Nat.lt_succ_self _))
        · exact bounded_mono le (wf.facts fl hf)
      spans := fun v1 src1 o1 w1 hm => by
        simp only [s1, List.mem_cons] at hm
        rcases hm with heq | hm
        · injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
          subst h1 h2 h3 h4
          exact ⟨Nat.lt_succ_self _, SVal.bounded_mono le hbs, bounded_mono le hbo⟩
        · exact ⟨Nat.lt_of_lt_of_le (wf.spans v1 src1 o1 w1 hm).1 le,
            SVal.bounded_mono le (wf.spans v1 src1 o1 w1 hm).2.1, bounded_mono le (wf.spans v1 src1 o1 w1 hm).2.2⟩ }

theorem varIdx_dot : ∀ (cs : List Int) (k v : Nat) (ρ : Nat → Int), varIdx cs k = some v →
    Arithmetic.dot cs (fun i => ρ (k + i)) = ρ v
  | [], _, _, _, h => by simp [varIdx] at h
  | c :: xs, k, v, ρ, h => by
    unfold varIdx at h
    split at h
    next hc0 =>
      have hc : c = 0 := beq_iff_eq.mp hc0
      subst hc
      have ih := varIdx_dot xs (k + 1) v ρ h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add]
      have e : (fun i => ρ (k + (i + 1))) = (fun i => ρ (k + 1 + i)) := funext fun i => by congr 1; omega
      rw [e]; exact ih
    next =>
      split at h
      next hc1 =>
        have hc : c = 1 := beq_iff_eq.mp hc1
        subst hc
        split at h
        next hz =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Arithmetic.dot, Int.one_mul, Nat.add_zero, Arithmetic.dot_allZero xs _ hz, Int.add_zero]
        next => cases h
      next => cases h

/-- The unknown `Sym.span` gives stands for the `w` bytes of the source at `o`. -/
theorem span_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {src : SVal} {o : Row} {w n : Nat} {f : Nat → Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hbs : src.bounded s.nvars) (hbo : bounded s.nvars o)
    (hs : SpanSource ctx s0 ρ src n f) (ho0 : 0 ≤ ev ρ o) (holt : ev ρ o + (w : Int) ≤ (n : Int)) (hw : validWidth w = true) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.span src o w).2 st ∧ (s.span src o w).1 < (s.span src o w).2.nvars ∧
      ρ' (s.span src o w).1 = (loadN f (ev ρ o).toNat w : Int) := by
  unfold Sym.span
  cases hl : lookupSpan s.facts src o w s.spans with
  | some v =>
    obtain ⟨o', hm, heq⟩ := lookupSpan_spec H.facts hl
    obtain ⟨n', f', hs', _, _, _, hrv⟩ := H.spans v src o' w hm
    obtain ⟨rfl, rfl⟩ := hs.unique hs'
    exact ⟨ρ, Carried.here H wf, (wf.spans v src o' w hm).1, by show ρ v = _; rw [hrv, heq]⟩
  | none =>
    obtain ⟨ρ1, c1, hnew⟩ := freshSpan_sound H wf hbs hbo hs ho0 holt hw
    exact ⟨ρ1, c1, Nat.lt_succ_self _, hnew⟩

/-- `n` spans of width `w` are the number that the `n * w` bytes from `o` on make. -/
private theorem spanSum_sound {ctx : Ctx} {s0 : State} {src : SVal} {w len : Nat} {f : Nat → Nat} (hw : validWidth w = true) {st : State} :
    ∀ (n : Nat) {s : Sym} {o : Row} {ρ : Nat → Int}, Holds ctx s0 ρ s st → WF ctx s → src.bounded s.nvars → bounded s.nvars o →
    SpanSource ctx s0 ρ src len f → 0 ≤ ev ρ o → ev ρ o + ((n * w : Nat) : Int) ≤ (len : Int) →
    ∃ ρ', Carried ctx s0 ρ s ρ' (Sym.spanSum src w n s o).2 st ∧ bounded (Sym.spanSum src w n s o).2.nvars (Sym.spanSum src w n s o).1 ∧
      ev ρ' (Sym.spanSum src w n s o).1 = (loadN f (ev ρ o).toNat (n * w) : Int)
  | 0, s, o, ρ, H, wf, _, _, _, _, _ => ⟨ρ, Carried.here H wf, bounded_const _ _, by simp [Sym.spanSum, loadN, ev_const]⟩
  | n + 1, s, o, ρ, H, wf, hbs, hbo, hs, ho0, holt => by
    have hnw : (n + 1) * w = w + n * w := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hnw] at holt
    obtain ⟨ρ1, c1, hv, ev1⟩ := span_sound H wf hbs hbo hs ho0 (by omega) hw
    simp only [Sym.spanSum]
    generalize s.span src o w = t at c1 hv ev1 ⊢
    obtain ⟨v, s1⟩ := t
    dsimp only at c1 hv ev1 ⊢
    have eo1 : ev ρ1 (Lin.add o (Lin.const (w : Int))) = ev ρ o + (w : Int) := by
      rw [ev_add, ev_const, ← ev_agree hbo c1.agree]
    obtain ⟨ρ2, c2, bhi, ehi⟩ := spanSum_sound hw n c1.holds c1.wf (SVal.bounded_mono c1.mono hbs)
      (bounded_add (bounded_mono c1.mono hbo) (bounded_const _ _)) (hs.agree hbs c1.agree) (by rw [eo1]; omega) (by rw [eo1]; omega)
    refine ⟨ρ2, c1.then c2, bounded_add (bounded_var (Nat.lt_of_lt_of_le hv c2.mono)) (bounded_scale _ bhi), ?_⟩
    have hto : (ev ρ o + (w : Int)).toNat = (ev ρ o).toNat + w := by omega
    rw [ev_add, ev_scale, ev_var, ← c2.agree v hv, ev1, ehi, spanPow256_eq hw, eo1, hto, hnw, loadN_add]
    simp only [Int.natCast_add, Int.natCast_mul]

/-- What only new unknowns, reads and facts tell apart. -/
theorem Sym.spanSum_same (src : SVal) (w : Nat) : ∀ (n : Nat) (s : Sym) (o : Row),
    ∃ nv sp fs, (Sym.spanSum src w n s o).2 = { s with nvars := nv, spans := sp, facts := fs }
  | 0, s, _ => ⟨s.nvars, s.spans, s.facts, rfl⟩
  | n + 1, s, o => by
    have one : ∃ nv sp fs, (s.span src o w).2 = { s with nvars := nv, spans := sp, facts := fs } := by
      unfold Sym.span; split
      · exact ⟨s.nvars, s.spans, s.facts, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    obtain ⟨_, _, _, e1⟩ := one
    obtain ⟨_, _, _, e2⟩ := Sym.spanSum_same src w n (s.span src o w).2 (Lin.add o (Lin.const (w : Int)))
    exact ⟨_, _, _, by simp only [Sym.spanSum]; rw [e2, e1]⟩

theorem Sym.cut_same {s s' : Sym} {x q r : Row} {m : Int} (h : s.cut x m = some (q, r, s')) :
    ∃ nv sp fs, s' = { s with nvars := nv, spans := sp, facts := fs } := by
  have both : ∀ (src : SVal) (w a b : Nat) (o₁ o₂ : Row), ∃ nv sp fs,
      (Sym.spanSum src w b (Sym.spanSum src w a s o₁).2 o₂).2 = { s with nvars := nv, spans := sp, facts := fs } := fun src w a b o₁ o₂ => by
    obtain ⟨_, _, _, e1⟩ := Sym.spanSum_same src w a s o₁
    obtain ⟨nv, sp, fs, e2⟩ := Sym.spanSum_same src w b (Sym.spanSum src w a s o₁).2 o₂
    exact ⟨nv, sp, fs, by rw [e2, e1]⟩
  unfold Sym.cut at h
  split at h
  · cases h
  · next src o w _ =>
    obtain ⟨k, _, h⟩ := Option.map_eq_some_iff.mp h
    dsimp only at h
    generalize (if (k % 2 == 1 || (lookupSpan s.facts src o 1 s.spans).isSome) = true then 1 else if (k % 4 == 2) = true then 2 else 4) = w' at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, _, h⟩ := h
    subst h
    split
    · exact both _ _ _ _ _ _
    · obtain ⟨nv, sp, fs, e⟩ := both _ _ _ _ _ _
      exact ⟨nv, sp, _, by rw [e]⟩

/-- A loaded word that is cut: the two are its quotient and its remainder. -/
theorem Sym.cut_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {x q r : Row} {m : Int}
    (h : s.cut x m = some (q, r, s')) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bx : bounded s.nvars x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ev ρ' q = ev ρ x / m ∧ ev ρ' r = ev ρ x % m ∧ bounded s'.nvars q ∧ bounded s'.nvars r := by
  unfold Sym.cut at h
  split at h
  · cases h
  next src o w hx =>
  unfold Sym.loaded at hx
  split at hx
  case isFalse => cases hx
  next hc0 =>
  obtain ⟨v, hv, hf⟩ := Option.bind_eq_some_iff.mp hx
  have hm := findSpanVar_mem hf
  have evx : ev ρ x = ρ v := by
    have := varIdx_dot x.coeff 0 v ρ hv
    simp only [Nat.zero_add] at this
    have c0 : x.constant = 0 := beq_iff_eq.mp hc0
    unfold ev; rw [this, c0, Int.add_zero]
  obtain ⟨len, f, hs, o0, olt, hw, hrv⟩ := H.spans v src o w hm
  obtain ⟨_, hbs, hbo⟩ := wf.spans v src o w hm
  obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.mp h
  have hkw : k < w := List.mem_range.mp (List.mem_of_find?_eq_some hk)
  have hkm := List.find?_some hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkm
  obtain ⟨k0, hkm⟩ := hkm
  have w8 : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
    simp only [validWidth, Bool.or_eq_true, beq_iff_eq] at hw; omega
  dsimp only at h
  generalize hw' : (if (k % 2 == 1 || (lookupSpan s.facts src o 1 s.spans).isSome) = true then 1 else if (k % 4 == 2) = true then 2 else 4) = w' at h
  have part : validWidth w' = true ∧ k / w' * w' = k ∧ (w - k) / w' * w' = w - k := by
    split at hw'
    · subst hw'; exact ⟨rfl, by omega, by omega⟩
    · next h1 =>
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
      split at hw'
      · next h2 => simp only [beq_iff_eq] at h2; subst hw'; exact ⟨rfl, by omega, by omega⟩
      · next h2 => simp only [beq_iff_eq] at h2; subst hw'; exact ⟨rfl, by omega, by omega⟩
  obtain ⟨hw'v, pk, pw⟩ := part
  obtain ⟨ρ1, c1, blo, elo⟩ := spanSum_sound hw'v (k / w') H wf hbs hbo hs o0 (by rw [pk]; omega)
  generalize Sym.spanSum src w' (k / w') s o = t1 at h c1 blo elo
  obtain ⟨lo, s1⟩ := t1
  have eo1 : ev ρ1 (Lin.add o (Lin.const (k : Int))) = ev ρ o + (k : Int) := by
    rw [ev_add, ev_const, ← ev_agree hbo c1.agree]
  obtain ⟨ρ2, c2, bhi, ehi⟩ := spanSum_sound hw'v ((w - k) / w') c1.holds c1.wf (SVal.bounded_mono c1.mono hbs)
    (bounded_add (bounded_mono c1.mono hbo) (bounded_const _ _)) (hs.agree hbs c1.agree) (by rw [eo1]; omega) (by rw [eo1, pw]; omega)
  dsimp only at h blo elo c1 c2 bhi ehi
  generalize Sym.spanSum src w' ((w - k) / w') s1 (Lin.add o (Lin.const (k : Int))) = t2 at h c2 bhi ehi
  obtain ⟨hi, s2⟩ := t2
  dsimp only at h c2 bhi ehi
  have c12 := c1.then c2
  rw [pk] at elo
  rw [pw, eo1, show (ev ρ o + (k : Int)).toNat = (ev ρ o).toNat + k by omega] at ehi
  have elo2 : ev ρ2 lo = (loadN f (ev ρ o).toNat k : Int) := by rw [← ev_agree blo c2.agree]; exact elo
  have small : loadN f (ev ρ o).toNat k < 256 ^ k := loadN_lt f _ k fun j hj => hs.byte_lt (by omega)
  have whole : ev ρ x = ev ρ2 lo + m * ev ρ2 hi := by
    rw [evx, hrv, elo2, ehi, ← hkm, show w = k + (w - k) by omega, loadN_add, show k + (w - k) - k = w - k by omega]
    simp only [Int.natCast_add, Int.natCast_mul]
  have lo0 : 0 ≤ ev ρ2 lo := by rw [elo2]; exact Int.natCast_nonneg _
  have lolt : ev ρ2 lo < m := by rw [elo2, ← hkm]; exact Int.ofNat_lt.mpr small
  have pos : 0 < m := Int.lt_of_le_of_lt lo0 lolt
  have eq_ : ev ρ2 hi = ev ρ x / m := by
    rw [whole, Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos), Int.ediv_eq_zero_of_lt lo0 lolt, Int.zero_add]
  have er_ : ev ρ2 lo = ev ρ x % m := by
    rw [whole, Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo0 lolt]
  have blo2 := bounded_mono c2.mono blo
  have bx2 := bounded_mono c12.mono bx
  have exx : ev ρ2 x = ev ρ x := (ev_agree bx c12.agree).symm
  injection h with h1 h; injection h with h2 h3; subst h1 h2 h3
  split
  · exact ⟨ρ2, c12, eq_, er_, bhi, blo2⟩
  · have same0 : ev ρ2 (Lin.sub x (Lin.add lo (Lin.scale m hi))) = 0 := by
      rw [ev_sub, ev_add, ev_scale, exx, whole]; omega
    have bs := bounded_sub bx2 (bounded_add blo2 (bounded_scale m bhi))
    refine ⟨ρ2, carried_addFacts (rows := [_, _]) c12 (fun fr hf => ?_) (fun fr hf => ?_), eq_, er_, bhi, blo2⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · rw [holds_iff, same0]; exact Int.le_refl 0
      · rw [List.mem_singleton.mp hf, holds_iff, ev_scale, same0]; decide
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact bs
      · rw [List.mem_singleton.mp hf]; exact bounded_scale _ bs

theorem Sym.bytes_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {x : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bx : bounded s.nvars x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.bytes x).2 st ∧ ev ρ' (s.bytes x).1 = ev ρ x ∧ bounded (s.bytes x).2.nvars (s.bytes x).1 := by
  unfold Sym.bytes
  cases hc : s.cut x 256 with
  | none => exact ⟨ρ, Carried.here H wf, rfl, bx⟩
  | some p =>
    obtain ⟨q, r, s1⟩ := p
    obtain ⟨ρ', c1, eq, er, bq, br⟩ := Sym.cut_sound hc H wf bx
    exact ⟨ρ', c1, by show ev ρ' (Lin.add r (Lin.scale 256 q)) = _; rw [ev_add, ev_scale, eq, er]; omega, bounded_add br (bounded_scale _ bq)⟩

/-- Soundness of `takeSpan`: the unknown it gives stands for the `w` bytes of the source at `o`. -/
private theorem takeSpan_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State}
    {src : SVal} {o : Row} {w n v : Nat} {f : Nat → Nat} {items rest : Items}
    (h : takeSpan ctx s src o w items = .ok ((v, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hbs : src.bounded s.nvars) (hbo : bounded s.nvars o)
    (hs : SpanSource ctx s0 ρ src n f) (ho0 : 0 ≤ ev ρ o) (holt : ev ρ o + (w : Int) ≤ (n : Int)) (hw : validWidth w = true) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ v < s'.nvars ∧ ρ' v = (loadN f (ev ρ o).toNat w : Int) := by
  unfold takeSpan at h
  have known : ∀ {v o'}, (v, src, o', w) ∈ s.spans → ev ρ o = ev ρ o' → v < s.nvars ∧ ρ v = (loadN f (ev ρ o).toNat w : Int) := by
    intro v o' hm heq
    obtain ⟨n', f', hs', _, _, _, hrv⟩ := H.spans v src o' w hm
    obtain ⟨rfl, rfl⟩ := hs.unique hs'
    exact ⟨(wf.spans v src o' w hm).1, by rw [hrv, heq]⟩
  cases hl : lookupSpan s.facts src o w s.spans with
  | some v0 =>
    simp only [hl] at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs'; subst hv hs'
    obtain ⟨o', hm, heq⟩ := lookupSpan_spec H.facts hl
    have k := known hm heq
    exact ⟨ρ, Carried.here H wf, k.1, k.2⟩
  | none =>
    simp only [hl] at h
    obtain ⟨opt, _, _, h⟩ := V.bind_ok h
    cases opt with
    | some v0 =>
      cases hlv : lookupSpanVar v0 src w s.spans with
      | none => simp only [hlv] at h; exact (refuse_ok h).elim
      | some o' =>
        simp only [hlv] at h
        obtain ⟨_, _, e3, h⟩ := V.bind_ok h
        obtain ⟨_, _, e4, h⟩ := V.bind_ok h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs'; subst hv hs'
        have g3 := entail_sound e3 ρ H.facts
        have g4 := entail_sound e4 ρ H.facts
        simp only [ev_sub] at g3 g4
        have k := known (lookupSpanVar_mem hlv) (by omega)
        exact ⟨ρ, Carried.here H wf, k.1, k.2⟩
    | none =>
      have hp := V.pure_ok h; injection hp with hp _
      have := span_sound H wf hbs hbo hs ho0 holt hw
      rw [← hp] at this; exact this

/-- Soundness of `spanParts`: the sum of `k` spans of width `w'` is the number that the `k * w'` bytes from `o` on make. -/
private theorem spanParts_sound {ctx : Ctx} {s0 : State} {src : SVal} {w' n : Nat} {f : Nat → Nat} (hw' : validWidth w' = true) :
    ∀ (k : Nat) {s s' : Sym} {o sum : Row} {items rest : Items} {ρ : Nat → Int} {st : State},
    spanParts ctx s src o w' k items = .ok ((sum, s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s → src.bounded s.nvars → bounded s.nvars o →
    SpanSource ctx s0 ρ src n f → 0 ≤ ev ρ o → ev ρ o + ((k * w' : Nat) : Int) ≤ (n : Int) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars sum ∧
      ev ρ' sum = (loadN f (ev ρ o).toNat (k * w') : Int)
  | 0, s, s', o, sum, items, rest, ρ, st, h, H, wf, _, _, _, _, _ => by
    simp only [spanParts] at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hr hs; subst hr hs
    exact ⟨ρ, Carried.here H wf, bounded_const _ _, by simp [loadN, ev_const]⟩
  | k + 1, s, s', o, sum, items, rest, ρ, st, h, H, wf, hbs, hbo, hs, ho0, holt => by
    simp only [spanParts] at h
    have hpow : spanPow256 w' = ((256 ^ w' : Nat) : Int) := spanPow256_eq hw'
    have hkw : (k + 1) * w' = w' + k * w' := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hkw] at holt
    obtain ⟨⟨v, s1⟩, r1, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨hi, s2⟩, r2, h2, h⟩ := V.bind_ok h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hr hs'; subst hr hs'
    obtain ⟨ρ1, c1, hv, ev1⟩ := takeSpan_sound h1 H wf hbs hbo hs ho0 (by omega) hw'
    have eo1 : ev ρ1 (Lin.add o (Lin.const (w' : Int))) = ev ρ o + (w' : Int) := by
      rw [ev_add, ev_const, ← ev_agree hbo c1.agree]
    have hbo1 : bounded s1.nvars (Lin.add o (Lin.const (w' : Int))) :=
      bounded_add (bounded_mono c1.mono hbo) (bounded_const _ _)
    obtain ⟨ρ2, c2, bhi, ehi⟩ := spanParts_sound hw' k h2 c1.holds c1.wf (SVal.bounded_mono c1.mono hbs) hbo1
      (hs.agree hbs c1.agree) (by rw [eo1]; omega) (by rw [eo1]; omega)
    refine ⟨ρ2, c1.then c2, bounded_add (bounded_var (Nat.lt_of_lt_of_le hv c2.mono)) (bounded_scale _ bhi), ?_⟩
    have hto : (ev ρ o + (w' : Int)).toNat = (ev ρ o).toNat + w' := by omega
    rw [ev_add, ev_scale, ev_var, ← c2.agree v hv, ev1, ehi, hpow, eo1, hto, hkw, loadN_add]
    simp only [Int.natCast_add, Int.natCast_mul]

theorem splitTagWidth_valid {name : String} {w : Nat} (h : splitTagWidth name = some w) : validWidth w = true := by
  unfold splitTagWidth at h
  split at h
  · injection h with h; subst h; rfl
  split at h
  · injection h with h; subst h; rfl
  split at h
  · injection h with h; subst h; rfl
  · cases h

/-- A word is the sum of its parts. -/
private theorem applySpanSplit_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State}
    {src : SVal} {v w' : Nat} {items rest : Items} (hw' : validWidth w' = true)
    (h : applySpanSplit ctx s src v w' items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st := by
  unfold applySpanSplit at h
  cases hf : findSpanVar v s.spans with
  | none => simp only [hf] at h; exact (refuse_ok h).elim
  | some triple =>
    rcases triple with ⟨src', o, w⟩
    simp only [hf] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hsrc, hlt⟩, hmod⟩ := hcond
      subst hsrc
      obtain ⟨⟨sum, s1⟩, _, hsp, h⟩ := V.bind_ok h
      have hp := V.pure_ok h; injection hp with hs' _; subst hs'
      have hm := findSpanVar_mem hf
      have hbw := wf.spans v _ o w hm
      obtain ⟨n, fn, hs, ho0, holt, _, hrv⟩ := H.spans v _ o w hm
      have hmul : w / w' * w' = w := by
        have := Nat.div_add_mod w w'
        rw [hmod, Nat.add_zero, Nat.mul_comm] at this
        exact this
      obtain ⟨ρ1, c1, bsum, esum⟩ := spanParts_sound hw' (w / w') hsp H wf hbw.2.1 hbw.2.2 hs ho0 (by rw [hmul]; exact holt)
      rw [hmul] at esum
      have evv : ρ1 v = ρ v := (c1.agree v hbw.1).symm
      have bv : bounded s1.nvars (Lin.var v) := bounded_var (Nat.lt_of_lt_of_le hbw.1 c1.mono)
      refine ⟨ρ1, carried_addFacts (rows := [_, _]) c1 (fun r hr => ?_) (fun r hr => ?_)⟩ <;> rcases List.mem_cons.mp hr with rfl | hr
      · rw [holds_iff, ev_sub, ev_var, evv, hrv, esum]; omega
      · rw [List.mem_singleton.mp hr, holds_iff, ev_sub, ev_var, evv, hrv, esum]; omega
      · exact bounded_sub bv bsum
      · rw [List.mem_singleton.mp hr]; exact bounded_sub bsum bv
    · exact (refuse_ok h).elim

private theorem popSpanSplits_sound {ctx : Ctx} {s0 : State} {src : SVal} {o : Row} {w w' : Nat} {s s' : Sym}
    {items rest : Items} {ρ : Nat → Int} {st : State} (h : popSpanSplits ctx src o w s items = .ok ((w', s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) : ∃ ρ', Carried ctx s0 ρ s ρ' s' st := by
  have loop : ∀ (fuel : Nat) {s : Sym} {items : Items} {ρ : Nat → Int}, popSpanSplitsLoop ctx src o w fuel s items = .ok ((w', s'), rest) →
      Holds ctx s0 ρ s st → WF ctx s → ∃ ρ', Carried ctx s0 ρ s ρ' s' st := fun fuel => by
    induction fuel with
    | zero =>
      intro s items ρ h H wf
      simp only [popSpanSplitsLoop] at h
      have hp := V.pure_ok h; injection hp with hp _; injection hp with _ hs; subst hs
      exact ⟨ρ, Carried.here H wf⟩
    | succ fuel ih =>
      intro s items ρ h H wf
      have same : ∀ {n : Nat} {it : Items}, (Except.ok ((n, s), it) : Except String ((Nat × Sym) × Items)) = .ok ((w', s'), rest) →
          ∃ ρ', Carried ctx s0 ρ s ρ' s' st := fun h => by
        injection h with h; injection h with hp _; injection hp with _ hs; subst hs; exact ⟨ρ, Carried.here H wf⟩
      simp only [popSpanSplitsLoop] at h
      split at h
      · split at h
        · next hw =>
          split at h
          · exact same h
          · obtain ⟨s1, _, h1, h⟩ := V.bind_ok h
            obtain ⟨ρ1, c1⟩ := applySpanSplit_sound (splitTagWidth_valid hw) h1 H wf
            obtain ⟨ρ2, c2⟩ := ih h c1.holds c1.wf
            exact ⟨ρ2, c1.then c2⟩
        · exact same h
      · exact same h
      · split at h
        · exact same h
        · simp only [need] at h; cases h
  unfold popSpanSplits at h
  split at h
  · exact loop _ h H wf
  · have hp := V.pure_ok h; injection hp with hp _; injection hp with _ hs; subst hs
    exact ⟨ρ, Carried.here H wf⟩

/-- What the state has for some bytes of a source is the number that they make, and they lie in it. -/
theorem readBefore_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {src : SVal} {len : Nat} {f : Nat → Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hs : SpanSource ctx s0 ρ src len f) : ∀ (n : Nat), n ≤ 3 → ∀ {o r : Row}, s.readBefore src n o = some r →
    bounded s.nvars r ∧ 0 ≤ ev ρ o ∧ ev ρ o + ((2 ^ n : Nat) : Int) ≤ len ∧ ev ρ r = (loadN f (ev ρ o).toNat (2 ^ n) : Int) := fun n => by
  have either : ∀ {a b : Option Row} {r : Row}, (a <|> b) = some r → a = some r ∨ b = some r := fun {a b r} h => by
    cases a with
    | none => exact Or.inr h
    | some _ => exact Or.inl h
  have whole : ∀ {w : Nat} {o r : Row}, (lookupSpan s.facts src o w s.spans).map Lin.var = some r →
      bounded s.nvars r ∧ 0 ≤ ev ρ o ∧ ev ρ o + (w : Int) ≤ len ∧ ev ρ r = (loadN f (ev ρ o).toNat w : Int) := fun {w o r} h => by
    obtain ⟨v, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o', hm, heq⟩ := lookupSpan_spec H.facts hl
    obtain ⟨n', f', hs', g0, g1, _, hrv⟩ := H.spans v src o' w hm
    obtain ⟨rfl, rfl⟩ := hs.unique hs'
    exact ⟨bounded_var (wf.spans v src o' w hm).1, by rw [heq]; exact g0, by rw [heq]; exact g1, by rw [ev_var, hrv, heq]⟩
  induction n with
  | zero =>
    intro _ o r h
    simp only [Sym.readBefore] at h
    exact (either h).elim whole fun h => nomatch h
  | succ n ih =>
    intro hn o r h
    simp only [Sym.readBefore] at h
    rcases either h with h | h
    · exact whole h
    · split at h
      · next lo hi hlo hhi =>
        injection h with h; subst h
        have eo : ev ρ (Lin.add o (Lin.const ((2 ^ n : Nat) : Int))) = ev ρ o + ((2 ^ n : Nat) : Int) := by rw [ev_add, ev_const]
        obtain ⟨b1, o0, _, e1⟩ := ih (by omega) hlo
        obtain ⟨b2, _, in2, e2⟩ := ih (by omega) hhi
        have hw : validWidth (2 ^ n) = true := by
          have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
          rcases this with rfl | rfl | rfl <;> rfl
        have far : ∀ (k : Nat), (ev ρ o + (k : Int)).toNat = (ev ρ o).toNat + k := fun k => by omega
        have two : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        refine ⟨bounded_add b1 (bounded_scale _ b2), o0, by rw [eo] at in2; rw [two, Int.natCast_add]; omega, ?_⟩
        rw [ev_add, ev_scale, e1, e2, eo, spanPow256_eq hw, far, two, loadN_add]
        simp only [Int.natCast_add, Int.natCast_mul]
      · cases h

/-- Adding a true bounded row via `addPlain` preserves `Holds` and `WF`. -/
theorem addPlain_mem {facts : Facts} {r f : Row} (m : f ∈ addPlain facts r) : f = r ∨ f ∈ facts := by
  unfold addPlain at m
  split at m
  · exact Or.inr m
  · exact (Facts.mem_more.mp m).elim Or.inl Or.inr

theorem carried_addPlain {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hr : 0 ≤ ev ρ r) (hb : bounded s.nvars r) :
    Carried ctx s0 ρ s ρ { s with facts := addPlain s.facts r } st :=
  ⟨Agree.refl _ _, Nat.le_refl _,
    { H with facts := fun f m => (addPlain_mem m).elim (fun e => e ▸ hr) (H.facts f) },
    { wf with words := wf.words.mono rfl rfl (Nat.le_refl _),
              facts := fun f m => (addPlain_mem m).elim (fun e => e ▸ hb) (wf.facts f) }, Ext.refl _⟩

/-- Unified soundness of `readBaseSpan` for any snapshot source `src` (`.region`, `.inRun`, `.mutCall`)
and width `w ∈ {1, 2, 4, 8}`. -/
theorem readBaseSpan_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {src : SVal} {lenRow o v : Row} {w n : Nat} {f : Nat → Nat}
    {assumed : Bool} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readBaseSpan ctx s src lenRow o w assumed items = .ok ((v, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hbs : src.bounded s.nvars) (hbo : bounded s.nvars o) (hblen : bounded s.nvars lenRow)
    (hs : SpanSource ctx s0 ρ src n f) (hlen : ev ρ lenRow = (n : Int))
    (hass : assumed = true → 0 ≤ ev ρ o ∧ ev ρ o + (w : Int) ≤ (n : Int)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars v ∧
      0 ≤ ev ρ' o ∧ ev ρ' o + (w : Int) ≤ (n : Int) ∧ validWidth w = true ∧
      ev ρ' v = (loadN f (ev ρ' o).toNat w : Int) := by
  unfold readBaseSpan at h
  split at h
  · exact (refuse_ok h).elim
  next hvw =>
    have hw : validWidth w = true := by simpa using hvw
    obtain ⟨small, pw⟩ : w.log2 ≤ 3 ∧ 2 ^ w.log2 = w := by
      have : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by simp only [validWidth, Bool.or_eq_true, beq_iff_eq] at hw; omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    cases hr : s.readBefore src w.log2 o with
    | some r =>
      simp only [hr] at h
      have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs'; subst hv hs'
      have k := readBefore_sound H wf hs _ small hr
      rw [pw] at k
      exact ⟨ρ, Sym.wordBounds_sound H wf k.1, k.1, k.2.1, k.2.2.1, hw, k.2.2.2⟩
    | none =>
      simp only [hr] at h
      obtain ⟨s0', _, e0, h⟩ := V.bind_ok h
      have hpre : 0 ≤ ev ρ o ∧ ev ρ o + (w : Int) ≤ (n : Int) ∧ Carried ctx s0 ρ s ρ s0' st := by
        cases assumed with
        | false =>
          obtain ⟨_, _, e1, e0⟩ := V.bind_ok e0
          obtain ⟨_, _, e2, e0⟩ := V.bind_ok e0
          have hp0 := V.pure_ok e0; injection hp0 with hs0 _; subst hs0
          have g1 := entail_sound e1 ρ H.facts
          have g2 := entail_sound e2 ρ H.facts
          simp only [ev_sub, ev_add, ev_const, hlen] at g2
          exact ⟨g1, by omega, Carried.here H wf⟩
        | true =>
          have hp0 := V.pure_ok e0; injection hp0 with hs0 _; subst hs0
          obtain ⟨g1, g2⟩ := hass rfl
          have c0a := carried_addPlain H wf g1 hbo
          have c0b := carried_addPlain (r := Lin.sub lenRow (Lin.add o (Lin.const (w : Int)))) c0a.holds c0a.wf
            (by simp only [ev_sub, ev_add, ev_const, hlen]; omega)
            (bounded_sub hblen (bounded_add hbo (bounded_const _ _)))
          exact ⟨g1, g2, c0a.then c0b⟩
      obtain ⟨g1, g2, c0⟩ := hpre
      obtain ⟨⟨w', s1⟩, _, ep, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1'⟩ := popSpanSplits_sound ep c0.holds c0.wf
      have c1 := c0.then c1'
      have eo1 : ev ρ1 o = ev ρ o := (ev_agree hbo c1.agree).symm
      have hbo1 := bounded_mono c1.mono hbo
      have hbs1 := SVal.bounded_mono c1.mono hbs
      have hs1 := hs.agree hbs c1.agree
      rw [← eo1] at g1 g2
      dsimp only at h
      cases hr1 : s1.readBefore src w.log2 o with
      | some r =>
        simp only [hr1] at h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs'; subst hv hs'
        have k := readBefore_sound c1.holds c1.wf hs1 _ small hr1
        rw [pw] at k
        exact ⟨ρ1, c1, k.1, g1, by omega, hw, k.2.2.2⟩
      | none =>
        simp only [hr1] at h
        obtain ⟨⟨v0, s2⟩, _, et, h⟩ := V.bind_ok h
        obtain ⟨ρ2, c2, hv0, e⟩ := takeSpan_sound et c1.holds c1.wf hbs1 hbo1 hs1 g1 (by omega) hw
        obtain ⟨s3, _, es, h⟩ := V.bind_ok h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs'; subst hv hs'
        obtain ⟨ρ3, c3⟩ : ∃ ρ3, Carried ctx s0 ρ2 s2 ρ3 s' st := by
          split at es
          · next hp => exact applySpanSplit_sound hp es c2.holds c2.wf
          · have := V.pure_ok es; injection this with hs _; subst hs; exact ⟨ρ2, Carried.here c2.holds c2.wf⟩
        have eo3 : ev ρ3 o = ev ρ1 o := ((ev_agree hbo1 c2.agree).trans (ev_agree (bounded_mono c2.mono hbo1) c3.agree)).symm
        exact ⟨ρ3, (c1.then c2).then c3, bounded_var (Nat.lt_of_lt_of_le hv0 c3.mono), by rw [eo3]; exact g1, by rw [eo3]; omega, hw,
          by rw [ev_var, ← c3.agree v0 hv0, eo3]; exact e⟩

theorem RegionLen.row_bounded {ctx : Ctx} {n : Nat} (regs : ctx.nreg ≤ n) (l : RegionLen) (h : ∀ r w, l = .reg r w → r < ctx.nreg) : bounded n l.row := by
  cases l with
  | reg r w => exact bounded_scale _ (bounded_var (Nat.lt_of_lt_of_le (h r w rfl) regs))
  | const n => exact bounded_const _ _

/-- Soundness of `readSpan`: reading `w` bytes (`w ∈ {1, 2, 4, 8}`) from read-only run `r`. -/
theorem readSpan_sound {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0) {s s' : Sym} {r w : Nat} {o v : Row}
    {assumed : Bool} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readSpan ctx s r o w assumed items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : bounded s.nvars o)
    (hass : assumed = true → ∀ base len, ctx.contract.regions[r]? = some (base, len) → 0 ≤ ev ρ o ∧ ev ρ o + (w : Int) ≤ (len.val s0 : Int)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars v ∧
      ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ 0 ≤ ev ρ' o ∧ ev ρ' o + (w : Int) ≤ (len.val s0 : Int) ∧
        ev ρ' v = (load s0.mem (s0.reg base + (ev ρ' o).toNat) w : Int) := by
  cases hreg : ctx.contract.regions[r]? with
  | none => simp only [readSpan, hreg] at h; exact (refuse_ok h).elim
  | some bl =>
    obtain ⟨base, len⟩ := bl
    simp only [readSpan, hreg] at h
    have hlt := regions_lt (List.mem_of_getElem? hreg)
    have hlen := RegionLen.ev_row H.entry len hlt.2
    obtain ⟨ρ', c, bv, g1, g2, _, hev⟩ := readBaseSpan_sound h H wf trivial hb (RegionLen.row_bounded wf.regs len hlt.2)
      (n := len.val s0) (f := fun k => (s0.mem (s0.reg base + k)).val) ⟨base, len, hreg, rfl, rfl⟩ hlen (fun ha => hass ha base len hreg)
    refine ⟨ρ', c, bv, base, len, rfl, g1, g2, ?_⟩
    rw [hev, loadN_shift]

/-! ## The value of an effect's expression -/

/-- What a value on symbols says of the number `x` the machine works out. -/
def EV.sem (ρ : Nat → Int) (n : Nat) (x : Nat) : EV → Prop
  | .lin r => x < M64 ∧ (x : Int) = ev ρ r ∧ bounded n r
  | .equal a b => x = (if ev ρ a = ev ρ b then 1 else 0) ∧ bounded n a ∧ bounded n b
  | .below a b => x = (if ev ρ a < ev ρ b then 1 else 0) ∧ bounded n a ∧ bounded n b

theorem EV.sem_agree {ρ ρ' : Nat → Int} {n m x : Nat} {v : EV} (h : EV.sem ρ n x v) (a : Agree n ρ ρ') (le : n ≤ m) : EV.sem ρ' m x v := by
  cases v with
  | lin r => exact ⟨h.1, by rw [← ev_agree h.2.2 a]; exact h.2.1, bounded_mono le h.2.2⟩
  | equal x y => exact ⟨by rw [← ev_agree h.2.1 a, ← ev_agree h.2.2 a]; exact h.1, bounded_mono le h.2.1, bounded_mono le h.2.2⟩
  | below x y => exact ⟨by rw [← ev_agree h.2.1 a, ← ev_agree h.2.2 a]; exact h.1, bounded_mono le h.2.1, bounded_mono le h.2.2⟩

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a', b') :: rest, a, b, h => by
    simp only [List.lookup] at h
    split at h
    next e =>
      injection h with h; subst h
      have : a = a' := by simpa using e
      subst this
      exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (lookup_mem h)

theorem findRegion_spec {addr : Row} : ∀ {l : List (Nat × RegionLen)} {k : Nat} {w : Where}, findRegion addr l k = some w →
    ∃ r o base len, w = .region r o ∧ k ≤ r ∧ l[r - k]? = some (base, len) ∧ o = Lin.sub addr (Lin.var base)
  | [], _, _, h => by simp [findRegion] at h
  | (base, len) :: more, k, w, h => by
    simp only [findRegion] at h
    split at h
    next =>
      injection h with h; subst h
      exact ⟨k, _, base, len, rfl, Nat.le_refl _, by simp, rfl⟩
    next =>
      obtain ⟨r, o, b, l, hw, hk, hr, ho⟩ := findRegion_spec h
      refine ⟨r, o, b, l, hw, by omega, ?_, ho⟩
      have : r - k = (r - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

theorem findOut_spec {addr : Row} : ∀ {l : List (String × Nat × RegionLen)} {k : Nat} {w : Where}, findOut addr l k = some w →
    ∃ r o name base n, w = .out r o ∧ k ≤ r ∧ l[r - k]? = some (name, base, n) ∧ o = Lin.sub addr (Lin.var base)
  | [], _, _, h => by simp [findOut] at h
  | (name, base, n) :: more, k, w, h => by
    simp only [findOut] at h
    split at h
    next =>
      injection h with h; subst h
      exact ⟨k, _, name, base, n, rfl, Nat.le_refl _, by simp, rfl⟩
    next =>
      obtain ⟨r, o, nm, b, n', hw, hk, hr, ho⟩ := findOut_spec h
      refine ⟨r, o, nm, b, n', hw, by omega, ?_, ho⟩
      have : r - k = (r - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

theorem outs_arg {c : Contract} {x : String} {r : Nat} {n : RegionLen} (h : (x, r, n) ∈ c.outs) : r ∈ c.argRegs := by
  obtain ⟨_, _, m⟩ := mem_outsOf.mp h; exact runsIn_base m

theorem outs_lt {c : Contract} {x : String} {r : Nat} {n : RegionLen} (h : (x, r, n) ∈ c.outs) : r < c.regs := argRegs_lt (outs_arg h)

/-- The register that says how long such an array is. -/
theorem outs_reg_lt {c : Contract} {x : String} {r lr w : Nat} {n : RegionLen} (h : (x, r, n) ∈ c.outs) (hr : n = .reg lr w) : lr < c.regs := by
  obtain ⟨_, _, m⟩ := mem_outsOf.mp h; exact runs_reg_lt m hr

/-- **Bytes of a run given to read that are still as they were at entry.** They are, where no run given to write has them. Where one does, the verifier has seen that it
holds there what it held at entry. So memory does, and `quiet` says of its marks what it says of a piece. -/
theorem Setting.still {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ) {T : List Node} {ps : List Piece} {mem : Nat → Byte}
    (entry : ∀ r, r < ctx.nreg → ρ r = s0.reg r) (outside : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → mem a = s0.mem a) (P : MemOk ctx s0 ρ T ps mem)
    {r b : Nat} {l : RegionLen} (hr : ctx.contract.regions[r]? = some (b, l)) {lo hi : Row} {quiet : Bool} (h : Ode.still ctx facts ps r lo hi quiet = true)
    {k : Nat} (hk : k < l.val s0) (h1 : ev ρ lo ≤ k) (h2 : (k : Int) < ev ρ hi) :
    mem (s0.reg b + k) = s0.mem (s0.reg b + k) ∧ ∀ m : Nat → Bool, (∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → m a = s0.marks.mem a) →
      MemMarksOk ctx s0 ρ ps m → quiet = true → ctx.contract.hiddenAt b = false → m (s0.reg b + k) = false := by
  have hm := List.mem_of_getElem? hr
  obtain ⟨_, apart⟩ := E.regionAt hm
  have noFrame : ctx.contract.inFrame s0 (s0.reg b + k) = false := by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  rcases E.region_out hm (Nat.le_add_right _ k) (by omega) with no | ⟨x, r', n, ho, ⟨i1, i2⟩, may⟩
  · exact ⟨outside _ noFrame no, fun m stable _ _ hid => by rw [stable _ noFrame no]; exact E.quiet.2.2.1 b l hm hid k hk⟩
  · obtain ⟨w, hw⟩ := List.getElem?_of_mem ho
    have len : ev ρ n.row = (n.val s0 : Int) := RegionLen.ev_row entry n fun _ _ e => outs_reg_lt ho e
    -- this is byte `q` of that run, which the newest piece that has it says to be what it was
    obtain ⟨q, hq⟩ : ∃ q, s0.reg b + k = s0.reg r' + q := ⟨s0.reg b + k - s0.reg r', by omega⟩
    have seen : ∃ p, newest ρ (.out w) (q : Int) ps = some p ∧ (∃ y ∈ p.says, y.entry w n = true) ∧ (quiet = true → p.quiet = true) := by
      unfold Ode.still at h
      have no : ctx.contract.shared.isEmpty = false := by
        cases hs : ctx.contract.shared with
        | nil => exact (may.elim (E.share_none hs) fun g => E.share_none hs g.1).elim
        | cons _ _ => rfl
      rw [no, Bool.false_or, hr] at h
      have h := List.all_eq_true.mp h ((x, r', n), w) (List.mem_zipIdx_iff_getElem?.mpr hw)
      dsimp only at h
      obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp h
      rcases may with may | ⟨may, e⟩
      · rw [may, Bool.not_true, Bool.false_or] at g2
        have eb := entry b (regions_lt hm).1; have er := entry r' (outs_lt ho)
        exact asAtEntry_sound hf g2 q (by omega) (by rw [ev_add, ev_sub, ev_var, ev_var]; omega) (by rw [ev_add, ev_sub, ev_var, ev_var]; omega) (by omega)
      · rw [may, Bool.not_true, Bool.false_or] at g1
        exact asAtEntry_sound hf g1 q (by omega) (by omega) (by omega) (by omega)
    obtain ⟨p, hn, ⟨y, my, hy⟩, quiet_⟩ := seen
    have := Says.entry_so hw (Nat.le_trans (Nat.le_add_left ..) (E.outAt ho).1) hy (by omega) ((P.so _ _ _ hn).says _ my)
    have ad : (Area.out w).addr ctx s0 q = s0.reg b + k := by simp only [Area.addr, Area.base, hw]; omega
    rw [(newest_mem hn).2.1, ad, ← hq] at this
    refine ⟨Fin.ext this, fun m _ Mm hq' _ => ?_⟩
    have := Mm _ _ _ hn (quiet_ hq')
    rwa [ad] at this

/-- Where its length is a number that is written out. -/
theorem Ctx.outWhole_some {ctx : Ctx} {w i m : Nat} (h : ctx.outWhole w = some (i, m)) : ∃ x, ctx.contract.outs[w]? = some (x, i, .const m) := by
  obtain ⟨⟨x, r, l⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp h
  cases l with
  | reg _ _ => cases hl
  | const n => cases hl; exact ⟨x, ho⟩

theorem Ctx.outSize_some {ctx : Ctx} {w m : Nat} (h : ctx.outSize w = some m) : ∃ x r, ctx.contract.outs[w]? = some (x, r, .const m) := by
  obtain ⟨⟨x, r, l⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp h
  cases l with
  | reg _ _ => cases hl
  | const n => cases hl; exact ⟨x, r, ho⟩

theorem locate_region {ctx : Ctx} {addr : Row} {r : Nat} {o : Row} (h : locate ctx addr = some (.region r o)) :
    ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ o = Lin.sub addr (Lin.var base) := by
  cases hk : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c' => simp only [locate, hk] at h; injection h with h; cases h
  | none =>
    simp only [locate, hk] at h
    cases hf : findRegion addr ctx.contract.regions 0 with
    | some w =>
      obtain ⟨r', o', b, l, rfl, _, hr, ho⟩ := findRegion_spec hf
      simp only [hf] at h
      cases h; exact ⟨b, l, by simpa using hr, ho⟩
    | none =>
      simp only [hf] at h
      obtain ⟨r', o', nm, b, n, hw, _⟩ := findOut_spec h
      cases hw

theorem locate_out {ctx : Ctx} {addr : Row} {w : Nat} {o : Row} (h : locate ctx addr = some (.out w o)) :
    ∃ name base n, ctx.contract.outs[w]? = some (name, base, n) ∧ o = Lin.sub addr (Lin.var base) := by
  cases hk : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c' => simp only [locate, hk] at h; injection h with h; cases h
  | none =>
    simp only [locate, hk] at h
    cases hf : findRegion addr ctx.contract.regions 0 with
    | some w' =>
      obtain ⟨r', o', b, l, rfl, _⟩ := findRegion_spec hf
      simp only [hf] at h
      cases h
    | none =>
      simp only [hf] at h
      obtain ⟨r', o', nm, b, n, hw, _, hr, ho⟩ := findOut_spec h
      injection hw with h1 h2
      subst h1 h2
      exact ⟨nm, b, n, by simpa using hr, ho⟩

theorem pow8 : (256 : Nat) ^ 8 = M64 := by decide

namespace Setting
variable {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
include E
/-- On AArch64 the stack pointer is a multiple of 16 at entry. -/
theorem alignedSp : s0.reg RSP % (if ctx.contract.arm64 then 16 else 8) = 0 := E.pre.2.2.2.2.2.2.2.2.1
theorem aligned (h : ctx.contract.arm64 = true) : s0.reg RSP % 16 = 0 := by simpa [h] using E.alignedSp
/-- Each declared parameter alignment precondition holds at entry. -/
theorem align {x : String} {al r : Nat} (h : (x, al) ∈ ctx.contract.aligns) (hpos : 0 < al) (hr : ctx.contract.regOf x = some r) :
    s0.reg r % al = 0 :=
  E.pre.2.2.2.2.2.2.2.2.2.1 x al h hpos r hr
/-- Each declared granule-disjointness precondition holds at entry. -/
theorem disjoint {x y : String} {L bx lx by_ ly : Nat} (h : (x, y, L) ∈ ctx.contract.disjoint) (hL : 0 < L)
    (hx : ctx.contract.bufSpan s0 x = some (bx, lx)) (hy : ctx.contract.bufSpan s0 y = some (by_, ly)) :
    ∀ i < lx, ∀ j < ly, (bx + i) / L ≠ (by_ + j) / L :=
  E.pre.2.2.2.2.2.2.2.2.2.2.1 x y L h hL bx lx by_ ly hx hy
/-- Each declared entry `ask` holds at entry under `ctx.contract.defs`. -/
theorem ask {e : SExpr} (h : e ∈ ctx.contract.asks) : Asserts ctx.contract.defs (ctx.contract.env s0) e :=
  E.pre.2.2.2.2.2.2.2.2.2.2.2 e h
end Setting

theorem memSize_le {f : String} {n : Nat} (h : memSize f = some n) : 0 < n ∧ n ≤ 8 := by
  unfold memSize at h
  repeat' split at h
  all_goals first | (injection h with h; subst h; exact ⟨by decide, by decide⟩) | cases h

/-- That a load is taken right: what memory holds there is the number that is given back. Proved in SoundLoad.lean, where the words are known. -/
abbrev LoadOk {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0) : Prop :=
  ∀ {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State},
    symLoad ctx s addr size items = .ok ((v, s'), rest) → 0 < size → size ≤ 8 → Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars addr →
    ∀ a : Nat, a < M64 → (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64 →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm s0).read a size = true ∧
      EV.sem ρ' s'.nvars (load st.mem a size) v

/-- That a store is taken right: it may be made, and afterwards what the state says is so of memory; and of the marks, where what is stored
has none if it is said to be quiet. -/
abbrev StoreOk {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0) : Prop :=
  ∀ {s s' : Sym} {f : String} {n : Nat} {addr xr : Row} {clean : Bool} {items rest : Items} {ρ : Nat → Int} {st : State},
    symMemStore ctx s f addr xr clean items = .ok (s', rest) → memSize f = some n → Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars addr →
    ∀ a x : Nat, a < M64 → (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64 → EV.sem ρ s.nvars x (.lin xr) →
    allowed (ctx.contract.perm s0).write a n = true ∧
      ∃ ρ', Carried ctx s0 ρ s ρ' s' { st with mem := store st.mem a x n } ∧
        ∀ (m : Nat → Bool) (b : Bool), (clean = true → b = false) → MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ' s'.mem (markBytes m a n b)

/-- Soundness of `readInRunSpan`: reading `w` bytes (`w ∈ {1, 2, 4, 8}`) from entry memory of mutable run `k`. -/
theorem readInRunSpan_sound {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0)
    {s s' : Sym} {k w : Nat} {o b : Row} {assumed : Bool} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readInRunSpan ctx s k o w assumed items = .ok ((b, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hbo : bounded s.nvars o)
    (hass : assumed = true → ∀ nm base n, ctx.contract.outs[k]? = some (nm, base, n) → 0 ≤ ev ρ o ∧ ev ρ o + (w : Int) ≤ (n.val s0 : Int)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧
      ∃ nm base n, ctx.contract.outs[k]? = some (nm, base, n) ∧
        0 ≤ ev ρ' o ∧ ev ρ' o + (w : Int) ≤ (n.val s0 : Int) ∧
        ev ρ' b = (load s0.mem (s0.reg base + (ev ρ' o).toNat) w : Int) := by
  unfold readInRunSpan at h
  cases ho : ctx.contract.outs[k]? with
  | none => simp only [ho] at h; exact (refuse_ok h).elim
  | some rn =>
    rcases rn with ⟨nm, base, n⟩
    simp only [ho] at h
    have hs : SpanSource ctx s0 ρ (.inRun k) (n.val s0) (fun j => (s0.mem (s0.reg base + j)).val) := ⟨nm, base, n, ho, rfl, rfl⟩
    have hlen : ev ρ n.row = (n.val s0 : Int) := RegionLen.ev_row H.entry n fun r _ hr => outs_reg_lt (List.mem_of_getElem? ho) hr
    obtain ⟨ρ', c, hbb, ho0, holt, _, hev⟩ := readBaseSpan_sound h H wf trivial hbo (RegionLen.row_bounded wf.regs n fun r _ hr => outs_reg_lt (List.mem_of_getElem? ho) hr) hs hlen
      (fun ha => hass ha nm base n ho)
    refine ⟨ρ', c, hbb, nm, base, n, rfl, ho0, holt, ?_⟩
    rw [hev, loadN_shift]

/-- `Sym.whole` gives the same number. -/
theorem Sym.whole_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Row} (b : bounded s.nvars r) :
    ev ρ (s.whole r) = ev ρ r ∧ bounded s.nvars (s.whole r) := by
  unfold Sym.whole
  dsimp only
  split
  · exact ⟨rfl, b⟩
  · cases hf : s.spans.find? _ with
    | none => exact ⟨rfl, b⟩
    | some p =>
      obtain ⟨v, src, o, w⟩ := p
      have he := List.find?_some hf
      exact ⟨plainEq_sound (Bool.and_eq_true_iff.mp he).2 ρ H.facts, bounded_var (wf.spans v src o w (List.mem_of_find?_eq_some hf)).1⟩

/-- What `divided` finds is a division the state knows, of a number that is the same. -/
theorem divided_known {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {x : Row} {m : Int} {q : Nat}
    (hd : divided s x m = some q) : ∃ x', Known.div x' m q ∈ s.known ∧ ev ρ x' = ev ρ x := by
  have found : ∀ {same : Row → Bool} {q : Nat}, (∀ x', same x' = true → ev ρ x' = ev ρ x) → (leastNat <| s.known.filterMap fun
      | .div x' m' q => if m' == m && same x' then some q else none
      | _ => none) = some q → ∃ x', Known.div x' m q ∈ s.known ∧ ev ρ x' = ev ρ x := fun {same q} hs h => by
    obtain ⟨k, hk, e⟩ := List.mem_filterMap.mp (leastNat_mem h)
    cases k with
    | div x' m' q' =>
      simp only at e
      split at e
      next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hx⟩ := hc
        injection e with e; subst e
        exact ⟨x', hk, hs x' hx⟩
      next => cases e
    | _ => cases e
  have either : ∀ {a b : Option Nat}, (a <|> b) = some q → a = some q ∨ b = some q := fun {a b} h => by
    cases a with
    | none => exact Or.inr h
    | some _ => exact Or.inl h
  unfold divided at hd
  dsimp only at hd
  rcases either hd with h | h
  · exact found (fun x' hx => by rw [beq_iff_eq.mp hx]) h
  · exact found (fun x' hx => plainEq_sound (Bool.and_eq_true_iff.mp hx).2 ρ H.facts) h

/-- So its two unknowns are the quotient and the remainder. -/
theorem divided_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {x : Row} {m : Int} (pos : 0 < m) {q : Nat}
    (hd : divided s x m = some q) : ρ q = ev ρ x / m ∧ ρ (q + 1) = ev ρ x % m := by
  obtain ⟨x', hk, e⟩ := divided_known H hd
  rw [← e]; exact H.known _ hk pos

/-- A number divided by a number above zero: the two new unknowns can be the quotient and the remainder. -/
theorem divide_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.divide x m) st ∧ ρ' s.nvars = ev ρ x / m ∧ ρ' (s.nvars + 1) = ev ρ x % m := by
  let ρ' : Nat → Int := fun k => if k = s.nvars then ev ρ x / m else if k = s.nvars + 1 then ev ρ x % m else ρ k
  have ag : Agree s.nvars ρ ρ' := fun k hk => by
    show ρ k = if k = s.nvars then _ else if k = s.nvars + 1 then _ else ρ k
    rw [if_neg (by omega), if_neg (by omega)]
  have H' := H.agree wf ag
  have ex : ev ρ' x = ev ρ x := (ev_agree hx ag).symm
  have nq : ρ' s.nvars = ev ρ x / m := by
    show (if s.nvars = s.nvars then _ else _) = _
    rw [if_pos rfl]
  have nr : ρ' (s.nvars + 1) = ev ρ x % m := by
    show (if s.nvars + 1 = s.nvars then _ else if s.nvars + 1 = s.nvars + 1 then _ else _) = _
    rw [if_neg (by omega), if_pos rfl]
  have le : s.nvars ≤ s.nvars + 2 := Nat.le_add_right _ _
  have bq : bounded (s.nvars + 2) (Lin.var s.nvars) := bounded_var (by omega)
  have br : bounded (s.nvars + 2) (Lin.var (s.nvars + 1)) := bounded_var (by omega)
  have bd : bounded (s.nvars + 2) (Lin.sub x (Lin.add (Lin.scale m (Lin.var s.nvars)) (Lin.var (s.nvars + 1)))) :=
    bounded_sub (bounded_mono le hx) (bounded_add (bounded_scale _ bq) br)
  have dv : ev ρ' (Lin.sub x (Lin.add (Lin.scale m (Lin.var s.nvars)) (Lin.var (s.nvars + 1)))) = 0 := by
    rw [ev_sub, ev_add, ev_scale, ev_var, ev_var, nq, nr, ex]
    have := Int.mul_ediv_add_emod (ev ρ x) m
    omega
  refine ⟨ρ', ⟨ag, le, ?_, ?_, Ext.refl _⟩, nq, nr⟩
  · exact {
      choices := H'.choices
      pieces := H'.pieces
      vecIntact := H'.vecIntact
      entry := H'.entry, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf,
      spec := H'.spec, mem := H'.mem, spans := H'.spans, words := H'.words,
      known := by
        intro k hk
        simp only [Sym.divide, List.mem_cons] at hk
        rcases hk with rfl | hk
        · intro _
          exact ⟨by rw [nq, ex], by rw [nr, ex]⟩
        · exact H'.known k hk
      facts := by
        intro f hf
        simp only [Sym.divide, Facts.mem_more, Facts.mem_none] at hf
        rcases hf with rfl | rfl | rfl | rfl | hf
        · rw [holds_iff, dv]; omega
        · rw [holds_iff, ev_scale, dv]; omega
        · rw [holds_iff, ev_var, nr]; exact Int.emod_nonneg _ (by omega)
        · rw [holds_iff, ev_sub, ev_const, ev_var, nr]
          have := Int.emod_lt_of_pos (ev ρ x) pos
          omega
        · exact H'.facts f hf }
  · exact {
      choices := fun x m => (wf.choices x m).mono le
      pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _)
      spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩
      regs := Nat.le_trans wf.regs le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      words := wf.words.mono rfl rfl le
      known := by
        intro k hk
        simp only [Sym.divide, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact ⟨bounded_mono le hx, show s.nvars + 1 < s.nvars + 2 by omega⟩
        · exact Known.wf_mono le (Nat.le_refl _) (wf.known k hk)
      facts := by
        intro f hf
        simp only [Sym.divide, Facts.mem_more, Facts.mem_none] at hf
        rcases hf with rfl | rfl | rfl | rfl | hf
        · exact bd
        · exact bounded_scale _ bd
        · exact br
        · exact bounded_sub (bounded_const _ _) br
        · exact bounded_mono le (wf.facts f hf) }

/-- What a division leaves as it was. -/
theorem symDivide_same (s : Sym) (x : Row) (m : Int) :
    ∃ nv sp fs kn, (symDivide s x m).2.2 = { s with nvars := nv, spans := sp, facts := fs, known := kn } := by
  unfold symDivide
  dsimp only
  split
  · next hc => obtain ⟨_, _, _, e⟩ := Sym.cut_same hc; exact ⟨_, _, _, s.known, by rw [e]⟩
  · exact ⟨s.nvars, s.spans, s.facts, s.known, rfl⟩
  · exact ⟨_, s.spans, _, _, rfl⟩

/-- A number of the machine divided by a number above zero: what `symDivide` gives is the quotient and the
remainder. -/
theorem symDivide_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symDivide s x m).2.2 st ∧
      ev ρ' (symDivide s x m).1 = ev ρ x / m ∧ ev ρ' (symDivide s x m).2.1 = ev ρ x % m ∧
      bounded (symDivide s x m).2.2.nvars (symDivide s x m).1 ∧ bounded (symDivide s x m).2.2.nvars (symDivide s x m).2.1 := by
  have split_ := ev_splitMod ρ x m
  have bs : bounded s.nvars (Lin.splitMod x m).1 ∧ bounded s.nvars (Lin.splitMod x m).2 :=
    ⟨Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx), Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)⟩
  unfold symDivide
  generalize Lin.splitMod x m = qr at split_ bs
  obtain ⟨q0, r0⟩ := qr
  dsimp only at split_ bs ⊢
  cases hc : s.cut r0 m with
  | some p =>
    obtain ⟨q, r, s'⟩ := p
    obtain ⟨ρ', c, eq, er, bq, br⟩ := Sym.cut_sound hc H wf bs.2
    refine ⟨ρ', c, ?_, ?_, bounded_add (bounded_mono c.mono bs.1) bq, br⟩
    · show ev ρ' (Lin.add q0 q) = _
      rw [ev_add, eq, ← ev_agree bs.1 c.agree, split_, Int.add_comm (m * _), Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos), Int.add_comm]
    · show ev ρ' r = _
      rw [er, split_, Int.add_comm (m * _), Int.add_mul_emod_self_left]
  | none =>
  cases hd : divided s x m with
  | some q =>
    dsimp only
    have u := divided_sound H pos hd
    obtain ⟨_, hk, _⟩ := divided_known H hd
    have b := wf.known _ hk
    exact ⟨ρ, Carried.here H wf, by rw [ev_var]; exact u.1, by rw [ev_var]; exact u.2,
           bounded_var (Nat.lt_of_succ_lt b.2), bounded_var b.2⟩
  | none =>
    dsimp only
    obtain ⟨ρ', c, hq, hr⟩ := divide_sound (ctx := ctx) (s0 := s0) H wf hx pos
    have le : s.nvars ≤ s.nvars + 2 := Nat.le_add_right _ _
    have bq : bounded (s.nvars + 2) (Lin.var s.nvars) := bounded_var (by omega)
    have br : bounded (s.nvars + 2) (Lin.var (s.nvars + 1)) := bounded_var (by omega)
    refine ⟨ρ', ⟨c.agree, c.mono, ?_, ?_, Ext.refl _⟩, by rw [ev_var]; exact hq, by rw [ev_var]; exact hr, bq, br⟩
    · exact {
        choices := c.holds.choices
        pieces := c.holds.pieces
        vecIntact := c.holds.vecIntact
        entry := c.holds.entry, reg := c.holds.reg, small := c.holds.small, zf := c.holds.zf, cf := c.holds.cf,
        spec := c.holds.spec, mem := c.holds.mem, spans := c.holds.spans, words := c.holds.words, known := c.holds.known,
        facts := by
          intro f hf
          rcases Facts.mem_append.mp hf with hb | hf
          · -- the quotient's bound
            unfold quotientBound at hb
            split at hb
            next k hk =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
              rw [holds_iff, ev_sub, ev_const, ev_var, hq]
              have le := Int.ediv_le_ediv pos (boundOf_sound hk ρ H.facts)
              omega
            next => cases hb
          · rcases Facts.mem_more.mp hf with rfl | hf
            · rw [holds_iff, ev_var, hq]; exact Int.ediv_nonneg x0 (by omega)
            · exact c.holds.facts f hf }
    · exact {
        choices := c.wf.choices
        pieces := c.wf.pieces
        regs := c.wf.regs, reg := c.wf.reg, zf := c.wf.zf, cf := c.wf.cf, spec := c.wf.spec,
        spans := c.wf.spans, words := c.wf.words.mono rfl rfl (Nat.le_refl _), known := c.wf.known,
        facts := by
          intro f hf
          rcases Facts.mem_append.mp hf with hb | hf
          · unfold quotientBound at hb
            split at hb
            next k hk =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
              exact bounded_sub (bounded_const _ _) bq
            next => cases hb
          · rcases Facts.mem_more.mp hf with rfl | hf
            · exact bq
            · exact c.wf.facts f hf }

theorem isWord32_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {r : Row} (h : isWord32 s r = true) :
    0 ≤ ev ρ r ∧ ev ρ r < W32i := by
  unfold isWord32 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, hv⟩ := h
  cases hvi : varIdx r.coeff 0 with
  | none => simp [hvi] at hv
  | some v =>
    simp only [hvi] at hv
    have hd := varIdx_dot r.coeff 0 v ρ hvi
    have e : ev ρ r = ρ v := by
      show Arithmetic.dot r.coeff ρ + r.constant = ρ v
      rw [hc, Int.add_zero]
      simpa using hd
    rw [e]
    exact inWord32_sound H.known hv

/-- A row seen at once to be no less than zero is no less than zero. -/
theorem knownNonneg_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {r : Row} (h : knownNonneg s r = true) : 0 ≤ ev ρ r := by
  unfold knownNonneg at h
  simp only [Bool.or_eq_true] at h
  rcases h with hw | ha
  · exact (isWord32_sound H hw).1
  · exact plain_sound ha ρ H.facts

theorem isWord32Row_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {r : Row} (h : isWord32Row s r = true) :
    0 ≤ ev ρ r ∧ ev ρ r < W32i := by
  unfold isWord32Row at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hw | ⟨h0, h1⟩
  · exact isWord32_sound H hw
  · have a0 := plain_sound h0 ρ H.facts
    have a1 := plain_sound h1 ρ H.facts
    simp only [ev_sub, ev_const] at a1
    unfold W32i at a1 ⊢
    omega

/-- Any number divided by a number above zero: what `Sym.quotRem` gives is the quotient and the remainder. -/
theorem quotRem_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.quotRem x m).2.2 st ∧
      ev ρ' (s.quotRem x m).1 = ev ρ x / m ∧ ev ρ' (s.quotRem x m).2.1 = ev ρ x % m ∧
      bounded (s.quotRem x m).2.2.nvars (s.quotRem x m).1 ∧ bounded (s.quotRem x m).2.2.nvars (s.quotRem x m).2.1 := by
  cases hn : knownNonneg s x with
  | true =>
    simp only [Sym.quotRem, hn, ↓reduceIte]
    exact symDivide_sound (ctx := ctx) (s0 := s0) H wf hx pos (knownNonneg_sound H hn)
  | false =>
  cases hd : divided s x m with
  | some q =>
    simp only [Sym.quotRem, hn, hd, Bool.false_eq_true, ↓reduceIte]
    have u := divided_sound H pos hd
    obtain ⟨_, hk, _⟩ := divided_known H hd
    have b := wf.known _ hk
    exact ⟨ρ, Carried.here H wf, by rw [ev_var]; exact u.1, by rw [ev_var]; exact u.2,
           bounded_var (Nat.lt_of_succ_lt b.2), bounded_var b.2⟩
  | none =>
    simp only [Sym.quotRem, hn, hd, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ρ', c, hq, hr⟩ := divide_sound (ctx := ctx) (s0 := s0) H wf hx pos
    exact ⟨ρ', c, by rw [ev_var]; exact hq, by rw [ev_var]; exact hr,
           bounded_var (show s.nvars < s.nvars + 2 by omega), bounded_var (show s.nvars + 1 < s.nvars + 2 by omega)⟩

theorem rowUpperAux_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : Facts} {known : List Known} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T) :
    ∀ (cs : List Int) (i : Nat) {u : Int}, rowUpperAux facts known cs i = some u →
      0 ≤ dot cs (fun k => ρ (i + k)) ∧ dot cs (fun k => ρ (i + k)) ≤ u
  | [], _, _, h => by simp only [rowUpperAux, Option.some.injEq] at h; subst h; simp [dot]
  | c :: cs, i, u, h => by
    unfold rowUpperAux at h
    split at h
    · next hc =>
      have hc0 : c = 0 := beq_iff_eq.mp hc
      have ih := rowUpperAux_sound hf hk cs (i + 1) h
      simp only [dot, hc0, Int.zero_mul, Int.zero_add]
      have hfn : (fun k => ρ (i + (k + 1))) = (fun k => ρ (i + 1 + k)) := by funext k; congr 1; omega
      rw [hfn]; exact ih
    · next hc =>
      split at h
      · cases h
      · next hneg =>
        dsimp only at h
        have hbi : ∀ ub : Int,
            (if plain facts (Lin.var i) then
              match boundOf facts (Lin.var i) with
              | some u => some u
              | none => if inWord32 i known then some (W32i - 1) else none
             else if inWord32 i known then some (W32i - 1) else none) = some ub →
            0 ≤ ρ i ∧ ρ i ≤ ub := by
          intro ub hub
          split at hub
          · next hp =>
            have hlo := plain_sound hp ρ hf; rw [ev_var] at hlo
            cases hb : boundOf facts (Lin.var i) with
            | some u' =>
              simp only [hb, Option.some.injEq] at hub; subst hub
              have hhi := boundOf_sound hb ρ hf; rw [ev_var] at hhi
              exact ⟨hlo, hhi⟩
            | none =>
              simp only [hb] at hub
              split at hub
              · next hw =>
                simp only [Option.some.injEq] at hub; subst hub
                have hw' := inWord32_sound hk hw; omega
              · cases hub
          · split at hub
            · next hw =>
              simp only [Option.some.injEq] at hub; subst hub
              have hw' := inWord32_sound hk hw; omega
            · cases hub
        generalize hub_e : (if plain facts (Lin.var i) = true then
            match boundOf facts (Lin.var i) with
            | some u => some u
            | none => if inWord32 i known = true then some (W32i - 1) else none
          else if inWord32 i known = true then some (W32i - 1) else none) = ubo at h
        cases ubo with
        | none => cases h
        | some ub =>
          cases hr : rowUpperAux facts known cs (i + 1) with
          | none => simp [hr] at h
          | some rest =>
            simp only [hr, Option.some.injEq] at h
            subst h
            obtain ⟨hlo, hhi⟩ := hbi ub hub_e
            have ih := rowUpperAux_sound hf hk cs (i + 1) hr
            have hfn : (fun k => ρ (i + (k + 1))) = (fun k => ρ (i + 1 + k)) := by funext k; congr 1; omega
            have h0 : 0 ≤ c * ρ i := Int.mul_nonneg (by omega) hlo
            have h1 : c * ρ i ≤ c * ub := Int.mul_le_mul_of_nonneg_left hhi (by omega)
            simp only [dot, Nat.add_zero, hfn]
            omega

theorem rowUpper_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : Facts} {known : List Known} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T)
    {r : Row} {u : Int} (h : rowUpper facts known r = some u) : 0 ≤ ev ρ r ∧ ev ρ r ≤ u := by
  unfold rowUpper at h
  split at h
  · cases h
  · next hneg =>
    cases ha : rowUpperAux facts known r.coeff 0 with
    | none => simp [ha] at h
    | some v =>
      simp only [ha, Option.map_some, Option.some.injEq] at h
      subst h
      have ih := rowUpperAux_sound hf hk r.coeff 0 ha
      have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
      rw [hfn] at ih
      simp only [ev]
      omega

theorem symSplit_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : Facts} {known : List Known} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T)
    {n : Nat} {x q r : Row} {m : Int} (hx : bounded n x) (pos : 0 < m)
    (h : symSplit facts known x m = some (q, r)) :
    ev ρ q = ev ρ x / m ∧ ev ρ r = ev ρ x % m ∧ bounded n q ∧ bounded n r := by
  unfold symSplit at h
  cases hu : rowUpper facts known (Lin.splitMod x m).2 with
  | none => simp [hu] at h
  | some u =>
    simp only [hu] at h
    split at h
    · next hlt =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hq, hr⟩ := h
      subst hq hr
      have hb := rowUpper_sound hf hk hu
      have hev := ev_splitMod ρ x m
      have hdiv : ev ρ x / m = ev ρ (Lin.splitMod x m).1 := by
        rw [hev, Int.mul_add_ediv_left _ _ (Int.ne_of_gt pos), Int.ediv_eq_zero_of_lt hb.1 (by omega), Int.add_zero]
      have hmod : ev ρ x % m = ev ρ (Lin.splitMod x m).2 := by
        rw [hev, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hb.1 (by omega)]
      refine ⟨hdiv.symm, hmod.symm, ?_, ?_⟩
      · exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
      · exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
    · cases h

private theorem bitCeiling_sound {facts : Facts} {r : Row} {u : Int} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : bitCeiling facts r = some u) : ev ρ r ≤ u := by
  unfold bitCeiling at h
  split at h
  next c hc => injection h with e; rw [ev_isConst hc, e]; exact Int.le_refl _
  next =>
    rcases List.mem_append.mp (least_mem h) with hd | hi
    · exact boundOf_sound (Option.mem_toList.mp hd) ρ hf
    · exact rowUpperBound_sound hf (Option.mem_toList.mp hi)

theorem productCeiling_sound {facts : Facts} {x y : Row} {u : Int} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : productCeiling facts x y = some u) (hx : 0 ≤ ev ρ x) (hy : 0 ≤ ev ρ y) : ev ρ x * ev ρ y ≤ u := by
  have of {a b : Int} (ha : (bitCeiling facts x).filter (decide <| · < top) = some a) (hb : (bitCeiling facts y).filter (decide <| · < top) = some b) :
      ev ρ x * ev ρ y ≤ a * b := by
    have ax := bitCeiling_sound hf (Option.filter_eq_some_iff.mp ha).1
    exact Int.mul_le_mul ax (bitCeiling_sound hf (Option.filter_eq_some_iff.mp hb).1) hy (Int.le_trans hx ax)
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact of ha hb

private theorem commonWidth_sound {facts : Facts} {x y : Row} {k xa xb : Nat} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : commonWidth facts x y = some k)
    (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y) : xa < 2 ^ k ∧ xb < 2 ^ k := by
  unfold commonWidth at h
  split at h
  next a b ha hb =>
    dsimp only at h
    split at h
    · injection h with e
      subst k
      have ax := bitCeiling_sound hf ha
      have by' := bitCeiling_sound hf hb
      have lt := Nat.lt_log2_self (n := (max a b).toNat)
      omega
    · cases h
  next => cases h

theorem symLow_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symLow s x m).2 st ∧ ev ρ' (symLow s x m).1 = ev ρ x % m ∧
      bounded (symLow s x m).2.nvars (symLow s x m).1 := by
  cases hk : (x.coeff.all fun c => c % m == 0) with
  | true =>
    simp only [symLow, hk, ↓reduceIte]
    exact ⟨ρ, Carried.here H wf, by rw [ev_const, ev_low_exact hk], bounded_const _ _⟩
  | false =>
    cases hw : (m == W32i && isWord32Row s x) with
    | true =>
      simp only [symLow, hk, hw, Bool.false_eq_true, ↓reduceIte]
      have hwb := Bool.and_eq_true_iff.mp hw
      have hm : m = W32i := beq_iff_eq.mp hwb.1
      have ⟨_, hlt⟩ := isWord32Row_sound H hwb.2
      exact ⟨ρ, Carried.here H wf, (Int.emod_eq_of_lt x0 (by omega)).symm, hx⟩
    | false =>
      cases hp : rowBoundedBy s.facts x (m - 1) with
      | true =>
        -- a number seen at once to be below the divisor is its own remainder
        simp only [symLow, hk, hw, hp, Bool.false_eq_true, ↓reduceIte]
        have g := rowBoundedBy_sound H.facts hp
        exact ⟨ρ, Carried.here H wf, (Int.emod_eq_of_lt x0 (by omega)).symm, hx⟩
      | false =>
        cases hs : symSplit s.facts s.known x m with
        | some qr =>
          obtain ⟨q, r⟩ := qr
          simp only [symLow, hk, hw, hp, hs, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, hr, _, br⟩ := symSplit_sound H.facts H.known hx pos hs
          exact ⟨ρ, Carried.here H wf, hr, br⟩
        | none =>
          simp only [symLow, hk, hw, hp, hs, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨g0, n0, ex, _⟩ := wrapBy_ev x pos ρ
          have b0 : 0 ≤ ev ρ (wrapBy x m).2.1 := Int.nonneg_of_mul_nonneg_right (by rw [ex]; exact x0) g0
          obtain ⟨ρ', c, _, hr, _, br⟩ := symDivide_sound (ctx := ctx) (s0 := s0) H wf (bounded_wrapBy hx) n0 b0
          exact ⟨ρ', c, by rw [ev_scale, hr]; exact wrapBy_rest x pos ρ, bounded_scale _ br⟩

theorem symQuot_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symQuot s x m).2 st ∧ ev ρ' (symQuot s x m).1 = ev ρ x / m ∧
      bounded (symQuot s x m).2.nvars (symQuot s x m).1 := by
  cases hk : (x.coeff.all fun c => c % m == 0) with
  | true =>
    simp only [symQuot, hk, ↓reduceIte]
    refine ⟨ρ, Carried.here H wf, ev_quot_exact pos hk, ?_⟩
    exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
  | false =>
    cases hs : symSplit s.facts s.known x m with
    | some qr =>
      obtain ⟨q, r⟩ := qr
      simp only [symQuot, hk, hs, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hq, _, bq, _⟩ := symSplit_sound H.facts H.known hx pos hs
      exact ⟨ρ, Carried.here H wf, hq, bq⟩
    | none =>
      simp only [symQuot, hk, hs, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ρ', c, hq, _, bq, _⟩ := symDivide_sound (ctx := ctx) (s0 := s0) H wf hx pos x0
      exact ⟨ρ', c, hq, bq⟩

theorem knownBin_mem {op : KnownBinOp} {x y : Row} :
    ∀ {l : List Known} {v : Nat}, knownBin op x y l = some v → Known.bin op v x y ∈ l ∨ Known.bin op v y x ∈ l
  | [], _, h => by simp [knownBin] at h
  | k :: more, v, h => by
    cases k with
    | bin op' v' x' y' =>
      simp only [knownBin] at h
      split at h
      next e =>
        injection h with h
        subst h
        obtain ⟨hop, hxy⟩ := e
        subst hop
        rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1 e2; exact Or.inl (List.mem_cons_self ..)
        · subst e1 e2; exact Or.inr (List.mem_cons_self ..)
      next => exact (knownBin_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | held _ _ _ | div _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ =>
      simp only [knownBin] at h; exact (knownBin_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- A bit set in both inputs appears once in each term on the left. -/
private theorem or_and_sum (a b : Nat) : (a ||| b) + (a &&& b) = a + b := by
  by_cases ha : a = 0
  · simp [ha]
  have ih := or_and_sum (a / 2) (b / 2)
  rw [← Nat.or_div_two, ← Nat.and_div_two] at ih
  have hor := Nat.or_mod_two_eq_one (a := a) (b := b)
  have hand := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)

private theorem bitWidthBound_wf {facts : Facts} {x y : Row} {v n : Nat} (hv : v < n) :
    ∀ f ∈ bitWidthBound facts x y v, bounded n f := by
  intro f m
  unfold bitWidthBound at m
  split at m
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m; subst m
    exact bounded_sub (bounded_const _ _) (bounded_var hv)
  · cases m

private theorem bitWidthBound_holds {facts : Facts} {x y : Row} {v : Nat} {ρ : Nat → Int}
    (hf : ∀ g ∈ facts, g.holds ρ) {xa xb z : Nat}
    (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y) (hv : ρ v = (z : Int))
    (hstep : ∀ k : Nat, xa < 2 ^ k → xb < 2 ^ k → z < 2 ^ k) :
    ∀ f ∈ bitWidthBound facts x y v, f.holds ρ := by
  intro f m
  unfold bitWidthBound at m
  split at m
  next k hfind =>
    obtain ⟨hxa, hxb⟩ := commonWidth_sound hf hfind hx hy
    have hpow : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
    have hz : z < 2 ^ k := hstep k hxa hxb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m; subst m
    rw [holds_iff, ev_sub, ev_const, ev_var, hv]; omega
  · cases m

theorem symOrKnown_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOrKnown s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have lt : xa ||| xb < M64 := by unfold M64 at *; exact Nat.or_lt_two_pow hx1 hy1
  unfold symOrKnown at h
  cases hk : knownBin .or x y s.known with
  | some v0 =>
    simp only [hk] at h
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    rcases knownBin_mem hk with m | m
    · obtain ⟨_, _, g⟩ := H.known _ m
      refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_var (wf.known _ m).1⟩
      rw [ev_var, g, ← hx2, ← hy2]; simp
    · obtain ⟨_, _, g⟩ := H.known _ m
      refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_var (wf.known _ m).1⟩
      rw [ev_var, g, ← hx2, ← hy2]; simp [Nat.or_comm]
  | none =>
    simp only [hk] at h
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    have new := extend_new ρ s.nvars ((xa ||| xb : Nat) : Int)
    have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have ag := extend_agree ρ s.nvars ((xa ||| xb : Nat) : Int)
    have ex : ev (extend ρ s.nvars ((xa ||| xb : Nat) : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
    have ey : ev (extend ρ s.nvars ((xa ||| xb : Nat) : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
    have bx := bounded_mono le hx3
    have by' := bounded_mono le hy3
    have l1 : xa ≤ xa ||| xb := Nat.left_le_or
    have l2 : xb ≤ xa ||| xb := Nat.right_le_or
    have sum := or_and_sum xa xb
    have lt2 : xa ||| xb < 2 ^ 64 := by have := lt; unfold M64 at this; exact this
    refine ⟨_, Carried.fresh H wf ((xa ||| xb : Nat) : Int) _ (.bin .or s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx, by'⟩ ?_ ?_, lt, lt, by rw [ev_var, new], bv⟩
    · intro f m
      rcases List.mem_append.mp m with m | m
      · rcases List.mem_append.mp m with m | m
        · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl
          · exact bv
          · exact bounded_sub (bounded_const _ _) bv
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl | rfl
          · exact bounded_sub bv bx
          · exact bounded_sub bv by'
          · exact bounded_sub (bounded_add bx by') bv
      · exact bitWidthBound_wf (Nat.lt_succ_self _) f m
    · intro f m
      rcases List.mem_append.mp m with m | m
      · rcases List.mem_append.mp m with m | m
        · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl
          · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
          · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl | rfl
          · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
          · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
          · rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey]; omega
      · exact bitWidthBound_holds
          (fun g mg => by rw [holds_iff, ← ev_agree (wf.facts g mg) ag, ← holds_iff]; exact H.facts g mg)
          ex.symm ey.symm new (fun _ ha hb => Nat.or_lt_two_pow ha hb) f m
    · refine ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, ?_⟩
      rw [new, ex, ey]; simp

/-- The bits of a number below 2^j and of any number, put together: the second number's bits from bit j on,
and what the first number's bits and the second's lower bits make. -/
theorem or_small {x k j : Nat} (hx : x < 2 ^ j) : x ||| k = 2 ^ j * (k / 2 ^ j) + (x ||| k % 2 ^ j) := by
  have h := (Nat.div_add_mod (x ||| k) (2 ^ j)).symm
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.zero_or] at h
  exact h

/-- The remainder by 2^j of a number that is no less than zero, as a number of the machine. -/
theorem emod_two_pow_toNat {k : Int} (k0 : 0 ≤ k) (j : Nat) : k % (2 : Int) ^ j = ((k.toNat % 2 ^ j : Nat) : Int) := by
  rw [Int.natCast_emod, Int.toNat_of_nonneg k0]; simp

/-- If `disjointOr facts known x y = some j`, then `y < 2^j` and `x` is a multiple of `2^j`, so `xa ||| xb = xa + xb`. -/
theorem disjointOr_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : Facts} {known : List Known} {x y : Row} {j : Nat} {ρ : Nat → Int}
    (h : disjointOr facts known x y = some j) (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T)
    (xa xb : Nat) (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y) :
    xa ||| xb = xa + xb := by
  unfold disjointOr at h
  cases hu : rowUpper facts known y with
  | none => simp [hu] at h
  | some u =>
    simp only [hu] at h
    split at h
    · cases h
    · obtain ⟨_, k, _, _, hk2, _⟩ := List.findSome?_eq_some_iff.mp h
      split at hk2
      next hcond =>
        injection hk2 with hj; subst hj
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨hult, hc0⟩, hall⟩ := hcond
        have hb := rowUpper_sound hf hk hu
        have hblt : xb < 2 ^ (k + 1) := Int.ofNat_lt.mp (by rw [hy]; exact Int.lt_of_le_of_lt hb.2 hult)
        have hamod_int : ev ρ x % ((2 : Int) ^ (k + 1)) = 0 := by rw [ev_low_exact hall, hc0]
        have hamod : xa % 2 ^ (k + 1) = 0 := by
          have hmod := emod_two_pow_toNat (k := (xa : Int)) (j := k + 1) (Int.natCast_nonneg xa)
          rw [Int.toNat_natCast, hx, hamod_int] at hmod
          exact Int.ofNat_eq_zero.mp hmod.symm
        have hsplit := or_small (k := xa) hblt
        have hwhole := Nat.div_add_mod xa (2 ^ (k + 1))
        rw [Nat.or_comm, hsplit, hamod, Nat.or_zero]; omega
      next => cases hk2

/-- Two numbers' bits put together, one of the two being the number zero or neither. -/
private theorem orValue_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : orValue s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  unfold orValue at h
  split at h
  next hy0 =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    have e := ev_isConst (ρ := ρ) hy0
    have xb0 : xb = 0 := by have := hy.2.1; omega
    subst xb0
    rw [Nat.or_zero]
    exact ⟨ρ, Carried.here H wf, hx.1, hx⟩
  next =>
    split at h
    next hx0 =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      have e := ev_isConst (ρ := ρ) hx0
      have xa0 : xa = 0 := by have := hx.2.1; omega
      subst xa0
      rw [Nat.zero_or]
      exact ⟨ρ, Carried.here H wf, hy.1, hy⟩
    next =>
      split at h
      next hdisj =>
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have lt : xa ||| xb < M64 := by unfold M64 at *; exact Nat.or_lt_two_pow hx.1 hy.1
        have heq : xa ||| xb = xa + xb := by
          simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hdisj
          rcases hdisj with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact disjointOr_sound hj H.facts H.known xa xb hx.2.1 hy.2.1
          · rw [Nat.or_comm, Nat.add_comm]; exact disjointOr_sound hj H.facts H.known xb xa hy.2.1 hx.2.1
        refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_add hx.2.2 hy.2.2⟩
        rw [heq, Int.natCast_add, ev_add, hx.2.1, hy.2.1]
      next =>
        exact symOrKnown_sound h H wf xa xb hx hy

theorem maskSpan_spec {m : Int} {k w : Nat} (h : maskSpan m = some (k, w)) :
    k < 64 ∧ 1 ≤ w ∧ k + w ≤ 64 ∧ m = (((2 ^ w - 1) * 2 ^ k : Nat) : Int) := by
  unfold maskSpan at h
  split at h
  · dsimp only at h
    split at h
    · next range =>
      cases h
      exact ⟨by omega,range.1,range.2.1,range.2.2⟩
    · contradiction
  · contradiction

theorem and_maskSpan (xa k w : Nat) :
    xa &&& ((2 ^ w - 1) * 2 ^ k) = ((xa / 2 ^ k) % 2 ^ w) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hki : k ≤ i
  · simp only [decide_eq_true hki, Bool.true_and, Nat.testBit_two_pow_sub_one,
               Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rw [Nat.sub_add_cancel hki, Bool.and_comm]
  · simp [hki]

private theorem dot_emod_zero {al : Nat} {ρ : Nat → Int} :
    ∀ (cs : List Int) (base : Nat),
      (∀ i, i < cs.length → cs.getD i 0 % (al : Int) = 0 ∨ ρ (base + i) % (al : Int) = 0) →
      Arithmetic.dot cs (fun k => ρ (base + k)) % (al : Int) = 0
  | [], _, _ => by simp [Arithmetic.dot]
  | c :: cs, base, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at h0
    have hrest : ∀ i, i < cs.length → cs.getD i 0 % (al : Int) = 0 ∨ ρ (base + 1 + i) % (al : Int) = 0 := by
      intro i hi
      have h' := h (i + 1) (Nat.succ_lt_succ hi)
      have heq : base + (i + 1) = base + 1 + i := by omega
      rw [heq] at h'
      simpa [List.getD] using h'
    have ih := dot_emod_zero cs (base + 1) hrest
    have hshift : Arithmetic.dot cs (fun k => ρ (base + (k + 1))) = Arithmetic.dot cs (fun k => ρ (base + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    simp only [Arithmetic.dot, Nat.add_zero, hshift]
    have hterm : (c * ρ base) % (al : Int) = 0 := by
      rcases h0 with hc | hr
      · rw [Int.mul_emod, hc, Int.zero_mul, Int.zero_emod]
      · rw [Int.mul_emod, hr, Int.mul_zero, Int.zero_emod]
    rw [Int.add_emod, hterm, ih, Int.add_zero, Int.zero_emod]

theorem isAligned_sound_of {c : Contract} {ρ : Nat → Int} {addr : Row} {al : Nat}
    (halign : ∀ x a0, (x, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x = some r → ρ r % (a0 : Int) = 0)
    (hsp : ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : isAligned c addr al = true) :
    0 < al ∧ ev ρ addr % (al : Int) = 0 := by
  unfold isAligned at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hpos, hc0⟩, hall⟩ := h
  refine ⟨hpos, ?_⟩
  have hdot := dot_emod_zero (al := al) (ρ := ρ) addr.coeff 0 fun i hi => by
    have hi' := hall i hi
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    rcases hi' with (hc | ⟨⟨x, a0⟩, hmem, ⟨ha0, hdvd⟩, hreg⟩) | ⟨hrsp, hsp_dvd⟩
    · exact Or.inl hc
    · right
      have hρ := halign x a0 hmem ha0 i hreg
      have hm : (a0 : Int) % (al : Int) = 0 := by exact_mod_cast hdvd
      have hd : (al : Int) ∣ (a0 : Int) := Int.dvd_of_emod_eq_zero hm
      have hd2 : (a0 : Int) ∣ ρ i := Int.dvd_of_emod_eq_zero hρ
      simpa using Int.emod_eq_zero_of_dvd (Int.dvd_trans hd hd2)
    · right
      subst hrsp
      have hm : ((if c.arm64 then 16 else 8 : Nat) : Int) % (al : Int) = 0 := by exact_mod_cast hsp_dvd
      have hd : (al : Int) ∣ ((if c.arm64 then 16 else 8 : Nat) : Int) := Int.dvd_of_emod_eq_zero hm
      have hd2 : ((if c.arm64 then 16 else 8 : Nat) : Int) ∣ ρ RSP := Int.dvd_of_emod_eq_zero hsp
      simpa using Int.emod_eq_zero_of_dvd (Int.dvd_trans hd hd2)
  have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
  rw [hfn] at hdot
  show (Arithmetic.dot addr.coeff ρ + addr.constant) % (al : Int) = 0
  rw [Int.add_emod, hdot, hc0, Int.add_zero, Int.zero_emod]

theorem isAligned_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {addr : Row} {al : Nat} (h : isAligned ctx.contract addr al = true) :
    0 < al ∧ ev ρ addr % (al : Int) = 0 :=
  isAligned_sound_of
    (fun x a0 hm ha0 r hr => by
      have hrlt : r < ctx.nreg := argRegs_lt (regOfIn_mem x ctx.contract.args ctx.contract.argRegs r hr)
      rw [H.entry r hrlt]
      exact_mod_cast E.align hm ha0 hr)
    (by
      rw [H.entry RSP ctx.rsp_lt]
      exact_mod_cast E.alignedSp)
    h

theorem extractField_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Int} {v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : extractField oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hxb : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) (.lin v) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hx1' : xa < M64 := hx1
  unfold extractField at h
  split at h
  next hm0 =>
    simp only [beq_iff_eq] at hm0
    have hxb0 : xb = 0 := by omega
    subst hxb0
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
    simp [ev_const]
  next =>
    cases hms : maskSpan m with
    | none => simp only [hms] at h; exact (refuse_ok h).elim
    | some kw =>
      rcases kw with ⟨k, w⟩
      obtain ⟨hk64, hw1, hkw64, hmeq⟩ := maskSpan_spec hms
      have hxb_eq : xb = (2 ^ w - 1) * 2 ^ k := by omega
      subst hxb_eq
      have hand := and_maskSpan xa k w
      have hlt : ((xa / 2 ^ k) % 2 ^ w) * 2 ^ k < M64 := by
        have h1 : (xa / 2 ^ k) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
        have h2 : ((xa / 2 ^ k) % 2 ^ w) * 2 ^ k < 2 ^ w * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
        have h3 : 2 ^ w * 2 ^ k ≤ M64 := by
          rw [← Nat.pow_add]; unfold M64; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      cases k with
      | zero =>
        simp only [hms] at h
        split at h
        next hal =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have ⟨c, hoc, hal'⟩ : ∃ c, oc = some c ∧ isAligned c x (2 ^ w) = true := by
            cases oc with
            | none => simp at hal
            | some c => exact ⟨c, rfl, by simpa using hal⟩
          have ⟨_, hmod0⟩ := isAligned_sound_of (halign c hoc) (harm c hoc) hal'
          rw [← hx2] at hmod0
          have hna : xa % 2 ^ w = 0 := by exact_mod_cast hmod0
          refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
          rw [hand, Nat.pow_zero, Nat.div_one, Nat.mul_one, hna, Nat.zero_mod, ev_const]; rfl
        next =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have posw : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
          obtain ⟨ρ', cr, hr, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ w) H wf hx3 posw (by rw [← hx2]; omega)
          have castw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
          refine ⟨ρ', cr, Nat.mod_lt _ (by decide), ?_, br⟩
          rw [hand, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt (by simpa using hlt),
              hr, ← hx2, Int.natCast_emod, castw]
      | succ k' =>
        simp only [hms] at h
        split at h
        next h64 =>
          simp only [beq_iff_eq] at h64
          split at h
          next hal =>
            have := V.pure_ok h
            injection this with hp _
            injection hp with h1 h2
            subst v s'
            have ⟨c, hoc, hal'⟩ : ∃ c, oc = some c ∧ isAligned c x (2 ^ (k' + 1)) = true := by
              cases oc with
              | none => simp at hal
              | some c => exact ⟨c, rfl, by simpa using hal⟩
            have ⟨_, hmod0⟩ := isAligned_sound_of (halign c hoc) (harm c hoc) hal'
            rw [← hx2] at hmod0
            have hna : xa % 2 ^ (k' + 1) = 0 := by exact_mod_cast hmod0
            have hdiv_lt : xa / 2 ^ (k' + 1) < 2 ^ w := by
              have hm64 : M64 = 2 ^ w * 2 ^ (k' + 1) := by
                rw [← Nat.pow_add, show w + (k' + 1) = 64 by omega]; rfl
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hm64]
              exact hx1'
            have heq_xa : (xa / 2 ^ (k' + 1)) * 2 ^ (k' + 1) = xa := by
              have := Nat.div_add_mod xa (2 ^ (k' + 1)); rw [hna, Nat.add_zero, Nat.mul_comm] at this; exact this
            refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, hx3⟩
            rw [hand, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdiv_lt, heq_xa, hx2]
          next =>
            have := V.pure_ok h
            injection this with hp _
            injection hp with h1 h2
            subst h1 h2
            have posk : (0 : Int) < (2 : Int) ^ (k' + 1) := Int.pow_pos (by decide)
            obtain ⟨ρ', cr, hq, bq⟩ := symQuot_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ (k' + 1)) H wf hx3 posk (by rw [← hx2]; omega)
            have castk : ((2 ^ (k' + 1) : Nat) : Int) = (2 : Int) ^ (k' + 1) := by simp
            have hdiv_lt : xa / 2 ^ (k' + 1) < 2 ^ w := by
              have hm64 : M64 = 2 ^ w * 2 ^ (k' + 1) := by
                rw [← Nat.pow_add, show w + (k' + 1) = 64 by omega]; rfl
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hm64]
              exact hx1'
            refine ⟨ρ', cr, Nat.mod_lt _ (by decide), ?_, bounded_scale _ bq⟩
            rw [hand, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdiv_lt, ev_scale, hq, ← hx2,
                Int.natCast_mul, Int.natCast_ediv, castk, Int.mul_comm]
        next =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have posk : (0 : Int) < (2 : Int) ^ (k' + 1) := Int.pow_pos (by decide)
          have posw : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
          obtain ⟨ρ1, c1, hq1, bq1⟩ := symQuot_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ (k' + 1)) H wf hx3 posk (by rw [← hx2]; omega)
          have hq1_nn : 0 ≤ ev ρ1 (symQuot s x ((2 : Int) ^ (k' + 1))).1 := by
            rw [hq1, ← hx2]; exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.le_of_lt posk)
          obtain ⟨ρ2, c2, hr2, br2⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ w) c1.holds c1.wf bq1 posw hq1_nn
          have castk : ((2 ^ (k' + 1) : Nat) : Int) = (2 : Int) ^ (k' + 1) := by simp
          have castw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
          refine ⟨ρ2, c1.then c2, Nat.mod_lt _ (by decide), ?_, bounded_scale _ br2⟩
          rw [hand, Nat.mod_eq_of_lt hlt, ev_scale, hr2, hq1, ← hx2,
              Int.natCast_mul, Int.natCast_emod, Int.natCast_ediv, castk, castw, Int.mul_comm]

/-- Splitting the mask at any bit splits the answer into two disjoint
parts. This identity needs no assumption about the choice of the cut. -/
private theorem and_parts (a m n : Nat) :
    a &&& m = (a &&& (m % 2^n)) + (a &&& (m - m % 2^n)) := by
  have low : a &&& (m % 2^n) = (a &&& m) % 2^n := by
    have below := Nat.and_lt_two_pow a (Nat.mod_lt m (Nat.two_pow_pos n))
    rw [← Nat.mod_eq_of_lt below, Nat.and_mod_two_pow, Nat.mod_mod, Nat.and_mod_two_pow]
  have rest : m - m % 2^n = 2^n * (m / 2^n) := by have := Nat.mod_add_div m (2^n); omega
  have high := Nat.mod_add_div (a &&& (2^n * (m / 2^n))) (2^n)
  rw [Nat.and_mod_two_pow, Nat.mul_mod_right, Nat.and_zero, Nat.zero_add,
      Nat.and_div_two_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)] at high
  rw [low, rest, ← high, ← Nat.and_div_two_pow, Nat.mod_add_div]

theorem Holds.more {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (rows : List Row) (hr : ∀ r ∈ rows, r.holds ρ) : Holds ctx s0 ρ { s with facts := rows ++ s.facts } st :=
  ⟨H.entry, H.reg, H.small, H.zf, H.cf, fun f m => (Facts.mem_append.mp m).elim (hr f) (H.facts f), H.spans, H.spec, H.mem, H.words, H.known, H.pieces, H.vecIntact, H.choices⟩

theorem WF.more {ctx : Ctx} {s : Sym} (wf : WF ctx s) (rows : List Row) (hb : ∀ r ∈ rows, bounded s.nvars r) : WF ctx { s with facts := rows ++ s.facts } :=
  ⟨wf.regs, wf.reg, wf.zf, wf.cf, fun f m => (Facts.mem_append.mp m).elim (hb f) (wf.facts f), wf.spans, wf.spec, wf.words.mono rfl rfl (Nat.le_refl _), wf.known, wf.pieces, wf.choices⟩

private theorem maskDividend_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {x a : Row} {c d limit : Int} (h : maskDividend s x limit = (a,c,d))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (b : bounded s.nvars x) :
    0 < d ∧ bounded s.nvars a ∧ ev ρ x % limit = c * ev ρ a / d % limit := by
  unfold maskDividend at h
  generalize hf : List.findSome? _ _ = hit at h
  cases hit with
  | none =>
    change (x, (1 : Int), (1 : Int)) = (a,c,d) at h
    cases h
    exact ⟨by decide, b, by rw [Int.ediv_one, Int.one_mul]⟩
  | some pair =>
    change pair = (a,c,d) at h
    subst pair
    obtain ⟨l, k, r, lk, pick, _⟩ := List.findSome?_eq_some_iff.mp hf
    have mem : k ∈ s.known := by rw [lk]; simp
    cases k with
    | div u m q =>
      dsimp only at pick
      split at pick
      next hm =>
        injection pick with eq
        cases eq
        exact ⟨hm.1, (wf.known _ mem).1, by rw [hm.2, ev_var, (H.known _ mem hm.1).1, Int.one_mul]⟩
      next =>
        split at pick
        next hm =>
          injection pick with eq
          cases eq
          refine ⟨by decide, (wf.known _ mem).1, ?_⟩
          rw [congrArg (ev ρ) hm.2.2.1, ev_scale, ev_var, (H.known _ mem hm.1).2, Int.ediv_one,
              Int.emod_def (ev ρ a) m, Int.mul_sub, ← Int.mul_assoc, Int.sub_emod,
              Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left hm.2.2.2), Int.sub_zero, Int.emod_emod]
        next => cases pick
    | _ => cases pick

private theorem lowCeiling_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {x : Row} (hx : 0 ≤ ev ρ x) (bx : bounded s.nvars x)
    {m : Int} (pos : 0 < m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (lowCeiling s x m).2 st ∧
      ev ρ x % m ≤ ev ρ' (lowCeiling s x m).1 ∧ bounded (lowCeiling s x m).2.nvars (lowCeiling s x m).1 := by
  have rem {z : Int} (hz : 0 ≤ z) : z % m ≤ z := by
    rw [Int.emod_def]
    exact Int.sub_le_self _ (Int.mul_nonneg (Int.le_of_lt pos) (Int.ediv_nonneg hz (Int.le_of_lt pos)))
  unfold lowCeiling
  rcases h : maskDividend s x m with ⟨a,c,d⟩
  obtain ⟨hd, ba, eq⟩ := maskDividend_sound h H wf bx
  dsimp only
  obtain ⟨ρ', c1, ea, ba'⟩ := Sym.bytes_sound H wf ba
  generalize s.bytes a = p at c1 ea ba' ⊢
  obtain ⟨a',s1⟩ := p
  dsimp only at c1 ea ba' ⊢
  refine ⟨ρ', c1, ?_⟩
  split
  next good =>
    obtain ⟨_, bound⟩ := Option.isSome_iff_exists.mp good
    have nn := (rowUpper_sound c1.holds.facts c1.holds.known bound).1
    refine ⟨?_, Nat.le_trans (strip_length _) (by rw [List.length_map]; exact bounded_scale c ba')⟩
    rw [eq, ← ea, ← ev_scale, ev_splitMod ρ' (Lin.scale c a') (d*m), Int.mul_assoc, Int.mul_add_ediv_left _ _ (Int.ne_of_gt hd),
        Int.mul_add_emod_self_left]
    exact Int.le_trans (rem (Int.ediv_nonneg nn (Int.le_of_lt hd))) (Int.ediv_le_self d nn)
  next => exact ⟨by rw [← ev_agree bx c1.agree]; exact rem hx, bounded_mono c1.mono bx⟩

private theorem unionFacts_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {x v : Row} {u m : Nat} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : EV.sem ρ s.nvars u (.lin x)) (hv : EV.sem ρ s.nvars ((u &&& m) % M64) (.lin v)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (unionFacts s x v m) st := by
  unfold unionFacts
  split
  · exact ⟨ρ, Carried.here H wf⟩
  generalize hp : List.findSome? _ _ = pair
  rcases pair with _ | ⟨a,b⟩
  · exact ⟨ρ, Carried.here H wf⟩
  have src : ∃ q, Known.bin .or q a b ∈ s.known ∧ x = Lin.var q := by
    obtain ⟨l, k, r, lk, pick, _⟩ := List.findSome?_eq_some_iff.mp hp
    have mem : k ∈ s.known := by rw [lk]; simp
    cases k with
    | bin op q y z =>
      cases op with
      | or =>
        dsimp only at pick
        split at pick
        next h => injection pick with eq; cases eq; exact ⟨q, mem, h⟩
        next => cases pick
      | and | xor | mul64 => cases pick
    | _ => cases pick
  obtain ⟨q, mem, rfl⟩ := src
  obtain ⟨ha,hb,hq⟩ := H.known _ mem
  obtain ⟨_,ba,bb⟩ := wf.known _ mem
  have eu := hx.2.1
  rw [ev_var, hq] at eu
  let k := m.log2 + 1
  have lim : m < 2^k := Nat.lt_log2_self
  have cut : (u &&& m) % M64 ≤ (ev ρ a).toNat % 2^k + (ev ρ b).toNat % 2^k := by
    refine Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (m := u % 2^k) ?_ ?_)
    · rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow u lim), Nat.and_mod_two_pow]
      exact Nat.and_le_left
    · rw [Int.ofNat_inj.mp eu, Nat.or_mod_two_pow]
      have := or_and_sum ((ev ρ a).toNat % 2^k) ((ev ρ b).toNat % 2^k)
      omega
  have le := Int.ofNat_le.mpr cut
  rw [hv.2.1, Int.natCast_add, Int.natCast_emod, Int.natCast_emod,
      Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at le
  have pos : 0 < (2 : Int)^k := Int.pow_pos (by decide)
  simp only [Int.toNat_natCast]
  have pow : ((2^k : Nat) : Int) = (2 : Int)^k := by simp
  rw [pow] at le
  obtain ⟨ρ1,c1,la,ra⟩ := lowCeiling_sound H wf ha ba pos
  generalize lowCeiling s a ((2 : Int)^k) = pa at c1 la ra ⊢
  obtain ⟨ta,s1⟩ := pa
  dsimp only at c1 la ra ⊢
  obtain ⟨ρ2,c2,lb,rb⟩ := lowCeiling_sound c1.holds c1.wf (by rw [← ev_agree bb c1.agree]; exact hb) (bounded_mono c1.mono bb) pos
  generalize lowCeiling s1 b ((2 : Int)^k) = pb at c2 lb rb ⊢
  obtain ⟨tb,s2⟩ := pb
  dsimp only at c2 lb rb ⊢
  have c12 := c1.then c2
  refine ⟨ρ2, carried_addFacts (rows := [_]) c12 (fun f hf => ?_) (fun f hf => ?_)⟩ <;> rw [List.mem_singleton.mp hf]
  · rw [holds_iff, ev_sub, ev_add, ← ev_agree hv.2.2 c12.agree, ← ev_agree ra c2.agree]
    rw [← ev_agree bb c1.agree] at lb
    exact Int.sub_nonneg.mpr (Int.le_trans le (Int.add_le_add la lb))
  · exact bounded_sub (bounded_add (bounded_mono c2.mono ra) rb) (bounded_mono c12.mono hv.2.2)

/-- What an OR's fields say leaves the rest as it was. -/
theorem unionFacts_shape (s : Sym) (x v : Row) (m : Int) : (unionFacts s x v m).shape = s.shape := by
  have low : ∀ (s : Sym) (x : Row) (m : Int), (lowCeiling s x m).2.shape = s.shape := fun s x m => by
    unfold lowCeiling Sym.bytes
    dsimp only
    cases hc : s.cut (maskDividend s x m).1 256 with
    | none => rfl
    | some p => obtain ⟨_, _, _⟩ := p; obtain ⟨_, _, _, e⟩ := Sym.cut_same hc; dsimp only; rw [e]; rfl
  unfold unionFacts
  split
  · rfl
  split
  · rfl
  · exact (low _ _ _).trans (low _ _ _)

theorem symAndField_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Int} {v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndField oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hxb : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) (.lin v) := by
  unfold symAndField at h
  obtain ⟨⟨r,t⟩, _, field, done⟩ := V.bind_ok h
  have hp := V.pure_ok done
  injection hp with eq _; injection eq with rv es; subst rv es
  obtain ⟨σ,c,hv⟩ := extractField_sound halign harm field H wf xa xb hx hxb
  subst m
  obtain ⟨τ,c'⟩ := unionFacts_sound c.holds c.wf (EV.sem_agree hx c.agree c.mono) hv
  exact ⟨τ, c.then c', EV.sem_agree hv c'.agree c'.mono⟩

theorem symAndFields_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Nat} {v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndFields oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& m) % M64) (.lin v) := by
  rw [symAndFields] at h
  dsimp only at h
  split at h
  · have lt := Nat.mod_lt m (Nat.two_pow_pos (maskEnd m))
    have enough : 1 < 2^maskEnd m := by omega
    have split_ : ∀ {q r : Row} {s1 : Sym}, ((symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int)).map (fun (q,r) => (q,r,s)) <|> s.cut x ((2^maskEnd m : Nat) : Int)) = some (q,r,s1) →
        ∃ ρ1, Carried ctx s0 ρ s ρ1 s1 st ∧ ev ρ1 q = ev ρ x / ((2^maskEnd m : Nat) : Int) ∧ ev ρ1 r = ev ρ x % ((2^maskEnd m : Nat) : Int) ∧
          bounded s1.nvars q ∧ bounded s1.nvars r := fun {q r s1} e => by
      cases cs : symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int) with
      | some pair =>
        obtain ⟨q',r'⟩ := pair
        rw [cs] at e
        injection e with e; injection e with e1 e; injection e with e2 e3; subst e1 e2 e3
        exact ⟨ρ, Carried.here H wf, symSplit_sound H.facts H.known hx.2.2 (by omega) cs⟩
      | none => rw [cs] at e; exact Sym.cut_sound e H wf hx.2.2
    generalize ((symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int)).map (fun (q,r) => (q,r,s)) <|> s.cut x ((2^maskEnd m : Nat) : Int)) = cut at h split_
    cases cut with
    | some pair =>
      obtain ⟨q,r,s1⟩ := pair
      dsimp only at h
      obtain ⟨ρ0,c0,eq,er,bq,br⟩ := split_ rfl
      have qr : EV.sem ρ0 s1.nvars (xa / 2^maskEnd m) (.lin q) :=
        ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx.1, by rw [eq, ← hx.2.1, Int.natCast_ediv],bq⟩
      have rr : EV.sem ρ0 s1.nvars (xa % 2^maskEnd m) (.lin r) :=
        ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx.1, by rw [er, ← hx.2.1, Int.natCast_emod],br⟩
      obtain ⟨⟨a,t⟩, _, lo, more⟩ := V.bind_ok h
      obtain ⟨⟨b,u⟩, _, hi, done⟩ := V.bind_ok more
      have hp := V.pure_ok done
      injection hp with hp _; injection hp with evv es; subst evv es
      obtain ⟨ρ1,c1,first⟩ := symAndField_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        lo c0.holds c0.wf _ _ rr rfl
      obtain ⟨ρ2,c2,other⟩ := symAndFields_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        hi c1.holds c1.wf _ (EV.sem_agree qr c1.agree c1.mono)
      have same := EV.sem_agree first c2.agree c2.mono
      have fits : (xa &&& m) < M64 := Nat.lt_of_le_of_lt Nat.and_le_left hx.1
      refine ⟨ρ2,c0.then (c1.then c2),Nat.mod_lt _ (by decide),?_,bounded_add same.2.2 (bounded_scale _ other.2.2)⟩
      rw [ev_add, ev_scale, ← same.2.1, ← other.2.1, ← Nat.and_mod_two_pow, ← Nat.and_div_two_pow,
          Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) fits),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits),
          ← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div]
    | none =>
      dsimp only at h
      obtain ⟨⟨a,t⟩, _, lo, more⟩ := V.bind_ok h
      obtain ⟨⟨b,u⟩, _, hi, done⟩ := V.bind_ok more
      have hp := V.pure_ok done
      injection hp with hp _; injection hp with er es; subst er es
      obtain ⟨ρ1,c1,first⟩ := symAndField_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        lo H wf xa _ hx rfl
      obtain ⟨ρ2,c2,other⟩ := symAndFields_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        hi c1.holds c1.wf xa (EV.sem_agree hx c1.agree c1.mono)
      have same := EV.sem_agree first c2.agree c2.mono
      have fits (v : Nat) : (xa &&& v) % M64 = xa &&& v :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx.1)
      refine ⟨ρ2,c1.then c2,Nat.mod_lt _ (by decide),?_,bounded_add same.2.2 other.2.2⟩
      rw [ev_add, ← same.2.1, ← other.2.1, fits, fits, fits, and_parts xa m (maskEnd m), Int.natCast_add]
  · exact symAndField_sound halign harm h H wf xa m hx rfl
termination_by m
decreasing_by all_goals first | omega | exact Nat.div_lt_self (by omega) (by omega)

private theorem maskOverlap_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {r x : Row} {w m : Int}
    {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : maskOverlap w s r x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (a b z : Nat) (hx : EV.sem ρ s.nvars a (.lin x)) (hb : b < M64) (hm : (b : Int) = m)
    (hr : EV.sem ρ s.nvars z (.lin r)) (sum : (z : Int) + w * ↑(a &&& b) = ↑a + ↑b) :
    ∃ σ, Carried ctx s0 ρ s σ s' st ∧ EV.sem σ s'.nvars z v := by
  unfold maskOverlap at h
  rw [← hm, Int.toNat_natCast, Nat.mod_eq_of_lt hb] at h
  obtain ⟨⟨both,t⟩, _, fields, done⟩ := V.bind_ok h
  have hp := V.pure_ok done
  injection hp with hp _; injection hp with evv es; subst evv es
  obtain ⟨σ,c,over⟩ := symAndFields_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
    fields H wf _ hx
  have left := EV.sem_agree hr c.agree c.mono
  have right := EV.sem_agree hx c.agree c.mono
  let d := Lin.sub (Lin.add r (Lin.scale w both)) (Lin.add x (Lin.const b))
  have bd : bounded t.nvars d := bounded_sub (bounded_add left.2.2 (bounded_scale w over.2.2))
    (bounded_add right.2.2 (bounded_const _ _))
  have zero : ev σ d = 0 := by
    unfold d
    rw [ev_sub, ev_add, ev_scale, ev_add, ev_const, ← left.2.1, ← over.2.1, ← right.2.1,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx.1), sum, Int.sub_self]
  let rows := [d, Lin.scale (-1) d]
  refine ⟨σ, ⟨c.agree, c.mono, c.holds.more rows ?_, c.wf.more rows ?_, c.ext⟩, left⟩
  · intro f mem
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [holds_iff, ev_scale, zero]
  · intro f mem
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact bd
    · exact bounded_scale _ bd

private theorem withOverlap_sound {ctx : Ctx} {s0 : State} {s t s' : Sym} {x y : Row} {w : Int}
    {u v : EV} {items rest : Items} {ρ σ : Nat → Int} {st : State}
    (h : withOverlap w s.nvars x y u t items = .ok ((v,s'),rest)) (c : Carried ctx s0 ρ s σ t st)
    (a b z : Nat) (hx : EV.sem ρ s.nvars a (.lin x)) (hy : EV.sem ρ s.nvars b (.lin y))
    (hz : EV.sem σ t.nvars z u) (sum : (z : Int) + w * ↑(a &&& b) = ↑a + ↑b) :
    ∃ ν, Carried ctx s0 ρ s ν s' st ∧ EV.sem ν s'.nvars z v := by
  have keep (h : (pure (u,t) : V (EV × Sym)) items = .ok ((v,s'),rest)) :
      ∃ ν, Carried ctx s0 ρ s ν s' st ∧ EV.sem ν s'.nvars z v := by
    have h := V.pure_ok h; injection h with hp _; cases hp; exact ⟨σ,c,hz⟩
  unfold withOverlap at h
  split at h
  · exact keep h
  · cases u with
    | lin r =>
      cases ey : Lin.isConst y with
      | some m =>
        simp only [ey] at h
        have hm := hy.2.1.trans (ev_isConst (ρ := ρ) ey)
        obtain ⟨ν,c',v'⟩ := maskOverlap_sound h c.holds c.wf a b z
          (EV.sem_agree hx c.agree c.mono) hy.1 hm hz sum
        exact ⟨ν,c.then c',v'⟩
      | none =>
        cases ex : Lin.isConst x with
        | some m =>
          simp only [ex,ey] at h
          have hm := hx.2.1.trans (ev_isConst (ρ := ρ) ex)
          obtain ⟨ν,c',v'⟩ := maskOverlap_sound h c.holds c.wf b a z
            (EV.sem_agree hy c.agree c.mono) hx.1 hm hz (by rw [Nat.and_comm, sum, Int.add_comm])
          exact ⟨ν,c.then c',v'⟩
        | none => simp only [ex,ey] at h; exact keep h
    | _ => exact keep h

theorem symOr_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOr s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  unfold symOr at h
  obtain ⟨⟨u,t⟩, _, hu, tail⟩ := V.bind_ok h
  obtain ⟨σ,c,lt,res⟩ := orValue_sound hu H wf xa xb hx hy
  have sum := or_and_sum xa xb
  obtain ⟨ν,c',v'⟩ := withOverlap_sound tail c xa xb _ hx hy res (by omega)
  exact ⟨ν,c',lt,v'⟩

theorem symAndConst_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Int} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndConst oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hxb : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAndConst at h
  split at h
  · exact (refuse_ok h).elim
  · obtain ⟨⟨a,t⟩, _, fields, done⟩ := V.bind_ok h
    have hp := V.pure_ok done
    injection hp with hp _; injection hp with er es; subst er es
    rw [← hxb, Int.toNat_natCast] at fields
    exact symAndFields_sound halign harm fields H wf xa hx

theorem symAndBitKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx0 : 0 ≤ ev ρ x) (hx1 : ev ρ x ≤ 1) (bx : bounded s.nvars x)
    (hy0 : 0 ≤ ev ρ y) (hy1 : ev ρ y ≤ 1) (by' : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symAndBitKnown s x y).2 st ∧
      bounded (symAndBitKnown s x y).2.nvars (symAndBitKnown s x y).1 ∧
      ev ρ' (symAndBitKnown s x y).1 = (((ev ρ x).toNat &&& (ev ρ y).toNat : Nat) : Int) := by
  have xa1 : (ev ρ x).toNat ≤ 1 := by omega
  have xb1 : (ev ρ y).toNat ≤ 1 := by omega
  have hbit : (ev ρ x).toNat &&& (ev ρ y).toNat ≤ 1 ∧
      (ev ρ x).toNat &&& (ev ρ y).toNat ≤ (ev ρ x).toNat ∧
      (ev ρ x).toNat &&& (ev ρ y).toNat ≤ (ev ρ y).toNat ∧
      (ev ρ x).toNat + (ev ρ y).toNat ≤ ((ev ρ x).toNat &&& (ev ρ y).toNat) + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;>
    simp [h1, h2]
  unfold symAndBitKnown
  by_cases cy1 : Lin.isConst y = some 1
  · simp only [cy1, ite_true]
    have ey : ev ρ y = 1 := ev_isConst cy1
    refine ⟨ρ, Carried.here H wf, bx, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1] <;> omega
  · simp only [cy1, ite_false]
    by_cases cx1 : Lin.isConst x = some 1
    · simp only [cx1, ite_true]
      have ex : ev ρ x = 1 := ev_isConst cx1
      refine ⟨ρ, Carried.here H wf, by', ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2] <;> omega
    · simp only [cx1, ite_false]
      by_cases c0 : (Lin.isConst y = some 0 || Lin.isConst x = some 0) = true
      · simp only [c0, ite_true]
        refine ⟨ρ, Carried.here H wf, bounded_const _ _, ?_⟩
        rw [ev_const]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at c0
        rcases c0 with hyc | hxc
        · have ey : ev ρ y = 0 := ev_isConst hyc; simp [ey]
        · have ex : ev ρ x = 0 := ev_isConst hxc; simp [ex]
      · simp only [c0, Bool.false_eq_true, ite_false]
        cases hk : knownBin .and x y s.known with
        | some v0 =>
          simp only [hk]
          rcases knownBin_mem hk with m | m
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g]⟩
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g, Nat.and_comm]⟩
        | none =>
          simp only [hk]
          let val : Int := (((ev ρ x).toNat &&& (ev ρ y).toNat : Nat) : Int)
          have new := extend_new ρ s.nvars val
          have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
          have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
          have ag := extend_agree ρ s.nvars val
          have ex : ev (extend ρ s.nvars val) x = ev ρ x := (ev_agree bx ag).symm
          have ey : ev (extend ρ s.nvars val) y = ev ρ y := (ev_agree by' ag).symm
          have bx' := bounded_mono le bx
          have by'' := bounded_mono le by'
          refine ⟨extend ρ s.nvars val, Carried.fresh H wf val _ (.bin .and s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx', by''⟩ ?_ ?_, bv, by rw [ev_var, new]⟩
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · exact bounded_sub (bounded_const _ _) bv
              · exact bounded_sub bx' bv
              · exact bounded_sub by'' bv
              · exact bounded_sub (bounded_add bv (bounded_const _ _)) (bounded_add bx' by'')
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
              · rw [holds_iff, ev_sub, ev_add, ev_add, ev_var, ev_const, new, ex, ey]; omega
          · exact ⟨by rw [ex]; exact hx0, by rw [ey]; exact hy0, by rw [new, ex, ey]⟩

theorem symOrBitKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx0 : 0 ≤ ev ρ x) (hx1 : ev ρ x ≤ 1) (bx : bounded s.nvars x)
    (hy0 : 0 ≤ ev ρ y) (hy1 : ev ρ y ≤ 1) (by' : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symOrBitKnown s x y).2 st ∧
      bounded (symOrBitKnown s x y).2.nvars (symOrBitKnown s x y).1 ∧
      ev ρ' (symOrBitKnown s x y).1 = (((ev ρ x).toNat ||| (ev ρ y).toNat : Nat) : Int) := by
  have xa1 : (ev ρ x).toNat ≤ 1 := by omega
  have xb1 : (ev ρ y).toNat ≤ 1 := by omega
  have hbit : (ev ρ x).toNat ||| (ev ρ y).toNat ≤ 1 ∧
      (ev ρ x).toNat ≤ (ev ρ x).toNat ||| (ev ρ y).toNat ∧
      (ev ρ y).toNat ≤ (ev ρ x).toNat ||| (ev ρ y).toNat ∧
      (ev ρ x).toNat ||| (ev ρ y).toNat ≤ (ev ρ x).toNat + (ev ρ y).toNat := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;>
    simp [h1, h2]
  unfold symOrBitKnown
  by_cases cy0 : Lin.isConst y = some 0
  · simp only [cy0, ite_true]
    have ey : ev ρ y = 0 := ev_isConst cy0
    refine ⟨ρ, Carried.here H wf, bx, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1] <;> omega
  · simp only [cy0, ite_false]
    by_cases cx0 : Lin.isConst x = some 0
    · simp only [cx0, ite_true]
      have ex : ev ρ x = 0 := ev_isConst cx0
      refine ⟨ρ, Carried.here H wf, by', ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2] <;> omega
    · simp only [cx0, ite_false]
      by_cases c1 : (Lin.isConst y = some 1 || Lin.isConst x = some 1) = true
      · simp only [c1, ite_true]
        refine ⟨ρ, Carried.here H wf, bounded_const _ _, ?_⟩
        rw [ev_const]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at c1
        rcases c1 with hyc | hxc
        · have ey : ev ρ y = 1 := ev_isConst hyc
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1]
        · have ex : ev ρ x = 1 := ev_isConst hxc
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2]
      · simp only [c1, Bool.false_eq_true, ite_false]
        cases hk : knownBin .or x y s.known with
        | some v0 =>
          simp only [hk]
          rcases knownBin_mem hk with m | m
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g]⟩
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g, Nat.or_comm]⟩
        | none =>
          simp only [hk]
          let val : Int := (((ev ρ x).toNat ||| (ev ρ y).toNat : Nat) : Int)
          have new := extend_new ρ s.nvars val
          have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
          have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
          have ag := extend_agree ρ s.nvars val
          have ex : ev (extend ρ s.nvars val) x = ev ρ x := (ev_agree bx ag).symm
          have ey : ev (extend ρ s.nvars val) y = ev ρ y := (ev_agree by' ag).symm
          have bx' := bounded_mono le bx
          have by'' := bounded_mono le by'
          refine ⟨extend ρ s.nvars val, Carried.fresh H wf val _ (.bin .or s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx', by''⟩ ?_ ?_, bv, by rw [ev_var, new]⟩
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · exact bounded_sub bv bx'
              · exact bounded_sub bv by''
              · exact bounded_sub (bounded_const _ _) bv
              · exact bounded_sub (bounded_add bx' by'') bv
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
              · rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey]; omega
          · exact ⟨by rw [ex]; exact hx0, by rw [ey]; exact hy0, by rw [new, ex, ey]⟩

theorem knownBinEq_mem {op : KnownBinOp} {facts : Facts} {x y : Row} :
    ∀ {l : List Known} {v : Nat}, knownBinEq op facts x y l = some v →
      ∃ x' y', Known.bin op v x' y' ∈ l ∧
        ((plainEq facts x' x = true ∧ plainEq facts y' y = true) ∨
         (plainEq facts x' y = true ∧ plainEq facts y' x = true))
  | [], _, h => by simp [knownBinEq] at h
  | .bin op' v' x' y' :: more, v, h => by
    simp only [knownBinEq] at h
    split at h
    next eq =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl, hxy⟩ := eq
      exact ⟨x', y', List.mem_cons_self .., hxy⟩
    next =>
      obtain ⟨xa, ya, hm, heq⟩ := knownBinEq_mem h
      exact ⟨xa, ya, List.mem_cons_of_mem _ hm, heq⟩
  | .held .. :: _, _, h | .div .. :: _, _, h
  | .word32 .. :: _, _, h | .rotr .. :: _, _, h | .termVal .. :: _, _, h => by
    simp only [knownBinEq] at h
    obtain ⟨xa, ya, hm, heq⟩ := knownBinEq_mem h
    exact ⟨xa, ya, List.mem_cons_of_mem _ hm, heq⟩

private theorem xor_and_sum (a b : Nat) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  by_cases ha : a = 0
  · simp [ha]
  have ih := xor_and_sum (a / 2) (b / 2)
  rw [← Nat.xor_div_two, ← Nat.and_div_two] at ih
  have hxor := Nat.xor_mod_two_eq_one (a := a) (b := b)
  have hand := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)

private theorem nat_xor_le_add (a b : Nat) : a ^^^ b ≤ a + b := by
  have := xor_and_sum a b
  omega

theorem symXorKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symXorKnown s x y).2 st ∧
      xa ^^^ xb < M64 ∧ EV.sem ρ' (symXorKnown s x y).2.nvars (xa ^^^ xb) (.lin (symXorKnown s x y).1) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hlt : xa ^^^ xb < M64 := by unfold M64 at *; exact Nat.xor_lt_two_pow hx1 hy1
  unfold symXorKnown
  by_cases hsm : plainEq s.facts x y = true
  · simp only [hsm, ite_true]
    have es : ev ρ x = ev ρ y := plainEq_sound hsm ρ H.facts
    have hab : xa = xb := by omega
    subst hab
    refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, bounded_const _ _⟩
    rw [Nat.xor_self, ev_const]; rfl
  · simp only [hsm, ite_false]
    by_cases cy0 : (Lin.isConst y = some 0 || constOf s.facts y = some 0) = true
    · simp only [cy0, ite_true]
      have ey : ev ρ y = 0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at cy0
        rcases cy0 with h | h
        · exact ev_isConst h
        · exact constOf_sound h ρ H.facts
      have hxb0 : xb = 0 := by omega
      subst hxb0
      refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, hx3⟩
      rw [Nat.xor_zero]; exact hx2
    · simp only [cy0, ite_false]
      by_cases cx0 : (Lin.isConst x = some 0 || constOf s.facts x = some 0) = true
      · simp only [cx0, ite_true]
        have ex : ev ρ x = 0 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at cx0
          rcases cx0 with h | h
          · exact ev_isConst h
          · exact constOf_sound h ρ H.facts
        have hxa0 : xa = 0 := by omega
        subst hxa0
        refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, hy3⟩
        rw [Nat.zero_xor]; exact hy2
      · simp only [cy0, cx0, hsm, Bool.false_eq_true, ite_false]
        cases hcf : xorConstFold s.facts x y with
        | some r =>
          simp only [hcf]
          unfold xorConstFold at hcf
          have hrc : r = Lin.const (((xa ^^^ xb) % M64 : Nat) : Int) := by
            cases hcx : constOf s.facts x <;> cases hcy : constOf s.facts y <;> simp [hcx, hcy] at hcf
            next cx cy =>
              have ex := constOf_sound hcx ρ H.facts
              have ey := constOf_sound hcy ρ H.facts
              have e1 : cx.toNat = xa := by omega
              have e2 : cy.toNat = xb := by omega
              rw [← hcf.2, e1, e2]; simp
          subst hrc
          refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, bounded_const _ _⟩
          show ((xa ^^^ xb : Nat) : Int) = ev ρ (Lin.const _)
          rw [ev_const, Nat.mod_eq_of_lt hlt]
        | none =>
          simp only [hcf]
          cases hk : knownBinEq .xor s.facts x y s.known with
          | some v =>
            obtain ⟨x', y', m, heq⟩ := knownBinEq_mem hk
            obtain ⟨_, _, g⟩ := H.known _ m
            refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, bounded_var (wf.known _ m).1⟩
            show ((xa ^^^ xb : Nat) : Int) = ev ρ (Lin.var v)
            rcases heq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
            · have ex' := plainEq_sound hx' ρ H.facts
              have ey' := plainEq_sound hy' ρ H.facts
              rw [ev_var, g, ex', ey', ← hx2, ← hy2]; simp
            · have ex' := plainEq_sound hx' ρ H.facts
              have ey' := plainEq_sound hy' ρ H.facts
              rw [ev_var, g, ex', ey', ← hx2, ← hy2]; simp [Nat.xor_comm]
          | none =>
            let z : Nat := xa ^^^ xb
            have new := extend_new ρ s.nvars (z : Int)
            have ag := extend_agree ρ s.nvars (z : Int)
            have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
            have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
            have bx1 := bounded_mono le hx3
            have by1 := bounded_mono le hy3
            have ex : ev (extend ρ s.nvars (z : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
            have ey : ev (extend ρ s.nvars (z : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
            have hle_add : z ≤ xa + xb := nat_xor_le_add xa xb
            have hxz : xa ≤ z + xb := by simpa [z, Nat.xor_assoc] using nat_xor_le_add z xb
            have hyz : xb ≤ z + xa := by simpa [show z = xb ^^^ xa from Nat.xor_comm _ _, Nat.xor_assoc] using nat_xor_le_add z xa
            refine ⟨_, Carried.fresh H wf (z : Int) _ (.bin .xor s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, hlt, hlt, ?_, bv⟩
            · intro f m
              rcases List.mem_append.mp m with m | m
              · rcases List.mem_append.mp m with m | m
                · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl
                  · exact bv
                  · exact bounded_sub (bounded_const _ _) bv
                · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl | rfl
                  · exact bounded_sub (bounded_add bx1 by1) bv
                  · exact bounded_sub (bounded_add bv bx1) by1
                  · exact bounded_sub (bounded_add bv by1) bx1
              · exact bitWidthBound_wf (Nat.lt_succ_self _) f m
            · intro f m
              rcases List.mem_append.mp m with m | m
              · rcases List.mem_append.mp m with m | m
                · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl
                  · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
                  · rw [holds_iff, ev_sub, ev_const, ev_var, new]; unfold top M64 at *; omega
                · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl | rfl <;>
                    rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey] <;> omega
              · exact bitWidthBound_holds
                  (fun g mg => by rw [holds_iff, ← ev_agree (wf.facts g mg) ag, ← holds_iff]; exact H.facts g mg)
                  ex.symm ey.symm new (fun k h1 h2 => Nat.xor_lt_two_pow h1 h2) f m
            · exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, by rw [new, ex, ey]; simp [z]⟩
            · show ((xa ^^^ xb : Nat) : Int) = ev (extend ρ s.nvars (z : Int)) (Lin.var s.nvars)
              rw [ev_var, new]

theorem symXor_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symXor s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ^^^ xb < M64 ∧ EV.sem ρ' s'.nvars (xa ^^^ xb) v := by
  obtain ⟨σ,c,lt,res⟩ := symXorKnown_sound H wf xa xb hx hy
  have sum := xor_and_sum xa xb
  unfold symXor at h
  obtain ⟨ν,c',v'⟩ := withOverlap_sound h c xa xb _ hx hy res (by omega)
  exact ⟨ν,c',lt,v'⟩

private theorem symMul64Cache_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    let res := match knownBinEq .mul64 s.facts x y s.known with
      | some v => (Lin.var v, s)
      | none =>
        let v := s.nvars
        let most := min top ((productCeiling s.facts x y).getD top)
        (Lin.var v, { s with
          nvars := v + 1, known := .bin .mul64 v x y :: s.known, facts := [Lin.var v, Lin.sub (Lin.const most) (Lin.var v)] ++ s.facts })
    ∃ ρ', Carried ctx s0 ρ s ρ' res.2 st ∧
      EV.sem ρ' res.2.nvars ((xa * xb) % M64) (.lin res.1) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hlt : (xa * xb) % M64 < M64 := Nat.mod_lt _ (by decide)
  dsimp only
  cases hkm : knownBinEq .mul64 s.facts x y s.known with
  | some v =>
    obtain ⟨x', y', hmem, heq⟩ := knownBinEq_mem hkm
    have hv := H.known _ hmem
    have hw := wf.known _ hmem
    refine ⟨ρ, Carried.here H wf, hlt, ?_, bounded_var hw.1⟩
    rw [ev_var, hv.2.2]
    rcases heq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · have ex' := plainEq_sound hx' ρ H.facts
      have ey' := plainEq_sound hy' ρ H.facts
      have hxa' : (ev ρ x').toNat = xa := by omega
      have hyb' : (ev ρ y').toNat = xb := by omega
      rw [hxa', hyb']
    · have ex' := plainEq_sound hx' ρ H.facts
      have ey' := plainEq_sound hy' ρ H.facts
      have hxa' : (ev ρ x').toNat = xb := by omega
      have hyb' : (ev ρ y').toNat = xa := by omega
      rw [hxa', hyb', Nat.mul_comm]
  | none =>
    let z : Nat := (xa * xb) % M64
    have new := extend_new ρ s.nvars (z : Int)
    have ag := extend_agree ρ s.nvars (z : Int)
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have bx1 := bounded_mono le hx3
    have by1 := bounded_mono le hy3
    have ex : ev (extend ρ s.nvars (z : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
    have ey : ev (extend ρ s.nvars (z : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
    have most : (z : Int) ≤ min top ((productCeiling s.facts x y).getD top) := by
      have small : (z : Int) ≤ top := by simp only [z, top, M64] at hlt ⊢; omega
      cases hu : productCeiling s.facts x y with
      | none => simpa using small
      | some u =>
        have g := productCeiling_sound H.facts hu (by omega) (by omega)
        rw [← hx2, ← hy2, ← Int.natCast_mul] at g
        have le : z ≤ xa * xb := Nat.mod_le _ _
        simp only [Option.getD_some]; omega
    refine ⟨_, Carried.fresh H wf (z : Int) _ (.bin .mul64 s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, hlt, ?_, bv⟩
    · intro f m
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
      rcases m with rfl | rfl
      · exact bv
      · exact bounded_sub (bounded_const _ _) bv
    · intro f m
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
      rcases m with rfl | rfl
      · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
      · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
    · exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, by rw [new, ex, ey]; simp [z]⟩
    · show ((z : Nat) : Int) = ev (extend ρ s.nvars (z : Int)) (Lin.var s.nvars)
      rw [ev_var, new]

theorem symMul64Known_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symMul64Known s x y).2 st ∧
      EV.sem ρ' (symMul64Known s x y).2.nvars ((xa * xb) % M64) (.lin (symMul64Known s x y).1) := by
  have scaled (u : Row) (a b : Nat) (e : EV.sem ρ s.nvars b (.lin u)) :
      let d := symLow s (Lin.scale a u) M64
      ∃ σ, Carried ctx s0 ρ s σ d.2 st ∧ EV.sem σ d.2.nvars ((a * b) % M64) (.lin d.1) := by
    have eq : ev ρ (Lin.scale a u) = ((a * b : Nat) : Int) := by rw [ev_scale, ← e.2.1, Int.natCast_mul]
    obtain ⟨σ, c, r, br⟩ := symLow_sound (m := (M64 : Int)) H wf (bounded_scale a e.2.2)
      (by decide) (by rw [eq]; omega)
    exact ⟨σ, c, Nat.mod_lt _ (by decide), by rw [r, eq, Int.natCast_emod], br⟩
  unfold symMul64Known
  cases cx : constOf s.facts x <;> cases cy : constOf s.facts y <;> dsimp only
  · exact symMul64Cache_sound H wf xa xb hx hy
  · rw [← constOf_sound cy ρ H.facts, ← hy.2.1, Nat.mul_comm]
    exact scaled x xb xa hx
  · rw [← constOf_sound cx ρ H.facts, ← hx.2.1]
    exact scaled y xa xb hy
  · refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
    rw [ev_const, ← constOf_sound cx ρ H.facts, ← constOf_sound cy ρ H.facts,
        ← hx.2.1, ← hy.2.1, Int.natCast_emod, Int.natCast_mul]

theorem symMul64_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symMul64 s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa * xb) % M64) v := by
  unfold symMul64 at h
  have := V.pure_ok h
  injection this with hp _
  injection hp with hv hs
  subst hv hs
  exact symMul64Known_sound H wf xa xb hx hy

theorem symAndVar_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symAndVar s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAndVar at h
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hlt : xa &&& xb < M64 := by unfold M64 at *; exact Nat.and_lt_two_pow xa hy1
  have hmod : (xa &&& xb) % M64 = xa &&& xb := Nat.mod_eq_of_lt hlt
  rw [hmod]
  by_cases hbit : (isBit s.facts x && isBit s.facts y) = true
  · simp only [hbit, ite_true] at h
    have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
    simp only [Bool.and_eq_true, isBit] at hbit
    have g1 := plain_sound hbit.1.1 ρ H.facts
    have g2 := plain_sound hbit.1.2 ρ H.facts
    have g3 := plain_sound hbit.2.1 ρ H.facts
    have g4 := plain_sound hbit.2.2 ρ H.facts
    simp only [ev_sub, ev_const] at g2 g4
    obtain ⟨ρ', c', brv, erv⟩ := symAndBitKnown_sound H wf g1 (by omega) hx3 g3 (by omega) hy3
    refine ⟨ρ', c', hlt, ?_, brv⟩
    show ((xa &&& xb : Nat) : Int) = ev ρ' (symAndBitKnown s x y).1
    rw [erv, ← hx2, ← hy2]; simp
  · simp only [hbit, ite_false] at h
    by_cases hsm : (x == y) = true
    · simp only [hsm, ite_true] at h
      have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
      have es : x = y := beq_iff_eq.mp hsm
      subst es
      have hab : xa = xb := by omega
      subst hab
      refine ⟨ρ, Carried.here H wf, hlt, ?_, hx3⟩
      rw [Nat.and_self]; exact hx2
    · simp only [hsm, ite_false] at h
      cases hk : knownBin .and x y s.known with
      | some v0 =>
        simp only [hk] at h
        have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
        rcases knownBin_mem hk with m | m
        · obtain ⟨_, _, g⟩ := H.known _ m
          refine ⟨ρ, Carried.here H wf, hlt, ?_, bounded_var (wf.known _ m).1⟩
          rw [ev_var, g, ← hx2, ← hy2]; simp
        · obtain ⟨_, _, g⟩ := H.known _ m
          refine ⟨ρ, Carried.here H wf, hlt, ?_, bounded_var (wf.known _ m).1⟩
          rw [ev_var, g, ← hx2, ← hy2]; simp [Nat.and_comm]
      | none =>
        simp only [hk] at h
        have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
        let z : Nat := xa &&& xb
        have new := extend_new ρ s.nvars (z : Int)
        have ag := extend_agree ρ s.nvars (z : Int)
        have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
        have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
        have bx1 := bounded_mono le hx3
        have by1 := bounded_mono le hy3
        have ex : ev (extend ρ s.nvars (z : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
        have ey : ev (extend ρ s.nvars (z : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
        have hle1 : z ≤ xa := Nat.and_le_left
        have hle2 : z ≤ xb := Nat.and_le_right
        refine ⟨_, Carried.fresh H wf (z : Int) _ (.bin .and s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, hlt, by rw [ev_var, new], bv⟩
        · intro f m
          rcases List.mem_append.mp m with m | m
          · rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bounded_sub bx1 bv
              · exact bounded_sub by1 bv
          · exact bitWidthBound_wf (Nat.lt_succ_self _) f m
        · intro f m
          rcases List.mem_append.mp m with m | m
          · rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; unfold top M64 at *; omega
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
          · exact bitWidthBound_holds
              (fun g mg => by rw [holds_iff, ← ev_agree (wf.facts g mg) ag, ← holds_iff]; exact H.facts g mg)
              ex.symm ey.symm new (fun k _ h2 => Nat.and_lt_two_pow xa h2) f m
        · exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, by rw [new, ex, ey]; simp [z]⟩

theorem symAndWord_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x y : Row} {m : Int} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndWord oc s x y m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) (hm : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAndWord at h
  cases hk : knownBin .and x y s.known with
  | some v0 =>
    simp only [hk] at h
    have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
    refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, ?_⟩
    · have small : xa &&& xb < M64 := Nat.and_lt_two_pow xa hy.1
      rw [Nat.mod_eq_of_lt small]
      rcases knownBin_mem hk with i | i
      · rw [ev_var, (H.known _ i).2.2, ← hx.2.1, ← hy.2.1]; simp
      · rw [ev_var, (H.known _ i).2.2, ← hx.2.1, ← hy.2.1]; simp [Nat.and_comm]
    · rcases knownBin_mem hk with i | i <;> exact bounded_var (wf.known _ i).1
  | none =>
    simp only [hk] at h
    obtain ⟨⟨pieces, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨word, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, g1⟩ := symAndConst_sound halign harm e1 H wf xa xb hx hm
    have up : ∀ {z : Nat} {r : Row}, EV.sem ρ s.nvars z (.lin r) → EV.sem ρ1 s1.nvars z (.lin r) := fun g =>
      ⟨g.1, by rw [← ev_agree g.2.2 c1.agree]; exact g.2.1, bounded_mono c1.mono g.2.2⟩
    obtain ⟨ρ2, c2, g2⟩ := symAndVar_sound e2 c1.holds c1.wf xa xb (up hx) (up hy)
    cases pieces with
    | lin a => ?_
    | _ => exact (refuse_ok h).elim
    cases word with
    | lin b => ?_
    | _ => exact (refuse_ok h).elim
    have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
    have ea : ev ρ2 a = ev ρ2 b := by rw [← ev_agree g1.2.2 c2.agree, ← g1.2.1, ← g2.2.1]
    have ba := bounded_mono c2.mono g1.2.2
    refine ⟨ρ2, carried_addFacts (rows := [Lin.sub b a, Lin.sub a b]) (c1.then c2) ?_ ?_, g2⟩ <;> intro f i <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at i <;> rcases i with rfl | rfl
    · rw [holds_iff, ev_sub, ea]; omega
    · rw [holds_iff, ev_sub, ea]; omega
    · exact bounded_sub g2.2.2 ba
    · exact bounded_sub ba g2.2.2

theorem symAnd_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAnd oc s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAnd at h
  cases hcx : constOf s.facts x with
  | some cx =>
    cases hcy : constOf s.facts y with
    | some cy =>
      simp only [hcx, hcy] at h
      have ex := constOf_sound hcx ρ H.facts
      have ey := constOf_sound hcy ρ H.facts
      have hx2 := hx.2.1
      have hy2 := hy.2.1
      have hnn : 0 ≤ cx ∧ 0 ≤ cy := ⟨by omega, by omega⟩
      simp only [hnn, ite_true] at h
      have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
      have e1 : cx.toNat = xa := by omega
      have e2 : cy.toNat = xb := by omega
      refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
      rw [ev_const, e1, e2]
    | none =>
      simp only [hcx, hcy] at h
      have ex := constOf_sound hcx ρ H.facts
      split at h
      · have := symAndWord_sound halign harm h H wf xb xa hy hx (by rw [hx.2.1, ex])
        rwa [Nat.and_comm] at this
      have := symAndConst_sound halign harm h H wf xb xa hy (by rw [hx.2.1, ex])
      rwa [Nat.and_comm] at this
  | none =>
    cases hcy : constOf s.facts y with
    | some cy =>
      simp only [hcx, hcy] at h
      have ey := constOf_sound hcy ρ H.facts
      split at h
      · exact symAndWord_sound halign harm h H wf xa xb hx hy (by rw [hy.2.1, ey])
      exact symAndConst_sound halign harm h H wf xa xb hx (by rw [hy.2.1, ey])
    | none =>
      simp only [hcx, hcy] at h
      exact symAndVar_sound h H wf xa xb hx hy

theorem rowWord32UpperAux_sound {ctx : Ctx} {s0 : State} {T : List Node} {known : List Known} {ρ : Nat → Int}
    (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T) :
    ∀ (cs : List Int) (i : Nat) {u : Int}, rowWord32UpperAux known cs i = some u →
      0 ≤ Arithmetic.dot cs (fun k => ρ (i + k)) ∧ Arithmetic.dot cs (fun k => ρ (i + k)) ≤ u
  | [], _, _, h => by simp only [rowWord32UpperAux, Option.some.injEq] at h; subst h; simp [Arithmetic.dot]
  | c :: cs, i, u, h => by
    simp only [rowWord32UpperAux] at h
    have shift_dot : Arithmetic.dot cs (fun k => ρ (i + (k + 1))) = Arithmetic.dot cs (fun k => ρ (i + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    split at h
    next hc0 =>
      have hc : c = 0 := by simpa using hc0
      subst hc
      have ih := rowWord32UpperAux_sound hk cs (i + 1) h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add, shift_dot]
      exact ih
    next hc0 =>
      split at h
      · cases h
      next hok =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
        obtain ⟨hpos, hw⟩ := hok
        have hcne : c ≠ 0 := by simpa using hc0
        have hcpos : 0 < c := by omega
        cases hr : rowWord32UpperAux known cs (i + 1) with
        | none => simp [hr] at h
        | some rest =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          subst h
          have ih := rowWord32UpperAux_sound hk cs (i + 1) hr
          have ⟨hv0, hv1⟩ := inWord32_sound hk hw
          simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
          have h1 : 0 ≤ c * ρ i := Int.mul_nonneg (by omega) hv0
          have h2 : c * ρ i ≤ c * (W32i - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega

theorem rowWord32Upper_sound {ctx : Ctx} {s0 : State} {T : List Node} {known : List Known} {ρ : Nat → Int}
    (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T) {r : Row} {u : Int} (h : rowWord32Upper known r = some u) :
    0 ≤ ev ρ r ∧ ev ρ r ≤ u := by
  unfold rowWord32Upper at h
  split at h
  · cases h
  · next hok =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    cases ha : rowWord32UpperAux known r.coeff 0 with
    | none => simp [ha] at h
    | some v =>
      simp only [ha, Option.map_some, Option.some.injEq] at h
      subst h
      have ih := rowWord32UpperAux_sound hk r.coeff 0 ha
      have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
      rw [hfn] at ih
      simp only [ev]
      omega

theorem inRangeFast_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State} {r : Row}
    (H : Holds ctx s0 ρ s st) (h : inRangeFast s r = true) : 0 ≤ ev ρ r ∧ ev ρ r < M64 := by
  unfold inRangeFast at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hlo, hhi⟩ | hup
  · have a0 := plain_sound hlo ρ H.facts
    have a1 := plain_sound hhi ρ H.facts
    simp only [ev_sub, ev_const, M64] at a1 ⊢
    omega
  · cases hu : rowWord32Upper s.known r with
    | none => simp [hu] at hup
    | some u =>
      simp only [hu, decide_eq_true_eq] at hup
      have ⟨a0, a1⟩ := rowWord32Upper_sound H.known hu
      omega

/-- The word turned is a new unknown. -/
theorem symRotr_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {ρ : Nat → Int} {st : State} {xa n : Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : (xa : Int) = ev ρ x) (bx : bounded s.nvars x) (lt : rotr (xa % W32) n < W32) :
    Carried ctx s0 ρ s (extend ρ s.nvars (rotr (xa % W32) n : Nat)) (symRotr s x n) st ∧
      ((rotr (xa % W32) n : Nat) : Int) = ev (extend ρ s.nvars (rotr (xa % W32) n : Nat)) (Lin.var s.nvars) := by
  have new := extend_new ρ s.nvars (rotr (xa % W32) n : Nat)
  have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
  have ex : ev (extend ρ s.nvars (rotr (xa % W32) n : Nat)) x = ev ρ x := (ev_agree bx (extend_agree ρ s.nvars _)).symm
  refine ⟨Carried.fresh H wf _ _ (.rotr s.nvars x n) ?_ ⟨Nat.lt_succ_self _, bounded_mono (Nat.le_succ _) bx⟩ ?_ ?_, by rw [ev_var, new]⟩
  · intro f m
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with rfl | rfl
    · exact bv
    · exact bounded_sub (bounded_const _ _) bv
  · intro f m
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with rfl | rfl
    · show 0 ≤ ev _ _
      rw [ev_var, new]; exact Int.natCast_nonneg _
    · show 0 ≤ ev _ _
      rw [ev_sub, ev_const, ev_var, new]; unfold W32 W32i at *; omega
  · show extend ρ s.nvars _ s.nvars = _
    rw [new, ex, ← hx]
    congr 2

theorem symPrim_sound {ctx : Ctx} {s0 : State} {f : String} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symPrim f s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim f [xa, xb] = some z ∧ EV.sem ρ' s'.nvars z v := by
  have hf := H.facts
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hx1' : xa < M64 := hx1
  have sx := signed_ev ρ x
  have sy := signed_ev ρ y
  unfold M64 at hx1 hy1
  unfold symPrim at h
  split at h
  next hc =>
    dsimp only at h
    split at h
    next hraw =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      have ⟨_, hhi⟩ := inRangeFast_sound H hraw
      simp only [ev_add] at hhi
      have hlt : xa + xb < M64 := by unfold M64 at hhi ⊢; omega
      refine ⟨ρ, Carried.here H wf, (xa + xb) % M64, by simp only [prim]; rw [if_pos hc], Nat.mod_lt _ (by decide), ?_, bounded_add hx3 hy3⟩
      rw [Nat.mod_eq_of_lt hlt, Int.natCast_add, ev_add, hx2, hy2]
    next =>
      obtain ⟨w, r0, _, h⟩ := V.bind_ok h
      cases w with
      | true =>
        simp only [ite_true] at h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have hpos : (0 : Int) < (M64 : Int) := by decide
        have hnn : 0 ≤ ev ρ (Lin.add x y) := by rw [ev_add, ← hx2, ← hy2]; omega
        obtain ⟨ρ', hc', er, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (M64 : Int)) H wf
          (bounded_add hx3 hy3) hpos hnn
        refine ⟨ρ', hc', (xa + xb) % M64, by simp only [prim]; rw [if_pos hc], Nat.mod_lt _ (by decide), ?_, br⟩
        rw [er, ev_add, ← hx2, ← hy2, Int.natCast_emod, Int.natCast_add]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
        unfold inRange at e1
        obtain ⟨_, r2, e2, e3⟩ := V.bind_ok e1
        have g1 := entail_sound e2 ρ hf
        have g2 := entail_sound e3 ρ hf
        simp only [ev_sub, ev_add, ev_const, top] at g1 g2
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        refine ⟨ρ, Carried.here H wf, (xa + xb) % M64, by simp only [prim]; rw [if_pos hc], ?_, ?_, bounded_add (bounded_signed hx3) (bounded_signed hy3)⟩
        · exact Nat.mod_lt _ (by decide)
        · rw [ev_add]; unfold M64; omega
  next hc =>
    split at h
    next hc2 =>
      dsimp only at h
      split at h
      next hraw =>
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have ⟨hlo, hhi⟩ := inRangeFast_sound H hraw
        simp only [ev_sub] at hlo hhi
        have hbmod : xb % M64 = xb := Nat.mod_eq_of_lt (by unfold M64; exact hy1)
        refine ⟨ρ, Carried.here H wf, (xa + (M64 - xb % M64)) % M64, by simp only [prim]; rw [if_neg hc, if_pos hc2], Nat.mod_lt _ (by decide), ?_, bounded_sub hx3 hy3⟩
        rw [hbmod, ev_sub, ← hx2, ← hy2]; unfold M64 at hhi ⊢; omega
      next =>
        obtain ⟨w, r0, _, h⟩ := V.bind_ok h
        cases w with
        | true =>
          simp only [ite_true] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have hpos : (0 : Int) < (M64 : Int) := by decide
          have hnn : 0 ≤ ev ρ (Lin.add (Lin.sub x y) (Lin.const (M64 : Int))) := by
            rw [ev_add, ev_sub, ev_const, ← hx2, ← hy2]; unfold M64; omega
          obtain ⟨ρ', hc', er, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (M64 : Int)) H wf
            (bounded_add (bounded_sub hx3 hy3) (bounded_const s.nvars _)) hpos hnn
          refine ⟨ρ', hc', (xa + (M64 - xb % M64)) % M64, by simp only [prim]; rw [if_neg hc, if_pos hc2], Nat.mod_lt _ (by decide), ?_, br⟩
          rw [er, ev_add, ev_sub, ev_const, ← hx2, ← hy2]
          have hbmod : xb % M64 = xb := Nat.mod_eq_of_lt (by unfold M64; exact hy1)
          rw [hbmod, Int.natCast_emod]
          have hcast : ((xa + (M64 - xb) : Nat) : Int) = (xa : Int) - (xb : Int) + (M64 : Int) := by
            unfold M64; omega
          rw [hcast]
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
          unfold inRange at e1
          obtain ⟨_, r2, e2, e3⟩ := V.bind_ok e1
          have g1 := entail_sound e2 ρ hf
          have g2 := entail_sound e3 ρ hf
          simp only [ev_sub, ev_const, top] at g1 g2
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          refine ⟨ρ, Carried.here H wf, (xa + (M64 - xb % M64)) % M64, by simp only [prim]; rw [if_neg hc, if_pos hc2], ?_, ?_, bounded_sub hx3 (bounded_signed hy3)⟩
          · exact Nat.mod_lt _ (by decide)
          · rw [ev_sub]; unfold M64; omega
    next hc2 =>
      split at h
      next hc3 =>
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have fe : f = "equal" := by simpa using hc3
        subst fe
        refine ⟨ρ, Carried.here H wf, (if xa % M64 = xb % M64 then 1 else 0), by simp [prim], ?_, hx3, hy3⟩
        unfold M64
        rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1, ← hx2, ← hy2]
        simp only [Int.natCast_inj]
      next hc3 =>
        split at h
        next hc4 =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have fe : f = "below" := by simpa using hc4
          subst fe
          refine ⟨ρ, Carried.here H wf, (if xa % M64 < xb % M64 then 1 else 0), by simp [prim], ?_, hx3, hy3⟩
          unfold M64
          rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1, ← hx2, ← hy2]
          simp only [Int.ofNat_lt]
        next hc4 =>
          split at h
          next hc5 =>
            have fe : f = "shl64" := by simpa using hc5
            subst fe
            cases hk : constOf s.facts y with
            | none => simp only [hk] at h; exact (refuse_ok h).elim
            | some k =>
              simp only [hk] at h
              split at h
              next hk2 =>
                have yk : (xb : Int) = k := by rw [hy2]; exact constOf_sound hk ρ hf
                have e : xb = k.toNat := by omega
                subst e
                have k64 : k.toNat < 64 := by omega
                have cast : ((2 ^ k.toNat : Nat) : Int) = (2 : Int) ^ k.toNat := by simp
                have castm : ((2 ^ (64 - k.toNat) : Nat) : Int) = (2 : Int) ^ (64 - k.toNat) := by simp
                have full : 2 ^ (64 - k.toNat) * 2 ^ k.toNat = M64 := by
                  rw [← Nat.pow_add, show 64 - k.toNat + k.toNat = 64 by omega]; rfl
                split at h
                · next hkw =>
                  have hkw' := Bool.and_eq_true_iff.mp hkw
                  have hk32 : k.toNat ≤ 32 := by have := decide_eq_true_eq.mp hkw'.1; omega
                  have ⟨_, hlt⟩ := isWord32Row_sound H hkw'.2
                  have hxa32 : xa < 2 ^ 32 := Int.ofNat_lt.mp (by rw [hx2]; unfold W32i at hlt; simpa using hlt)
                  have small : xa < 2 ^ (64 - k.toNat) := Nat.lt_of_lt_of_le hxa32 (Nat.pow_le_pow_right (by decide) (by omega))
                  obtain ⟨kept, rest1, ek, h⟩ := V.bind_ok h
                  have ekept : kept = true := by
                    have := V.pure_ok ek; simp only [Prod.mk.injEq] at this; exact this.1
                  subst ekept
                  simp only [if_true] at h
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with h1 h2
                  subst h1 h2
                  have lt : xa * 2 ^ k.toNat < M64 := by
                    rw [← full]; exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
                  refine ⟨ρ, Carried.here H wf, (xa <<< k.toNat) % M64, by simp [prim], Nat.mod_lt _ (by decide), ?_, bounded_scale _ hx3⟩
                  rw [ev_scale, ← hx2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt, Int.natCast_mul, cast, Int.mul_comm]
                · next =>
                  obtain ⟨kept, rest1, ek, h⟩ := V.bind_ok h
                  cases kept with
                  | true =>
                    -- the number is shown to be small enough: the doublings stay below 2^64
                    have g2 := staysBelow_sound ek ρ hf
                    simp only [if_true] at h
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with h1 h2
                    subst h1 h2
                    have small : xa < 2 ^ (64 - k.toNat) := by
                      have : ((xa : Nat) : Int) < ((2 ^ (64 - k.toNat) : Nat) : Int) := by rw [castm, hx2]; omega
                      exact Int.ofNat_lt.mp this
                    have lt : xa * 2 ^ k.toNat < M64 := by
                      rw [← full]; exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
                    refine ⟨ρ, Carried.here H wf, (xa <<< k.toNat) % M64, by simp [prim], Nat.mod_lt _ (by decide), ?_, bounded_scale _ hx3⟩
                    rw [ev_scale, ← hx2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt, Int.natCast_mul, cast, Int.mul_comm]
                  | false =>
                    -- else: so many doublings, wrapped
                    simp only [Bool.false_eq_true, if_false] at h
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with h1 h2
                    subst h1 h2
                    have ek : ev ρ (Lin.scale (2 ^ k.toNat) x) = ((xa * 2 ^ k.toNat : Nat) : Int) := by rw [ev_scale, ← hx2, Int.natCast_mul, cast, Int.mul_comm]
                    obtain ⟨ρ', hc, er, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (M64 : Int)) H wf (bounded_scale (2 ^ k.toNat) hx3) (by decide) (by rw [ek]; omega)
                    refine ⟨ρ', hc, (xa <<< k.toNat) % M64, by simp [prim], Nat.mod_lt _ (by decide), ?_, br⟩
                    rw [er, ek, Nat.shiftLeft_eq, Int.natCast_emod]
              next => exact (refuse_ok h).elim
          next hc5 =>
            split at h
            next hc6 =>
              have fe : f = "shr64" := by simpa using hc6
              subst fe
              cases hk : constOf s.facts y with
              | none => simp only [hk] at h; exact (refuse_ok h).elim
              | some k =>
                simp only [hk] at h
                split at h
                next hk2 =>
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with h1 h2
                  subst h1 h2
                  have yk : (xb : Int) = k := by rw [hy2]; exact constOf_sound hk ρ hf
                  have e : xb = k.toNat := by omega
                  subst e
                  have pos : (0 : Int) < 2 ^ k.toNat := Int.pow_pos (by decide)
                  obtain ⟨ρ', c, hq, bq⟩ := symQuot_sound (ctx := ctx) (s0 := s0) H wf hx3 pos (by rw [← hx2]; omega)
                  have cast : ((2 ^ k.toNat : Nat) : Int) = (2 : Int) ^ k.toNat := by simp
                  refine ⟨ρ', c, (xa % M64) >>> k.toNat, by simp [prim], ?_, ?_, bq⟩
                  · rw [Nat.mod_eq_of_lt hx1', Nat.shiftRight_eq_div_pow]
                    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx1'
                  · rw [hq, ← hx2, Nat.mod_eq_of_lt hx1', Nat.shiftRight_eq_div_pow, Int.natCast_ediv, cast]
                next => exact (refuse_ok h).elim
            next hc6 =>
              split at h
              next hc7 =>
                have fe : f = "and64" := by simpa using hc7
                subst fe
                obtain ⟨ρ', c, hsem⟩ := symAnd_sound (fun _ hc => by cases hc) (fun _ hc => by cases hc) h H wf xa xb ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
                exact ⟨ρ', c, (xa &&& xb) % M64, by simp [prim], hsem⟩
              next =>
                split at h
                next hc8 =>
                  have fe : f = "sub8" := by simpa using hc8
                  subst fe
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with h1 h2
                  subst h1 h2
                  obtain ⟨ρ1, c1, e1, b1⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256) H wf hy3 (by decide) (by rw [← hy2]; omega)
                  have ex : ev ρ1 x = ev ρ x := (ev_agree hx3 c1.agree).symm
                  obtain ⟨ρ2, c2, e2, b2⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256)
                    (x := Lin.sub (Lin.add x (Lin.const 256)) (symLow s y 256).1)
                    c1.holds c1.wf (bounded_sub (bounded_add (bounded_mono c1.mono hx3) (bounded_const _ _)) b1)
                    (by decide) (by
                      rw [ev_sub, ev_add, ev_const, ex, e1, ← hx2]
                      have := Int.emod_lt_of_pos (ev ρ y) (show (0 : Int) < 256 by decide)
                      omega)
                  refine ⟨ρ2, c1.then c2, (xa + (256 - xb % 256)) % 256, by simp [prim], ?_, ?_, b2⟩
                  · have := Nat.mod_lt (xa + (256 - xb % 256)) (show 0 < 256 by decide)
                    unfold M64; omega
                  · rw [e2, ev_sub, ev_add, ev_const, ex, e1, ← hx2, ← hy2]
                    omega
                next =>
                  split at h
                  next hc9 =>
                    have fe : f = "setlow8" := by simpa using hc9
                    subst fe
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with h1 h2
                    subst h1 h2
                    obtain ⟨ρ1, c1, e1, b1⟩ := symQuot_sound (ctx := ctx) (s0 := s0) (m := 256) H wf hx3 (by decide) (by rw [← hx2]; omega)
                    have ey : ev ρ1 y = ev ρ y := (ev_agree hy3 c1.agree).symm
                    obtain ⟨ρ2, c2, e2, b2⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256) (x := y) c1.holds c1.wf
                      (bounded_mono c1.mono hy3) (by decide) (by rw [ey, ← hy2]; omega)
                    have eq : ev ρ2 (symQuot s x 256).1 = ev ρ1 (symQuot s x 256).1 := (ev_agree b1 c2.agree).symm
                    refine ⟨ρ2, c1.then c2, xa % M64 / 256 * 256 + xb % 256, by simp [prim], ?_, ?_,
                      bounded_add (bounded_scale _ (bounded_mono c2.mono b1)) b2⟩
                    · unfold M64; omega
                    · rw [ev_add, ev_scale, eq, e1, e2, ey, ← hx2, ← hy2]
                      unfold M64; omega
                  next => exact (refuse_ok h).elim

theorem rotr64_lt {w n : Nat} (hw : w < M64) (hn : n ≤ 64) : rotr64 w n < M64 := by
  unfold rotr64 M64 at *
  have hp : 2 ^ n * 2 ^ (64 - n) = 2 ^ 64 := by rw [← Nat.pow_add, Nat.add_sub_of_le hn]
  have h1 : w / 2 ^ n < 2 ^ (64 - n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), Nat.mul_comm, hp]; exact hw
  have h2 : w % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h3 : (w % 2 ^ n + 1) * 2 ^ (64 - n) ≤ 2 ^ n * 2 ^ (64 - n) := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul, hp] at h3; omega

theorem symRor64_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {k : Nat} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x)
    (hk : k ≤ 64) (x0 : 0 ≤ ev ρ x) (xlt : ev ρ x < M64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symRor64 s x k).2 st ∧
      ev ρ' (symRor64 s x k).1 = (rotr64 (ev ρ x).toNat k : Int) ∧
      bounded (symRor64 s x k).2.nvars (symRor64 s x k).1 := by
  unfold symRor64
  by_cases h0 : k = 0 ∨ k = 64
  · rcases h0 with rfl | rfl
    · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, rotr64, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.add_zero]
      exact ⟨ρ, Carried.here H wf, by omega, hx⟩
    · have hltM : (ev ρ x).toNat < 2 ^ 64 := by unfold M64 at xlt; omega
      simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, rotr64, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
                 Nat.div_eq_of_lt hltM, Nat.mod_eq_of_lt hltM, Nat.zero_add]
      exact ⟨ρ, Carried.here H wf, by omega, hx⟩
  · have hne : (k == 0 || k == 64) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr h)⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
    have hpow : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by rw [Int.natCast_pow]; rfl
    have hpow2 : (2 : Int) ^ (64 - k) = ((2 ^ (64 - k) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
    obtain ⟨ρ', c, eq, er, bq, br⟩ := symDivide_sound (ctx := ctx) (s0 := s0) H wf hx (hpow ▸ hpos) x0
    let d := symDivide s x (2 ^ k)
    let out := Lin.add d.1 (Lin.scale (2 ^ (64 - k)) d.2.1)
    let hi := Lin.sub (Lin.const top) out
    have bout : bounded d.2.2.nvars out := bounded_add bq (bounded_scale _ br)
    have hev : ev ρ' out = (rotr64 (ev ρ x).toNat k : Int) := by
      simp only [out, d, ev_add, ev_scale]
      rw [eq, er, hpow, hpow2, rotr64]
      have hxnat : ev ρ x = ((ev ρ x).toNat : Int) := by omega
      rw [hxnat, Int.toNat_natCast, ← Int.natCast_ediv, ← Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.mul_comm]
    have hlt : rotr64 (ev ρ x).toNat k < M64 := rotr64_lt (by unfold M64 at xlt ⊢; omega) hk
    have hf1 : out.holds ρ' := by change 0 ≤ ev ρ' out; rw [hev]; omega
    have hf2 : hi.holds ρ' := by
      change 0 ≤ ev ρ' hi; simp only [hi, ev_sub, ev_const, hev]; unfold M64 at hlt; unfold top; omega
    have bf2 : bounded d.2.2.nvars hi := bounded_sub (bounded_const _ _) bout
    let fs1 := if plain d.2.2.facts out then d.2.2.facts else [out] ++ d.2.2.facts
    let fs2 := if plain fs1 hi then fs1 else [hi] ++ fs1
    have hfs1 : ∀ f ∈ fs1, f.holds ρ' ∧ bounded d.2.2.nvars f := fun f m => by
      dsimp only [fs1] at m; split at m
      · exact ⟨c.holds.facts f m, c.wf.facts f m⟩
      · rcases Facts.mem_more.mp m with rfl | m
        · exact ⟨hf1, bout⟩
        · exact ⟨c.holds.facts f m, c.wf.facts f m⟩
    have hfs2 : ∀ f ∈ fs2, f.holds ρ' ∧ bounded d.2.2.nvars f := fun f m => by
      dsimp only [fs2] at m; split at m
      · exact hfs1 f m
      · rcases Facts.mem_more.mp m with rfl | m
        · exact ⟨hf2, bf2⟩
        · exact hfs1 f m
    have hH : Holds ctx s0 ρ' { d.2.2 with facts := fs2 } st :=
      { c.holds with facts := fun f m => (hfs2 f m).1 }
    have hW : WF ctx { d.2.2 with facts := fs2 } :=
      { c.wf with words := c.wf.words.mono rfl rfl (Nat.le_refl _), facts := fun f m => (hfs2 f m).2 }
    exact ⟨ρ', ⟨c.agree, c.mono, hH, hW, c.ext⟩, hev, bout⟩

theorem symRor64By_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y r : Row} {lim : Int} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symRor64By s x y lim items = .ok ((r, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) (hlim : lim ≤ 64) (x0 : 0 ≤ ev ρ x) (xlt : ev ρ x < M64) :
    0 ≤ ev ρ y ∧ ev ρ y ≤ lim ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
      ev ρ' r = (rotr64 (ev ρ x).toNat (ev ρ y).toNat : Int) ∧ bounded s'.nvars r := by
  unfold symRor64By at h
  cases hk : constOf s.facts y with
  | none => simp only [hk] at h; exact (refuse_ok h).elim
  | some k =>
    simp only [hk] at h
    split at h
    next hr =>
      have ek : ev ρ y = k := constOf_sound hk ρ H.facts
      have := V.pure_ok h; injection this with hp _
      have h1 : r = (symRor64 s x k.toNat).1 := congrArg Prod.fst hp
      have h2 : s' = (symRor64 s x k.toNat).2 := congrArg Prod.snd hp
      subst h1 h2
      obtain ⟨ρ', c, evr, br⟩ := symRor64_sound H wf hx (k := k.toNat) (by omega) x0 xlt
      exact ⟨by omega, by omega, ρ', c, by rw [ek]; exact evr, br⟩
    next => exact (refuse_ok h).elim

theorem symPrim2_sound {ctx : Ctx} {s0 : State} {f : String} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symPrim2 f s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim f [xa, xb] = some z ∧ EV.sem ρ' s'.nvars z v := by
  unfold symPrim2 at h
  split at h
  next hf =>
    have fe : f = "ror32" := by simpa using hf
    subst fe
    cases hk : constOf s.facts y with
    | none => simp only [hk] at h; exact (refuse_ok h).elim
    | some k =>
      simp only [hk] at h
      split at h
      next hr =>
        have ek : ev ρ y = k := constOf_sound hk ρ H.facts
        have hy2 := hy.2.1
        have hb : k.toNat = xb := by omega
        have hb32 : xb < 32 := by omega
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        rw [hb]
        have lt : rotr (xa % W32) xb < W32 := rotr_lt (Nat.mod_lt _ (by decide)) (Nat.le_of_lt hb32)
        obtain ⟨c, e⟩ := symRotr_sound H wf hx.2.1 hx.2.2 (n := xb) lt
        refine ⟨_, c, rotr (xa % W32) xb, by simp [prim, hb32], ?_, e, bounded_var (Nat.lt_succ_self _)⟩
        exact Nat.lt_trans lt (by decide)
      next => exact (refuse_ok h).elim
  next =>
    split at h
    next hf =>
      have fe : f = "ror64" := by simpa using hf
      subst fe
      obtain ⟨⟨r, s1⟩, _, hr, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
      have x0 : 0 ≤ ev ρ x := by have := hx.2.1; omega
      have xlt : ev ρ x < M64 := by have := hx.1; have := hx.2.1; omega
      obtain ⟨_, hy63, ρ', c, evr, br⟩ := symRor64By_sound hr H wf hx.2.2 (by decide) x0 xlt
      have hb64 : xb < 64 := by have := hy.2.1; omega
      have hxa : (ev ρ x).toNat = xa := by have := hx.2.1; omega
      have hxb : (ev ρ y).toNat = xb := by have := hy.2.1; omega
      have hlt : rotr64 (xa % M64) xb < M64 := rotr64_lt (Nat.mod_lt _ (by decide)) (Nat.le_of_lt hb64)
      refine ⟨ρ', c, rotr64 (xa % M64) xb, by simp [prim, hb64], hlt, ?_, br⟩
      rw [evr, hxa, hxb, Nat.mod_eq_of_lt hx.1]
    next => exact symPrim_sound h H wf xa xb hx hy

theorem M64_cast : (M64 : Int) = 2 ^ 64 := by decide

/-- `on16`: in a function for AArch64 the stack pointer is a multiple of 16 where it is a multiple of 16 away
from where it was at the function's entry (there the caller has seen to it that it is one). So the
processor does not fault, and the value is the stack pointer. -/
theorem symOn16_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {x : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOn16 ctx s x items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim "on16" [xa] = some z ∧ EV.sem ρ' s'.nvars z v := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  unfold symOn16 at h
  cases hc : Lin.isConst (Lin.sub x (Lin.var RSP)) with
  | none => simp only [hc] at h; exact (refuse_ok h).elim
  | some c =>
    simp only [hc] at h
    split at h
    next hcond =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have e := ev_isConst (ρ := ρ) hc
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at e
      have al := E.aligned hcond.1
      have hz : xa % 16 = 0 := by omega
      exact ⟨ρ, Carried.here H wf, xa, by simp [prim, hz], hx1, hx2, hx3⟩
    next => exact (refuse_ok h).elim

/-- A primitive of one number: what the verifier holds for it is what the account says of it; and it is no
reading of memory. -/
theorem symPrim1_sound {ctx : Ctx} {s0 : State} {f : String} {s s' : Sym} {x : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symPrim1 f s x items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) :
    memSize f = none ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim f [xa] = some z ∧ EV.sem ρ' s'.nvars z v := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hx1' : xa < M64 := hx1
  unfold symPrim1 at h
  split at h
  next hc =>
    have fe : f = "low32" := by simpa using hc
    subst fe
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    obtain ⟨ρ', c, hr, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 2 ^ 32) H wf hx3 (by decide) (by rw [← hx2]; omega)
    refine ⟨by decide, ρ', c, xa % 2 ^ 32, by simp [prim], Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx1', ?_, br⟩
    rw [hr, ← hx2]; omega
  next =>
    split at h
    next hc =>
      have fe : f = "low8" := by simpa using hc
      subst fe
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      obtain ⟨ρ', c, hr, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256) H wf hx3 (by decide) (by rw [← hx2]; omega)
      refine ⟨by decide, ρ', c, xa % 256, by simp [prim], Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx1', ?_, br⟩
      rw [hr, ← hx2]; omega
    next => exact (refuse_ok h).elim

theorem flagVal_none_regOf {bind : Bind} {n : String} {r : Nat} {s : State} (h : regOf bind n = some r) :
    flagVal s n = none := by
  have no : ∀ s, isRegisterLetter s = false → regIndex s = none → regOf bind s ≠ some r := by
    intro s h1 h2 he; unfold regOf at he; rw [h1] at he; simp [h2] at he
  unfold flagVal
  by_cases h1 : n = "zf"
  · subst h1; exact absurd h (no "zf" (by decide) (by decide))
  by_cases h2 : n = "nzf"
  · subst h2; exact absurd h (no "nzf" (by decide) (by decide))
  by_cases h3 : n = "cf"
  · subst h3; exact absurd h (no "cf" (by decide) (by decide))
  by_cases h4 : n = "ncf"
  · subst h4; exact absurd h (no "ncf" (by decide) (by decide))
  by_cases h5 : n = "hi"
  · subst h5; exact absurd h (no "hi" (by decide) (by decide))
  by_cases h6 : n = "nhi"
  · subst h6; exact absurd h (no "nhi" (by decide) (by decide))
  simp [h1, h2, h3, h4, h5, h6]

theorem symValue_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (hlw : LoadOk E) (bind : Bind) :
    ∀ (e : Expr) {s s' : Sym} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State},
    symValue ctx bind s e items = .ok ((v, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    ∃ ρ' x, Carried ctx s0 ρ s ρ' s' st ∧ value (ctx.contract.perm s0) bind st e = some x ∧ EV.sem ρ' s'.nvars x v
  | .number n, s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    split at h
    next hn =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      exact ⟨ρ, n, Carried.here H wf, by simp [value], by unfold M64; exact hn, by simp, bounded_const _ _⟩
    next => exact (refuse_ok h).elim
  | .lane _ _, s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    exact (refuse_ok h).elim
  | .name n, s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    split at h
    next hletter =>
      cases hb : (bind.lookup n).bind readInt with
      | none => simp only [hb] at h; exact (refuse_ok h).elim
      | some i =>
        simp only [hb] at h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        refine ⟨ρ, (i % (M64 : Int)).toNat, Carried.here H wf, by simp [value, hletter, hb], ?_, ?_, bounded_const _ _⟩
        · rw [M64_cast]; unfold M64; omega
        · rw [ev_const, M64_cast]; omega
    next hletter =>
      cases hr : ctx.regOf bind n with
      | none => simp only [hr] at h; exact (refuse_ok h).elim
      | some r =>
        simp only [hr] at h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        obtain ⟨hr', lt⟩ := Ctx.regOf_some hr
        exact ⟨ρ, st.reg r, Carried.here H wf, by simp [value, hletter, hr', flagVal_none_regOf hr'], H.small r, H.reg r lt, wf.reg r lt⟩
  | .call f [a, b], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ1, xa, c1, va, sa⟩ := symValue_sound E hlw bind a e1 H wf
    obtain ⟨ρ2, xb, c2, vb, sb⟩ := symValue_sound E hlw bind b e2 c1.holds c1.wf
    have sa2 := EV.sem_agree sa c2.agree c2.mono
    cases x with
    | equal _ _ => exact (refuse_ok h).elim
    | below _ _ => exact (refuse_ok h).elim
    | lin x =>
      cases y with
      | equal _ _ => exact (refuse_ok h).elim
      | below _ _ => exact (refuse_ok h).elim
      | lin y =>
        simp only at h
        cases hm : memSize f with
        | some size =>
          simp only [hm] at h
          have sx := signed_ev ρ2 x
          have sy := signed_ev ρ2 y
          have hx1 := sa2.1
          have hy1 := sb.1
          unfold M64 at hx1 hy1
          have hmod : (((xa + (xb + 0)) % M64 : Nat) : Int) % 2 ^ 64 = ev ρ2 (Lin.add (signed x) (signed y)) % 2 ^ 64 := by
            rw [ev_add]; unfold M64; have := sa2.2.1; have := sb.2.1; omega
          obtain ⟨ρ3, c3, al, sv⟩ := hlw h (memSize_le hm).1 (memSize_le hm).2 c2.holds c2.wf (bounded_add (bounded_signed sa2.2.2) (bounded_signed sb.2.2))
            ((xa + (xb + 0)) % M64) (Nat.mod_lt _ (by decide)) hmod
          exact ⟨ρ3, _, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, sumList, al, if_true], sv⟩
        | none =>
          simp only [hm] at h
          split at h
          next hor =>
            have fe : f = "or64" := by simpa using hor
            obtain ⟨ρ3, c3, lt, sem⟩ := symOr_sound h c2.holds c2.wf xa xb sa2 sb
            have hz : prim f [xa, xb] = some ((xa ||| xb) % M64) := by rw [fe]; simp [prim]
            refine ⟨ρ3, (xa ||| xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz], ?_⟩
            rw [Nat.mod_eq_of_lt lt]; exact sem
          next =>
            split at h
            next hand =>
              have fe : f = "and64" := by simpa using hand
              obtain ⟨ρ3, c3, sem⟩ := symAnd_sound
                (fun c hc x0 a0 hm0 ha0 r hr => by injection hc with hc; subst hc; rw [c2.holds.entry r (argRegs_lt (regOfIn_mem x0 ctx.contract.args ctx.contract.argRegs r hr))]; exact_mod_cast E.align hm0 ha0 hr)
                (fun c hc => by injection hc with hc; subst hc; rw [c2.holds.entry RSP ctx.rsp_lt]; exact_mod_cast E.alignedSp)
                h c2.holds c2.wf xa xb sa2 sb
              have hz : prim f [xa, xb] = some ((xa &&& xb) % M64) := by rw [fe]; simp [prim]
              exact ⟨ρ3, (xa &&& xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz], sem⟩
            next =>
              split at h
              next hxor =>
                have fe : f = "xor64" := by simpa using hxor
                obtain ⟨ρ3, c3, lt, sem⟩ := symXor_sound h c2.holds c2.wf xa xb sa2 sb
                have hz : prim f [xa, xb] = some ((xa ^^^ xb) % M64) := by rw [fe]; simp [prim]
                refine ⟨ρ3, (xa ^^^ xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz], ?_⟩
                rw [Nat.mod_eq_of_lt lt]; exact sem
              next =>
                split at h
                next hmul =>
                  have fe : f = "mul64" := by simpa using hmul
                  obtain ⟨ρ3, c3, sem⟩ := symMul64_sound h c2.holds c2.wf xa xb sa2 sb
                  have hz : prim f [xa, xb] = some ((xa * xb) % M64) := by rw [fe]; simp [prim]
                  exact ⟨ρ3, (xa * xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz], sem⟩
                next =>
                  obtain ⟨ρ3, c3, z, hz, sz⟩ := symPrim2_sound h c2.holds c2.wf xa xb sa2 sb
                  exact ⟨ρ3, z, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz], sz⟩
  | .call f [], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    exact (refuse_ok h).elim
  | .call f [a], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, xa, c1, va, sa⟩ := symValue_sound E hlw bind a e1 H wf
    cases x with
    | equal _ _ => exact (refuse_ok h).elim
    | below _ _ => exact (refuse_ok h).elim
    | lin x =>
      simp only at h
      split at h
      next hon =>
        -- `on16(sp)`: the stack pointer as the base of a load or store
        have fe : f = "on16" := by simpa using hon
        obtain ⟨ρ2, c2, z, hz, sz⟩ := symOn16_sound E h c1.holds c1.wf xa sa
        subst fe
        have hm : memSize "on16" = none := by decide
        exact ⟨ρ2, z, c1.then c2, by simp only [value, values, va, hm, hz], sz⟩
      next =>
        obtain ⟨hm, ρ2, c2, z, hz, sz⟩ := symPrim1_sound h c1.holds c1.wf xa sa
        exact ⟨ρ2, z, c1.then c2, by simp only [value, values, va, hm, hz], sz⟩
  | .call f [a, b, c], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h1⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h2⟩ := V.bind_ok h1
    obtain ⟨⟨z, s3⟩, r3, e3, h3⟩ := V.bind_ok h2
    obtain ⟨ρ1, xa, c1, va, sa⟩ := symValue_sound E hlw bind a e1 H wf
    obtain ⟨ρ2, xb, c2, vb, sb⟩ := symValue_sound E hlw bind b e2 c1.holds c1.wf
    obtain ⟨ρ3, xc, c3, vc, sc⟩ := symValue_sound E hlw bind c e3 c2.holds c2.wf
    cases x with
    | equal _ _ | below _ _ => exact (refuse_ok h3).elim
    | lin rx =>
      cases y with
      | equal _ _ | below _ _ => exact (refuse_ok h3).elim
      | lin ry =>
        cases z with
        | equal _ _ | below _ _ => exact (refuse_ok h3).elim
        | lin rz =>
          simp only at h3
          split at h3
          · next hf =>
            have fe : f = "set16" := by simpa using hf
            subst fe
            cases hcx : Lin.isConst rx with
            | none => simp only [hcx] at h3; exact (refuse_ok h3).elim
            | some cx =>
              cases hcy : Lin.isConst ry with
              | none => simp only [hcx, hcy] at h3; exact (refuse_ok h3).elim
              | some cy =>
                cases hcz : Lin.isConst rz with
                | none => simp only [hcx, hcy, hcz] at h3; exact (refuse_ok h3).elim
                | some cz =>
                  simp only [hcx, hcy, hcz] at h3
                  split at h3
                  · next hcond =>
                    have := V.pure_ok h3
                    injection this with hp _
                    injection hp with hv hs
                    subst hv hs
                    have hxa : (xa : Int) = cx := sa.2.1.trans (ev_isConst hcx)
                    have hxb : (xb : Int) = cy := sb.2.1.trans (ev_isConst hcy)
                    have hxc : (xc : Int) = cz := sc.2.1.trans (ev_isConst hcz)
                    have exa : cx.toNat = xa := by omega
                    have exb : cy.toNat = xb := by omega
                    have exc : cz.toNat = xc := by omega
                    let v0 := (xa % M64 - ((xa % M64 / 2 ^ xc) % 65536) * 2 ^ xc + (xb % 65536) * 2 ^ xc) % M64
                    have hm : memSize "set16" = none := by decide
                    have hp' : prim "set16" [xa, xb, xc] = some v0 := by simp [prim, v0]
                    refine ⟨ρ3, v0, c1.then (c2.then c3), ?_, Nat.mod_lt _ (by decide), by simp [ev_const, v0, exa, exb, exc], bounded_const _ _⟩
                    simp only [value, values, va, vb, vc, hm, hp']
                  · exact (refuse_ok h3).elim
          · exact (refuse_ok h3).elim
  | .call f (_ :: _ :: _ :: _ :: _), s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    exact (refuse_ok h).elim

/-! ## A statement of an effect -/

theorem Holds.setZf {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (f : Flag) (b : Bool) (hf : f.holds ρ b) : Holds ctx s0 ρ { s with zf := f } { st with zf := b } :=
  ⟨H.entry, H.reg, H.small, hf, H.cf, H.facts, H.spans, H.spec, H.mem, H.words, H.known, H.pieces, H.vecIntact, H.choices⟩

theorem Holds.setCf {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (f : Flag) (b : Bool) (hf : f.holds ρ b) : Holds ctx s0 ρ { s with cf := f } { st with cf := b } :=
  ⟨H.entry, H.reg, H.small, H.zf, hf, H.facts, H.spans, H.spec, H.mem, H.words, H.known, H.pieces, H.vecIntact, H.choices⟩

theorem WF.setZf {s : Sym} (wf : WF ctx s) (f : Flag) (hb : f.bounded s.nvars) : WF ctx { s with zf := f } :=
  ⟨wf.regs, wf.reg, hb, wf.cf, wf.facts, wf.spans, wf.spec, wf.words.mono rfl rfl (Nat.le_refl _), wf.known, wf.pieces, wf.choices⟩

theorem WF.setCf {s : Sym} (wf : WF ctx s) (f : Flag) (hb : f.bounded s.nvars) : WF ctx { s with cf := f } :=
  ⟨wf.regs, wf.reg, wf.zf, hb, wf.facts, wf.spans, wf.spec, wf.words.mono rfl rfl (Nat.le_refl _), wf.known, wf.pieces, wf.choices⟩

theorem Holds.put {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (r x : Nat) (xr : Row) (hx : x < M64) (hxr : (x : Int) = ev ρ xr) : Holds ctx s0 ρ (s.put r xr) (setReg st r x) where
  choices := H.choices
  pieces := H.pieces
  vecIntact := H.vecIntact
  entry := H.entry
  reg r' hr' := by
    simp only [Sym.put, setReg]
    split
    · rw [Nat.mod_eq_of_lt hx]; exact hxr
    · exact H.reg r' hr'
  small r' := by
    simp only [setReg]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact H.small r'
  zf := H.zf
  cf := H.cf
  facts := H.facts
  spans := H.spans
  spec := H.spec
  mem := H.mem
  words := H.words
  known := H.known

theorem WF.put {s : Sym} (wf : WF ctx s) (r : Nat) (xr : Row) (hb : bounded s.nvars xr) : WF ctx (s.put r xr) where
  choices := wf.choices
  pieces := wf.pieces
  regs := wf.regs
  reg r' hr' := by
    simp only [Sym.put]
    split
    · exact hb
    · exact wf.reg r' hr'
  zf := wf.zf
  cf := wf.cf
  facts := wf.facts
  spans := wf.spans
  spec := wf.spec
  words := wf.words.mono rfl rfl (Nat.le_refl _)
  known := wf.known

theorem Flag.equal_holds {ρ : Nat → Int} {a b : Row} {x : Nat} (h : x = if ev ρ a = ev ρ b then 1 else 0) :
    (Flag.equal a b).holds ρ (x != 0) := by
  simp only [Flag.holds]
  by_cases e : ev ρ a = ev ρ b <;> simp [h, e]

theorem Flag.below_holds {ρ : Nat → Int} {a b : Row} {x : Nat} (h : x = if ev ρ a < ev ρ b then 1 else 0) :
    (Flag.below a b).holds ρ (x != 0) := by
  simp only [Flag.holds]
  by_cases e : ev ρ a < ev ρ b <;> simp [h, e]

theorem each_mem {α : Type} {f : α → V Unit} : ∀ {l : List α} {items : Items} {r : Unit × Items},
    each f l items = .ok r → ∀ a ∈ l, ∃ items' r', f a items' = .ok r'
  | [], _, _, _, _, m => nomatch m
  | x :: more, items, r, h, a, m => by
    simp only [each] at h
    obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
    cases m with
    | head => exact ⟨items, _, e1⟩
    | tail _ m => exact each_mem h a m

theorem symDivByte_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symDivByte s x).2.2 st ∧
      ev ρ' (symDivByte s x).1 = ev ρ x / 256 ∧ ev ρ' (symDivByte s x).2.1 = ev ρ x % 256 ∧
      bounded (symDivByte s x).2.2.nvars (symDivByte s x).1 ∧ bounded (symDivByte s x).2.2.nvars (symDivByte s x).2.1 := by
  cases hk : (x.coeff.all fun c => c % 256 == 0) with
  | true =>
    simp only [symDivByte, hk, ↓reduceIte]
    refine ⟨ρ, Carried.here H wf, ev_quot_exact (by decide) hk, ?_, ?_, bounded_const _ _⟩
    · rw [ev_const, ev_low_exact hk]
    · exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
  | false =>
    cases hp : plain s.facts (Lin.sub (Lin.const 255) x) with
    | true =>
      simp only [symDivByte, hk, hp, Bool.false_eq_true, ↓reduceIte]
      have hle := plain_sound hp ρ H.facts
      simp only [ev_sub, ev_const] at hle
      refine ⟨ρ, Carried.here H wf, ?_, ?_, bounded_const _ _, hx⟩
      · rw [ev_const]; omega
      · omega
    | false =>
      cases hs : symSplit s.facts s.known x 256 with
      | some qr =>
        obtain ⟨q, r⟩ := qr
        simp only [symDivByte, hk, hp, hs, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hq, hr, bq, br⟩ := symSplit_sound H.facts H.known hx (by decide) hs
        exact ⟨ρ, Carried.here H wf, hq, hr, bq, br⟩
      | none =>
        simp only [symDivByte, hk, hp, hs, Bool.false_eq_true, ↓reduceIte]
        exact symDivide_sound (ctx := ctx) (s0 := s0) H wf hx (by decide) x0

/-- A step that keeps the shape keeps both flags and `q`. -/
theorem Sym.flags_of_shape {s s' : Sym} (h : s'.shape = s.shape) : s'.zf = s.zf ∧ s'.cf = s.cf :=
  ⟨congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2.1) h⟩

theorem Sym.q_of_shape {s s' : Sym} (h : s'.shape = s.shape) : s'.q = s.q :=
  congrArg (fun x => x.2.2.2) h

theorem symDivide_shape (s : Sym) (x : Row) (m : Int) : (symDivide s x m).2.2.shape = s.shape := by
  obtain ⟨_, _, _, _, e⟩ := symDivide_same s x m; rw [e]; rfl

theorem symDivByte_shape (s : Sym) (x : Row) : (symDivByte s x).2.2.shape = s.shape := by
  unfold symDivByte
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact symDivide_shape ..

theorem values_two {perm : Perm} {bind : Bind} {st : State} {a b : Expr} {xa xb : Nat}
    (h1 : value perm bind st a = some xa) (h2 : value perm bind st b = some xb) : values perm bind st [a, b] = some [xa, xb] := by
  simp [values, h1, h2]

private theorem takeSpan_shape {ctx : Ctx} {s s' : Sym} {src : SVal} {o : Row} {w v : Nat} {items rest : Items}
    (h : takeSpan ctx s src o w items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold takeSpan at h
  cases hl : lookupSpan s.facts src o w s.spans with
  | some _ => simp only [hl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | none =>
    simp only [hl] at h
    obtain ⟨mv, _, _, h⟩ := V.bind_ok h
    cases mv with
    | none =>
      have hp := V.pure_ok h; injection hp with hp _
      have e : s' = (s.span src o w).2 := congrArg (fun t => t.2) hp
      rw [e]; unfold Sym.span; split <;> rfl
    | some v0 =>
      cases hl2 : lookupSpanVar v0 src w s.spans with
      | none => simp only [hl2] at h; exact (refuse_ok h).elim
      | some _ =>
        simp only [hl2] at h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

private theorem spanParts_shape {ctx : Ctx} {src : SVal} {w' : Nat} :
    ∀ (k : Nat) {s s' : Sym} {o sum : Row} {items rest : Items},
    spanParts ctx s src o w' k items = .ok ((sum, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, h => by
    simp only [spanParts] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | k + 1, s, s', o, sum, items, rest, h => by
    simp only [spanParts] at h
    obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s2⟩, _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with hp _; injection hp with _ hs'; subst hs'
    exact (spanParts_shape k h2).trans (takeSpan_shape h1)

private theorem applySpanSplit_shape {ctx : Ctx} {src : SVal} {s s' : Sym} {v w' : Nat} {items rest : Items}
    (h : applySpanSplit ctx s src v w' items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold applySpanSplit at h
  cases hf : findSpanVar v s.spans with
  | none => simp only [hf] at h; exact (refuse_ok h).elim
  | some triple =>
    simp only [hf] at h
    split at h
    · obtain ⟨⟨_, s1⟩, _, hsp, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hs' _; subst hs'
      show s1.shape = s.shape
      exact spanParts_shape _ hsp
    · exact (refuse_ok h).elim

private theorem popSpanSplits_shape {ctx : Ctx} {src : SVal} {o : Row} {w w' : Nat} {s s' : Sym} {items rest : Items}
    (h : popSpanSplits ctx src o w s items = .ok ((w', s'), rest)) : s'.shape = s.shape := by
  have loop : ∀ (fuel : Nat) {s : Sym} {items : Items}, popSpanSplitsLoop ctx src o w fuel s items = .ok ((w', s'), rest) → s'.shape = s.shape := fun fuel => by
    induction fuel with
    | zero => intro s items h; simp only [popSpanSplitsLoop] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    | succ fuel ih =>
      intro s items h
      have same : ∀ {n : Nat} {it : Items}, (Except.ok ((n, s), it) : Except String ((Nat × Sym) × Items)) = .ok ((w', s'), rest) → s'.shape = s.shape := fun h => by
        injection h with h; injection h with hp _; injection hp with _ hs; subst hs; rfl
      simp only [popSpanSplitsLoop] at h
      split at h
      · split at h
        · split at h
          · exact same h
          · obtain ⟨s1, _, h1, h⟩ := V.bind_ok h; exact (ih h).trans (applySpanSplit_shape h1)
        · exact same h
      · exact same h
      · split at h
        · exact same h
        · simp only [need] at h; cases h
  unfold popSpanSplits at h
  split at h
  · exact loop _ h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

theorem readBaseSpan_shape {ctx : Ctx} {s s' : Sym} {src : SVal} {lenRow o v : Row} {w : Nat} {assumed : Bool} {items rest : Items}
    (h : readBaseSpan ctx s src lenRow o w assumed items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold readBaseSpan at h
  split at h
  · exact (refuse_ok h).elim
  · cases hr : s.readBefore src w.log2 o with
    | some _ => simp only [hr] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    | none =>
      simp only [hr] at h
      obtain ⟨s0', _, e0, h⟩ := V.bind_ok h
      have hs0 : s0'.shape = s.shape := by
        cases assumed with
        | false =>
          obtain ⟨_, _, _, e0⟩ := V.bind_ok e0; obtain ⟨_, _, _, e0⟩ := V.bind_ok e0
          have := V.pure_ok e0; injection this with hs _; subst hs; rfl
        | true =>
          have := V.pure_ok e0; injection this with hs _; subst hs; rfl
      obtain ⟨⟨w', s1⟩, _, ep, h⟩ := V.bind_ok h
      dsimp only at h
      refine Eq.trans ?_ ((popSpanSplits_shape ep).trans hs0)
      cases hr1 : s1.readBefore src w.log2 o with
      | some _ => simp only [hr1] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      | none =>
        simp only [hr1] at h
        obtain ⟨⟨_, s2⟩, _, et, h⟩ := V.bind_ok h
        obtain ⟨s3, _, es, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        refine Eq.trans ?_ (takeSpan_shape et)
        dsimp only at es
        split at es
        · exact applySpanSplit_shape es
        · have := V.pure_ok es; injection this with hs _; rw [← hs]

theorem readSpan_shape {ctx : Ctx} {s s' : Sym} {r w : Nat} {o v : Row} {assumed : Bool} {items rest : Items}
    (h : readSpan ctx s r o w assumed items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold readSpan at h
  cases ho : ctx.contract.regions[r]? with
  | none => simp [ho] at h; exact (refuse_ok h).elim
  | some _ => simp only [ho] at h; exact readBaseSpan_shape h

theorem readInRunSpan_shape {ctx : Ctx} {s s' : Sym} {k w : Nat} {o v : Row} {assumed : Bool} {items rest : Items}
    (h : readInRunSpan ctx s k o w assumed items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold readInRunSpan at h
  cases ho : ctx.contract.outs[k]? with
  | none => simp [ho] at h; exact (refuse_ok h).elim
  | some _ => simp only [ho] at h; exact readBaseSpan_shape h

theorem readStanding_shape {ctx : Ctx} {v : SVal} {s : Sym} {o : Row} {size : Nat} {assumed : Bool} {r : Row × Sym} {items rest : Items}
    (h : readStanding ctx s v o size assumed items = .ok (r, rest)) : r.2.shape = s.shape := by
  unfold readStanding at h
  cases v with
  | region _ => exact readSpan_shape h
  | slice _ _ _ =>
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    exact readSpan_shape h
  | inRun _ => exact readInRunSpan_shape h
  | inSlice _ _ _ =>
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    exact readInRunSpan_shape h
  | mutCall _ _ _ => exact readBaseSpan_shape h
  | _ => exact (refuse_ok h).elim

theorem withTab_shape {s s' : Sym} {ids : List Nat} {p : Tab → List Nat × Tab} {items rest : Items}
    (h : withTab s p items = .ok ((ids, s'), rest)) : s'.shape = s.shape := by
  unfold withTab at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

/-- The state has more unknowns, facts and terms, and is otherwise what it was. -/
def Sym.Grown (s s' : Sym) : Prop := ∃ nv sp fs tb kn, s' = { s with nvars := nv, spans := sp, facts := fs, tab := tb, known := kn }

theorem Sym.Grown.refl (s : Sym) : Sym.Grown s s := ⟨s.nvars, s.spans, s.facts, s.tab, s.known, rfl⟩
theorem Sym.Grown.trans {a b c : Sym} (h : Sym.Grown a b) (h' : Sym.Grown b c) : Sym.Grown a c := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; obtain ⟨_, _, _, _, _, rfl⟩ := h'; exact ⟨_, _, _, _, _, rfl⟩
theorem Sym.Grown.tab (s : Sym) (t : Tab) : Sym.Grown s { s with tab := t } := ⟨s.nvars, s.spans, s.facts, t, s.known, rfl⟩
theorem Sym.Grown.known (s : Sym) (k : List Known) : Sym.Grown s { s with known := k } := ⟨s.nvars, s.spans, s.facts, s.tab, k, rfl⟩
theorem Sym.Grown.keeps {s s' : Sym} (h : Sym.Grown s s') : s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.zf = s.zf ∧ s'.cf = s.cf ∧ s'.q = s.q := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Sym.Grown.shape {s s' : Sym} (h : Sym.Grown s s') : s'.shape = s.shape := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl

theorem Sym.span_grown (s : Sym) (src : SVal) (o : Row) (w : Nat) : Sym.Grown s (s.span src o w).2 := by
  unfold Sym.span; split
  · exact .refl s
  · exact ⟨_, _, _, s.tab, s.known, rfl⟩

theorem symDivide_grown (s : Sym) (x : Row) (m : Int) : Sym.Grown s (symDivide s x m).2.2 := by
  obtain ⟨_, _, _, _, e⟩ := symDivide_same s x m; exact ⟨_, _, _, s.tab, _, e⟩

theorem Sym.valueWords_grown (v : SVal) : ∀ (m k : Nat) (s : Sym), Sym.Grown s (Sym.valueWords v m k s).2
  | 0, _, s => .refl s
  | m + 1, k, s => by
    simp only [Sym.valueWords]
    refine Sym.Grown.trans ?_ (Sym.valueWords_grown v m (k + 1) _)
    refine Sym.Grown.trans ?_ (.tab _ _)
    split
    · exact .refl s
    · exact Sym.span_grown ..

theorem holdAll_grown {one : SVal → Sym → Option (Key × Sym)} (h1 : ∀ {v s k s'}, one v s = some (k, s') → Sym.Grown s s') :
    ∀ {vs : List SVal} {s s' : Sym} {ks : List Key}, holdAll one vs s = some (ks, s') → Sym.Grown s s'
  | [], _, _, _, h => by injection h with h; injection h with _ h; subst h; exact .refl _
  | v :: vs, s, s', ks, h => by
    obtain ⟨⟨k, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ks', s2⟩, e2, h⟩ := Option.map_eq_some_iff.mp h
    injection h with _ h; subst h
    exact (h1 e1).trans (holdAll_grown h1 e2)

theorem Sym.holdWords_grown {ctx : Ctx} : ∀ {fuel : Nat} {v : SVal} {s s' : Sym} {k : Key}, Sym.holdWords ctx fuel v s = some (k, s') → Sym.Grown s s' := by
  have easy {v : SVal} {s s' : Sym} {k : Key} (h : (v.key? ctx).map (·, s) = some (k, s')) : Sym.Grown s s' := by
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; injection h with _ h; subst h; exact .refl _
  intro fuel
  induction fuel with
  | zero => intro v s s' k h; exact easy h
  | succ fuel ih =>
    intro v s s' k h
    unfold Sym.holdWords at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; injection h with _ h; subst h; exact .tab _ _
    · next n f vs =>
      split at h
      · cases h
      · have g := Sym.valueWords_grown (.mutCall n f vs) (n / 4) 0 s
        dsimp only at h
        split at h
        · injection h with h; injection h with _ h; subst h; exact g
        · split at h
          · next e => injection h with h; injection h with _ h; subst h; exact (g.trans (holdAll_grown ih e)).trans (.known _ _)
          · injection h with h; injection h with _ h; subst h; exact g
    · exact easy h

theorem Piece.wordsByValue_same {ctx : Ctx} {p : Piece} {s : Sym} : ∃ says, (p.wordsByValue ctx s).1 = { p with says := says } ∧ Sym.Grown s (p.wordsByValue ctx s).2 := by
  unfold Piece.wordsByValue
  split
  · next h => obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact ⟨_, rfl, Sym.holdWords_grown h⟩
  · exact ⟨p.says, rfl, .refl s⟩

theorem Piece.withWords_same {ctx : Ctx} {j : Option (Nat × Nat)} {p : Piece} {s : Sym} : ∃ says, (p.withWords ctx j s).1 = { p with says := says } ∧ Sym.Grown s (p.withWords ctx j s).2 := by
  unfold Piece.withWords
  repeat' first
    | exact ⟨p.says, rfl, .refl s⟩
    | exact Piece.wordsByValue_same
    | exact ⟨_, rfl, .tab _ _⟩
    | split
    | dsimp only
  next heq =>
    refine ⟨_, rfl, Sym.Grown.trans ?_ (.tab _ _)⟩
    split at heq <;> injection heq with _ h <;> rw [← h]
    · exact .refl s
    · exact symDivide_grown s _ W32i

theorem withWordsAll_shape (ctx : Ctx) (which : Piece → Bool) (j : Option (Nat × Nat)) : ∀ (ps : List Piece) (s : Sym),
    (withWordsAll ctx which j ps s).1.map (fun p => (p.area, p.lo, p.len, p.quiet)) = ps.map fun p => (p.area, p.lo, p.len, p.quiet)
  | [], _ => rfl
  | p :: older, s => by
    simp only [withWordsAll, List.map_cons]
    rw [withWordsAll_shape ctx which j older]
    congr 1
    split
    · obtain ⟨_, e, _⟩ := @Piece.withWords_same ctx j p s; rw [e]
    · rfl

theorem withWordsAll_grown (ctx : Ctx) (which : Piece → Bool) (j : Option (Nat × Nat)) : ∀ (ps : List Piece) (s : Sym), Sym.Grown s (withWordsAll ctx which j ps s).2
  | [], s => .refl s
  | p :: older, s => by
    simp only [withWordsAll]
    refine Sym.Grown.trans ?_ (withWordsAll_grown ctx which j older _)
    split
    · exact (@Piece.withWords_same ctx j p s).choose_spec.2
    · exact .refl s

theorem Sym.touchThese_reg (ctx : Ctx) (s : Sym) (which : Piece → Bool) (j : Option (Nat × Nat)) : (s.touchThese ctx which j).reg = s.reg :=
  (withWordsAll_grown ctx which j s.mem { s with mem := [] }).keeps.1

theorem Sym.touchThese_shape (ctx : Ctx) (s : Sym) (which : Piece → Bool) (j : Option (Nat × Nat)) : (s.touchThese ctx which j).shape = s.shape := by
  have k := (withWordsAll_grown ctx which j s.mem { s with mem := [] }).keeps
  exact Prod.ext (withWordsAll_shape ctx which j s.mem _) (Prod.ext k.2.2.1 (Prod.ext k.2.2.2.1 k.2.2.2.2))

theorem Sym.touch_shape (ctx : Ctx) (s : Sym) (w : Nat) : (s.touch ctx w).shape = s.shape := Sym.touchThese_shape ..

theorem Sym.touchAt_shape (ctx : Ctx) (s : Sym) (o : Int) (n : Nat) : ∀ a : Area, (s.touchAt ctx o n a).shape = s.shape
  | .out w => Sym.touch_shape ctx s w
  | .frame => Sym.touchThese_shape ..

theorem symLoadWords_shape {ctx : Ctx} {s s' : Sym} {addr : Row} {width : Nat} {ids : List Nat} {items rest : Items}
    (h : symLoadWords ctx s addr width items = .ok ((ids, s'), rest)) : s'.shape = s.shape := by
  unfold symLoadWords at h
  dsimp only at h
  repeat' vsplit at h
  all_goals first
    | exact (refuse_ok h).elim
    | exact withTab_shape h
    | (have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact Sym.touchThese_shape ..)
    | (obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact withTab_shape h)

theorem rowOfTerm_shape (s : Sym) (id : Nat) : (rowOfTerm s id).2.shape = s.shape := by
  unfold rowOfTerm
  cases s.tab.arr[id]? with
  | none => cases knownTermVal id s.known <;> rfl
  | some nd =>
    cases nd with
    | atom r =>
      dsimp only
      by_cases hw : isWord32Row s r = true
      · simp only [hw, ↓reduceIte]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]; cases knownTermVal id s.known <;> rfl
    | _ => dsimp only; cases knownTermVal id s.known <;> rfl

theorem valOfTerm_shape (s : Sym) (id : Nat) : (valOfTerm s id).2.shape = s.shape := by
  unfold valOfTerm; dsimp only; split <;> exact rowOfTerm_shape s id

theorem holdCallRow_shape (s : Sym) (c : SCall) (hi : Option Nat) : (holdCallRow s c hi).2.shape = s.shape := by
  unfold holdCallRow; cases knownValue s.spec c <;> rfl

theorem symLow_shape (s : Sym) (x : Row) (m : Int) : (symLow s x m).2.shape = s.shape := by
  unfold symLow; split; · rfl
  · split; · rfl
    · split; · rfl
      · split
        · rfl
        · exact symDivide_shape s _ _

theorem symQuot_shape (s : Sym) (x : Row) (m : Int) : (symQuot s x m).2.shape = s.shape := by
  unfold symQuot; split; · rfl
  · split
    · rfl
    · exact symDivide_shape s x m

theorem partOf_shape (s : Sym) (x : Row) (k n size : Nat) : (partOf s x k n size).2.shape = s.shape := by
  unfold partOf
  dsimp only
  split
  · exact symQuot_shape ..
  · exact (symLow_shape ..).trans (symQuot_shape ..)

theorem partOfWords_shape {s s' : Sym} {ids : List Nat} {k size : Nat} {r : Row} (h : partOfWords s ids k size = some (r, s')) : s'.shape = s.shape := by
  unfold partOfWords at h
  split at h
  · cases h
  · next id _ =>
    have h0 := valOfTerm_shape s id
    generalize valOfTerm s id = v at h h0
    obtain ⟨r0, s1⟩ := v
    dsimp only at h h0
    split at h
    · obtain ⟨id1, _, h⟩ := Option.map_eq_some_iff.mp h
      have h1 := valOfTerm_shape s1 id1
      injection h with _ h; subst h; exact h1.trans h0
    · split at h
      · injection h with h
        have := partOf_shape s1 r0 (k % 4) 4 size
        rw [h] at this; exact this.trans h0
      · cases h

theorem inArea_shape {ctx : Ctx} {s s' : Sym} {a : Area} {o : Row} {size : Nat} {items rest : Items}
    (h : inArea ctx s a o size items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold inArea at h
  vsplit at h
  · exact (refuse_ok h).elim
  · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with hp _; subst hp
    split <;> rfl

theorem extractField_shape {oc : Option Contract} {s s' : Sym} {x r : Row} {m : Int} {items rest : Items}
    (h : extractField oc s x m items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold extractField at h
  by_cases h0 : (m == 0) = true
  · simp only [h0, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : maskSpan m with
    | none => simp only [hm] at h; exact (refuse_ok h).elim
    | some kw =>
      rcases kw with ⟨k, w⟩
      simp only [hm] at h
      cases k with
      | zero =>
        by_cases ha : oc.any (fun c => isAligned c x (2 ^ w)) = true
        · simp only [ha, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s x _
      | succ k' =>
        by_cases h64 : (k' + 1 + w == 64) = true
        · simp only [h64, ↓reduceIte] at h
          by_cases ha : oc.any (fun c => isAligned c x (2 ^ (k' + 1))) = true
          · simp only [ha, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symQuot_shape s x _
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
          exact (symLow_shape _ _ _).trans (symQuot_shape s x _)

theorem symAndField_shape {oc : Option Contract} {s s' : Sym} {x r : Row} {m : Int} {items rest : Items}
    (h : symAndField oc s x m items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold symAndField at h
  obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
  exact (unionFacts_shape ..).trans (extractField_shape e1)

theorem symAndFields_shape {oc : Option Contract} {s s' : Sym} {x r : Row} {m : Nat} {items rest : Items}
    (h : symAndFields oc s x m items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold symAndFields at h; dsimp only at h
  by_cases hcond : 0 < m % 2 ^ maskEnd m ∧ m % 2 ^ maskEnd m < m
  · rw [if_pos hcond] at h
    have split_ : ∀ {q r : Row} {s1 : Sym}, ((symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int)).map (fun (q,r) => (q,r,s)) <|> s.cut x ((2^maskEnd m : Nat) : Int)) = some (q,r,s1) →
        s1.shape = s.shape := fun {q r s1} e => by
      cases cs : symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int) with
      | some pair => rw [cs] at e; injection e with e; injection e with _ e; injection e with _ e; rw [← e]
      | none => rw [cs] at e; obtain ⟨_, _, _, e⟩ := Sym.cut_same e; rw [e]; rfl
    generalize ((symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int)).map (fun (q,r) => (q,r,s)) <|> s.cut x ((2^maskEnd m : Nat) : Int)) = hs at h split_
    cases hs with
    | some qr =>
      obtain ⟨_, _, s0⟩ := qr
      have e0 := split_ rfl
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs2; subst hs2
      exact ((symAndFields_shape e2).trans (symAndField_shape e1)).trans e0
    | none =>
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs2; subst hs2
      exact (symAndFields_shape e2).trans (symAndField_shape e1)
  · rw [if_neg hcond] at h; exact symAndField_shape h
termination_by m
decreasing_by
  all_goals first | omega | exact Nat.div_lt_self (by omega) (Nat.lt_of_le_of_lt hcond.1 (Nat.mod_lt _ (Nat.two_pow_pos _)))

theorem withOverlap_shape {w : Int} {before : Nat} {x y : Row} {v v' : EV} {t s' : Sym} {items rest : Items}
    (h : withOverlap w before x y v t items = .ok ((v', s'), rest)) : s'.shape = t.shape := by
  unfold withOverlap at h
  split at h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · cases v with
    | equal _ _ | below _ _ => have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    | lin r =>
      cases hy : Lin.isConst y with
      | some m =>
        simp only [hy] at h; unfold maskOverlap at h; obtain ⟨⟨_, t1⟩, _, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        show t1.shape = t.shape; exact symAndFields_shape e1
      | none =>
        cases hx : Lin.isConst x with
        | some m =>
          simp only [hy, hx] at h; unfold maskOverlap at h; obtain ⟨⟨_, t1⟩, _, e1, h⟩ := V.bind_ok h
          have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
          show t1.shape = t.shape; exact symAndFields_shape e1
        | none =>
          simp only [hy, hx] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

theorem symOrKnown_shape {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symOrKnown s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symOrKnown at h; cases hko : knownBin .or x y s.known <;> simp only [hko] at h <;>
    (have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl)

theorem symOr_shape {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symOr s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symOr at h
  obtain ⟨⟨v1, t⟩, _, e1, h2⟩ := V.bind_ok h
  have ht : t.shape = s.shape := by
    unfold orValue at e1
    by_cases h1 : Lin.isConst y = some 0
    · simp only [h1, ↓reduceIte] at e1; have := V.pure_ok e1; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · simp only [h1, ↓reduceIte] at e1
      by_cases h2 : Lin.isConst x = some 0
      · simp only [h2, ↓reduceIte] at e1; have := V.pure_ok e1; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · simp only [h2, ↓reduceIte] at e1
        by_cases h3 : ((disjointOr s.facts s.known x y).isSome || (disjointOr s.facts s.known y x).isSome) = true
        · simp only [h3, ↓reduceIte] at e1; have := V.pure_ok e1; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at e1
          exact symOrKnown_shape e1
  exact (withOverlap_shape h2).trans ht

theorem symOrBitKnown_shape (s : Sym) (x y : Row) : (symOrBitKnown s x y).2.shape = s.shape := by
  unfold symOrBitKnown; repeat (first | rfl | split)

theorem symXorKnown_shape (s : Sym) (x y : Row) : (symXorKnown s x y).2.shape = s.shape := by
  unfold symXorKnown; repeat (first | rfl | split)

theorem symXor_shape {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symXor s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symXor at h
  exact (withOverlap_shape h).trans (symXorKnown_shape s x y)

theorem symMul64Known_shape (s : Sym) (x y : Row) : (symMul64Known s x y).2.shape = s.shape := by
  unfold symMul64Known
  cases constOf s.facts x <;> cases constOf s.facts y
  · cases knownBinEq .mul64 s.facts x y s.known <;> rfl
  · exact symLow_shape s _ _
  · exact symLow_shape s _ _
  · rfl

theorem symMul64_shape {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symMul64 s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symMul64 at h
  have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
  exact symMul64Known_shape s x y

theorem symAndBitKnown_shape (s : Sym) (x y : Row) : (symAndBitKnown s x y).2.shape = s.shape := by
  unfold symAndBitKnown; repeat (first | rfl | split)

theorem symAndVar_shape {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symAndVar s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symAndVar at h
  split at h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
    exact symAndBitKnown_shape s x y
  · split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · cases hka : knownBin .and x y s.known <;> simp only [hka] at h <;>
        (have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl)

theorem symAnd_shape {oc : Option Contract} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symAnd oc s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  have hconst : ∀ {s s' : Sym} {x : Row} {m : Int} {v : EV} {items rest : Items},
      symAndConst oc s x m items = .ok ((v, s'), rest) → s'.shape = s.shape := by
    intro s s' x m v items rest h1
    unfold symAndConst at h1; split at h1
    · exact (refuse_ok h1).elim
    · obtain ⟨⟨_, s1⟩, _, e1, h1⟩ := V.bind_ok h1
      have := V.pure_ok h1; injection this with hp _; injection hp with _ hs; subst hs; exact symAndFields_shape e1
  have hword : ∀ {x y : Row} {m : Int}, symAndWord oc s x y m items = .ok ((v, s'), rest) → s'.shape = s.shape := by
    intro x y m h
    unfold symAndWord at h
    cases hk : knownBin .and x y s.known <;> simp only [hk] at h
    rotate_left
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · obtain ⟨⟨a, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨b, s2⟩, _, e2, h⟩ := V.bind_ok h
      have e := (symAndVar_shape e2).trans (hconst e1)
      cases a <;> cases b <;> first
        | exact (refuse_ok h).elim
        | (have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact e)
  unfold symAnd at h
  cases hcx : constOf s.facts x <;> cases hcy : constOf s.facts y <;> simp only [hcx, hcy] at h
  · exact symAndVar_shape h
  · split at h
    · exact hword h
    · exact hconst h
  · split at h
    · exact hword h
    · exact hconst h
  · split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · exact hconst h

theorem symPrim_shape {f : String} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symPrim f s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symPrim at h
  by_cases h1 : (f == "add64" || f == "at") = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : inRangeFast s (Lin.add x y) = true
    · simp only [h2, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w, _, _, h⟩ := V.bind_ok h
      cases w with
      | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s _ _
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (f == "sub64") = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : inRangeFast s (Lin.sub x y) = true
      · simp only [h3, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨w, _, _, h⟩ := V.bind_ok h
        cases w with
        | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s _ _
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (f == "equal") = true
      · simp only [h3, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : (f == "below") = true
        · simp only [h4, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h5 : (f == "shl64") = true
          · simp only [h5, ↓reduceIte] at h
            cases hc : constOf s.facts y with
            | none => simp only [hc] at h; exact (refuse_ok h).elim
            | some k =>
              simp only [hc] at h; split at h
              · split at h
                · obtain ⟨kept, _, _, h⟩ := V.bind_ok h
                  cases kept with
                  | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s _ _
                · obtain ⟨kept, _, _, h⟩ := V.bind_ok h
                  cases kept with
                  | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s _ _
              · exact (refuse_ok h).elim
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h6 : (f == "shr64") = true
            · simp only [h6, ↓reduceIte] at h
              cases hc : constOf s.facts y with
              | none => simp only [hc] at h; exact (refuse_ok h).elim
              | some k =>
                simp only [hc] at h; split at h
                · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symQuot_shape s _ _
                · exact (refuse_ok h).elim
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h7 : (f == "and64") = true
              · simp only [h7, ↓reduceIte] at h; exact symAnd_shape h
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h8 : (f == "sub8") = true
                · simp only [h8, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
                  exact (symLow_shape _ _ _).trans (symLow_shape s _ _)
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h9 : (f == "setlow8") = true
                  · simp only [h9, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
                    exact (symLow_shape _ _ _).trans (symQuot_shape s _ _)
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
                    exact (refuse_ok h).elim

theorem symRor64_shape (s : Sym) (x : Row) (k : Nat) : (symRor64 s x k).2.shape = s.shape := by
  unfold symRor64
  split
  · rfl
  · exact symDivide_shape s x (2 ^ k)

theorem symRor64By_shape {s s' : Sym} {x y r : Row} {lim : Int} {items rest : Items}
    (h : symRor64By s x y lim items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold symRor64By at h
  cases hk : constOf s.facts y with
  | none => simp only [hk] at h; exact (refuse_ok h).elim
  | some k =>
    simp only [hk] at h
    split at h
    · have := V.pure_ok h; injection this with hp _
      have hs : s' = (symRor64 s x k.toNat).2 := congrArg Prod.snd hp; subst hs
      exact symRor64_shape s x k.toNat
    · exact (refuse_ok h).elim

theorem symPrim2_shape {f : String} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symPrim2 f s x y items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symPrim2 at h
  split at h
  · cases hk : constOf s.facts y with
    | none => simp only [hk] at h; exact (refuse_ok h).elim
    | some k =>
      simp only [hk] at h
      split at h
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · exact (refuse_ok h).elim
  · split at h
    · obtain ⟨⟨r, s1⟩, _, hr, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
      exact symRor64By_shape hr
    · exact symPrim_shape h

theorem symPrim1_shape {f : String} {s s' : Sym} {x : Row} {v : EV} {items rest : Items}
    (h : symPrim1 f s x items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symPrim1 at h
  split at h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s x _
  · split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_shape s x _
    · exact (refuse_ok h).elim

theorem symOn16_shape {ctx : Ctx} {s s' : Sym} {x : Row} {v : EV} {items rest : Items}
    (h : symOn16 ctx s x items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symOn16 at h
  cases hc : Lin.isConst (Lin.sub x (Lin.var RSP)) with
  | none => simp only [hc] at h; exact (refuse_ok h).elim
  | some c =>
    simp only [hc] at h; split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · exact (refuse_ok h).elim

/-! ## A row held for the use of a definition -/

/-- The row held for a use of a definition is its value, where that is a number below what is said. -/
theorem holdCallRow_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {c : SCall} (hc : c.bounded s.nvars) (hv : c.valid ctx s0 ρ) {hi : Option Nat} {n : Nat} (val : CallValue ctx s0 ρ c (.int n)) (lt : ∀ b, hi = some b → n < b) :
    Got ctx s0 ρ s st n (holdCallRow s c hi) := by
  unfold holdCallRow
  cases hk : knownValue s.spec c with
  | some r =>
    dsimp only
    have m := knownValue_mem hk
    have e : ev ρ r = n := by have := CallValue.unique (H.spec _ m).2 val; injection this
    have b := (wf.spec _ m).2
    refine ⟨ρ, carried_addFacts (Carried.here H wf) (fun f hf => ?_) (fun f hf => ?_), b, e⟩ <;> split at hf
    · rename_i k
      have := lt _ rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [holds_iff, e]; omega
      · rw [List.mem_singleton.mp hf, holds_iff, ev_sub, ev_const, e]; omega
    · cases hf
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact b
      · rw [List.mem_singleton.mp hf]; exact bounded_sub (bounded_const _ _) b
    · cases hf
  | none =>
    dsimp only
    have ag := extend_agree ρ s.nvars n
    have new : ev (extend ρ s.nvars n) (Lin.var s.nvars) = n := by rw [ev_var]; exact extend_new ρ s.nvars n
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have b : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have H' := H.agree wf ag
    have rows : ∀ f ∈ holdBds s.nvars hi, f.holds (extend ρ s.nvars n) ∧ bounded (s.nvars + 1) f := fun f hf => by
      unfold holdBds at hf
      split at hf
      · have := lt _ rfl
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨by rw [holds_iff, new]; omega, b⟩
        · rw [List.mem_singleton.mp hf]; exact ⟨by rw [holds_iff, ev_sub, ev_const, new]; omega, bounded_sub (bounded_const _ _) b⟩
      · rw [List.mem_singleton.mp hf]; exact ⟨by rw [holds_iff, new]; omega, b⟩
    refine ⟨extend ρ s.nvars n, ⟨ag, le, ?_, ?_, Ext.refl _⟩, b, new⟩
    · exact { H' with
        facts := fun f hf => (Facts.mem_append.mp hf).elim (fun h => (rows f h).1) (H'.facts f)
        spec := fun f hf => (List.mem_cons.mp hf).elim (fun e => by subst e; exact ⟨(SCall.valid_agree hc ag).mp hv, by rw [new]; exact (CallValue_agree hc ag _).mp val⟩) (H'.spec f) }
    · exact {
        regs := Nat.le_trans wf.regs le
        reg := fun r hr => bounded_mono le (wf.reg r hr)
        zf := Flag.bounded_mono le wf.zf
        cf := Flag.bounded_mono le wf.cf
        facts := fun f hf => (Facts.mem_append.mp hf).elim (fun h => (rows f h).2) fun h => bounded_mono le (wf.facts f h)
        spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩
        spec := fun f hf => (List.mem_cons.mp hf).elim (fun e => by subst e; exact ⟨SCall.bounded_mono le hc, b⟩) fun h => SFact.bounded_mono le (wf.spec f h)
        words := wf.words.mono rfl rfl le
        known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m)
        choices := fun x m => (wf.choices x m).mono le
        pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _) }

end Ode
