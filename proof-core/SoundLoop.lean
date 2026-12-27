import SoundCallW
/-!
# Why the verifier's yes is right, 7c: a place of a loop, and the vector registers there

A loop is cut at a place the proof names. Here: what a place says of a state of the machine there
(`AtPlace`): of the registers it names, and of the vector registers lane by lane (`LaneSays`). Then the
verifier's work on first coming to a place (`generalize`) and on coming there again (`arrive`): of the state
it came in, the place says what it says; and of every state of which the place says so, what the general
state holds is so. The words of the vector registers are, in the general state, unknowns of their own:
each is given the word the machine's register holds, and the definition the place names is then known to
give those words.
-/
namespace Ode
open Arithmetic

/-! ## What a place says of the machine -/

private theorem frameLookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {k : α} {v : β},
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: more, k, v, h => by
    simp only [List.lookup] at h
    cases hc : (k == a) with
    | true =>
      simp only [hc, Option.some.injEq] at h
      subst h; rw [beq_iff_eq.mp hc]; exact List.mem_cons_self ..
    | false =>
      simp only [hc] at h
      exact List.mem_cons_of_mem _ (frameLookup_mem h)

/-- The names of a place as values, in a state of the machine there: a name the place gives is what its
register or stack slot holds; the contract's names are what they were at entry. -/
def placeVals (ctx : Ctx) (pl : Place) (s0 st : State) : List (String × Val) :=
  pl.names.map (fun nr => (nr.1, Val.int (st.reg nr.2))) ++
  pl.frameVars.map (fun no => (no.1, Val.int (load st.mem ((s0.reg RSP : Int) + no.2).toNat 8))) ++
  ctx.contract.env s0

theorem wholeAt_mem {facts : List Row} {a : Area} {lo hi : Row} {mem : List Piece} {p : Piece} (h : wholeAt facts a lo hi mem = some p) : p ∈ mem := by
  unfold wholeAt at h
  split at h
  · next t ht => exact ((stretches_from (P := fun _ => True) mem trivial trivial (fun _ _ => ⟨trivial, trivial⟩) t (ht ▸ List.mem_singleton.mpr rfl)).2.2 p h).1
  · cases h

/-- The number that stands in eight bytes of the frame. -/
theorem cellAt_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {o : Int} {v : Row}
    (h : cellAt s o = some v) : -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧ (load st.mem ((s0.reg RSP : Int) + o).toNat 8 : Int) = ev ρ v := by
  unfold cellAt at h
  split at h
  · next q hw =>
    split at h
    · next hc =>
      have elo := ev_isConst (ρ := ρ) (beq_iff_eq.mp (Bool.and_eq_true .. ▸ hc).1)
      have here : ∀ x : Int, o ≤ x → x < o + 8 → newest ρ .frame x s.mem = some q := fun x h1 h2 =>
        wholeAt_sound hw H.facts x (by rw [ev_const]; exact h1) (by rw [ev_const]; exact h2)
      have mv := Piece.num?_mem h
      have q0 := newest_mem (here o (by omega) (by omega))
      have so : ∀ x : Int, o ≤ x → x < o + 8 → q.so ctx s0 ρ s.terms st.mem x := fun x h1 h2 => H.pieces.so .frame x q (here x h1 h2)
      have ins : ∀ x : Int, o ≤ x → x < o + 8 → Area.frame.inside ctx s0 x := fun x h1 h2 => q0.2.1 ▸ (so x h1 h2).inside (Or.inl (List.ne_nil_of_mem mv))
      obtain ⟨g0, g1⟩ := H.pieces.good q q0.1 _ mv
      have i0 := ins o (by omega) (by omega); have i7 := ins (o + 7) (by omega) (by omega)
      have e8 : (256 : Nat) ^ 8 = M64 := by decide
      have bytes := load_of_bytesLE 8 (Area.frame.addr ctx s0 o) (ev ρ v).toNat st.mem (by rw [e8]; omega) fun b hb => by
        have := (so (o + b) (by omega) (by omega)).says _ mv
        rw [q0.2.1, E.addr_add i0] at this
        simp only [Says.so] at this
        rw [this, elo, show (o + (b : Int) - o).toNat = b by omega]
      refine ⟨i0.1, by have := i7.2; omega, ?_⟩
      show (load st.mem (Area.frame.addr ctx s0 o) 8 : Int) = ev ρ v
      rw [bytes]; exact Int.toNat_of_nonneg g0
    · cases h
  · cases h

theorem cellAt_bounded {ctx : Ctx} {s : Sym} (wf : WF ctx s) {o : Int} {v : Row} (h : cellAt s o = some v) : bounded s.nvars v := by
  unfold cellAt at h
  split at h
  · next q hw =>
    split at h
    · exact (wf.pieces q (wholeAt_mem hw)).says _ (Piece.num?_mem h)
    · cases h
  · cases h

theorem semEnv_placeEnv {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (pl : Place) (H : Holds ctx s0 ρ s st)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) (hfr : frameVarsPresent pl.frameVars s = true) :
    semEnv ctx s0 ρ (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
  have h2 := semEnv_symEnv ctx s0 ρ H.entry
  unfold semEnv at h2 ⊢
  unfold placeEnv placeVals localEnv
  rw [List.map_append, List.map_append, List.map_map, List.map_map, h2]
  congr 1
  congr 1
  · apply List.map_congr_left
    intro ⟨n, r⟩ m
    simp only [Function.comp, semv]
    rw [H.reg r (hn (n, r) m)]
  · apply List.map_congr_left
    intro ⟨n, o⟩ m
    simp only [Function.comp, semv]
    have hsome : (cellAt s o).isSome = true := List.all_eq_true.mp hfr (n, o) m
    cases hl : cellAt s o with
    | none => simp [hl] at hsome
    | some v => simp only [Option.getD_some]; rw [(cellAt_sound E H hl).2.2]

theorem placeEnv_bounded {ctx : Ctx} (pl : Place) {s : Sym} (wf : WF ctx s)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) (hfr : frameVarsPresent pl.frameVars s = true) :
    EnvB s.nvars (placeEnv ctx pl s) := by
  intro nv m
  unfold placeEnv localEnv at m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨⟨n, r⟩, hm, rfl⟩ := List.mem_map.mp m
      exact wf.reg r (hn (n, r) hm)
    · obtain ⟨⟨n, o⟩, hm, rfl⟩ := List.mem_map.mp m
      have hsome : (cellAt s o).isSome = true := List.all_eq_true.mp hfr (n, o) hm
      cases hl : cellAt s o with
      | none => simp [hl] at hsome
      | some v =>
        show SVal.bounded s.nvars (SVal.lin ((cellAt s o).getD (Lin.const 0)))
        rw [hl]; exact cellAt_bounded wf hl
  · exact (symEnv_bounded ctx.contract).mono wf.regs nv m

theorem placeEnv_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (pl : Place) (s : Sym) :
    EnvV ctx s0 ρ (placeEnv ctx pl s) := by
  intro nv m
  unfold placeEnv localEnv at m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp m; trivial
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp m; trivial
  · exact symEnv_valid ctx s0 ρ nv m

/-! ## A place, and the general state -/

/-- What a place says a loop has written, of a state of the machine there: the array is one given to write or lies in the frame; the definition is a
list made thing by thing, of no more things than there is room for; and each thing of the list from `lo` to before `hi` stands at its place. -/
def WroteSays (ctx : Ctx) (pl : Place) (s0 st : State) (c : Wrote) : Prop :=
  ∃ (a : Area) (o : Int) (n : Nat) (k l : Int) (names : List (String × Val)) (x : String) (b : SExpr) (count eb : Nat),
    c.place ctx = some (a, o, n) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int k) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int l) ∧ 0 ≤ k ∧ l ≤ (count : Int) ∧
    IsList ctx (.numbers 1) (placeVals ctx pl s0 st) (.call c.f c.args) names (x, b, count, eb) ∧ count * eb ≤ n ∧
    ∀ j : Nat, k ≤ j → (j : Int) < l →
      Value ctx.defs ((x, .int (j : Int)) :: names) b (.int (load st.mem (a.addr ctx s0 (o + (eb * j : Nat))) eb))

/-- `y` is the address of a byte that the place says a loop has written. -/
def Wrote.byte (ctx : Ctx) (pl : Place) (s0 st : State) (c : Wrote) (y : Nat) : Prop :=
  ∃ (a : Area) (o : Int) (n : Nat) (k l : Int) (names : List (String × Val)) (x : String) (b : SExpr) (count eb j r : Nat),
    c.place ctx = some (a, o, n) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int k) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int l) ∧
    IsList ctx (.numbers 1) (placeVals ctx pl s0 st) (.call c.f c.args) names (x, b, count, eb) ∧
    r < eb ∧ k ≤ j ∧ (j : Int) < l ∧ y = a.addr ctx s0 (o + (eb * j + r : Nat))

/-- Where the place says that these bytes may show in the trace, none of them has a mark. -/
def WroteQuiet (ctx : Ctx) (pl : Place) (s0 st : State) (c : Wrote) : Prop := c.quiet = true → ∀ y, c.byte ctx pl s0 st y → st.marks.mem y = false

/-- Every `quiet` `mut` clause at place `pl` has all bytes of that run clear in concrete memory marks `m`. -/
def PlaceMutMarksOk (ctx : Ctx) (pl : Place) (s0 : State) (m : Nat → Bool) : Prop :=
  ∀ nm e q, (nm, e, q) ∈ pl.muts → q = true →
    ∀ (w : Nat) r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (nm, r, n) →
      ∀ k, k < n → m (s0.reg r + k) = false

/-- What the clauses of a place say of the marks is so. -/
def PlaceClean (ctx : Ctx) (pl : Place) (s0 st : State) : Prop := PlaceMutMarksOk ctx pl s0 st.marks.mem ∧ ∀ c ∈ pl.wrote, WroteQuiet ctx pl s0 st c

/-- The marks at a place: as its clauses say, and of memory as it was in `first`. -/
def PlaceMarksOk (ctx : Ctx) (pl : Place) (s0 : State) (first : Sym) (ρ : Nat → Int) (st : State) : Prop :=
  PlaceClean ctx pl s0 st ∧ MemMarksOk ctx s0 ρ first.mem st.marks.mem

/-- From where such an array begins, as many bytes as there may be lie in its area. -/
theorem Wrote.place_inside {ctx : Ctx} {c : Wrote} {a : Area} {o : Int} {n : Nat} (h : c.place ctx = some (a, o, n)) (s0 : State) {x : Int} (h1 : o ≤ x) (h2 : x < o + n) :
    a.inside ctx s0 x := by
  unfold Wrote.place at h
  split at h
  · next run _ =>
    cases hf : findOutNamed run ctx.contract.outs 0 with
    | none => rw [hf] at h; cases h
    | some wn =>
      obtain ⟨w, k⟩ := wn
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨r, _, hw⟩ := findOutNamed_spec hf
      simp only [Nat.sub_zero] at hw
      exact ⟨run, r, _, hw, h1, by omega⟩
  · split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := Contract.stack_le_stackAt ctx.contract s0
      exact ⟨by omega, by omega⟩
    · cases h

theorem Wrote.said_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {c : Wrote} {at_ : Area × Int × Nat} {L M : Row} {l : Each} {by_ : Option (String × List SVal)} {s3 : Sym} {items rest : Items}
    (h : c.said ctx pl s items = .ok ((at_, L, M, l, by_, s3), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ3, Carried ctx s0 ρ s ρ3 s3 st ∧ c.place ctx = some at_ ∧ bounded s3.nvars L ∧ bounded s3.nvars M ∧
      Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int (ev ρ3 L)) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int (ev ρ3 M)) ∧
      IsList ctx (.numbers 1) (placeVals ctx pl s0 st) (.call c.f c.args) (semEnv ctx s0 ρ3 l.env) (l.x, l.b, l.n, l.eb) ∧
      l.Ok ctx s0 ρ3 s3.nvars by_ := by
  unfold Wrote.said at h
  split at h
  next => exact (refuse_ok h).elim
  next hfr =>
  have hfr : frameVarsPresent pl.frameVars s = true := by simpa using hfr
  cases hfo : c.place ctx with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some at0 =>
    simp only [hfo] at h
    have envb : EnvB s.nvars (placeEnv ctx pl s) := placeEnv_bounded pl wf hn hfr
    have env0 := semEnv_placeEnv E pl H hn hfr
    -- a number of the clause, worked out in a later state
    have number : ∀ {e : SExpr} {t t1 t2 : Sym} {r : SRes} {N : Row} {i1 i2 i3 i4 : Items} {ρt : Nat → Int}, Carried ctx s0 ρ s ρt t st →
        seval ctx (placeEnv ctx pl s) t e i1 = .ok ((r, t1), i2) → numberV ctx (opener ctx DEEP) t1 r i3 = .ok ((N, t2), i4) →
        ∃ ρ', Carried ctx s0 ρ s ρ' t2 st ∧ Agree t.nvars ρt ρ' ∧ t.nvars ≤ t2.nvars ∧ bounded t2.nvars N ∧ Value ctx.defs (placeVals ctx pl s0 st) e (.int (ev ρ' N)) := fun {e t t1 t2 r N i1 i2 i3 i4 ρt} ct e1 e2 => by
      obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E _ e e1 ct.holds ct.wf (envb.mono ct.mono) (placeEnv_valid pl s)
      obtain ⟨ρ2, c2, v, b⟩ := numberV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
      exact ⟨ρ2, ct.then (c1.then c2), (c1.then c2).agree, (c1.then c2).mono, b, by rw [← env0, semEnv_agree envb (ct.then c1).agree]; exact v⟩
    obtain ⟨⟨rlo, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨L0, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨rhi, s4⟩, _, e3, h⟩ := V.bind_ok h
    obtain ⟨⟨M0, s5⟩, _, e4, h⟩ := V.bind_ok h
    obtain ⟨⟨l0, by0, s6⟩, _, e5, h⟩ := V.bind_ok h
    obtain ⟨ρ2, c2, _, _, bL, vlo⟩ := number (Carried.here H wf) e1 e2
    obtain ⟨ρ5, c5, a5, le5, bM, vhi⟩ := number c2 e3 e4
    obtain ⟨ρ3, c3, is, more⟩ := eachOf_sound E LIST e5 (.inl rfl) c5.holds c5.wf (envb.mono c5.mono) (placeEnv_valid pl s)
    have c13 := c5.then c3
    have hp := V.pure_ok h
    injection hp with hp _
    injection hp with hat hp; injection hp with hL hp; injection hp with hM hp
    injection hp with hl hp; injection hp with hby hs3
    subst hat hL hM hl hby hs3
    refine ⟨ρ3, c13, rfl, bounded_mono (Nat.le_trans le5 c3.mono) bL, bounded_mono c3.mono bM, ?_, ?_, ?_, more⟩
    · rw [← ev_agree bL (Agree.trans le5 a5 c3.agree)]; exact vlo
    · rw [← ev_agree bM c3.agree]; exact vhi
    · rw [← env0, semEnv_agree envb c13.agree]; exact is

/-- The bytes from where to where the place says that a list stands are those of its things from `lo` to before `hi`. -/
theorem saidRange_spec {ρ : Nat → Int} {n : Nat} {o : Int} {lo hi : Row} {count eb : Nat} (bl : bounded n lo) (bh : bounded n hi)
    (h0 : 0 ≤ ev ρ lo) (h1 : ev ρ hi ≤ (count : Int)) :
    bounded n (saidRange o eb lo hi).1 ∧ bounded n (saidRange o eb lo hi).2 ∧ o ≤ ev ρ (saidRange o eb lo hi).1 ∧
    ev ρ (saidRange o eb lo hi).2 ≤ o + (count * eb : Nat) ∧
    ∀ j r : Nat, r < eb → (ev ρ (saidRange o eb lo hi).1 ≤ o + (eb * j + r : Nat) ∧ o + ((eb * j + r : Nat) : Int) < ev ρ (saidRange o eb lo hi).2 ↔
      ev ρ lo ≤ j ∧ (j : Int) < ev ρ hi) := by
  have mul : ∀ {x y : Int}, x ≤ y → (eb : Int) * x ≤ eb * y := fun h => Int.mul_le_mul_of_nonneg_left h (by omega)
  have next : ∀ j : Nat, (eb : Int) * ((j : Int) + 1) = eb * j + eb := fun j => by rw [Int.mul_add, Int.mul_one]
  have nat : ∀ j r : Nat, ((eb * j + r : Nat) : Int) = (eb : Int) * j + r := fun j r => by rw [Int.natCast_add, Int.natCast_mul]
  have all : ((count * eb : Nat) : Int) = (eb : Int) * count := by rw [Int.natCast_mul, Int.mul_comm]
  have g0 := mul h0; rw [Int.mul_zero] at g0
  have g1 := mul h1
  simp only [saidRange, ev_const, ev_add, ev_scale]
  refine ⟨bounded_add (bounded_const _ _) (bounded_scale _ bl), bounded_add (bounded_const _ _) (bounded_scale _ bh), by omega, by rw [all]; omega,
    fun j r hr => ⟨fun ⟨h1, h2⟩ => ⟨Int.not_lt.mp fun lt => ?_, Int.not_le.mp fun le => ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩⟩
  · have := mul (show (j : Int) + 1 ≤ ev ρ lo by omega); rw [next] at this; rw [nat] at h1; omega
  · have := mul le; rw [nat] at h2; omega
  · have := mul h1; rw [nat]; omega
  · have := mul (show (j : Int) + 1 ≤ ev ρ hi by omega); rw [next] at this; rw [nat]; omega

/-- Steps that leave the mutable runs as they are leave them so one after another. -/
theorem fold_shape {α : Type} {f : Sym → α → V Sym} (each : ∀ {s s' : Sym} {a : α} {items rest : Items}, f s a items = .ok (s', rest) → s'.shape = s.shape) :
    ∀ (l : List α) {s s' : Sym} {items rest : Items}, fold f s l items = .ok (s', rest) → s'.shape = s.shape
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    exact (fold_shape each more h).trans (each e1)

private theorem valueOf_shape {ctx : Ctx} {msg : String} {of : Things} {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {l : Each} {items rest : Items}
    (h : valueOf ctx msg of env s e items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  unfold valueOf at h
  obtain ⟨⟨res, s1⟩, _, e1, h⟩ := V.bind_ok h
  refine Eq.trans ?_ (seval_shape e1)
  cases res with
  | val v =>
    dsimp only at h
    cases hi : itself ctx of v with
    | none => simp only [hi] at h; exact (refuse_ok h).elim
    | some _ => simp only [hi] at h; cases V.pure_ok h; rfl
  | _ => exact (refuse_ok h).elim

private theorem eachOf_shape {ctx : Ctx} {msg : String} :
    ∀ (fuel : Nat) {of : Things} {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items},
    eachOf ctx msg fuel of env s e items = .ok ((l, by_, s'), rest) → s'.shape = s.shape := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; exact (refuse_ok h).elim
  | succ fuel ih =>
    intro of env s s' e l by_ items rest h
    unfold eachOf at h
    have last : (match e with | .letx .. | .ifx .. | .call .. => False | _ => True) → s'.shape = s.shape := fun no => by
      have h : (match of.made e with
          | some (x, b, n, eb) => pure (⟨env, x, b, n, eb⟩, none, s)
          | none => do
            let (l, s) ← valueOf ctx msg of env s e
            pure (l, none, s) : V (Each × Option (String × List SVal) × Sym)) items = .ok ((l, by_, s'), rest) := by
        cases e <;> first | exact no.elim | exact h
      cases hm : of.made e with
      | some _ => simp only [hm] at h; cases V.pure_ok h; rfl
      | none => simp only [hm] at h; obtain ⟨⟨_, _⟩, _, h1, h⟩ := V.bind_ok h; cases V.pure_ok h; exact valueOf_shape h1
    cases e with
    | letx x e1 rest1 =>
      dsimp only at h
      obtain ⟨⟨v, s1⟩, _, e1', h⟩ := V.bind_ok h
      refine Eq.trans ?_ (seval_shape e1')
      have go : ∀ {i r}, (do let (v, s) ← argumentV ctx (opener ctx DEEP) s1 v; eachOf ctx msg fuel of ((x, v) :: env) s rest1 : V (Each × Option (String × List SVal) × Sym)) i = .ok ((l, by_, s'), r) → s'.shape = s1.shape := fun h => by
        obtain ⟨⟨_, _⟩, _, e2, h⟩ := V.bind_ok h; exact (ih h).trans (argumentV_shape (opener_shape DEEP) e2)
      cases v with
      | val w => cases w with
        | bool _ => exact (refuse_ok h).elim
        | _ => exact go h
      | _ => exact go h
    | ifx c a b =>
      dsimp only at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      dsimp only at h
      split at h
      · exact (ih h).trans (seval_shape e1)
      · exact (refuse_ok h).elim
    | call f args =>
      dsimp only at h
      split at h
      · cases hg : of.given f args with
        | none => simp only [hg] at h; exact (refuse_ok h).elim
        | some given =>
          simp only [hg] at h
          obtain ⟨⟨_, _, s1⟩, _, h1, h⟩ := V.bind_ok h
          dsimp only at h
          split at h
          · cases V.pure_ok h; exact ih h1
          · exact (refuse_ok h).elim
      · cases hd : findDef ctx.defs f with
        | none => simp only [hd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hd] at h
          obtain ⟨⟨av, s1⟩, _, e1, h⟩ := V.bind_ok h
          refine Eq.trans ?_ (seval_shape e1)
          cases av with
          | list _ =>
            dsimp only at h
            split at h
            · exact (refuse_ok h).elim
            · obtain ⟨⟨_, _, s2⟩, _, h2, h⟩ := V.bind_ok h
              cases V.pure_ok h; exact ih h2
          | _ => exact (refuse_ok h).elim
    | _ => exact last trivial

private theorem Wrote.said_shape {ctx : Ctx} {pl : Place} {s s3 : Sym} {c : Wrote} {at_ : Area × Int × Nat} {L M : Row} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items}
    (h : c.said ctx pl s items = .ok ((at_, L, M, l, by_, s3), rest)) : s3.shape = s.shape := by
  unfold Wrote.said at h
  split at h
  · exact (refuse_ok h).elim
  · cases hfo : c.place ctx with
    | none => simp only [hfo] at h; exact (refuse_ok h).elim
    | some _ =>
      simp only [hfo] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s4⟩, _, e3, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s5⟩, _, e4, h⟩ := V.bind_ok h
      obtain ⟨⟨_, _, s6⟩, _, e5, h⟩ := V.bind_ok h
      cases V.pure_ok h
      exact (eachOf_shape LIST e5).trans ((numberVWith_shape (opener_shape DEEP) e4).trans ((seval_shape e3).trans ((numberVWith_shape (opener_shape DEEP) e2).trans (seval_shape e1))))

/-- To show what is owed of a list writes nothing. -/
theorem Listed.show1_shape {ctx : Ctx} {m : Listed} {s s' : Sym} {o : Owed} {owed : List Owed} {items rest : Items}
    (h : m.show1 ctx s o items = .ok ((owed, s'), rest)) : s'.shape = s.shape := by
  have here : ∀ {l : List Owed} {t : Sym} {it : Items}, (pure (l, t) : V (List Owed × Sym)) it = .ok ((owed, s'), rest) → t.shape = s.shape → s'.shape = s.shape := fun h e => by
    have := V.pure_ok h; injection this with h1 _; injection h1 with _ h1; rw [h1]; exact e
  cases o with
  | element j =>
    simp only [Listed.show1] at h
    obtain ⟨⟨n, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨res, s2⟩, _, h2, h⟩ := V.bind_ok h
    have e := (seval_shape h2).trans (loadIn_shape _ h1)
    cases res with
    | tail c hi =>
      dsimp only at h
      vsplit at h
      · exact here h e
      · obtain ⟨⟨v, s3⟩, _, h3, h⟩ := V.bind_ok h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact here h ((numberVWith_shape (opener_shape DEEP) h3).trans e)
    | val v =>
      cases v with
      | lin v => dsimp only at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h e
      | _ => exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim
  | alike l j => simp only [Listed.show1] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl
  | fact within goal =>
    cases within with
    | some within => simp only [Listed.show1] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl
    | none => simp only [Listed.show1] at h; obtain ⟨s1, _, h1, h⟩ := V.bind_ok h; exact here h (specGoal_shape SPEC_FUEL h1)
  | part lo hi =>
    simp only [Listed.show1] at h
    vsplit at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl

theorem showsIn_shape {ctx : Ctx} {m : Listed} : ∀ (fuel : Nat) {owed : List Owed} {s s' : Sym} {items rest : Items},
    showsIn ctx m fuel owed s items = .ok (s', rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, h => by
    simp only [showsIn] at h
    split at h
    · cases V.pure_ok h; rfl
    · exact (refuse_ok h).elim
  | fuel + 1, owed, _, _, _, _, h => by
    simp only [showsIn] at h
    exact fold_shape (fun h => by
      obtain ⟨⟨_, _⟩, _, h1, h⟩ := V.bind_ok h
      exact (showsIn_shape fuel h).trans (Listed.show1_shape h1)) owed h

/-- What is to be shown of what a place says a loop has written, taken apart. -/
theorem wroteStart_spec {ctx : Ctx} {pl : Place} {s s1 : Sym} {c : Wrote} {m : Listed} {owed : List Owed} {items rest : Items} (h : wroteStart ctx pl s c items = .ok (((m, owed), s1), rest)) :
    ∃ n L M by_ r1 r2 r3 lo z, owed = [.part lo z] ∧ (c.quiet = true → quietAt s1.facts m.a lo z s1.mem = true) ∧ c.said ctx pl s items = .ok (((m.a, m.o, n), L, M, m.list, by_, s1), r1) ∧
      m.list.n * m.list.eb ≤ n ∧
      entail s1.facts L r1 = .ok ((), r2) ∧ entail s1.facts (Lin.sub (Lin.const (m.list.n : Nat)) M) r2 = .ok ((), r3) ∧ (lo, z) = saidRange m.o m.list.eb L M := by
  unfold wroteStart at h
  obtain ⟨⟨⟨a, o, n⟩, L, M, l, by_, s2⟩, r1, eh, h⟩ := V.bind_ok h
  dsimp only at h
  split at h
  next => exact (refuse_ok h).elim
  next hn =>
  obtain ⟨_, r2, g1, h⟩ := V.bind_ok h
  obtain ⟨_, r3, g2, h⟩ := V.bind_ok h
  split at h
  next => exact (refuse_ok h).elim
  next hq =>
  have := V.pure_ok h; injection this with h _; injection h with h h3; injection h with h1 h2; subst h1 h2 h3
  exact ⟨n, L, M, by_, r1, r2, r3, _, _, rfl, fun q => by simpa [q] using hq, eh, by dsimp only; omega, g1, g2, rfl⟩

theorem wroteShown_shape {ctx : Ctx} {pl : Place} {s s' : Sym} {c : Wrote} {items rest : Items} (h : wroteShown ctx pl s c items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold wroteShown at h
  obtain ⟨⟨⟨m, owed⟩, s1⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eh, _⟩ := wroteStart_spec h1
  exact (showsIn_shape _ h).trans (Wrote.said_shape eh)

/-- What a place says a loop has written, where it is shown, is so, and what it says of the marks is so where that is so of what is known. -/
theorem wroteShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {c : Wrote} {s' : Sym} {items rest : Items} (h : wroteShown ctx pl s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ WroteSays ctx pl s0 st c ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → WroteQuiet ctx pl s0 st c) := by
  unfold wroteShown at h
  obtain ⟨⟨⟨⟨a, o, l, uses⟩, owed⟩, s3⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨n, L, M, by_, r1, r2, r3, lo, z, rfl, hq, eh, fits, g1, g2, ends⟩ := wroteStart_spec h1
  dsimp only at h hq eh fits g1 g2 ends
  obtain ⟨ρ3, c13, hpl, bL, bM, vlo3, vhi3, is, said⟩ := Wrote.said_sound E pl hn eh H wf
  have be := said.bounded
  have g1 : 0 ≤ ev ρ3 L := entail_sound g1 ρ3 c13.holds.facts
  have g2 := entail_sound g2 ρ3 c13.holds.facts
  rw [ev_sub, ev_const] at g2
  obtain ⟨ba, bz, _, top, range⟩ := saidRange_spec (o := o) (eb := l.eb) bL bM g1 (by omega : ev ρ3 M ≤ (l.n : Int))
  rw [← ends] at ba bz top range
  dsimp only at ba bz top range
  have ok : Listed.Ok ctx s0 ρ3 s3.nvars ⟨a, o, l, uses⟩ := ⟨said.width, be, said.valid⟩
  obtain ⟨ρ4, c4, g⟩ := showsIn_sound E _ h c13.holds c13.wf ok fun o mo => by rw [List.mem_singleton.mp mo]; exact ⟨ba, bz, top⟩
  have part := g _ (List.mem_singleton.mpr rfl)
  refine ⟨ρ4, c13.then c4, ⟨a, o, n, ev ρ3 L, ev ρ3 M, semEnv ctx s0 ρ3 l.env, l.x, l.b, l.n, l.eb, hpl, vlo3, vhi3, g1, by omega, is, fits, fun j k1 k2 => ?_⟩,
    fun Mm q y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := (range j 0 (by have := said.width; omega)).mpr ⟨k1, k2⟩
    rw [Nat.add_zero] at h1 h2
    rw [ev_agree ba c4.agree] at h1; rw [ev_agree bz c4.agree] at h2
    obtain ⟨v, he, hl⟩ := part j h1 h2
    dsimp only at he hl
    unfold Each.elem at he
    rw [hl, semEnv_agree be c4.agree]; exact he
  · obtain ⟨a', o', n', k', l', names', x', b', hi', eb', j, r, hpl', hk, hl, is', hr, on1, on2, rfl⟩ := hy
    rw [hpl] at hpl'; cases hpl'
    have ek : k' = ev ρ3 L := by have := Value.unique hk vlo3; injection this
    have el : l' = ev ρ3 M := by have := Value.unique hl vhi3; injection this
    obtain ⟨_, ep⟩ := IsList.unique is' is
    simp only [Prod.mk.injEq] at ep
    obtain ⟨_, _, _, rfl⟩ := ep
    subst ek el
    obtain ⟨h1, h2⟩ := (range j r hr).mpr ⟨on1, on2⟩
    obtain ⟨p', new, pq⟩ := quietAt_sound (hq q) c13.holds.facts _ h1 h2
    exact (Mm.carry (Wrote.said_shape eh) wf c13.agree) _ _ p' new pq

theorem wroteShown_all {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    ∀ (cs : List Wrote) {s s' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (wroteShown ctx pl) s cs items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ c ∈ cs, WroteSays ctx pl s0 st c) ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ∀ c ∈ cs, WroteQuiet ctx pl s0 st c)
  | [], _, _, _, _, ρ, h, H, wf => by
    simp only [fold] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, (fun _ m => nomatch m), fun _ _ m => nomatch m⟩
  | c :: more, _, _, _, _, _, h, H, wf => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1, says, q1⟩ := wroteShown_sound E pl hn e1 H wf
    obtain ⟨ρ2, c2, rest, q2⟩ := wroteShown_all E pl hn more h c1.holds c1.wf
    exact ⟨ρ2, c1.then c2, List.forall_mem_cons.mpr ⟨says, rest⟩, fun Mm => List.forall_mem_cons.mpr ⟨q1 Mm, q2 (Mm.carry (wroteShown_shape e1) wf c1.agree)⟩⟩

/-- A piece that has no byte changes nothing of what is known. -/
theorem Holds.write_none {s : Sym} (H : Holds ctx s0 ρ s st) {q : Piece} (no : ∀ a x, ¬ q.has ρ a x) (good : q.good ctx s0 ρ) (hb : q.bounds = []) :
    Holds ctx s0 ρ (s.write q) st :=
  { H with pieces := ⟨fun a x p hp => H.pieces.so a x p (newest_write (no a x) ▸ hp), fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ good) fun hp => H.pieces.good p (List.mem_filter.mp hp).1,
      fun a p hp o m c hc all => by
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hb] at hc; cases hc
        · exact H.pieces.below a p (List.mem_filter.mp hp).1 o m c hc fun k hk => newest_write (no a (o + k)) ▸ all k hk⟩ }

/-- What a place says a loop has written, taken as known in the place's general state: it is so there. -/
theorem supposeWrote_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {c : Wrote} {g' : Sym} {items rest : Items} (h : supposeWrote ctx pl g c items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (says : WroteSays ctx pl s0 st c) :
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧ (WroteQuiet ctx pl s0 st c → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ' g'.mem st.marks.mem) := by
  unfold supposeWrote at h
  obtain ⟨⟨⟨ar, o, n⟩, L, M, l, by_, g3⟩, _, eh, h⟩ := V.bind_ok h
  obtain ⟨ρ3, c13, hpl, bL, bM, vlo', vhi', is', said⟩ := Wrote.said_sound E pl hn eh H wf
  have shape := Wrote.said_shape eh
  dsimp only at h
  · obtain ⟨a', o', n', k, z, names, x', b', hi', eb', hpl', va, vz, k0, l1, is, hin, hall⟩ := says
    rw [hpl] at hpl'; cases hpl'
    have ea : k = ev ρ3 L := by have := Value.unique va vlo'; injection this
    have ez : z = ev ρ3 M := by have := Value.unique vz vhi'; injection this
    obtain ⟨en, ep⟩ := IsList.unique is is'
    simp only [Prod.mk.injEq] at ep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ep
    subst ea ez en
    have pos : 0 < l.eb := by have := said.width; omega
    obtain ⟨ba, bz, low, top, range⟩ := saidRange_spec (o := o) (eb := l.eb) bL bM k0 l1
    generalize saidRange o l.eb L M = az at h ba bz low top range
    obtain ⟨A, Z⟩ := az
    dsimp only at h ba bz low top range
    cases V.pure_ok h
    have len : ev ρ3 (Lin.sub Z A) = ev ρ3 Z - ev ρ3 A := ev_sub ..
    -- a thing of the list, one of whose bytes is said to be written
    have elem : ∀ j r' : Nat, r' < l.eb → ev ρ3 A ≤ o + (l.eb * j + r' : Nat) → o + ((l.eb * j + r' : Nat) : Int) < ev ρ3 Z →
        l.elem ctx s0 ρ3 j (load st.mem (ar.addr ctx s0 (o + (l.eb * j : Nat))) l.eb) := fun j r' hr h1 h2 => hall j ((range j r' hr).mp ⟨h1, h2⟩).1 ((range j r' hr).mp ⟨h1, h2⟩).2
    have good : Piece.good ctx s0 ρ3 ⟨ar, A, Lin.sub Z A, [.made l by_ (Lin.const o)], [], c.quiet⟩ := fun y hy => by
      rw [List.mem_singleton.mp hy, Piece.ev_hi]; dsimp only; rw [len]
      exact said.good fun j _ ⟨r', hr, h1, h2⟩ => ⟨_, load_lt_pow256 _ _ _, elem j r' hr (by omega) (by omega)⟩
    have wf' : WF ctx (g3.write ⟨ar, A, Lin.sub Z A, [.made l by_ (Lin.const o)], [], c.quiet⟩) :=
      c13.wf.write ⟨ba, bounded_sub bz ba, fun y hy => by rw [List.mem_singleton.mp hy]; exact said.wf _ _⟩
    by_cases hl : ev ρ3 A ≤ ev ρ3 Z
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ev ρ3 Z - ev ρ3 A by omega)
      have hlen : ev ρ3 (Lin.sub Z A) = k := by rw [len]; exact hk
      have ins : ∀ j : Nat, j < k → ar.inside ctx s0 (ev ρ3 A + j) := fun j hj => Wrote.place_inside hpl s0 (by omega) (by omega)
      -- which byte of which thing it is
      have which : ∀ j : Nat, j < k → ∃ j' r' : Nat, r' < l.eb ∧ j' < l.n ∧ ev ρ3 A + j = o + (l.eb * j' + r' : Nat) := fun j hj => by
        obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ev ρ3 A + j - o by omega)
        have dm := Nat.div_add_mod d l.eb
        have lt : d < l.n * l.eb := by omega
        exact ⟨d / l.eb, d % l.eb, Nat.mod_lt _ pos, (Nat.div_lt_iff_lt_mul pos).mpr lt, by omega⟩
      refine ⟨ρ3, ⟨c13.agree, c13.mono, Holds.write E c13.holds (mem := st.mem) hlen ins (fun _ _ => rfl) good (fun j hj y hy => ?_) nofun, wf'⟩,
        fun Q Mm => MemMarksOk.write E c13.holds hlen ins (m := st.marks.mem) (fun _ _ => rfl) (fun q j hj => ?_) (Mm.carry shape wf c13.agree)⟩
      · rw [List.mem_singleton.mp hy]
        refine Each.Ok.so fun j' r' v hj' hr' hx hv => ?_
        dsimp only at hx ⊢
        have hx' : ev ρ3 A + j = o + (l.eb * j' + r' : Nat) := by omega
        have e := elem j' r' hr' (by omega) (by omega)
        have := Value.unique hv e; injection this with this
        have ev' : v = load st.mem (ar.addr ctx s0 (o + (l.eb * j' : Nat))) l.eb := by omega
        have ad : ar.addr ctx s0 (ev ρ3 A + j) = ar.addr ctx s0 (o + (l.eb * j' : Nat)) + r' := by
          have g := E.addr_add (a := ar) (x := o + (l.eb * j' : Nat)) (k := r') (Wrote.place_inside hpl s0 (by omega) (by
            have : l.eb * (j' + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ hj'
            rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at this; omega))
          rw [← g]; congr 1; omega
        rw [ev', load_byteAt_gen l.eb _ r' st.mem hr', ← ad]
      · obtain ⟨j', r', hr', hj', e⟩ := which j hj
        dsimp only
        rw [e]
        obtain ⟨g1, g2⟩ := (range j' r' hr').mp ⟨by omega, by omega⟩
        exact Q q _ ⟨ar, o, n, _, _, _, l.x, l.b, l.n, l.eb, j', r', hpl, va, vz, is, hr', g1, g2, rfl⟩
    · have no : ∀ a x, ¬ Piece.has ρ3 ⟨ar, A, Lin.sub Z A, [.made l by_ (Lin.const o)], [], c.quiet⟩ a x := fun a x hx => by
        obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [len] at h2; omega
      exact ⟨ρ3, ⟨c13.agree, c13.mono, c13.holds.write_none no good rfl, wf'⟩, fun _ Mm a x q hq => (Mm.carry shape wf c13.agree) a x q (newest_write (no a x) ▸ hq)⟩

theorem supposeWrote_all {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    ∀ (cs : List Wrote) {g g' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (supposeWrote ctx pl) g cs items = .ok (g', rest) → Holds ctx s0 ρ g st → WF ctx g →
    (∀ c ∈ cs, WroteSays ctx pl s0 st c) →
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧ ((∀ c ∈ cs, WroteQuiet ctx pl s0 st c) → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ' g'.mem st.marks.mem)
  | [], _, _, _, _, ρ, h, H, wf, _ => by
    simp only [fold] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, fun _ => id⟩
  | c :: more, _, _, _, _, _, h, H, wf, says => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1, m1⟩ := supposeWrote_sound E pl hn e1 H wf (says c (List.mem_cons_self ..))
    obtain ⟨ρ2, c2, m2⟩ := supposeWrote_all E pl hn more h c1.holds c1.wf fun c' m => says c' (List.mem_cons_of_mem _ m)
    exact ⟨ρ2, c1.then c2, fun Q Mm => m2 (fun c' m => Q c' (List.mem_cons_of_mem _ m)) (m1 (Q c (List.mem_cons_self ..)) Mm)⟩

private theorem mutShownOne_sound {p : Program} (E : Setting ctx p s0) (kind : String) (pl : Place)
    {env : List (String × SVal)} {clause : String × SExpr × Bool} {s s' : Sym} {items rest : Items}
    (h : mutShownOne ctx kind pl env s clause items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = placeVals ctx pl s0 st) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.shape = s.shape ∧
      (∀ w r n, findOutNamed clause.1 ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (clause.1, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) clause.2.1
          (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → clause.2.2 = true →
        ∀ w r n, findOutNamed clause.1 ctx.contract.outs 0 = some (w, n) →
          ctx.contract.outs[w]? = some (clause.1, r, n) →
          ∀ k, k < n → st.marks.mem (s0.reg r + k) = false) := by
  rcases clause with ⟨runNm, expr, quiet⟩
  unfold mutShownOne at h
  cases hfo : findOutNamed runNm ctx.contract.outs 0 with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some wn =>
    rcases wn with ⟨w, n⟩
    simp only [hfo] at h
    obtain ⟨r, _, hw⟩ := findOutNamed_spec hfo
    simp only [Nat.sub_zero] at hw
    by_cases hmr : mutRun ctx w = true
    · simp only [hmr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hva : valueAt ctx s (.out w) (Lin.const 0) n false s.mem with
      | none => simp only [hva] at h; exact (refuse_ok h).elim
      | some pmb =>
        rcases pmb with ⟨mvAct, known⟩
        simp only [hva] at h
        by_cases hbadq : (quiet && !known) = true
        · simp only [hbadq, ↓reduceIte] at h; exact (refuse_ok h).elim
        simp only [hbadq, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨mvSpec, s1⟩, _, e1, h⟩ := V.bind_ok h
        obtain ⟨hvAct, hbAct, hmlAct, bsAct, hsemAct, hlenAct, hmemAct⟩ := H.valueAt E wf (bounded_const _ _) hva
        have ad : ∀ k : Nat, (Area.out w).addr ctx s0 (ev ρ (Lin.const 0) + k) = s0.reg r + k := fun k => by simp only [Area.addr, Area.base, hw, ev_const]; omega
        obtain ⟨habB, habV, habL⟩ := peelPuts_base_props hbAct hvAct hmlAct
        obtain ⟨ρ1, c1, hbSpec, hvSpec, hmlSpec, hvalSpec⟩ := evalMut_sound E (.spec _) MUT_FUEL e1 H wf envb envv ⟨habB, habV, habL⟩
        have hsemAct1 : semv ctx s0 ρ1 mvAct = .bytes bsAct := by rw [← semv_agree hbAct c1.agree, hsemAct]
        have hvAct1 := (SVal.valid_agree hbAct c1.agree).mp hvAct
        obtain ⟨bsSpec, _, _, hsemSpec⟩ := SVal.mut_bytes hmlSpec hvSpec
        obtain ⟨ρ2, c2, hbs_eq⟩ := mutEq_sound E h c1.holds c1.wf
          (SVal.bounded_mono c1.mono hbAct) hbSpec hvAct1 hvSpec hmlAct hsemAct1 hlenAct hsemSpec
        have hbsMem : bsAct = (List.range n).map fun k => (st.mem (s0.reg r + k)).val := by
          refine List.ext_getElem (by simp [hlenAct]) fun k hk1 hk2 => ?_
          rw [List.getElem_map, List.getElem_range]
          have := (hmemAct k (hlenAct ▸ hk1)).2; rw [ad, List.getElem?_eq_getElem hk1] at this; injection this
        refine ⟨ρ2, c1.then c2, (mutEq_shape h).trans (evalMut_shape (.spec _) MUT_FUEL e1), ?_, ?_⟩
        · intro w' r' n' hfo' hw'
          dsimp only at hfo' hw' ⊢
          injection hfo' with hfo'; injection hfo' with hw_eq hn_eq; subst hw_eq hn_eq
          have hweq := hw.symm.trans hw'; injection hweq with hweq; injection hweq with _ hweq; injection hweq with hr_eq _; subst hr_eq
          rw [henv ρ1 c1.agree, hsemSpec, ← hbs_eq, hbsMem] at hvalSpec
          exact ⟨hmr, hvalSpec⟩
        · intro Mm hq w' r' n' hfo' hw' k hk
          dsimp only at hq hfo' hw'
          injection hfo' with hfo'; injection hfo' with hw_eq hn_eq; subst hw_eq hn_eq
          have hweq := hw.symm.trans hw'; injection hweq with hweq; injection hweq with _ hweq; injection hweq with hr_eq _; subst hr_eq
          have all : known = true := by
            cases known with
            | true => rfl
            | false => simp [hq] at hbadq
          obtain ⟨_, _, _, _, _, _, g⟩ := valueAt_sound (T := s.terms) H.facts (bounded_const _ _) hva H.pieces.good wf.pieces
          obtain ⟨p', e, _, q', _⟩ := g k hk
          rw [← ad]; exact Mm _ _ p' e (q' all)
    · simp only [Bool.eq_false_iff.mpr hmr, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim

private theorem mutShown_fold_sound {p : Program} (E : Setting ctx p s0) (kind : String) (pl : Place)
    {env : List (String × SVal)} :
    ∀ (clauses : List (String × SExpr × Bool)) {s s' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (mutShownOne ctx kind pl env) s clauses items = .ok (s', rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = placeVals ctx pl s0 st) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.shape = s.shape ∧
      (∀ nm e q, (nm, e, q) ∈ clauses → ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (nm, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ∀ nm e q, (nm, e, q) ∈ clauses → q = true →
        ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
          ctx.contract.outs[w]? = some (nm, r, n) →
          ∀ k, k < n → st.marks.mem (s0.reg r + k) = false)
  | [], s, s', items, rest, ρ, h, H, wf, _, _, _ => by
    simp only [fold] at h; cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, rfl, (fun _ _ _ m => nomatch m), (fun _ _ _ _ m => nomatch m)⟩
  | cl :: more, s, s', items, rest, ρ, h, H, wf, envb, envv, henv => by
    simp only [fold] at h
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, hm1, hval1, hmk1⟩ := mutShownOne_sound E kind pl e1 H wf envb envv henv
    obtain ⟨ρ2, c2, hm2, hval2, hmk2⟩ := mutShown_fold_sound E kind pl more h c1.holds c1.wf
      (envb.mono c1.mono) (envv.agree envb c1.agree)
      (fun ρ' ag => henv ρ' (Agree.trans c1.mono c1.agree ag))
    refine ⟨ρ2, c1.then c2, hm2.trans hm1, ?_, ?_⟩
    · intro nm e q m
      rcases List.mem_cons.mp m with heq | m
      · subst heq; exact hval1
      · exact hval2 nm e q m
    · intro Mm nm e q m hq
      rcases List.mem_cons.mp m with heq | m
      · subst heq; exact hmk1 Mm hq
      · exact hmk2 (Mm.carry hm1 wf c1.agree) nm e q m hq

theorem mutShown_sound {p : Program} (E : Setting ctx p s0) (kind : String) (pl : Place)
    {env : List (String × SVal)} {s s' : Sym} {items rest : Items}
    (h : mutShown ctx kind pl env s items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = placeVals ctx pl s0 st) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.shape = s.shape ∧
      (∀ nm e q, (nm, e, q) ∈ pl.muts → ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (nm, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem) := by
  unfold mutShown at h
  split at h
  · exact (refuse_ok h).elim
  · exact mutShown_fold_sound E kind pl pl.muts h H wf envb envv henv

private theorem supposeMut_sound {p : Program} (E : Setting ctx p s0) (pl : Place) {g0 : Sym}
    {clause : String × SExpr × Bool} {g g' : Sym} {items rest : Items}
    (h : supposeMut ctx pl g0 g clause items = .ok (g', rest))
    (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (envb : EnvB g.nvars (placeEnv ctx pl g0)) (envv : EnvV ctx s0 ρ (placeEnv ctx pl g0))
    (henv : ∀ ρ', Agree g.nvars ρ ρ' → semEnv ctx s0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl s0 st)
    (hval : ∀ w r n, findOutNamed clause.1 ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (clause.1, r, n) →
      mutRun ctx w = true ∧
      Value ctx.defs (placeVals ctx pl s0 st) clause.2.1
        (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) :
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧
      (MemMarksOk ctx s0 ρ g.mem st.marks.mem →
        (clause.2.2 = true → ∀ w r n, findOutNamed clause.1 ctx.contract.outs 0 = some (w, n) →
          ctx.contract.outs[w]? = some (clause.1, r, n) → ∀ k, k < n → st.marks.mem (s0.reg r + k) = false) →
        MemMarksOk ctx s0 ρ' g'.mem st.marks.mem) := by
  rcases clause with ⟨runNm, expr, quiet⟩
  unfold supposeMut at h
  cases hfo : findOutNamed runNm ctx.contract.outs 0 with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some wn =>
    rcases wn with ⟨w, n⟩
    simp only [hfo] at h
    obtain ⟨r, _, hw⟩ := findOutNamed_spec hfo
    simp only [Nat.sub_zero] at hw
    by_cases hmr : mutRun ctx w = true
    · simp only [hmr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨mv, g1⟩, _, e1, h⟩ := V.bind_ok h
      have hp := V.pure_ok h; injection hp with hg' _; subst hg'
      have hve0 := (hval w r n hfo hw).2
      have hwit : true = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
          Value ctx.defs (semEnv ctx s0 ρ (placeEnv ctx pl g0)) expr (.bytes bs) := fun _ => by
        refine ⟨(List.range n).map fun k => (st.mem (s0.reg r + k)).val, by simp, ?_, ?_⟩
        · intro b mb; obtain ⟨k, _, rfl⟩ := List.mem_map.mp mb; exact (st.mem (s0.reg r + k)).isLt
        · rw [henv ρ (Agree.refl _ _)]; exact hve0
      obtain ⟨ρ1, c1, hbmv, hvmv, hmlmv, hvalmv⟩ := evalMut_sound E (.place true) MUT_FUEL e1 H wf envb envv hwit
      rw [henv ρ1 c1.agree] at hvalmv
      have hsem_eq : semv ctx s0 ρ1 mv = .bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val) :=
        Value.unique hvalmv hve0
      have ins : ∀ k : Nat, k < n → (Area.out w).inside ctx s0 (ev ρ1 (Lin.const 0) + k) := fun k hk => ⟨runNm, r, n, hw, by rw [ev_const]; omega, by rw [ev_const]; omega⟩
      have ad : ∀ k : Nat, (Area.out w).addr ctx s0 (ev ρ1 (Lin.const 0) + k) = s0.reg r + k := fun k => by simp only [Area.addr, Area.base, hw, ev_const]; omega
      obtain ⟨wf1, nv1⟩ := WF.lay c1.wf (a := .out w) (lo := Lin.const 0) (n := n) (quiet := quiet) (bounded_const _ _) mv hbmv
      refine ⟨ρ1, ⟨c1.agree, nv1 ▸ c1.mono, Holds.lay E c1.holds ins mv (mem := st.mem) hvmv hmlmv hsem_eq (fun k hk => ?_) (fun _ _ => rfl), wf1⟩, fun Mm hqm => ?_⟩
      · rw [ad, List.getElem?_map, List.getElem?_range hk]; rfl
      · refine MemMarksOk.lay E c1.holds.pieces ins (m := st.marks.mem) (fun _ _ => rfl) (fun hq k hk => ?_) (Mm.carry (evalMut_shape (.place true) MUT_FUEL e1) wf c1.agree) hvmv hmlmv
        rw [ad]; exact hqm hq w r n rfl hw k hk
    · simp only [Bool.eq_false_iff.mpr hmr, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim

theorem supposeMut_all_sound {p : Program} (E : Setting ctx p s0) (pl : Place) {g0 : Sym} :
    ∀ (clauses : List (String × SExpr × Bool)) {g g' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (supposeMut ctx pl g0) g clauses items = .ok (g', rest) →
    Holds ctx s0 ρ g st → WF ctx g →
    EnvB g.nvars (placeEnv ctx pl g0) → EnvV ctx s0 ρ (placeEnv ctx pl g0) →
    (∀ ρ', Agree g.nvars ρ ρ' → semEnv ctx s0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl s0 st) →
    (∀ nm e q, (nm, e, q) ∈ clauses → ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (nm, r, n) →
      mutRun ctx w = true ∧
      Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) →
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧
      (MemMarksOk ctx s0 ρ g.mem st.marks.mem →
        (∀ nm e q, (nm, e, q) ∈ clauses → q = true →
          ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
            ctx.contract.outs[w]? = some (nm, r, n) → ∀ k, k < n → st.marks.mem (s0.reg r + k) = false) →
        MemMarksOk ctx s0 ρ' g'.mem st.marks.mem)
  | [], g, g', items, rest, ρ, h, H, wf, _, _, _, _ => by
    simp only [fold] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, fun Mm _ => Mm⟩
  | cl :: more, g, g', items, rest, ρ, h, H, wf, envb, envv, henv, hvals => by
    simp only [fold] at h
    obtain ⟨g1, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, hm1⟩ := supposeMut_sound E pl e1 H wf envb envv henv (hvals cl.1 cl.2.1 cl.2.2 (List.mem_cons_self ..))
    obtain ⟨ρ2, c2, hm2⟩ := supposeMut_all_sound E pl more h c1.holds c1.wf
      (envb.mono c1.mono) (envv.agree envb c1.agree)
      (fun ρ' ag => henv ρ' (Agree.trans c1.mono c1.agree ag))
      (fun nm e q m => hvals nm e q (List.mem_cons_of_mem _ m))
    refine ⟨ρ2, c1.then c2, fun Mm hpm =>
      hm2 (hm1 Mm (hpm cl.1 cl.2.1 cl.2.2 (List.mem_cons_self ..)))
          (fun nm e q m => hpm nm e q (List.mem_cons_of_mem _ m))⟩

private theorem tabExtCheck_sound {a b : Tab} (h : tabExtCheck a b = true) : Ext a.list b.list := by
  unfold tabExtCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨by simpa [Tab.list] using h.1, fun j hj => ?_⟩
  have h1 := h.2 j (List.mem_range.mpr (by simpa [Tab.list] using hj))
  simp only [beq_iff_eq] at h1
  simpa [Tab.list] using h1

private theorem tabAllOk_sound {n : Nat} {t : Tab} (h : tabAllOk n t = true) :
    WFT t.list ∧ (∀ (j : Nat) (r : Row), t.list[j]? = some (Node.atom r) → bounded n r) ∧
    (∀ (j a k : Nat), t.list[j]? = some (Node.shift .rotr a k) → k ≤ 32) := by
  unfold tabAllOk at h
  have hall := List.all_eq_true.mp h
  have getOk : ∀ i nd, t.list[i]? = some nd → nodeOk n i nd = true := by
    intro i nd hi
    have hlt : i < t.arr.size := by
      have : i < t.list.length := (List.getElem?_eq_some_iff.mp hi).1
      simpa [Tab.list] using this
    have h1 := hall i (List.mem_range.mpr hlt)
    have h2 : t.arr[i]? = some nd := by simpa [Tab.list] using hi
    simpa [h2] using h1
  refine ⟨?_, ?_, ?_⟩
  · intro i nd hi j mj
    have hok := getOk i nd hi
    cases nd with
    | atom _ => simp [Node.parts] at mj
    | input _ _ => simp [Node.parts] at mj
    | shift op a k =>
      cases op with
      | rotr =>
        simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [Node.parts, List.mem_singleton] at mj
        subst mj; exact hok.1
      | shl | shr =>
        simp only [nodeOk, List.all_eq_true, decide_eq_true_eq] at hok
        exact hok j mj
    | add _ | bin _ _ _ | sel _ _ _ =>
      simp only [nodeOk, List.all_eq_true, decide_eq_true_eq] at hok
      exact hok j mj
  · intro j r hj
    have hok := getOk j (.atom r) hj
    simpa [nodeOk, bounded] using hok
  · intro j a k hj
    have hok := getOk j (.shift .rotr a k) hj
    simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.2

private theorem keptVecOf_mem {kv : List Nat} {m : Nat} {vec : List (Nat × List Nat)} {r : Nat} {ids : List Nat}
    (h : (r, ids) ∈ keptVecOf kv m vec) :
    vec.lookup r = some ids ∧ (ids.length = 4 ∨ ids.length = 16) ∧ ∀ i ∈ ids, i < m := by
  unfold keptVecOf at h
  obtain ⟨r', _, hr⟩ := List.mem_filterMap.mp h
  cases hlk : vec.lookup r' with
  | none => simp [hlk] at hr
  | some ids' =>
    simp only [hlk] at hr
    split at hr
    · next hcond =>
      injection hr with hp
      injection hp with hreq hidseq
      subst hreq hidseq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hlk, hcond.1, hcond.2⟩
    · cases hr

/-- What a place says is so of a state of the machine there. -/
structure PlaceSays (ctx : Ctx) (pl : Place) (s0 st : State) : Prop where
  facts : ∀ e ∈ pl.facts, Asserts ctx.defs (placeVals ctx pl s0 st) e
  wrote : ∀ c ∈ pl.wrote, WroteSays ctx pl s0 st c
  muts : ∀ nm e q, (nm, e, q) ∈ pl.muts →
    ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (nm, r, n) →
      mutRun ctx w = true ∧
      Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))

/-- What a place says, where it is shown, is so. -/
theorem placeShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind : String}
    {s' : Sym} {items rest : Items} (h : placeShown ctx kind pl s items = .ok (s', rest)) (hfr : frameVarsPresent pl.frameVars s = true)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ PlaceSays ctx pl s0 st ∧ s'.shape = s.shape ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceClean ctx pl s0 st) := by
  unfold placeShown at h
  obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
  obtain ⟨s2, _, e2, em⟩ := V.bind_ok h
  have envb := placeEnv_bounded pl wf hn hfr
  have env0 := semEnv_placeEnv E pl H hn hfr
  obtain ⟨ρ1, c1, a1⟩ := establish_all E _ pl.facts e1 H wf envb (placeEnv_valid pl s)
  obtain ⟨ρ2, c2, says, qs⟩ := wroteShown_all E pl hn pl.wrote e2 c1.holds c1.wf
  have c12 := c1.then c2
  obtain ⟨ρ3, c3, sh3, amuts, hpm⟩ := mutShown_sound E kind pl em c12.holds c12.wf (envb.mono c12.mono) (placeEnv_valid pl s)
    (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans c12.mono c12.agree ag)]; exact env0)
  have sh2 := (fold_shape wroteShown_shape _ e2).trans (establish_all_shape pl.facts e1)
  refine ⟨ρ3, c12.then c3, ⟨fun e m => ?_, says, amuts⟩, sh3.trans sh2, fun Mm => ⟨hpm (Mm.carry sh2 wf c12.agree), qs (Mm.carry (establish_all_shape pl.facts e1) wf c1.agree)⟩⟩
  have := a1 e m
  rwa [← semEnv_agree envb c1.agree, env0] at this

/-! ### Lists of pieces that say what others say -/

/-- Of its bytes the piece `p` says no more than `q` says of the same bytes. (`T`, `T'`: the tables of terms that they speak of.) -/
structure Piece.Follows (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T T' : List Node) (p q : Piece) : Prop where
  quiet : p.quiet = true → q.quiet = true
  says : ∀ y ∈ p.says, ∃ z ∈ q.says, ∀ x c, z.so ctx s0 ρ T' (ev ρ q.lo) x c → y.so ctx s0 ρ T (ev ρ p.lo) x c
  bounds : ∀ b ∈ p.bounds, b ∈ q.bounds ∧ ev ρ q.lo = ev ρ p.lo ∧ ev ρ q.len = ev ρ p.len

/-- Two pieces, each the newest that has a byte that both have, are one. -/
theorem newest_one {ρ : Nat → Int} {a : Area} {x y : Int} : ∀ {ps : List Piece} {p q : Piece}, newest ρ a x ps = some p → newest ρ a y ps = some q → p.has ρ a y → q.has ρ a x → p = q
  | [], _, _, h, _, _, _ => nomatch h
  | r :: older, p, q, h1, h2, hp, hq => by
    by_cases hx : r.has ρ a x
    · rw [newest_cons_has hx] at h1; injection h1 with h1; subst h1
      rw [newest_cons_has hp] at h2; injection h2
    · by_cases hy : r.has ρ a y
      · rw [newest_cons_has hy] at h2; injection h2 with h2; subst h2; exact absurd hq hx
      · rw [newest_cons_not hx] at h1; rw [newest_cons_not hy] at h2; exact newest_one h1 h2 hp hq

theorem MemOk.zero {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) {p : Piece} (hp : p ∈ ps) {o : Int} {b : Nat} (hb : (o, 0, b) ∈ p.bounds) : 0 < b :=
  h.below .frame p hp o 0 b hb fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- **A list of pieces is right where one that is right says the same**: at every byte the newest piece here tells nothing, or the newest there says all that it
says. What is so of a thing wherever it was written has to be known of each piece, also of one that lies under others. -/
theorem MemOk.follows {T T' : List Node} {ps qs : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T' qs mem)
    (now : ∀ a x p, newest ρ a x ps = some p → ¬ p.tells ∨ ∃ q, newest ρ a x qs = some q ∧ p.Follows ctx s0 ρ T T' q)
    (good : ∀ p ∈ ps, p.good ctx s0 ρ ∧ ∀ o b, (o, 0, b) ∈ p.bounds → 0 < b) :
    MemOk ctx s0 ρ T ps mem ∧ ∀ m, MemMarksOk ctx s0 ρ qs m → MemMarksOk ctx s0 ρ ps m := by
  refine ⟨⟨fun a x p hp => ?_, fun p hp => (good p hp).1, fun a p hp o n b hb all => ?_⟩, fun m Mm a x p hp hq => ?_⟩
  · rcases now a x p hp with no | ⟨q, hq, F⟩
    · exact ⟨fun t => absurd t no, fun y hy => absurd (Or.inl (List.ne_nil_of_mem hy)) no⟩
    · have g := h.so a x q hq
      have area : q.area = p.area := (newest_mem hq).2.1.trans (newest_mem hp).2.1.symm
      refine ⟨fun t => area ▸ g.inside ?_, fun y hy => ?_⟩
      · rcases t with t | t | t
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ t; obtain ⟨z, hz, _⟩ := F.says y hy; exact Or.inl (List.ne_nil_of_mem hz)
        · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ t; exact Or.inr (Or.inl (List.ne_nil_of_mem (F.bounds b hb).1))
        · exact Or.inr (Or.inr (F.quiet t))
      · obtain ⟨z, hz, i⟩ := F.says y hy
        exact i x _ (area ▸ g.says z hz)
  · cases n with
    | zero => exact (good p hp).2 o b hb
    | succ n =>
      have tells : p.tells := Or.inr (Or.inl (List.ne_nil_of_mem hb))
      have there : ∀ k : Nat, k < n + 1 → ∃ q, newest ρ a (o + k) qs = some q ∧ p.Follows ctx s0 ρ T T' q := fun k hk => (now a _ p (all k hk)).resolve_left fun no => no tells
      obtain ⟨q, hq, F⟩ := there 0 (by omega)
      refine h.below a q (newest_mem hq).1 o (n + 1) b (F.bounds _ hb).1 fun k hk => ?_
      obtain ⟨q', hq', F'⟩ := there k hk
      have has : ∀ {r : Piece} {k : Nat}, k < n + 1 → p.Follows ctx s0 ρ T T' r → r.area = a → r.has ρ a (o + k) := fun hk F e => by
        have := (newest_mem (all _ hk)).2; rw [Piece.has, Piece.ev_hi] at this
        exact ⟨e, by rw [(F.bounds _ hb).2.1]; exact this.2.1, by rw [Piece.ev_hi, (F.bounds _ hb).2.1, (F.bounds _ hb).2.2]; exact this.2.2⟩
      rw [newest_one hq hq' (has hk F (newest_mem hq).2.1) (has (by omega) F' (newest_mem hq').2.1)]; exact hq'
  · rcases now a x p hp with no | ⟨q, hq', F⟩
    · exact absurd (Or.inr (Or.inr hq)) no
    · exact Mm a x q hq' (F.quiet hq)

theorem Piece.Follows.refl (T : List Node) (p : Piece) : p.Follows ctx s0 ρ T T p := ⟨id, fun y hy => ⟨y, hy, fun _ _ => id⟩, fun _ hb => ⟨hb, rfl, rfl⟩⟩

/-- The pieces of some areas alone. -/
theorem MemOk.areas {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) (keep : Area → Bool) :
    MemOk ctx s0 ρ T (ps.filter fun p => keep p.area) mem ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → MemMarksOk ctx s0 ρ (ps.filter fun p => keep p.area) m := by
  refine h.follows (fun a x p hp => Or.inr ⟨p, ?_, .refl _ _⟩) fun p hp => ⟨h.good p (List.mem_filter.mp hp).1, fun o b hb => h.zero (List.mem_filter.mp hp).1 hb⟩
  have hk : keep a = true := (newest_mem hp).2.1 ▸ (List.mem_filter.mp (newest_mem hp).1).2
  rwa [newest_filter fun q _ no hx => by rw [hx.1, hk] at no; cases no] at hp

/-- Of some pieces it is no longer said that they are quiet. -/
theorem MemOk.unquiet {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) (some' : Piece → Bool) :
    MemOk ctx s0 ρ T (ps.map fun q => if some' q then { q with quiet := false } else q) mem ∧
    ∀ m, MemMarksOk ctx s0 ρ ps m → MemMarksOk ctx s0 ρ (ps.map fun q => if some' q then { q with quiet := false } else q) m := by
  have same : ∀ p : Piece, (if some' p then { p with quiet := false } else p).area = p.area ∧ (if some' p then { p with quiet := false } else p).lo = p.lo ∧
      (if some' p then { p with quiet := false } else p).len = p.len ∧ (if some' p then { p with quiet := false } else p).says = p.says ∧
      (if some' p then { p with quiet := false } else p).bounds = p.bounds ∧ ((if some' p then { p with quiet := false } else p).quiet = true → p.quiet = true) := fun p => by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  have newest_map : ∀ {a x} {l : List Piece}, newest ρ a x (l.map fun q => if some' q then { q with quiet := false } else q) = (newest ρ a x l).map fun q => if some' q then { q with quiet := false } else q := by
    intro a x l
    induction l with
    | nil => rfl
    | cons p older ih =>
      obtain ⟨e1, e2, e3, _⟩ := same p
      have iff : Piece.has ρ (if some' p then { p with quiet := false } else p) a x ↔ p.has ρ a x := by simp only [Piece.has, Piece.ev_hi, e1, e2, e3]
      rw [List.map_cons]
      by_cases hp : p.has ρ a x
      · rw [newest_cons_has hp, newest_cons_has (iff.mpr hp)]; rfl
      · rw [newest_cons_not hp, newest_cons_not fun g => hp (iff.mp g), ih]
  refine h.follows (fun a x p' hp => ?_) fun p' hp => ?_
  · rw [newest_map] at hp
    obtain ⟨p, hn, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨_, e2, e3, e4, e5, e6⟩ := same p
    exact Or.inr ⟨p, hn, e6, fun y hy => ⟨y, e4 ▸ hy, fun _ _ g => by rw [e2]; exact g⟩, fun b hb => ⟨e5 ▸ hb, by rw [e2], by rw [e3]⟩⟩
  · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, e2, e3, e4, e5, _⟩ := same p
    refine ⟨fun y hy => ?_, fun o b hb => h.zero mp (e5 ▸ hb)⟩
    rw [Piece.ev_hi, e2, e3, ← Piece.ev_hi]; exact h.good p mp y (e4 ▸ hy)

/-- Pieces that are right by themselves, put in front of a list that is right. -/
theorem MemOk.fronts {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) : ∀ {qs : List Piece},
    (∀ q ∈ qs, q.good ctx s0 ρ ∧ (∀ x, q.has ρ q.area x → q.so ctx s0 ρ T mem x) ∧ q.bounds = []) → MemOk ctx s0 ρ T (qs ++ ps) mem
  | [], _ => h
  | q :: qs, all => by
    have ih := MemOk.fronts h (qs := qs) fun q hq => all q (List.mem_cons_of_mem _ hq)
    obtain ⟨good, so, none⟩ := all q (List.mem_cons_self ..)
    refine ⟨fun a x p hp => ?_, fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ good) (ih.good p), fun a p hp o m c hb seen => ?_⟩
    · rw [List.cons_append] at hp
      by_cases hq : q.has ρ a x
      · rw [newest_cons_has hq] at hp; injection hp with hp; subst hp; exact so x ⟨rfl, hq.2⟩
      · rw [newest_cons_not hq] at hp; exact ih.so a x p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [none] at hb; cases hb
      · refine ih.below a p hp o m c hb fun k hk => ?_
        have := seen k hk
        rw [List.cons_append] at this
        by_cases hq : q.has ρ a (o + k)
        · rw [newest_cons_has hq] at this; injection this with this; subst this; rw [none] at hb; cases hb
        · rw [newest_cons_not hq] at this; exact this

theorem MemMarksOk.fronts {ps : List Piece} {m : Nat → Bool} (h : MemMarksOk ctx s0 ρ ps m) : ∀ {qs : List Piece},
    (∀ q ∈ qs, q.quiet = true → ∀ x, q.has ρ q.area x → m (q.area.addr ctx s0 x) = false) → MemMarksOk ctx s0 ρ (qs ++ ps) m
  | [], _ => h
  | q :: qs, all => fun a x p hp hc => by
    rw [List.cons_append] at hp
    by_cases hq : q.has ρ a x
    · rw [newest_cons_has hq] at hp; injection hp with hp; subst hp
      have := all q (List.mem_cons_self ..) hc x ⟨rfl, hq.2⟩; rwa [hq.1] at this
    · rw [newest_cons_not hq] at hp; exact MemMarksOk.fronts h (qs := qs) (fun q hq => all q (List.mem_cons_of_mem _ hq)) a x p hp hc

/-- A piece for eight bytes of the frame that are quiet if they were: what that says of them. -/
theorem slot_quiet {facts : List Row} (hf : ∀ f ∈ facts, f.holds ρ) {ps : List Piece} {T : List Node} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) {o : Int}
    (q : quietAt facts .frame (Lin.const o) (Lin.const (o + 8)) ps = true) {x : Int} (h1 : o ≤ x) (h2 : x < o + 8) :
    Area.frame.inside ctx s0 x ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → m (Area.frame.addr ctx s0 x) = false := by
  obtain ⟨r, hr, hq⟩ := quietAt_sound q hf x (by rw [ev_const]; exact h1) (by rw [ev_const]; exact h2)
  exact ⟨(newest_mem hr).2.1 ▸ (h.so _ x r hr).inside (Or.inr (Or.inr hq)), fun m Mm => Mm _ x r hr hq⟩

/-- What is known of memory where a place begins is so: of some slots nothing, of the rest what was known, of some of it not that it is quiet. -/
theorem Place.remembers_sound (pl : Place) {facts : List Row} (hf : ∀ f ∈ facts, f.holds ρ) {ps : List Piece} {T : List Node} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) :
    MemOk ctx s0 ρ T (pl.remembers ctx facts ps) mem ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → MemMarksOk ctx s0 ρ (pl.remembers ctx facts ps) m := by
  have slots : ∀ q ∈ pl.frameDrop.map (fun o => (⟨.frame, Lin.const o, Lin.const 8, [], [], false⟩ : Piece)) ++
      pl.genFrameVars.map (fun o => ⟨.frame, Lin.const o, Lin.const 8, [], [], quietAt facts .frame (Lin.const o) (Lin.const (o + 8)) ps⟩),
      q.says = [] ∧ q.bounds = [] ∧ (q.quiet = true → ∀ x, q.has ρ q.area x → q.area.inside ctx s0 x ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → m (q.area.addr ctx s0 x) = false) := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨o, _, rfl⟩ := List.mem_map.mp hq
    · exact ⟨rfl, rfl, nofun⟩
    · refine ⟨rfl, rfl, fun hq x hx => ?_⟩
      obtain ⟨_, h1, h2⟩ := hx
      rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2
      exact slot_quiet hf h hq h1 h2
  have front := h.fronts fun q hq => by
    obtain ⟨e1, e2, e3⟩ := slots q hq
    refine ⟨fun y hy => by rw [e1] at hy; (cases hy), fun x hx => ⟨fun t => ?_, fun y hy => by rw [e1] at hy; (cases hy)⟩, e2⟩
    rcases t with t | t | t
    · exact absurd e1 t
    · exact absurd e2 t
    · exact (e3 t x hx).1
  obtain ⟨g1, g2⟩ := front.unquiet fun q => q.area == .frame && (if ctx.resultPass then pl.markedFrameResult else pl.markedFrame).any fun o => !q.apart [] (Lin.const o) (Lin.const (o + 8))
  exact ⟨g1, fun m Mm => g2 m (Mm.fronts fun q hq t x hx => ((slots q hq).2.2 t x hx).2 m Mm)⟩

theorem Place.remembers_wf (pl : Place) {facts : List Row} {ps : List Piece} {n t : Nat} (h : ∀ p ∈ ps, p.wf n t) : ∀ q ∈ pl.remembers ctx facts ps, q.wf n t := fun q hq => by
  unfold Place.remembers at hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  have w : q'.wf n t := by
    rcases List.mem_append.mp hq' with hq' | hq'
    · rcases List.mem_append.mp hq' with hq' | hq' <;> obtain ⟨o, _, rfl⟩ := List.mem_map.mp hq' <;> exact ⟨bounded_const _ _, bounded_const _ _, nofun⟩
    · exact h q' hq'
  have both : ∀ c : Bool, (if c then { q' with quiet := false } else q').wf n t := fun c => by
    cases c
    · exact w
    · exact ⟨w.lo, w.len, w.says⟩
  exact both _

/-- What a place says of a state of the machine there, `first` being what the verifier held when a path
first came there and `ρs` what its unknowns then were: those unknowns are still what they were, the
registers kept and what was written are as `first` has them, memory outside the frame is as at entry, the
place's facts are so of what the named registers hold, and the vector registers hold, lane by lane, what
the place says of them. -/
structure AtPlace (ctx : Ctx) (pl : Place) (s0 : State) (first : Sym) (ρs ρ : Nat → Int) (st : State) : Prop where
  outer : Agree first.nvars ρs ρ
  entry : ∀ r, r < ctx.nreg → ρ r = s0.reg r
  kept : ∀ r, r < ctx.nreg → pl.keep.contains r = true → (st.reg r : Int) = ev ρ (first.reg r)
  small : ∀ r, st.reg r < M64
  written : MemOk ctx s0 ρ first.terms first.mem st.mem
  frameSlots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0
  mem : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → st.mem a = s0.mem a
  says : PlaceSays ctx pl s0 st
  vecIntact : ∀ r ∈ first.vecIntact, st.vec r = s0.vec r
  keptVec : ∀ r ids, first.vec.lookup r = some ids → ∀ j, j < ids.length →
    st.vec r j = den (inpOf ctx s0) ρ first.terms (ids.getD j 0)

/-- A path has come to a place in a state of which it says what it says. -/
theorem AtPlace.here {pl : Place} {first : Sym} (H : Holds ctx s0 ρ first st)
    (slots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0) (says : PlaceSays ctx pl s0 st) :
    AtPlace ctx pl s0 first ρ ρ st :=
  ⟨Agree.refl _ _, H.entry, fun r hr _ => H.reg r hr, H.small, H.pieces, slots, H.mem, says, H.vecIntact, H.words.vec⟩

theorem Place.keptOf_wf (pl : Place) (wf : WF ctx s) : WF ctx (pl.keptOf ctx s) :=
  { wf with
    words := ⟨wf.words.table, wf.words.atoms, fun x ids hlk => by
      have ⟨_, hlen, hlt⟩ := keptVecOf_mem (frameLookup_mem hlk)
      exact ⟨hlen, fun i hi => by simpa [Sym.terms, Tab.list, Place.keptOf] using hlt i hi⟩, wf.words.rotrs⟩
    pieces := pl.remembers_wf fun p hp => wf.pieces p (List.mem_filter.mp hp).1 }

/-- What a place keeps of a state is so, and so are its marks. -/
theorem Place.keptOf_sound (pl : Place) (H : Holds ctx s0 ρ s st) :
    Holds ctx s0 ρ (pl.keptOf ctx s) st ∧ ∀ m, MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ (pl.keptOf ctx s).mem m := by
  obtain ⟨a1, a2⟩ := H.pieces.areas fun a => match a with | .out w => pl.carries ctx w | .frame => true
  obtain ⟨b1, b2⟩ := pl.remembers_sound H.facts a1
  exact ⟨{ H with words := ⟨fun x ids hlk => H.words.vec x ids (keptVecOf_mem (frameLookup_mem hlk)).1⟩, pieces := b1 }, fun m Mm => b2 m (a2 m Mm)⟩

def generalRho (nvars nreg : Nat) (gSlots : List Int) (s0 st : State) (ρ : Nat → Int) : Nat → Int :=
  fun k =>
    if nvars ≤ k ∧ k < nvars + nreg then (st.reg (k - nvars) : Int)
    else if nvars + nreg ≤ k ∧ k < nvars + nreg + gSlots.length then
      (load st.mem ((s0.reg RSP : Int) + gSlots.getD (k - (nvars + nreg)) 0).toNat 8 : Int)
    else ρ k

private theorem genFrameVars_mem {pl : Place} {k : Nat} (hk : k < pl.genFrameVars.length) :
    ∃ n, (n, pl.genFrameVars.getD k 0) ∈ pl.frameVars := by
  have hm : pl.genFrameVars[k] ∈ pl.genFrameVars := List.getElem_mem hk
  have heq : pl.genFrameVars.getD k 0 = pl.genFrameVars[k] := by simp [List.getD, hk]
  rw [heq]
  unfold Place.genFrameVars at hm
  obtain ⟨⟨n, o⟩, hmf, rfl⟩ := List.mem_map.mp hm
  exact ⟨n, (List.mem_filter.mp hmf).1⟩

theorem general_wf (pl : Place) {first : Sym} (wf : WF ctx first) : WF ctx (first.general ctx.nreg pl) := by
  have le : first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length := by omega
  refine { regs := Nat.le_trans wf.regs le, reg := ?_, zf := trivial, cf := trivial, facts := ?_,
           bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩,
           spec := fun f m => SFact.bounded_mono le (wf.spec f m),
           words := ⟨wf.words.table, fun j r h => bounded_mono le (wf.words.atoms j r h), wf.words.vec, wf.words.rotrs⟩,
           known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
           pieces := ?_,
           mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩ }
  · intro r hr
    show bounded (first.nvars + ctx.nreg + pl.genFrameVars.length)
      (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    split
    · exact bounded_mono le (wf.reg r hr)
    · exact bounded_var (by omega)
  · intro f m
    simp only [Sym.general, List.mem_append] at m
    rcases m with (m | m) | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := List.mem_range.mp (List.mem_filter.mp hr).1
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show first.nvars + r < first.nvars + ctx.nreg + pl.genFrameVars.length by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show first.nvars + r < first.nvars + ctx.nreg + pl.genFrameVars.length by omega))
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      have hk := List.mem_range.mp hk
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show first.nvars + ctx.nreg + k < first.nvars + ctx.nreg + pl.genFrameVars.length by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show first.nvars + ctx.nreg + k < first.nvars + ctx.nreg + pl.genFrameVars.length by omega))
    · exact bounded_mono le (wf.facts f m)
  · intro q m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp m
      have hk := List.mem_range.mp hk
      refine ⟨bounded_const _ _, bounded_const _ _, fun y hy => ?_⟩
      rw [List.mem_singleton.mp hy]
      exact bounded_var (show first.nvars + ctx.nreg + k < first.nvars + ctx.nreg + pl.genFrameVars.length by omega)
    · exact (wf.pieces q m).wf_mono le (Nat.le_refl _)

/-- `first` knows of its unknowns what `base` knows of them. -/
structure SameKnown (base first : Sym) : Prop where
  nvars : first.nvars = base.nvars
  facts : first.facts = base.facts
  bytes : first.bytes = base.bytes
  spec : first.spec = base.spec
  known : first.known = base.known
  mutBytes : first.mutBytes = base.mutBytes
  terms : Ext base.terms first.terms

theorem SameKnown.refl (s : Sym) : SameKnown s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Ext.refl _⟩

/-- What the general state says of memory is so: the slots that the place names and does not keep hold the unknowns made for them. -/
theorem general_mem (pl : Place) {first : Sym} {mem : Nat → Byte} (hf : ∀ f ∈ first.facts, f.holds ρ) (h : MemOk ctx s0 ρ first.terms first.mem mem)
    (slots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0) (E : ∀ x k, Area.frame.inside ctx s0 x → Area.frame.addr ctx s0 (x + (k : Nat)) = Area.frame.addr ctx s0 x + k)
    (val : ∀ k, k < pl.genFrameVars.length → ρ (first.nvars + ctx.nreg + k) = (load mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int)) :
    MemOk ctx s0 ρ first.terms (first.general ctx.nreg pl).mem mem ∧ ∀ m, MemMarksOk ctx s0 ρ first.mem m → MemMarksOk ctx s0 ρ (first.general ctx.nreg pl).mem m := by
  have has : ∀ {o x : Int} {y : List Says} {q : Bool}, Piece.has ρ ⟨.frame, Lin.const o, Lin.const 8, y, [], q⟩ .frame x → o ≤ x ∧ x < o + 8 := fun hx => by
    obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2; exact ⟨h1, h2⟩
  refine ⟨h.fronts fun q hq => ?_, fun m Mm => Mm.fronts fun q hq t x hx => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    obtain ⟨nm, hm⟩ := genFrameVars_mem hk
    obtain ⟨s1, s2⟩ := slots nm _ hm
    have e8 : (256 : Nat) ^ 8 = M64 := by decide
    have sm := load_lt mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8
    rw [e8] at sm
    refine ⟨fun y hy => ?_, fun x hx => ⟨fun _ => ?_, fun y hy => ?_⟩, rfl⟩
    · rw [List.mem_singleton.mp hy]; simp only [Says.good, ev_var, val k hk]; omega
    · obtain ⟨h1, h2⟩ := has hx; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := has hx
      rw [List.mem_singleton.mp hy]
      simp only [Says.so, ev_var, val k hk, ev_const, Int.toNat_natCast]
      rw [load_byteAt_gen 8 _ _ mem (by omega)]
      have := E (pl.genFrameVars.getD k 0) (x - pl.genFrameVars.getD k 0).toNat ⟨s1, by omega⟩
      rw [show pl.genFrameVars.getD k 0 + ((x - pl.genFrameVars.getD k 0).toNat : Int) = x by omega] at this
      rw [this]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2⟩ := has hx
    exact (slot_quiet hf h t h1 h2).2 m Mm

/-- Of every state of the machine of which the place says what it says, what the general state holds is
so: the registers and frame slots not kept are the unknowns the general state made for them, and what was
so of the unknowns of before, when the path first came there, is so still. -/
theorem general_holds {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place) {base first : Sym}
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first)
    {ρb ρ : Nat → Int} {stb st : State} (Hb : Holds ctx s0 ρb base stb)
    (A : AtPlace ctx pl s0 first ρb ρ st) :
    Holds ctx s0 (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ)
      (first.general ctx.nreg pl) st ∧
    ∀ m, MemMarksOk ctx s0 ρ first.mem m → MemMarksOk ctx s0 (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ) (first.general ctx.nreg pl).mem m := by
  let ρG := generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ
  have ag : Agree first.nvars ρ ρG := by
    intro k hk
    show ρ k = generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ k
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
  have hbase := wff.regs
  have hentry : ∀ r, r < ctx.nreg → ρG r = s0.reg r := by
    intro r hr
    show generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ r = s0.reg r
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
    exact A.entry r hr
  have agb : Agree base.nvars ρb ρG := by
    rw [← same.nvars]; exact Agree.trans (Nat.le_refl _) A.outer ag
  have Hg := Hb.agree wfb agb
  have O := A.written.mono wff.pieces ag wff.words.table wff.words.atoms (Ext.refl _)
  have val : ∀ k, k < pl.genFrameVars.length → ρG (first.nvars + ctx.nreg + k) = (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int) := fun k hk => by
    show generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ (first.nvars + ctx.nreg + k) = _
    unfold generalRho
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  obtain ⟨pieces, marks⟩ := general_mem pl (fun f m => by rw [same.facts] at m; exact Hg.facts f m) O A.frameSlots (fun x k hx => E.addr_add hx) val
  refine ⟨{ entry := hentry, reg := ?_, small := A.small, zf := trivial, cf := trivial, facts := ?_, pieces := pieces, mem := A.mem, vecIntact := A.vecIntact,
            bytes := by simp only [Sym.general, same.bytes]; exact Hg.bytes
            spec := by simp only [Sym.general, same.spec]; exact Hg.spec
            words := ⟨fun x ids h j hj => by
              have hlt := (wff.words.vec x ids h).2 _ (List.getElem_mem hj)
              have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
              rw [A.keptVec x ids h j hj, heq]
              exact (den_agree wff.words.table (fun k r hk => (ev_agree (wff.words.atoms k r hk) ag).symm) hlt).symm⟩
            known := fun k mk => by
              simp only [Sym.general, Sym.terms, same.known] at mk ⊢
              exact Known.holds_mono (wfb.known k mk) agb wfb.words.table wfb.words.atoms same.terms (Hb.known k mk)
            mutBytes := by simp only [Sym.general, same.mutBytes]; exact Hg.mutBytes },
          fun m Mm => marks m (Mm.agree (fun p hp => ⟨(wff.pieces p hp).lo, (wff.pieces p hp).len⟩) ag)⟩
  · intro r hr
    show (st.reg r : Int) = ev ρG (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    by_cases hk : pl.keep.contains r = true
    · rw [if_pos hk, ← ev_agree (wff.reg r hr) ag]
      exact A.kept r hr hk
    · rw [if_neg hk, ev_var]
      show (st.reg r : Int) = generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ (first.nvars + r)
      unfold generalRho
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · intro f m
    simp only [Sym.general, List.mem_append] at m
    rcases m with (m | m) | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := List.mem_range.mp (List.mem_filter.mp hr).1
      have sm := A.small r
      unfold M64 at sm
      have val : generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ (first.nvars + r) = st.reg r := by
        unfold generalRho
        rw [if_pos (by omega), Nat.add_sub_cancel_left]
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · rw [holds_iff, ev_var, val]; omega
      · rw [holds_iff, ev_sub, ev_const, ev_var, val]; simp only [top]; omega
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      have hk := List.mem_range.mp hk
      have h256 : (256 : Nat) ^ 8 = M64 := by decide
      have sm := load_lt st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8
      rw [h256] at sm
      unfold M64 at sm
      have val : generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ (first.nvars + ctx.nreg + k) =
          (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int) := by
        unfold generalRho
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · rw [holds_iff, ev_var, val]; omega
      · rw [holds_iff, ev_sub, ev_const, ev_var, val]; simp only [top]; omega
    · rw [same.facts] at m; exact Hg.facts f m

theorem mapV_all {α β : Type} {f : α → V β} :
    ∀ {xs : List α} {ys : List β} {it r : Items},
    mapV f xs it = .ok (ys, r) →
    ∀ x ∈ xs, ∃ y it1 r1, f x it1 = .ok (y, r1) ∧ y ∈ ys
  | [], _, _, _, _, _, hx => nomatch hx
  | a :: rest, _, _, _, h, x, hx => by
    simp only [mapV] at h
    obtain ⟨b, r1, hf, h2⟩ := V.bind_ok h
    obtain ⟨bs, _, hm, hp⟩ := V.bind_ok h2
    have hq := V.pure_ok hp; injection hq with hy _; subst hy
    cases hx with
    | head => exact ⟨b, _, r1, hf, List.mem_cons_self ..⟩
    | tail _ mt =>
      obtain ⟨y, it1, r1', hf', my⟩ := mapV_all hm x mt
      exact ⟨y, it1, r1', hf', List.mem_cons_of_mem _ my⟩

theorem evalGeneralDecreases_all {ctx : Ctx} {pl : Place} {g0 : Sym} :
    ∀ {gs : List Sym} {gds : List (Sym × Row)} {it r : Items},
    evalGeneralDecreases ctx pl g0 gs it = .ok (gds, r) →
    ∀ g ∈ gs, ∃ g1 d it1 r1 it2 r2,
      seval ctx (placeEnv ctx pl g0) g pl.decreases it1 = .ok ((.val (.lin d), g1), r1) ∧
      entail g1.facts d it2 = .ok ((), r2) ∧ (g1, d) ∈ gds
  | [], _, _, _, _, _, hg => nomatch hg
  | g' :: rest, _, _, _, h, g, hg => by
    simp only [evalGeneralDecreases] at h
    obtain ⟨⟨dres, g1⟩, r1, he, h2⟩ := V.bind_ok h
    cases dres with
    | list _ | tail _ _ | bit _ => exact (refuse_ok h2).elim
    | val v =>
      cases v with
      | lin d =>
        simp only at h2
        obtain ⟨_, r2, hent, h3⟩ := V.bind_ok h2
        obtain ⟨more, _, hm, hp⟩ := V.bind_ok h3
        have hq := V.pure_ok hp; injection hq with hy _; subst hy
        cases hg with
        | head => exact ⟨g1, d, _, r1, r1, r2, he, hent, List.mem_cons_self ..⟩
        | tail _ mt =>
          obtain ⟨g1', d', it1, r1', it2, r2', he', hent', m'⟩ := evalGeneralDecreases_all hm g mt
          exact ⟨g1', d', it1, r1', it2, r2', he', hent', List.mem_cons_of_mem _ m'⟩
      | _ => exact (refuse_ok h2).elim

theorem finishGeneralBranch_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {g0 g gm : Sym} {it rest : Items} {ρ : Nat → Int} {st : State}
    (hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    (h : finishGeneralBranch ctx pl g0 g it = .ok (gm, rest))
    (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (hle : g0.nvars ≤ g.nvars) (envb0 : EnvB g0.nvars (placeEnv ctx pl g0))
    (env0 : semEnv ctx s0 ρ (placeEnv ctx pl g0) = placeVals ctx pl s0 st)
    (says : PlaceSays ctx pl s0 st) :
    ∃ ρm, Carried ctx s0 ρ g ρm gm st ∧
      (MemMarksOk ctx s0 ρ g.mem st.marks.mem → PlaceClean ctx pl s0 st → MemMarksOk ctx s0 ρm gm.mem st.marks.mem) := by
  unfold finishGeneralBranch at h
  obtain ⟨gr, _, er, emg⟩ := V.bind_ok h
  obtain ⟨ρr, clr, Mr⟩ := supposeWrote_all E pl hnames pl.wrote er H wf says.wrote
  obtain ⟨ρm, cm, hMm⟩ := supposeMut_all_sound E pl pl.muts emg clr.holds clr.wf
    (envb0.mono (Nat.le_trans hle clr.mono)) (placeEnv_valid pl g0)
    (fun ρx ag => by
      rw [← semEnv_agree (envb0.mono hle) (Agree.trans clr.mono clr.agree ag)]
      exact env0)
    says.muts
  exact ⟨ρm, clr.then cm, fun Mm hPm => hMm (Mr hPm.2 Mm) hPm.1⟩

/-- Of every state of the machine of which the place says what it says, one of the general states holds. -/
theorem buildGeneralPlace_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind : String}
    {base first g0 : Sym} {gs : List Sym} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (h : buildGeneralPlace ctx kind pl first items = .ok ((g0, gs), rest))
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first) (Hb : Holds ctx s0 ρb base stb) (A : AtPlace ctx pl s0 first ρb ρ st) :
    EnvB g0.nvars (placeEnv ctx pl g0) ∧ ∃ g ∈ gs, WF ctx g ∧ g0.nvars ≤ g.nvars ∧ first.nvars ≤ g.nvars ∧
      ∃ ρ', Holds ctx s0 ρ' g st ∧ Agree first.nvars ρ ρ' ∧ semEnv ctx s0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl s0 st ∧
        (PlaceMarksOk ctx pl s0 first ρ st → MemMarksOk ctx s0 ρ' g.mem st.marks.mem) := by
  unfold buildGeneralPlace at h
  split at h
  next => exact (refuse_ok h).elim
  next hfr0 =>
  split at h
  next => exact (refuse_ok h).elim
  next =>
  obtain ⟨gs1, _, e2, h⟩ := V.bind_ok h
  obtain ⟨gs2, _, hmap, h⟩ := V.bind_ok h
  cases V.pure_ok h
  have hfr0 : frameVarsPresent pl.frameVars (first.general ctx.nreg pl) = true := by simpa using hfr0
  obtain ⟨H0, M0⟩ := general_holds E pl wfb wff same Hb A
  have ag0 : Agree first.nvars ρ (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have envb0 := placeEnv_bounded pl (general_wf pl wff) hnames hfr0
  have env0 := semEnv_placeEnv E pl H0 hnames hfr0
  obtain ⟨ga, mga, ρa, ca⟩ := supposeMany_sound E _ pl.facts e2 (List.mem_singleton_self _) H0 (general_wf pl wff) envb0 (placeEnv_valid pl _)
    (fun e m => by rw [env0]; exact A.says.facts e m)
  obtain ⟨g0m, mg0m, shape⟩ := supposeMany_shape pl.facts e2 mga
  obtain ⟨g, _, _, hfin, mg⟩ := mapV_all hmap ga mga
  obtain ⟨ρm, cm, hMm⟩ := finishGeneralBranch_sound E pl hnames hfin ca.holds ca.wf ca.mono envb0
    (by rw [← semEnv_agree envb0 ca.agree]; exact env0) A.says
  have c := ca.then cm
  have le0 : first.nvars ≤ (first.general ctx.nreg pl).nvars := by show first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length; omega
  exact ⟨envb0, g, mg, c.wf, c.mono, Nat.le_trans le0 c.mono, ρm, c.holds, Agree.trans le0 ag0 c.agree, by rw [← semEnv_agree envb0 c.agree]; exact env0,
    fun hPm => hMm ((M0 _ hPm.2).carry (List.mem_singleton.mp mg0m ▸ shape) (general_wf pl wff) ca.agree) hPm.1⟩

/-- The same of two states: when every disjunctive fact of `pl` uses only names on which `placeVals` agree
between them, both land in the same general state. -/
theorem buildGeneralPlace_two_sound {p : Program} {a0 b0 : State} (Ea : Setting ctx p a0) (Eb : Setting ctx p b0) (pl : Place) (ok : String → Bool)
    (hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind : String}
    {base first g0 : Sym} {gs : List Sym} {items rest : Items} {ρab ρbb ρa ρb : Nat → Int} {stab stbb sta stb : State}
    (h : buildGeneralPlace ctx kind pl first items = .ok ((g0, gs), rest))
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first) (Hba : Holds ctx a0 ρab base stab) (Hbb : Holds ctx b0 ρbb base stbb)
    (hclean : ∀ e ∈ pl.facts, e.hasOr = true → e.namesOk ok [] = true)
    (Aa : AtPlace ctx pl a0 first ρab ρa sta) (Ab : AtPlace ctx pl b0 first ρbb ρb stb)
    (hag : ∀ x, ok x = true → (placeVals ctx pl a0 sta).lookup x = (placeVals ctx pl b0 stb).lookup x) :
    EnvB g0.nvars (placeEnv ctx pl g0) ∧ ∃ g ∈ gs, WF ctx g ∧ g0.nvars ≤ g.nvars ∧ first.nvars ≤ g.nvars ∧
      (∃ ρ', Holds ctx a0 ρ' g sta ∧ Agree first.nvars ρa ρ' ∧ semEnv ctx a0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl a0 sta ∧
        (PlaceMarksOk ctx pl a0 first ρa sta → MemMarksOk ctx a0 ρ' g.mem sta.marks.mem)) ∧
      (∃ ρ', Holds ctx b0 ρ' g stb ∧ Agree first.nvars ρb ρ' ∧ semEnv ctx b0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl b0 stb ∧
        (PlaceMarksOk ctx pl b0 first ρb stb → MemMarksOk ctx b0 ρ' g.mem stb.marks.mem)) := by
  unfold buildGeneralPlace at h
  split at h
  next => exact (refuse_ok h).elim
  next hfr0 =>
  split at h
  next => exact (refuse_ok h).elim
  next =>
  obtain ⟨gs1, _, e2, h⟩ := V.bind_ok h
  obtain ⟨gs2, _, hmap, h⟩ := V.bind_ok h
  cases V.pure_ok h
  have hfr0 : frameVarsPresent pl.frameVars (first.general ctx.nreg pl) = true := by simpa using hfr0
  obtain ⟨Ha0, Ma0⟩ := general_holds Ea pl wfb wff same Hba Aa
  obtain ⟨Hb0, Mb0⟩ := general_holds Eb pl wfb wff same Hbb Ab
  have aga0 : Agree first.nvars ρa (generalRho first.nvars ctx.nreg pl.genFrameVars a0 sta ρa) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have agb0 : Agree first.nvars ρb (generalRho first.nvars ctx.nreg pl.genFrameVars b0 stb ρb) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have envb0 := placeEnv_bounded pl (general_wf pl wff) hnames hfr0
  have enva0 := semEnv_placeEnv Ea pl Ha0 hnames hfr0
  have envb0' := semEnv_placeEnv Eb pl Hb0 hnames hfr0
  obtain ⟨ga, mga, ⟨ρaa, caa⟩, ⟨ρab, cab⟩⟩ := supposeMany_two_sound Ea Eb _ ok pl.facts e2
    (List.mem_singleton_self _) Ha0 Hb0 (general_wf pl wff) envb0 (placeEnv_valid pl _) (placeEnv_valid pl _)
    (fun e m => by rw [enva0]; exact Aa.says.facts e m)
    (fun e m => by rw [envb0']; exact Ab.says.facts e m)
    hclean
    (fun x hx => by rw [enva0, envb0']; exact hag x hx)
  obtain ⟨g0m, mg0m, shape⟩ := supposeMany_shape pl.facts e2 mga
  rw [List.mem_singleton.mp mg0m] at shape
  obtain ⟨g, _, _, hfin, mg⟩ := mapV_all hmap ga mga
  obtain ⟨ρam, cam, hMma⟩ := finishGeneralBranch_sound Ea pl hnames hfin caa.holds caa.wf caa.mono envb0
    (by rw [← semEnv_agree envb0 caa.agree]; exact enva0) Aa.says
  obtain ⟨ρbm, cbm, hMmb⟩ := finishGeneralBranch_sound Eb pl hnames hfin cab.holds cab.wf cab.mono envb0
    (by rw [← semEnv_agree envb0 cab.agree]; exact envb0') Ab.says
  have ca := caa.then cam
  have cb := cab.then cbm
  have le0 : first.nvars ≤ (first.general ctx.nreg pl).nvars := by show first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length; omega
  exact ⟨envb0, g, mg, ca.wf, ca.mono, Nat.le_trans le0 ca.mono,
    ⟨ρam, ca.holds, Agree.trans le0 aga0 ca.agree, by rw [← semEnv_agree envb0 ca.agree]; exact enva0,
      fun hPm => hMma ((Ma0 _ hPm.2).carry shape (general_wf pl wff) caa.agree) hPm.1⟩,
    ⟨ρbm, cb.holds, Agree.trans le0 agb0 cb.agree, by rw [← semEnv_agree envb0 cb.agree]; exact envb0',
      fun hPm => hMmb ((Mb0 _ hPm.2).carry shape (general_wf pl wff) cab.agree) hPm.1⟩⟩

/-- What `generalize` asks of a place and of the state in which a path comes there. -/
private theorem generalize_guard {ctx : Ctx} {s : Sym} {pl : Place}
    (h : ¬(!pl.keep.contains RSP || pl.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) || !frameVarsPresent pl.frameVars s) = true) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ frameVarsPresent pl.frameVars s = true := by
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at h
  refine ⟨fun nr m => ?_, by simpa using h.2⟩
  have := List.any_eq_false.mp h.1.2 nr m
  simpa using this

private theorem frameSlots_of {p : Program} (E : Setting ctx p s0) {pl : Place} (H : Holds ctx s0 ρ s st) (hfr : frameVarsPresent pl.frameVars s = true) :
    ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
  intro n o hm
  have hsome : (cellAt s o).isSome = true := List.all_eq_true.mp hfr (n, o) hm
  cases hl : cellAt s o with
  | none => simp [hl] at hsome
  | some v => have := cellAt_sound E H hl; exact ⟨this.1, this.2.1⟩

/-- The verifier's work when a path first comes to a place: of the state it came in, the place says what
it says; and of every state of which the place says so (the unknowns of before being what they were), at
least one surviving branch `(g, d) ∈ gds` holds, with `d ≥ 0` matching `pl.decreases`. -/
theorem generalize_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {s first : Sym} {gds : List (Sym × Row)} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : generalize ctx pl s items = .ok ((gds, first), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first ∧ ∃ ρ1, Agree s.nvars ρ ρ1 ∧ s.nvars ≤ first.nvars ∧ AtPlace ctx pl s0 first ρ1 ρ1 st ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMarksOk ctx pl s0 first ρ1 st) ∧
      ∀ ρ' st', AtPlace ctx pl s0 first ρ1 ρ' st' →
        ∃ g d, (g, d) ∈ gds ∧ WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
            (PlaceMarksOk ctx pl s0 first ρ' st' → MemMarksOk ctx s0 ρ'' g.mem st'.marks.mem) ∧
            Agree first.nvars ρ' ρ'' ∧ 0 ≤ ev ρ'' d ∧
            Value ctx.defs (placeVals ctx pl s0 st') pl.decreases (.int (ev ρ'' d)) := by
  unfold generalize at h
  split at h
  next => exact (refuse_ok h).elim
  next hguard =>
  obtain ⟨hnames, hfr⟩ := generalize_guard hguard
  obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
  dsimp only at h
  split at h
  next => exact (refuse_ok h).elim
  next =>
  obtain ⟨⟨g0, gs⟩, _, hbg, h⟩ := V.bind_ok h
  obtain ⟨_, _, hegd, h⟩ := V.bind_ok h
  cases V.pure_ok h
  obtain ⟨ρ1, c1, says, hms, hpm⟩ := placeShown_sound E pl hnames e1 hfr H wf
  have wf0 := pl.keptOf_wf c1.wf
  obtain ⟨H0, M0⟩ := pl.keptOf_sound c1.holds
  refine ⟨hnames, wf0, ρ1, c1.agree, c1.mono, .here H0 (frameSlots_of E H hfr) says, fun Mm => ⟨hpm Mm, M0 _ (Mm.carry hms wf c1.agree)⟩, fun ρ' st' A => ?_⟩
  obtain ⟨envb0, gm, mgm, wm, le0, lef, ρm, Hm, agm, env0, hMm⟩ := buildGeneralPlace_sound E pl hnames hbg wf0 wf0 (.refl _) H0 A
  obtain ⟨g1, d', _, _, _, _, he3, he4, mg1d⟩ := evalGeneralDecreases_all hegd gm mgm
  obtain ⟨ρb, cb, sem, bd⟩ := seval_sound E _ pl.decreases he3 Hm wm (envb0.mono le0) (placeEnv_valid pl g0)
  rw [← semEnv_agree (envb0.mono le0) cb.agree, env0] at sem
  exact ⟨g1, d', mg1d, cb.wf, Nat.le_trans lef cb.mono, bd, ρb, cb.holds,
    (fun hPm => (hMm hPm).carry (seval_shape he3) wm cb.agree),
    Agree.trans lef agm cb.agree, entail_sound he4 ρb cb.holds.facts, sem⟩

/-- Two-state coverage for `generalize` (used by `explore_trace`): when every disjunctive fact of `pl`
uses only names on which `placeVals` agree between `stax` and `stbx`, BOTH states land in the SAME
generalized branch `(g, d) ∈ gds`. -/
theorem generalize_two_sound {ctx : Ctx} {p : Program} {a0 b0 : State}
    (Ea : Setting ctx p a0) (Eb : Setting ctx p b0) (pl : Place) (ok : String → Bool)
    {s first : Sym} {gds : List (Sym × Row)} {items rest : Items} {ρa ρb : Nat → Int} {sta stb : State}
    (h : generalize ctx pl s items = .ok ((gds, first), rest))
    (Ha : Holds ctx a0 ρa s sta) (Hb : Holds ctx b0 ρb s stb) (wf : WF ctx s)
    (hclean : ∀ e ∈ pl.facts, e.hasOr = true → e.namesOk ok [] = true) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first ∧
    ∃ ρa1 ρb1, Agree s.nvars ρa ρa1 ∧ Agree s.nvars ρb ρb1 ∧ s.nvars ≤ first.nvars ∧
      (∀ f ∈ first.facts, f.holds ρa1) ∧ AtPlace ctx pl a0 first ρa1 ρa1 sta ∧ AtPlace ctx pl b0 first ρb1 ρb1 stb ∧
      (MemMarksOk ctx a0 ρa s.mem sta.marks.mem → PlaceMarksOk ctx pl a0 first ρa1 sta) ∧
      (MemMarksOk ctx b0 ρb s.mem stb.marks.mem → PlaceMarksOk ctx pl b0 first ρb1 stb) ∧
      ∀ ρax ρbx stax stbx,
        AtPlace ctx pl a0 first ρa1 ρax stax → AtPlace ctx pl b0 first ρb1 ρbx stbx →
        (∀ x, ok x = true → (placeVals ctx pl a0 stax).lookup x = (placeVals ctx pl b0 stbx).lookup x) →
        ∃ g d, (g, d) ∈ gds ∧ WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          (∃ ρa'', Holds ctx a0 ρa'' g stax ∧
            (PlaceMarksOk ctx pl a0 first ρax stax → MemMarksOk ctx a0 ρa'' g.mem stax.marks.mem) ∧
            Agree first.nvars ρax ρa'' ∧ 0 ≤ ev ρa'' d ∧
            Value ctx.defs (placeVals ctx pl a0 stax) pl.decreases (.int (ev ρa'' d))) ∧
          (∃ ρb'', Holds ctx b0 ρb'' g stbx ∧
            (PlaceMarksOk ctx pl b0 first ρbx stbx → MemMarksOk ctx b0 ρb'' g.mem stbx.marks.mem) ∧
            Agree first.nvars ρbx ρb'' ∧ 0 ≤ ev ρb'' d ∧
            Value ctx.defs (placeVals ctx pl b0 stbx) pl.decreases (.int (ev ρb'' d))) := by
  unfold generalize at h
  split at h
  next => exact (refuse_ok h).elim
  next hguard =>
  obtain ⟨hnames, hfr⟩ := generalize_guard hguard
  obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
  dsimp only at h
  split at h
  next => exact (refuse_ok h).elim
  next =>
  obtain ⟨⟨g0, gs⟩, _, hbg, h⟩ := V.bind_ok h
  obtain ⟨_, _, hegd, h⟩ := V.bind_ok h
  cases V.pure_ok h
  obtain ⟨ρa1, ca1, saysa, hms, hpma⟩ := placeShown_sound Ea pl hnames e1 hfr Ha wf
  obtain ⟨ρb1, cb1, saysb, _, hpmb⟩ := placeShown_sound Eb pl hnames e1 hfr Hb wf
  have wf0 := pl.keptOf_wf ca1.wf
  obtain ⟨Ha0, Ma0⟩ := pl.keptOf_sound ca1.holds
  obtain ⟨Hb0, Mb0⟩ := pl.keptOf_sound cb1.holds
  refine ⟨hnames, wf0, ρa1, ρb1, ca1.agree, cb1.agree, ca1.mono, Ha0.facts, .here Ha0 (frameSlots_of Ea Ha hfr) saysa, .here Hb0 (frameSlots_of Eb Hb hfr) saysb,
    fun Mm => ⟨hpma Mm, Ma0 _ (Mm.carry hms wf ca1.agree)⟩, fun Mm => ⟨hpmb Mm, Mb0 _ (Mm.carry hms wf cb1.agree)⟩,
    fun ρax ρbx stax stbx Aax Abx hag => ?_⟩
  obtain ⟨envb0, gm, mgm, wm, le0, lef, ⟨ρam, Ham, agam, enva0, hMma⟩, ⟨ρbm, Hbm, agbm, envb0', hMmb⟩⟩ :=
    buildGeneralPlace_two_sound Ea Eb pl ok hnames hbg wf0 wf0 (.refl _) Ha0 Hb0 hclean Aax Abx hag
  obtain ⟨g1, d', _, _, _, _, he3, he4, mg1d⟩ := evalGeneralDecreases_all hegd gm mgm
  obtain ⟨ρa'', ca, sema, bd⟩ := seval_sound Ea _ pl.decreases he3 Ham wm (envb0.mono le0) (placeEnv_valid pl g0)
  obtain ⟨ρb'', cb, semb, _⟩ := seval_sound Eb _ pl.decreases he3 Hbm wm (envb0.mono le0) (placeEnv_valid pl g0)
  rw [← semEnv_agree (envb0.mono le0) ca.agree, enva0] at sema
  rw [← semEnv_agree (envb0.mono le0) cb.agree, envb0'] at semb
  exact ⟨g1, d', mg1d, ca.wf, Nat.le_trans lef ca.mono, bd,
    ⟨ρa'', ca.holds, (fun hPm => (hMma hPm).carry (seval_shape he3) wm ca.agree),
     Agree.trans lef agam ca.agree, entail_sound he4 ρa'' ca.holds.facts, sema⟩,
    ⟨ρb'', cb.holds, (fun hPm => (hMmb hPm).carry (seval_shape he3) wm cb.agree),
     Agree.trans lef agbm cb.agree, entail_sound he4 ρb'' cb.holds.facts, semb⟩⟩

/-- What another piece is seen to say of the same bytes too. -/
theorem Piece.saidBy_sound {facts : List Row} (hf : ∀ f ∈ facts, f.holds ρ) {T T' : List Node} (hw : WFT T) (ext : Ext T T') {n : Nat} {p r : Piece} (wp : p.wf n T.length) (h : p.saidBy facts r = true) :
    p.Follows ctx s0 ρ T T' r ∧ (r.good ctx s0 ρ → p.good ctx s0 ρ) := by
  unfold Piece.saidBy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨hq, h⟩ := h
  have quiet : p.quiet = true → r.quiet = true := fun e => by rcases hq with hq | hq; rw [e] at hq; (cases hq); exact hq
  rcases h with ⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact ⟨⟨quiet, fun y hy => by rw [h1] at hy; (cases hy), fun b hb => by rw [h2] at hb; (cases hb)⟩, fun _ y hy => by rw [h1] at hy; (cases hy)⟩
  have row : ∀ {a b : Row}, (a == b) = true ∨ plainEq facts a b = true → ev ρ a = ev ρ b := fun h => h.elim (fun h => by rw [beq_iff_eq.mp h]) fun h => plainEq_sound h ρ hf
  have elo := row h1; have elen := row h2
  -- one thing that is seen to be said is the other, or a number that is equal
  have same : ∀ {y z : Says}, y.same facts z = true → y = z ∨ ∃ a b, y = .num a ∧ z = .num b ∧ ev ρ a = ev ρ b := fun {y z} h => by
    unfold Says.same at h
    split at h
    · next a b => exact Or.inr ⟨a, b, rfl, rfl, row (Bool.or_eq_true .. ▸ h)⟩
    · exact Or.inl (beq_iff_eq.mp h)
  have found : ∀ y ∈ p.says, ∃ z ∈ r.says, y.same facts z = true := fun y hy => List.any_eq_true.mp (List.all_eq_true.mp h3 y hy)
  refine ⟨⟨quiet, fun y hy => ?_, fun b hb => ⟨List.contains_iff_mem.mp (List.all_eq_true.mp h4 b hb), elo, elen⟩⟩, fun g y hy => ?_⟩
  · obtain ⟨z, hz, e⟩ := found y hy
    refine ⟨z, hz, fun x c so => ?_⟩
    rw [elo] at so
    rcases same e with rfl | ⟨a, b, rfl, rfl, e'⟩
    · cases y with
      | words ids => exact fun i hi => by rw [← den_ext hw ext (wp.says _ hy i (List.mem_of_getElem? hi))]; exact so i hi
      | _ => exact so
    · simp only [Says.so] at so ⊢; rw [e']; exact so
  · obtain ⟨z, hz, e⟩ := found y hy
    have := g z hz
    rw [Piece.ev_hi, elo, elen, ← Piece.ev_hi] at this
    rcases same e with rfl | ⟨a, b, rfl, rfl, e'⟩
    · exact this
    · simp only [Says.good] at this ⊢; rw [e']; exact this

/-- Where a piece is the newest that has a byte, none of those before it has the byte. -/
theorem newest_at {ρ : Nat → Int} {a : Area} {x : Int} : ∀ {ps : List Piece} {p : Piece}, newest ρ a x ps = some p → ∃ k, ps[k]? = some p ∧ newest ρ a x (ps.take k) = none
  | [], _, h => nomatch h
  | q :: older, p, h => by
    by_cases hq : q.has ρ a x
    · rw [newest_cons_has hq] at h; exact ⟨0, h, rfl⟩
    · rw [newest_cons_not hq] at h
      obtain ⟨k, h1, h2⟩ := newest_at h
      exact ⟨k + 1, h1, by rw [List.take_succ_cons, newest_cons_not hq]; exact h2⟩

/-- What `first` holds of memory is so where `s` is seen to hold it too, and so are its marks. What is so of a thing wherever it was written is not seen
from `s` for a piece that lies under others: it has to be known. -/
theorem writtenMatches_sound {first : Sym} (H : Holds ctx s0 ρ s st) (wff : WF ctx first) (hm : writtenMatches first s = true)
    (ext : Ext first.terms s.terms) (good : ∀ p ∈ first.mem, p.good ctx s0 ρ ∧ ∀ o b, (o, 0, b) ∈ p.bounds → 0 < b) :
    MemOk ctx s0 ρ first.terms first.mem st.mem ∧ ∀ m, MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ first.mem m := by
  refine H.pieces.follows (fun a x p hp => ?_) good
  obtain ⟨k, hk, older⟩ := newest_at hp
  obtain ⟨mp, area, h1, h2⟩ := newest_mem hp
  have none_fell := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp (List.isEmpty_iff.mp hm)) (p, k) (List.mem_zipIdx_iff_getElem?.mpr hk)
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at none_fell
  obtain ⟨before, all⟩ := stretches_sound (a := p.area) H.facts (first.mem.take k) p.lo p.hi
  obtain ⟨t, mt, t1, t2⟩ := all x h1 h2
  have ht := List.all_eq_true.mp none_fell t mt
  cases hq : t.piece with
  | some q => have := (before t mt).2.2 q hq x t1 t2; rw [area, older] at this; cases this
  | none =>
    simp only [hq, Option.isSome_none, Bool.false_or] at ht
    obtain ⟨now, all⟩ := stretches_sound (a := p.area) H.facts s.mem t.lo t.hi
    obtain ⟨u, mu, u1, u2⟩ := all x t1 t2
    have hu := List.all_eq_true.mp ht u mu
    cases hr : u.piece with
    | none =>
      simp only [hr, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hu
      refine Or.inl fun t => ?_
      rcases t with t | t | t
      · exact t hu.1.1
      · exact t hu.1.2
      · rw [hu.2] at t; cases t
    | some r =>
      simp only [hr] at hu
      have hn := (now u mu).2.2 r hr x u1 u2
      exact Or.inr ⟨r, area ▸ hn, (Piece.saidBy_sound H.facts wff.words.table ext (wff.pieces p mp) hu).1⟩

private theorem arriveCommon_checks {ctx : Ctx} {kind vecMsg : String} {pl : Place} {first s s1m : Sym} {items rm : Items}
    (hc : arriveCommon ctx kind vecMsg pl first s items = .ok (s1m, rm)) :
    (∀ r, pl.keep.contains r = true → s.reg r = first.reg r) ∧
    writtenMatches first s = true ∧
    frameVarsPresent pl.frameVars s = true ∧
    (∀ r ∈ first.vecIntact, r ∈ s.vecIntact) ∧
    (first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) = true ∧
    tabExtCheck first.tab s.tab = true ∧
    placeShown ctx kind pl s items = .ok (s1m, rm) := by
  unfold arriveCommon at hc
  cases hfind : pl.keep.find? (fun r => s.reg r != first.reg r) with
  | some _ => simp only [hfind] at hc; exact (refuse_ok hc).elim
  | none =>
    simp only [hfind] at hc
    cases h1 : (first.q.regq.all s.q.regq.contains) with
    | false => simp only [h1, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h3 : writtenMatches first s with
    | false => simp only [h3, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h5 : frameVarsPresent pl.frameVars s with
    | false => simp only [h5, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h6 : (first.vecIntact.all s.vecIntact.contains) with
    | false => simp only [h6, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h7 : (first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) with
    | false => simp only [h7, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h7, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h8 : tabExtCheck first.tab s.tab with
    | false => simp only [h8, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h8, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    refine ⟨fun r hr => ?_, rfl, rfl, fun r m => List.contains_iff_mem.mp (List.all_eq_true.mp h6 r m), rfl, rfl, hc⟩
    have := List.find?_eq_none.mp hfind r (List.contains_iff_mem.mp hr)
    by_cases c : s.reg r = first.reg r
    · exact c
    · exact absurd (bne_iff_ne.mpr c) this

/-- A path that comes to a place where paths have come before comes there in a state of which the place says what
it says, and in which what it keeps is as it was. -/
theorem arriveCommon_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind vecMsg : String}
    {first s' : Sym} {items rest : Items} {ρb : Nat → Int}
    (h : arriveCommon ctx kind vecMsg pl first s items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first)
    (ha : Agree first.nvars ρb ρ) (good : ∀ p ∈ first.mem, p.good ctx s0 ρ ∧ ∀ o b, (o, 0, b) ∈ p.bounds → 0 < b) :
    AtPlace ctx pl s0 first ρb ρ st ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st) ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnvB s.nvars (placeEnv ctx pl s) ∧ semEnv ctx s0 ρ' (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
  obtain ⟨hkeep, hout, hfr, hvi, hveq, htab, hshown⟩ := arriveCommon_checks h
  have ext := tabExtCheck_sound htab
  have hkv : ∀ r ids, first.vec.lookup r = some ids → ∀ j, j < ids.length →
      st.vec r j = den (inpOf ctx s0) ρ first.terms (ids.getD j 0) := by
    intro r ids hlf j hj
    have hmem := frameLookup_mem hlf
    have hslk : s.vec.lookup r = some ids := beq_iff_eq.mp (List.all_eq_true.mp hveq (r, ids) hmem)
    have hlt := (wff.words.vec r ids hlf).2 _ (List.getElem_mem hj)
    have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
    rw [H.words.vec r ids hslk j hj, heq]
    exact den_ext wff.words.table ext hlt
  obtain ⟨ρ', c, says, _, hpm⟩ := placeShown_sound E pl hn hshown hfr H wf
  have envb := placeEnv_bounded pl wf hn hfr
  obtain ⟨written, Mw⟩ := writtenMatches_sound H wff hout ext good
  exact ⟨⟨ha, H.entry, (fun r hr hk => by rw [← hkeep r hk]; exact H.reg r hr), H.small,
      written, frameSlots_of E H hfr, H.mem, says,
      fun r hr => H.vecIntact r (hvi r hr), hkv⟩,
    fun Mm => ⟨hpm Mm, Mw _ Mm⟩,
    ρ', c, envb, by rw [← semEnv_agree envb c.agree]; exact semEnv_placeEnv E pl H hn hfr⟩

/-- The verifier's work when a path comes again to a place (`was`: what the place keeps was so when a path came there before): of the state of the machine there the place
says what it says, and the place's number there is less than `d` was. -/
theorem arrive_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {first s : Sym} {d : Row} {items : Items} {r : Unit × Items} {ρ : Nat → Int} {st : State}
    (h : arrive ctx pl first d s items = .ok r) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first) (hd : bounded s.nvars d)
    {mem : Nat → Byte} (was : MemOk ctx s0 ρ first.terms first.mem mem) :
    AtPlace ctx pl s0 first ρ ρ st ∧
    (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st) ∧
    ∃ n : Int, Value ctx.defs (placeVals ctx pl s0 st) pl.decreases (.int n) ∧ n + 1 ≤ ev ρ d := by
  unfold arrive at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨at_, hpm, ρ1, c1, envb, env1⟩ := arriveCommon_sound E pl hn hc H wf wff (Agree.refl _ _) fun p hp => ⟨was.good p hp, fun _ _ hb => was.zero hp hb⟩
  obtain ⟨⟨dres, s2⟩, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨ρ2, c2, sem, bd⟩ := seval_sound E _ pl.decreases e2 c1.holds c1.wf (envb.mono c1.mono) (placeEnv_valid pl s)
  have env2 : semEnv ctx s0 ρ2 (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    rw [← semEnv_agree (envb.mono c1.mono) c2.agree]; exact env1
  refine ⟨at_, hpm, ?_⟩
  cases dres with
  | list _ | tail _ _ | bit _ => exact (refuse_ok h).elim
  | val v =>
    cases v with
    | lin d' =>
      simp only at h
      have g := entail_sound h ρ2 c2.holds.facts
      simp only [ev_sub, ev_const] at g
      rw [env2] at sem
      refine ⟨ev ρ2 d', sem, ?_⟩
      rw [ev_agree hd (c1.then c2).agree]
      omega
    | _ => exact (refuse_ok h).elim

/-! ## Acyclic mid-function join places -/

mutual
theorem svalScoped_bounded {n : Nat} : ∀ (v : SVal), svalScoped n v = true → v.bounded n
  | .lin r, h | .word r, h => by simpa [svalScoped, SVal.bounded, bounded] using h
  | .words v, h => svalScoped_bounded v h
  | .items l, h => svalListScoped_bounded l h
  | .region _, _ => trivial
  | .slice _ o l, h => by
    simp only [svalScoped, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | .bool _, _ => trivial
  | .seq _ _ args _, h => svalArgsScoped_bounded args h
  | .inRun _, _ => trivial
  | .put base o v, h => by
    simp only [svalScoped, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨svalScoped_bounded base h.1.1, h.1.2, h.2⟩
  | .mutCall _ _ args, h => svalListScoped_bounded args h

theorem svalListScoped_bounded {n : Nat} : ∀ (args : List SVal), svalListScoped n args = true → SVal.boundedList n args
  | [], _ => trivial
  | v :: rest, h => by
    simp only [svalListScoped, Bool.and_eq_true] at h
    exact ⟨svalScoped_bounded v h.1, svalListScoped_bounded rest h.2⟩

theorem svalArgsScoped_bounded {n : Nat} : ∀ (args : List (Option SVal)), svalArgsScoped n args = true → SVal.boundedArgs n args
  | [], _ => trivial
  | none :: rest, h => svalArgsScoped_bounded rest h
  | some v :: rest, h => by
    simp only [svalArgsScoped, Bool.and_eq_true] at h
    exact ⟨svalScoped_bounded v h.1, svalArgsScoped_bounded rest h.2⟩
end

/-- What is left of a piece in a scope speaks only of what is there. -/
theorem Piece.scoped_wf (n t : Nat) (p : Piece) : (p.scoped ctx n t).wf n t := by
  unfold Piece.scoped
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, h.2, fun y hy => ?_⟩
    obtain ⟨_, hy⟩ := List.mem_filter.mp hy
    cases y with
    | num r => exact (of_decide_eq_true hy : r.coeff.length ≤ n)
    | words ids => exact fun i hi => of_decide_eq_true (List.all_eq_true.mp hy i hi)
    | value v st => obtain ⟨h1, h2⟩ := Bool.and_eq_true .. ▸ hy; exact ⟨svalScoped_bounded v h1, (of_decide_eq_true h2 : st.coeff.length ≤ n)⟩
    | made l by_ st =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true .. ▸ hy
      obtain ⟨h0, h1⟩ := Bool.and_eq_true .. ▸ h1
      refine ⟨fun nv m => svalScoped_bounded nv.2 (List.all_eq_true.mp h0 nv m), fun f args e => ?_, (of_decide_eq_true h2 : st.coeff.length ≤ n)⟩
      subst e
      exact SVal.boundedList_iff.mp (svalListScoped_bounded args h1)
  · split <;> exact ⟨bounded_const _ _, bounded_const _ _, nofun⟩

theorem joinFirst_props {ctx : Ctx} {base s first : Sym} {pl : Place}
    (hj : joinFirst ctx base s pl = some first) (wfb : WF ctx base) :
    SameKnown base first ∧ (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first := by
  unfold joinFirst at hj
  let firstTab := if pl.keepVec.isEmpty then base.tab else tabPrefixBounded base.nvars s.tab
  let keptVec := keptVecOf pl.keepVec firstTab.arr.size s.vec
  let normRow (r : Row) : Row := match constOf s.facts r with | some k => Lin.const k | none => r
  let mem0 := (pl.remembers ctx s.facts (s.outputs (pl.carries ctx)).mem).map fun q =>
    ({ q with lo := normRow q.lo, says := q.says.map fun x => match x with | .num r => if q.area == .frame then x else .num (normRow r) | x => x } : Piece).scoped ctx base.nvars firstTab.arr.size
  let mem := (mem0.zipIdx.filter fun (q, k) =>
    let over := stretches s.facts q.area (mem0.take k) q.lo q.hi
    over.any (·.piece.isNone) || base.mem.contains q && over.all fun t => t.piece.any fun r => r.num?.isSome && Lin.isConst r.len == some 1).map (·.1)
  change (if !(pl.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)) ||
      !(pl.frameKeep.all fun o => (cellAt { base with mem := mem } o).isSome) ||
      !(pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) ||
      !(pl.keepVec.all fun r => keptVec.any fun kv => kv.1 == r) ||
      !pl.keep.contains RSP || pl.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
      !frameVarsPresent pl.frameVars s then none
    else some { base with
      reg := fun r => if pl.keep.contains r then s.reg r else base.reg r,
      mem := mem,
      tab := firstTab,
      vec := keptVec,
      vecIntact := base.vecIntact.filter s.vecIntact.contains,
      q := { regq := placeQuiet ctx pl s.q.regq } }) = some first at hj
  split at hj
  · cases hj
  · next hguard =>
    injection hj with hf
    have hkept : ∀ r, pl.keep.contains r = true → r < ctx.nreg ∧ bounded base.nvars (s.reg r) := by
      intro r hr
      have hall : (pl.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)) = true := by
        cases hx : (pl.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)) with
        | true => rfl
        | false => exfalso; apply hguard; simp [hx]
      have h1 := List.all_eq_true.mp hall r (List.contains_iff_mem.mp hr)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1
    have hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg := by
      intro ⟨n, r⟩ m
      by_cases c : r < ctx.nreg
      · exact c
      · exfalso; apply hguard
        have hany : (pl.names.any fun x => decide (ctx.nreg ≤ x.2)) = true :=
          List.any_eq_true.mpr ⟨(n, r), m, by simp only [decide_eq_true_eq]; omega⟩
        simp [hany]
    have htabOk : (pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) = true := by
      cases hx : (pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) with
      | true => rfl
      | false => exfalso; apply hguard; simp [hx]
    have htabProps : Ext base.terms firstTab.list ∧ WFT firstTab.list ∧
        (∀ (j : Nat) (r : Row), firstTab.list[j]? = some (Node.atom r) → bounded base.nvars r) ∧
        (∀ (j a k : Nat), firstTab.list[j]? = some (Node.shift .rotr a k) → k ≤ 32) := by
      cases he : pl.keepVec.isEmpty with
      | true =>
        have hft : firstTab = base.tab := by simp [firstTab, he]
        rw [hft]
        exact ⟨Ext.refl _, wfb.words.table, wfb.words.atoms, wfb.words.rotrs⟩
      | false =>
        simp only [he, Bool.false_or, Bool.and_eq_true] at htabOk
        have h1 := tabExtCheck_sound htabOk.1
        have ⟨h2, h3, h4⟩ := tabAllOk_sound htabOk.2
        exact ⟨h1, h2, h3, h4⟩
    obtain ⟨hext, hwft, hatoms, hrotrs⟩ := htabProps
    subst hf
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hext⟩, hnames, ?_⟩
    refine { wfb with
      reg := ?_
      words := ⟨hwft, hatoms, ?_, hrotrs⟩
      known := fun k m => Known.wf_mono (Nat.le_refl _) hext.le (wfb.known k m)
      pieces := fun q m => ?_ }
    · intro r hr
      show bounded base.nvars (if pl.keep.contains r = true then s.reg r else base.reg r)
      split
      · next hk => exact (hkept r hk).2
      · exact wfb.reg r hr
    · intro x ids hlk
      show (ids.length = 4 ∨ ids.length = 16) ∧ ∀ i ∈ ids, i < firstTab.list.length
      have ⟨_, hlen, hlt⟩ := keptVecOf_mem (frameLookup_mem hlk)
      exact ⟨hlen, fun i hi => by simpa [Tab.list] using hlt i hi⟩
    · obtain ⟨⟨q', _⟩, mf, rfl⟩ := List.mem_map.mp (show q ∈ mem from m)
      obtain ⟨q0, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mf).1))
      have := Piece.scoped_wf (ctx := ctx) base.nvars firstTab.arr.size
        { q0 with lo := normRow q0.lo, says := q0.says.map fun x => match x with | .num r => if q0.area == .frame then x else .num (normRow r) | x => x }
      exact ⟨this.lo, this.len, fun y hy => Says.wf_mono (Nat.le_refl _) (by simp [Sym.terms, Tab.list]) (this.says y hy)⟩

theorem generalizeJoin_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {base s first : Sym} {gs : List Sym} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (hj : joinFirst ctx base s pl = some first)
    (h : generalizeJoin ctx pl first items = .ok (gs, rest))
    (Hb : Holds ctx s0 ρb base stb) (wfb : WF ctx base) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ first.nvars = base.nvars ∧ WF ctx first ∧
    ∀ ρ' st', AtPlace ctx pl s0 first ρb ρ' st' →
      ∃ g ∈ gs, ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
        (PlaceMarksOk ctx pl s0 first ρ' st' → MemMarksOk ctx s0 ρ'' g.mem st'.marks.mem) ∧
        WF ctx g ∧ base.nvars ≤ g.nvars ∧ Agree base.nvars ρ' ρ'' := by
  obtain ⟨same, hnames, wff⟩ := joinFirst_props hj wfb
  unfold generalizeJoin at h
  obtain ⟨⟨g0, gs'⟩, _, hbg, hpure⟩ := V.bind_ok h
  cases V.pure_ok hpure
  refine ⟨hnames, same.nvars, wff, fun ρ' st' A => ?_⟩
  obtain ⟨_, g, mg, wg, _, lef, ρ'', Hg, ag, _, hM⟩ := buildGeneralPlace_sound E pl hnames hbg wfb wff same Hb A
  exact ⟨g, mg, ρ'', Hg, hM, wg, same.nvars ▸ lef, same.nvars ▸ ag⟩

theorem generalizeJoin_two_sound {ctx : Ctx} {p : Program} {a0 b0 : State}
    (Ea : Setting ctx p a0) (Eb : Setting ctx p b0) (pl : Place) (ok : String → Bool)
    {base s first : Sym} {gs : List Sym} {items rest : Items} {ρab ρbb : Nat → Int} {stab stbb : State}
    (hj : joinFirst ctx base s pl = some first)
    (h : generalizeJoin ctx pl first items = .ok (gs, rest))
    (Hba : Holds ctx a0 ρab base stab) (Hbb : Holds ctx b0 ρbb base stbb) (wfb : WF ctx base)
    (hclean : ∀ e ∈ pl.facts, e.hasOr = true → e.namesOk ok [] = true) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ first.nvars = base.nvars ∧ WF ctx first ∧
    ∀ ρa' ρb' sta' stb',
      AtPlace ctx pl a0 first ρab ρa' sta' → AtPlace ctx pl b0 first ρbb ρb' stb' →
      (∀ x, ok x = true → (placeVals ctx pl a0 sta').lookup x = (placeVals ctx pl b0 stb').lookup x) →
      ∃ g ∈ gs,
        (∃ ρa'', Holds ctx a0 ρa'' g sta' ∧
          (PlaceMarksOk ctx pl a0 first ρa' sta' → MemMarksOk ctx a0 ρa'' g.mem sta'.marks.mem) ∧
          WF ctx g ∧ base.nvars ≤ g.nvars ∧ Agree base.nvars ρa' ρa'') ∧
        (∃ ρb'', Holds ctx b0 ρb'' g stb' ∧
          (PlaceMarksOk ctx pl b0 first ρb' stb' → MemMarksOk ctx b0 ρb'' g.mem stb'.marks.mem) ∧
          Agree base.nvars ρb' ρb'') := by
  obtain ⟨same, hnames, wff⟩ := joinFirst_props hj wfb
  unfold generalizeJoin at h
  obtain ⟨⟨g0, gs'⟩, _, hbg, hpure⟩ := V.bind_ok h
  cases V.pure_ok hpure
  refine ⟨hnames, same.nvars, wff, fun ρa' ρb' sta' stb' Aa Ab hag => ?_⟩
  obtain ⟨_, g, mg, wg, _, lef, ⟨ρa'', Ha, aga, _, hMa⟩, ⟨ρb'', Hb, agb, _, hMb⟩⟩ :=
    buildGeneralPlace_two_sound Ea Eb pl ok hnames hbg wfb wff same Hba Hbb hclean Aa Ab hag
  exact ⟨g, mg, ⟨ρa'', Ha, hMa, wg, same.nvars ▸ lef, same.nvars ▸ aga⟩, ⟨ρb'', Hb, hMb, same.nvars ▸ agb⟩⟩

theorem arriveJoin_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {first s : Sym} {items : Items} {r : Unit × Items} {ρb ρ : Nat → Int} {st : State}
    (h : arriveJoin ctx pl first s items = .ok r) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first)
    (ha : Agree first.nvars ρb ρ) :
    AtPlace ctx pl s0 first ρb ρ st ∧
    (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st) := by
  unfold arriveJoin at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  split at h
  · next hs =>
    have ext := tabExtCheck_sound (arriveCommon_checks hc).2.2.2.2.2.1
    obtain ⟨at_, hpm, _⟩ := arriveCommon_sound E pl hn hc H wf wff ha fun p hp => by
      -- each thing that `first` says this path says too
      have said := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp hs) p hp
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at said
      rcases said with ⟨e1, e2⟩ | said
      · exact ⟨fun y hy => by rw [e1] at hy; (cases hy), fun o b hb => by rw [e2] at hb; (cases hb)⟩
      · obtain ⟨q, hq, hs⟩ := List.any_eq_true.mp said
        obtain ⟨F, g⟩ := Piece.saidBy_sound (ctx := ctx) (s0 := s0) H.facts wff.words.table ext (wff.pieces p hp) (Bool.and_eq_true .. ▸ hs).2
        exact ⟨g (H.pieces.good q hq), fun o b hb => H.pieces.zero hq (F.bounds _ hb).1⟩
    exact ⟨at_, hpm⟩
  · exact (refuse_ok h).elim

end Ode
