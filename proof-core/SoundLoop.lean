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

/-- The value of one `at` binding of a place in machine state `st`. -/
def placeAtVal (ctx : Ctx) (s0 st : State) : String × (String ⊕ Int) × Nat × Nat × Bool → String × Val
  | (x, arr, off, sz, _) =>
    let v := match placeAt ctx arr off sz with
      | some (a, lo) => load st.mem (a.addr ctx s0 lo) sz
      | none => 0
    (x, Val.int v)

/-- The names of a place without `pl.places`, in machine state `st`. -/
def placeEnvVals (ctx : Ctx) (pl : Place) (s0 st : State) : List (String × Val) :=
  pl.names.map (fun nr => (nr.1, Val.int (st.reg nr.2))) ++
  pl.frameVars.map (fun no => (no.1, Val.int (load st.mem ((s0.reg RSP : Int) + no.2).toNat 8))) ++
  ctx.contract.env s0

/-- The names of a place as values, in a state of the machine there: a name the place gives is what its
array element, register or stack slot holds; the contract's names are what they were at entry. -/
def placeVals (ctx : Ctx) (pl : Place) (s0 st : State) : List (String × Val) :=
  pl.places.map (placeAtVal ctx s0 st) ++ placeEnvVals ctx pl s0 st

theorem placeAt_inside {ctx : Ctx} {arr : String ⊕ Int} {off sz : Nat} {a : Area} {lo : Int}
    (h : placeAt ctx arr off sz = some (a, lo)) (s0 : State) :
    validWidth sz = true ∧ 0 < sz ∧ sz ≤ 8 ∧ 256 ^ sz ≤ M64 ∧ ∀ k < sz, a.inside ctx s0 (lo + k) := by
  unfold placeAt arrayAt at h
  obtain ⟨⟨a0, base, n⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next hc =>
    injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨hvw, hle⟩ := Bool.and_eq_true .. ▸ hc
    obtain ⟨m, rfl, hle⟩ : ∃ m, n = .const m ∧ off + sz ≤ m := by
      cases n with
      | reg _ => cases hle
      | const m => exact ⟨m, rfl, of_decide_eq_true hle⟩
    have hsz : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 := by simp only [validWidth, Bool.or_eq_true, beq_iff_eq] at hvw; omega
    have hpos : 0 < sz := by rcases hsz with rfl | rfl | rfl | rfl <;> decide
    have hle8 : sz ≤ 8 := by rcases hsz with rfl | rfl | rfl | rfl <;> decide
    have hpow : 256 ^ sz ≤ M64 := by rcases hsz with rfl | rfl | rfl | rfl <;> decide
    refine ⟨hvw, hpos, hle8, hpow, fun k hk => ?_⟩
    cases arr with
    | inl run =>
      obtain ⟨⟨w, len⟩, hf, heq⟩ := Option.map_eq_some_iff.mp ha
      cases heq
      obtain ⟨r, _, hw⟩ := findOutNamed_spec hf
      simp only [Nat.sub_zero] at hw
      exact ⟨run, r, .const m, hw, by omega, by show _ < (m : Int); omega⟩
    | inr o =>
      dsimp only at ha
      split at ha
      · next ho =>
        cases ha
        have := Contract.stack_le_stackAt ctx.contract s0
        exact ⟨by omega, by omega⟩
      · cases ha
  · cases h

theorem wholeAt_mem {facts : Facts} {a : Area} {lo hi : Row} {mem : List Piece} {p : Piece} (h : wholeAt facts a lo hi mem = some p) : p ∈ mem := by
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
    semEnv ctx s0 ρ (placeEnv ctx pl s) = placeEnvVals ctx pl s0 st := by
  have h2 := semEnv_symEnv ctx s0 ρ H.entry
  unfold semEnv at h2 ⊢
  unfold placeEnv placeEnvVals localEnv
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

/-- What a place says of an array, of a state of the machine there: from byte `lo` to before byte `hi` the array holds the bytes with the same numbers of what
stands there. It is one given to write, or lies in the frame, and has room for them. Where the place says that this is all of it, that has `hi` bytes. -/
def ArraySays (ctx : Ctx) (pl : Place) (s0 st : State) (c : PlaceArray) : Prop :=
  ∃ (a : Area) (o : Int) (n : RegionLen) (lo hi : Int),
    c.place ctx = some (a, o, n) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int lo) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int hi) ∧ 0 ≤ lo ∧ hi ≤ n.val s0 ∧
    (∀ j : Nat, lo ≤ j → (j : Int) < hi → ByteOf ctx (placeVals ctx pl s0 st) c.what j (st.mem (a.addr ctx s0 (o + j))).val) ∧
    (c.all = true → ∃ mem : Nat → Byte, Value ctx.defs (placeVals ctx pl s0 st) c.what (.bytes ((List.range hi.toNat).map fun k => (mem k).val)))

/-- `y` is the address of a byte that the place speaks of. -/
def PlaceArray.byte (ctx : Ctx) (pl : Place) (s0 st : State) (c : PlaceArray) (y : Nat) : Prop :=
  ∃ (a : Area) (o : Int) (n : RegionLen) (k z : Int) (i : Nat), c.place ctx = some (a, o, n) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int k) ∧
    Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int z) ∧ k ≤ i ∧ (i : Int) < z ∧ y = a.addr ctx s0 (o + i)

/-- Where the place says that these bytes may show in the trace, none of them has a mark. -/
def ArrayQuiet (ctx : Ctx) (pl : Place) (s0 st : State) (c : PlaceArray) : Prop := c.quiet = true → ∀ y, c.byte ctx pl s0 st y → st.marks.mem y = false

/-- What the clauses of a place say of the marks is so. -/
def PlaceClean (ctx : Ctx) (pl : Place) (s0 st : State) : Prop :=
  (∀ c ∈ pl.arrays, ArrayQuiet ctx pl s0 st c) ∧
  (∀ x arr off sz q, (x, arr, off, sz, q) ∈ pl.places → atQuiet ctx q = true → ∀ a lo, placeAt ctx arr off sz = some (a, lo) →
    ∀ j < sz, st.marks.mem (a.addr ctx s0 (lo + j)) = false)

/-- The marks at a place: as its clauses say, and of memory as it was in `first`. -/
def PlaceMarksOk (ctx : Ctx) (pl : Place) (s0 : State) (first : Sym) (ρ : Nat → Int) (st : State) : Prop :=
  PlaceClean ctx pl s0 st ∧ MemMarksOk ctx s0 ρ first.mem st.marks.mem

/-- From where such an array begins, as many bytes as there may be lie in its area. -/
theorem PlaceArray.place_inside {ctx : Ctx} {c : PlaceArray} {a : Area} {o : Int} {n : RegionLen} (h : c.place ctx = some (a, o, n)) (s0 : State) {x : Int} (h1 : o ≤ x) (h2 : x < o + n.val s0) :
    a.inside ctx s0 x := by
  unfold PlaceArray.place arrayAt at h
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
      simp only [RegionLen.val] at h2
      exact ⟨by omega, by omega⟩
    · cases h

/-- How long such an array is, as a row. -/
theorem PlaceArray.place_row {ctx : Ctx} {c : PlaceArray} {a : Area} {o : Int} {n : RegionLen} (h : c.place ctx = some (a, o, n)) {ρ : Nat → Int} {s0 : State}
    (entry : ∀ r, r < ctx.nreg → ρ r = s0.reg r) : ev ρ n.row = n.val s0 := by
  refine RegionLen.ev_row entry n fun r w e => ?_
  unfold PlaceArray.place arrayAt at h
  split at h
  · obtain ⟨⟨w, k⟩, hf, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    obtain ⟨_, _, hw⟩ := findOutNamed_spec hf
    exact outs_reg_lt (List.mem_of_getElem? hw) e
  · split at h
    · cases h; cases e
    · cases h

/-- Where all is said, it is said from the first byte on. -/
theorem PlaceArray.whole_spec {ctx : Ctx} {c : PlaceArray} {a : Area} {o : Int} {n : Nat} (h : c.whole ctx = some (a, o, n)) :
    c.all = true ∧ c.lo = .num 0 ∧ c.hi = .num n ∧ ∃ room : Nat, c.place ctx = some (a, o, .const room) ∧ n ≤ room := by
  unfold PlaceArray.whole at h
  split at h
  next a' o' room z hall hp hlo hhi =>
    split at h
    next hc => cases h; exact ⟨hall, hlo, by rw [hhi, Int.toNat_of_nonneg hc.1], room, hp, by omega⟩
    next => cases h
  next => cases h

theorem PlaceArray.said_sound {p : Program} (E : Setting ctx p s0) {pl : Place} {env names : List (String × SVal)} {vals : List (String × Val)} {x : SExpr}
    {c : PlaceArray} {at_ : Area × Int × RegionLen} {L M : Row} {l : Each} {by_ : Option (String × List SVal)} {s3 : Sym} {items rest : Items}
    (h : c.said ctx env names x s items = .ok ((at_, L, M, l, by_, s3), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env) (env0 : semEnv ctx s0 ρ env = placeVals ctx pl s0 st)
    (namesb : EnvB s.nvars names) (namesv : EnvV ctx s0 ρ names) (names0 : semEnv ctx s0 ρ names = vals) :
    ∃ ρ3, Carried ctx s0 ρ s ρ3 s3 st ∧ c.place ctx = some at_ ∧ bounded s3.nvars L ∧ bounded s3.nvars M ∧
      Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int (ev ρ3 L)) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int (ev ρ3 M)) ∧
      l.Is ctx s0 ρ3 1 vals x ∧ l.Ok ctx s0 ρ3 s3.nvars by_ := by
  unfold PlaceArray.said at h
  cases hfo : c.place ctx with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some at0 =>
    simp only [hfo] at h
    obtain ⟨⟨rlo, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨L0, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨rhi, s4⟩, _, e3, h⟩ := V.bind_ok h
    obtain ⟨⟨M0, s5⟩, _, e4, h⟩ := V.bind_ok h
    obtain ⟨⟨l0, by0, s6⟩, _, e5, h⟩ := V.bind_ok h
    obtain ⟨ρ2, c2, _, _, bL, vlo⟩ := number_sound E envb envv (Carried.here H wf) e1 e2
    obtain ⟨ρ5, c5, a5, le5, bM, vhi⟩ := number_sound E envb envv c2 e3 e4
    rw [env0] at vlo vhi
    obtain ⟨ρ3, c3, is, more⟩ := eachOf_sound E LIST e5 (.inl rfl) c5.holds c5.wf (namesb.mono c5.mono) (namesv.agree namesb c5.agree)
    have c13 := c5.then c3
    have hp := V.pure_ok h
    injection hp with hp _
    injection hp with hat hp; injection hp with hL hp; injection hp with hM hp
    injection hp with hl hp; injection hp with hby hs3
    subst hat hL hM hl hby hs3
    refine ⟨ρ3, c13, rfl, bounded_mono (Nat.le_trans le5 c3.mono) bL, bounded_mono c3.mono bM, ?_, ?_, ?_, more⟩
    · rw [← ev_agree bL (Agree.trans le5 a5 c3.agree)]; exact vlo
    · rw [← ev_agree bM c3.agree]; exact vhi
    · rw [← names0, semEnv_agree namesb c13.agree]; exact is

/-- Steps that leave the mutable runs as they are leave them so one after another. -/
theorem fold_shape {α : Type} {f : Sym → α → V Sym} (each : ∀ {s s' : Sym} {a : α} {items rest : Items}, f s a items = .ok (s', rest) → s'.shape = s.shape) :
    ∀ (l : List α) {s s' : Sym} {items rest : Items}, fold f s l items = .ok (s', rest) → s'.shape = s.shape
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    exact (fold_shape each more h).trans (each e1)

private theorem PlaceArray.said_shape {ctx : Ctx} {env names : List (String × SVal)} {x : SExpr} {s s3 : Sym} {c : PlaceArray} {at_ : Area × Int × RegionLen} {L M : Row} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items}
    (h : c.said ctx env names x s items = .ok ((at_, L, M, l, by_, s3), rest)) : s3.shape = s.shape := by
  unfold PlaceArray.said at h
  cases hfo : c.place ctx with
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
  | run v j size =>
    simp only [Listed.show1] at h
    obtain ⟨⟨n, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨x, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    exact here h ((readArray_shape (opener_shape DEEP) h2).trans (loadIn_shape _ h1))
  | alike l j => simp only [Listed.show1] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl
  | fact within goal =>
    cases within with
    | some within => simp only [Listed.show1] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl
    | none => simp only [Listed.show1] at h; obtain ⟨s1, _, h1, h⟩ := V.bind_ok h; exact here h (specGoal_shape SPEC_FUEL h1)
  | part lo hi =>
    simp only [Listed.show1] at h
    vsplit at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
      split at h
      · obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact here h rfl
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

/-- What is to be shown of an array of which a place says a part of a list, taken apart. -/
theorem listStart_spec {ctx : Ctx} {pl : Place} {env names : List (String × SVal)} {x : SExpr} {s s1 : Sym} {c : PlaceArray} {m : Listed} {owed : List Owed} {items rest : Items}
    (h : listStart ctx pl env names x s c items = .ok (((m, owed), s1), rest)) :
    ∃ n L M by_ r1, owed = [.part (Lin.add (Lin.const m.o) L) (Lin.add (Lin.const m.o) M)] ∧
      (c.quiet = true → quietAt s1.facts m.a (Lin.add (Lin.const m.o) L) (Lin.add (Lin.const m.o) M) s1.mem = true) ∧
      c.said ctx env names x s items = .ok (((m.a, m.o, n), L, M, m.list, by_, s1), r1) ∧
      (∀ ρ : Nat → Int, (∀ f ∈ s1.facts, f.holds ρ) → 0 ≤ ev ρ L ∧ ev ρ M ≤ (m.list.n * m.list.eb : Nat) ∧ ev ρ M ≤ ev ρ n.row) ∧
      (∃ q, m.before s1 (Lin.add (Lin.const m.o) L) = some (q, 0)) ∧ ∃ q, m.before s1 (Lin.add (Lin.const m.o) M) = some (q, 0) := by
  unfold listStart at h
  obtain ⟨⟨⟨a, o, n⟩, L, M, l, by_, s2⟩, r1, eh, h⟩ := V.bind_ok h
  dsimp only at h
  split at h
  next => exact (refuse_ok h).elim
  next hw =>
  obtain ⟨_, r2, g1, h⟩ := V.bind_ok h
  obtain ⟨g2, _, h⟩ : (∀ ρ : Nat → Int, (∀ f ∈ s2.facts, f.holds ρ) → ev ρ M ≤ (l.n * l.eb : Nat) ∧ ev ρ M ≤ ev ρ n.row) ∧ ∃ r3, (if c.quiet && !quietAt s2.facts a (Lin.add (Lin.const o) L) (Lin.add (Lin.const o) M) s2.mem
      then refuse (c.mayShow pl) else pure ((⟨a, o, l, false⟩, [.part (Lin.add (Lin.const o) L) (Lin.add (Lin.const o) M)]), s2) : V ((Listed × List Owed) × Sym)) r3 = .ok (((m, owed), s1), rest) := by
    cases n with
    | const k =>
      obtain ⟨_, r3, g2, h⟩ := V.bind_ok h
      refine ⟨fun ρ hf => ?_, r3, h⟩
      have g := entail_sound g2 ρ hf
      rw [ev_sub, ev_const] at g
      show _ ∧ ev ρ M ≤ ev ρ (Lin.const k); rw [ev_const]; omega
    | reg r w =>
      obtain ⟨_, _, g2, h⟩ := V.bind_ok h
      obtain ⟨_, r3, g3, h⟩ := V.bind_ok h
      refine ⟨fun ρ hf => ?_, r3, h⟩
      have g := entail_sound g2 ρ hf; have g' := entail_sound g3 ρ hf
      rw [ev_sub] at g; rw [ev_sub, ev_const] at g'
      exact ⟨by omega, by omega⟩
  split at h
  next => exact (refuse_ok h).elim
  next hq =>
  have := V.pure_ok h; injection this with h _; injection h with h h3; injection h with h1 h2; subst h1 h2 h3
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, not_or] at hw
  have at_ : ∀ t, ¬ ((Listed.mk a o l false).before s1 t).all (fun x => x.2 != 0) = true → ∃ q, (Listed.mk a o l false).before s1 t = some (q, 0) := fun t no => by
    cases hb : (Listed.mk a o l false).before s1 t with
    | none => rw [hb] at no; exact absurd rfl no
    | some qk =>
      obtain ⟨q, k⟩ := qk
      rw [hb] at no
      have : k = 0 := by simpa using no
      exact ⟨q, by rw [this]⟩
  exact ⟨n, L, M, by_, r1, rfl, fun q => by simpa [q] using hq, eh, fun ρ hf => ⟨entail_sound g1 ρ hf, g2 ρ hf⟩, at_ _ hw.1, at_ _ hw.2⟩

theorem arrayStart_shape {ctx : Ctx} {pl : Place} {env : List (String × SVal)} {s s' : Sym} {c : PlaceArray} {res : Option (Listed × List Owed)} {items rest : Items}
    (h : arrayStart ctx pl env s c items = .ok ((res, s'), rest)) : s'.shape = s.shape := by
  have list : ∀ {names x t items}, (do
      let (m, s) ← listStart ctx pl env names x t c
      if c.all && c.whole ctx != some (m.1.a, m.1.o, m.1.list.n * m.1.list.eb) then refuse NOT_THE_END else pure (some m, s) : V (Option (Listed × List Owed) × Sym)) items = .ok ((res, s'), rest) →
      s'.shape = t.shape := fun h => by
    obtain ⟨⟨_, _⟩, _, h1, h⟩ := V.bind_ok h
    dsimp only at h
    split at h
    · exact (refuse_ok h).elim
    · cases V.pure_ok h; obtain ⟨_, _, _, _, _, _, _, eh, _⟩ := listStart_spec h1; exact PlaceArray.said_shape eh
  unfold arrayStart at h
  dsimp only at h
  split at h
  · exact list h
  · cases hwh : c.whole ctx with
    | none => simp only [hwh] at h; exact (refuse_ok h).elim
    | some at_ =>
      obtain ⟨a, o, n⟩ := at_
      rw [hwh] at h
      dsimp only at h
      obtain ⟨words, _, _, h⟩ := V.bind_ok h
      cases words with
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · exact (refuse_ok h).elim
        · split at h
          · exact (refuse_ok h).elim
          · cases V.pure_ok h; exact Sym.touchAt_shape ctx s o n a
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨left, _⟩, _, h1, h⟩ := V.bind_ok h
      cases left with
      | none => rw [← hwh] at h; exact (list h).trans (sameAt_shape h1)
      | some pair =>
        obtain ⟨known, mlist⟩ := pair
        cases mlist with
        | some l => rw [← hwh] at h; exact (list h).trans (sameAt_shape h1)
        | none =>
          dsimp only at h
          split at h
          · exact (refuse_ok h).elim
          · cases V.pure_ok h; exact sameAt_shape h1

theorem arrayShown_shape {ctx : Ctx} {pl : Place} {env : List (String × SVal)} {s s' : Sym} {c : PlaceArray} {items rest : Items} (h : arrayShown ctx pl env s c items = .ok (s', rest)) :
    s'.shape = s.shape := by
  unfold arrayShown at h
  obtain ⟨⟨res, _⟩, _, h1, h⟩ := V.bind_ok h
  cases res with
  | none => cases V.pure_ok h; exact arrayStart_shape h1
  | some => exact (showsIn_shape _ h).trans (arrayStart_shape h1)

/-- What a place says an array holds, where it is shown thing by thing: each byte is that of the list; and where all of the list is shown, its bytes are the
value of what stands there. (`x`, whose names have the values `vals`: what is said, or what that is in the end.) -/
theorem listShown_sound {p : Program} (E : Setting ctx p s0) {pl : Place} {env names : List (String × SVal)} {vals : List (String × Val)} {x : SExpr} {c : PlaceArray} {m : Listed} {owed : List Owed}
    {s1 s' : Sym} {items items1 rest : Items}
    (h1 : listStart ctx pl env names x s c items = .ok (((m, owed), s1), items1)) (h : shows ctx m owed s1 items1 = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env) (env0 : semEnv ctx s0 ρ env = placeVals ctx pl s0 st)
    (namesb : EnvB s.nvars names) (namesv : EnvV ctx s0 ρ names) (names0 : semEnv ctx s0 ρ names = vals) :
    ∃ ρ' n lo hi, Carried ctx s0 ρ s ρ' s' st ∧ c.place ctx = some (m.a, m.o, n) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int lo) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int hi) ∧
      0 ≤ lo ∧ hi ≤ n.val s0 ∧ (∀ j : Nat, lo ≤ j → (j : Int) < hi → ByteOf ctx vals x j (st.mem (m.a.addr ctx s0 (m.o + j))).val) ∧
      (lo = 0 → hi = (m.list.n * m.list.eb : Nat) → Value ctx.defs vals x (.bytes ((List.range (m.list.n * m.list.eb)).map fun k : Nat => (st.mem (m.a.addr ctx s0 (m.o + k))).val))) ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ArrayQuiet ctx pl s0 st c) := by
  obtain ⟨a, o, l, uses⟩ := m
  obtain ⟨n, L, M, by_, r1, rfl, hq, eh, within, ⟨first, whole⟩, last, whole'⟩ := listStart_spec h1
  dsimp only at h hq eh within whole whole'
  obtain ⟨ρ3, c13, hpl, bL, bM, vlo3, vhi3, is, said⟩ := PlaceArray.said_sound E eh H wf envb envv env0 namesb namesv names0
  have be := said.bounded
  have pos : 0 < l.eb := by have := said.width; omega
  obtain ⟨g1, g2, g3⟩ := within ρ3 c13.holds.facts
  rw [PlaceArray.place_row hpl c13.holds.entry] at g3
  obtain ⟨count, isL, _, own⟩ := id is
  have ba : bounded s1.nvars (Lin.add (Lin.const o) L) := bounded_add (bounded_const _ _) bL
  have bz : bounded s1.nvars (Lin.add (Lin.const o) M) := bounded_add (bounded_const _ _) bM
  have ea : ev ρ3 (Lin.add (Lin.const o) L) = o + ev ρ3 L := by rw [ev_add, ev_const]
  have ez : ev ρ3 (Lin.add (Lin.const o) M) = o + ev ρ3 M := by rw [ev_add, ev_const]
  -- the numbers of the first thing, and of the first that is not said
  obtain ⟨k, hk⟩ : ∃ k : Nat, ev ρ3 L = l.eb * k := by
    have at_ := (Listed.before_spec whole c13.holds c13.wf ba).2.2
    dsimp only at at_
    generalize ev ρ3 first = q at at_
    have q0 : 0 ≤ q := Int.not_lt.mp fun lt => by have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < l.eb by omega) lt; omega
    exact ⟨q.toNat, by rw [Int.toNat_of_nonneg q0]; omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Int, ev ρ3 M = l.eb * m := by
    have at_ := (Listed.before_spec whole' c13.holds c13.wf bz).2.2
    dsimp only at at_
    exact ⟨ev ρ3 last, by omega⟩
  have ok : Listed.Ok ctx s0 ρ3 s1.nvars ⟨a, o, l, uses⟩ := ⟨said.width, be, said.valid⟩
  obtain ⟨ρ4, c4, g⟩ := showsIn_sound E _ h c13.holds c13.wf ok fun o mo => by rw [List.mem_singleton.mp mo]; exact ⟨ba, bz, by dsimp only; rw [ez]; omega⟩
  have part := g _ (List.mem_singleton.mpr rfl)
  -- a thing of the list, all of which is in the part, is the number that stands there
  have thing : ∀ j : Nat, ev ρ3 L ≤ (l.eb * j : Nat) → ((l.eb * j : Nat) : Int) < ev ρ3 M →
      Value ctx.defs ((l.x, .int (j : Int)) :: semEnv ctx s0 ρ3 l.env) l.b (.int (load st.mem (a.addr ctx s0 (o + (l.eb * j : Nat))) l.eb)) := fun j k1 k2 => by
    obtain ⟨v, he, hl⟩ := part j (by rw [← ev_agree ba c4.agree, ea]; dsimp only; omega) (by rw [← ev_agree bz c4.agree, ez]; dsimp only; omega)
    dsimp only at he hl
    unfold Each.elem at he
    rw [hl, semEnv_agree be c4.agree]; exact he
  refine ⟨ρ4, n, ev ρ3 L, ev ρ3 M, c13.then c4, hpl, vlo3, vhi3, g1, by omega, fun j k1 k2 => ?_, fun z1 z2 => ?_, fun Mm q y hy => ?_⟩
  · -- the thing that has this byte is all in the part, which begins and ends between two things
    have split := Nat.div_add_mod j l.eb
    have small := Nat.mod_lt j pos
    have le : l.eb * k ≤ l.eb * (j / l.eb) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; have := Int.natCast_mul l.eb k; omega))
    have most : l.eb * (j / l.eb) < l.eb * l.n := by have := Nat.mul_comm l.n l.eb; omega
    have el := thing (j / l.eb) (by have := Int.natCast_mul l.eb k; omega) (by omega)
    have b := ByteOf.thing isL (own _ _ el (Nat.lt_of_mul_lt_mul_left most)) (load_lt_pow256 _ _ _) el
    rw [load_byteAt_gen l.eb _ _ st.mem small, ← E.addr_add (PlaceArray.place_inside hpl s0 (by omega) (by omega))] at b
    rwa [show o + (l.eb * (j / l.eb) : Nat) + ((j % l.eb : Nat) : Int) = o + j by omega] at b
  · -- all of the list is in the part
    have each : ∀ j, j < l.n → ev ρ3 L ≤ (l.eb * j : Nat) ∧ ((l.eb * j : Nat) : Int) + l.eb ≤ ev ρ3 M := fun j hj => by
      have lt : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at lt
      dsimp only at z2; omega
    obtain ⟨things, hv, hl⟩ := (is.all fun j hj => ⟨_, thing j (each j hj).1 (by have := (each j hj).2; omega)⟩).value_of st.mem (a.addr ctx s0 o) fun j hj => by
      dsimp only at hj ⊢
      have lt : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at lt
      have := thing j (by omega) (by dsimp only at z2; omega)
      rwa [E.addr_add (PlaceArray.place_inside hpl s0 (by omega) (by dsimp only at z2; omega)), Nat.mul_comm] at this
    cases ofIntsLE_one hl
    dsimp only at z2 ⊢
    have same : (List.range (l.n * l.eb)).map (fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val) = (List.range (l.n * l.eb)).map (fun k : Nat => (st.mem (a.addr ctx s0 o + k)).val) :=
      List.map_congr_left fun k hk => by
        have := List.mem_range.mp hk
        rw [E.addr_add (PlaceArray.place_inside hpl s0 (by omega) (by omega))]
    rw [same, Val.bytes, List.map_map]; exact hv
  · obtain ⟨a', o', n', k', z', i, hpl', hk', hz', on1, on2, rfl⟩ := hy
    rw [hpl] at hpl'; cases hpl'
    have ek : k' = ev ρ3 L := by have := Value.unique hk' vlo3; injection this
    have el : z' = ev ρ3 M := by have := Value.unique hz' vhi3; injection this
    subst ek el
    obtain ⟨p', new, pq⟩ := quietAt_sound (hq q) c13.holds.facts (o + i) (by rw [ea]; omega) (by rw [ez]; omega)
    exact (Mm.carry (PlaceArray.said_shape eh) wf c13.agree) _ _ p' new pq

/-- What a place says an array holds, where it is shown, is so, and what it says of the marks is so where that is so of what is known. -/
theorem arrayShown_sound {p : Program} (E : Setting ctx p s0) {pl : Place} {env : List (String × SVal)}
    {c : PlaceArray} {s' : Sym} {items rest : Items} (h : arrayShown ctx pl env s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env) (env0 : semEnv ctx s0 ρ env = placeVals ctx pl s0 st) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ArraySays ctx pl s0 st c ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ArrayQuiet ctx pl s0 st c) := by
  unfold arrayShown at h
  obtain ⟨⟨res, s1⟩, _, h1, h⟩ := V.bind_ok h
  -- thing by thing, what is said, or what that is in the end; and where all of the list is said, that is all of it
  have list : ∀ {names : List (String × SVal)} {x : SExpr} {t : Sym} {ρt : Nat → Int} {items0 items1 : Items}, (do
      let (m, s) ← listStart ctx pl env names x t c
      if c.all && c.whole ctx != some (m.1.a, m.1.o, m.1.list.n * m.1.list.eb) then refuse NOT_THE_END else pure (some m, s) : V (Option (Listed × List Owed) × Sym)) items0 = .ok ((res, s1), items1) →
      (∀ m owed, res = some (m, owed) → shows ctx m owed s1 items1 = .ok (s', rest)) → Carried ctx s0 ρ s ρt t st → t.shape = s.shape → EnvB t.nvars names → EnvV ctx s0 ρt names →
      ∃ (ρ' : Nat → Int) (a : Area) (o : Int) (n : RegionLen) (lo hi : Int), Carried ctx s0 ρ s ρ' s' st ∧ c.place ctx = some (a, o, n) ∧
        Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int lo) ∧ Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int hi) ∧ 0 ≤ lo ∧ hi ≤ n.val s0 ∧
        (∀ j : Nat, lo ≤ j → (j : Int) < hi → ByteOf ctx (semEnv ctx s0 ρt names) x j (st.mem (a.addr ctx s0 (o + j))).val) ∧
        (c.all = true → lo = 0 ∧ Value ctx.defs (semEnv ctx s0 ρt names) x (.bytes ((List.range hi.toNat).map fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val))) ∧
        (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ArrayQuiet ctx pl s0 st c) := fun {names x t ρt items0 items1} h1 h ct shape namesb namesv => by
    obtain ⟨⟨⟨m, owed⟩, _⟩, _, h1, h2⟩ := V.bind_ok h1
    dsimp only at h2
    split at h2
    · exact (refuse_ok h2).elim
    next hall =>
    cases V.pure_ok h2
    obtain ⟨ρ', n, lo, hi, c1, hpl, vlo, vhi, lo0, hin, all, value, quiet⟩ := listShown_sound E h1 (h _ _ rfl) ct.holds ct.wf (envb.mono ct.mono) (envv.agree envb ct.agree)
      (by rw [← semEnv_agree envb ct.agree]; exact env0) namesb namesv rfl
    refine ⟨ρ', m.a, m.o, n, lo, hi, ct.then c1, hpl, vlo, vhi, lo0, hin, all, fun said => ?_, fun Mm => quiet (Mm.carry shape wf ct.agree)⟩
    have hwh : c.whole ctx = some (m.a, m.o, m.list.n * m.list.eb) := by simpa [said] using hall
    obtain ⟨_, elo, ehi, _⟩ := PlaceArray.whole_spec hwh
    rw [elo] at vlo; rw [ehi] at vhi
    have e1 := Value.unique vlo (Value.num (by omega)); injection e1 with e1
    have e2 := Value.unique vhi (Value.num (Int.natCast_nonneg _)); injection e2 with e2
    rw [e2, Int.toNat_natCast]; exact ⟨e1, value e1 e2⟩
  -- it is so of what is said
  have direct : ∀ {items0 items1 : Items}, (do
      let (m, s) ← listStart ctx pl env env c.what s c
      if c.all && c.whole ctx != some (m.1.a, m.1.o, m.1.list.n * m.1.list.eb) then refuse NOT_THE_END else pure (some m, s) : V (Option (Listed × List Owed) × Sym)) items0 = .ok ((res, s1), items1) →
      (∀ m owed, res = some (m, owed) → shows ctx m owed s1 items1 = .ok (s', rest)) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ArraySays ctx pl s0 st c ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ArrayQuiet ctx pl s0 st c) := fun h1 h => by
    obtain ⟨ρ', a, o, n, lo, hi, c1, hpl, vlo, vhi, lo0, hin, all, value, quiet⟩ := list h1 h (Carried.here H wf) rfl envb envv
    rw [env0] at all value
    exact ⟨ρ', c1, ⟨a, o, n, lo, hi, hpl, vlo, vhi, lo0, hin, all, fun said => ⟨_, (value said).2⟩⟩, quiet⟩
  unfold arrayStart at h1
  dsimp only at h1
  cases isL : c.isList ctx with
  | true => simp only [isL, ↓reduceIte] at h1; exact direct h1 fun _ _ e => by subst e; exact h
  | false =>
    simp only [isL, Bool.false_eq_true, ↓reduceIte] at h1
    cases hwh : c.whole ctx with
    | none => simp only [hwh] at h1; exact (refuse_ok h1).elim
    | some at_ =>
    obtain ⟨a, o, n⟩ := at_
    rw [hwh] at h1
    dsimp only at h1
    -- all of it is one value
    have one : ∀ {ρ' s'}, Carried ctx s0 ρ s ρ' s' st → Value ctx.defs (placeVals ctx pl s0 st) c.what (.bytes ((List.range n).map fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val)) →
        (MemMarksOk ctx s0 ρ s.mem st.marks.mem → c.quiet = true → ∀ k : Nat, k < n → st.marks.mem (a.addr ctx s0 (o + k)) = false) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ArraySays ctx pl s0 st c ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ArrayQuiet ctx pl s0 st c) := fun c1 hval hq => by
      obtain ⟨_, lo0, hin, room, hpl, le⟩ := PlaceArray.whole_spec hwh
      have vlo : Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int 0) := by rw [lo0]; exact Value.num (by omega)
      have vhi : Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int n) := by rw [hin]; exact Value.num (Int.natCast_nonneg n)
      refine ⟨_, c1, ⟨a, o, .const room, 0, n, hpl, vlo, vhi, by omega, Int.ofNat_le.mpr le, fun j _ hj => .value (mem := fun k : Nat => st.mem (a.addr ctx s0 (o + k))) hval (by omega), fun _ => ⟨_, hval⟩⟩, fun Mm q y hy => ?_⟩
      obtain ⟨a', o', n', k', z', i, hpl', _, hz', _, on2, rfl⟩ := hy
      rw [hpl] at hpl'; cases hpl'
      have ez : z' = n := by have := Value.unique hz' vhi; injection this
      exact hq Mm q i (by omega)
    obtain ⟨words, _, _, h1⟩ := V.bind_ok h1
    cases words with
    | true =>
      -- its words are seen to be the ones that are said
      simp only [↓reduceIte] at h1
      split at h1
      · exact (refuse_ok h1).elim
      next stand =>
      split at h1
      · exact (refuse_ok h1).elim
      next hq =>
      cases V.pure_ok h1; cases V.pure_ok h
      obtain ⟨ρ1, c1⟩ := Sym.touchAt_sound H wf o n a
      have stand : wordsStandAt ctx (namesOnWords ctx.contract env) (s.touchAt ctx o n a) a o n c.what = true := by simp at stand; exact stand.2
      obtain ⟨bs, val, len, hm⟩ := wordsStandAt_sound E c1.holds c1.wf (namesOnWords_sound c1.holds env) stand
      rw [← semEnv_agree envb c1.agree, env0] at val
      have same : bs = (List.range n).map fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val := by
        apply List.ext_getElem (by simp [len])
        intro k h1 h2
        have := hm k h1
        rw [List.getElem?_eq_getElem h1] at this
        simpa using this
      refine one c1 (same ▸ val) fun Mm q k hk => ?_
      obtain ⟨p', new, pq⟩ := quietAt_sound (by simpa [q] using hq) H.facts (o + k) (by rw [ev_const]; omega) (by rw [ev_const]; omega)
      exact Mm _ _ p' new pq
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨⟨left, _⟩, _, h1, h2⟩ := V.bind_ok h1
    obtain ⟨ρ', c1, is⟩ := sameAt_sound E h1 H wf envb envv
    cases left with
    | none =>
      rw [← hwh] at h2
      obtain ⟨ρ2, a2, o2, n2, lo, hi, c2, hpl, vlo, vhi, lo0, hin, _, value, quiet⟩ :=
        list h2 (fun _ _ e => by subst e; exact h) c1 (sameAt_shape h1) (envb.mono c1.mono) (envv.agree envb c1.agree)
      rw [← semEnv_agree envb c1.agree, env0] at value
      exact ⟨ρ2, c2, ⟨a2, o2, n2, lo, hi, hpl, vlo, vhi, lo0, hin, fun j hj1 hj2 => by
        obtain ⟨z, vz⟩ := value (PlaceArray.whole_spec hwh).1
        exact .value (mem := fun k : Nat => st.mem (a2.addr ctx s0 (o2 + k))) vz (by omega), fun _ => ⟨_, (value (PlaceArray.whole_spec hwh).1).2⟩⟩, quiet⟩
    | some pair =>
      obtain ⟨known, mlist⟩ := pair
      rw [env0] at is
      cases mlist with
      | some l =>
        -- it is a list in the end, which has the values that what is said has
        obtain ⟨names, x⟩ := l
        obtain ⟨namesb, namesv, same⟩ := is
        rw [← hwh] at h2
        obtain ⟨ρ2, a2, o2, n2, lo, hi, c2, hpl, vlo, vhi, lo0, hin, _, value, quiet⟩ := list h2 (fun _ _ e => by subst e; exact h) c1 (sameAt_shape h1) namesb namesv
        obtain ⟨z, value⟩ := value (PlaceArray.whole_spec hwh).1
        have value := (same _).mpr value
        exact ⟨ρ2, c2, ⟨a2, o2, n2, lo, hi, hpl, vlo, vhi, lo0, hin, fun j _ hj => .value (mem := fun k : Nat => st.mem (a2.addr ctx s0 (o2 + k))) value (by omega), fun _ => ⟨_, value⟩⟩, quiet⟩
      | none =>
        obtain ⟨hval, hq⟩ := is
        dsimp only at h2
        split at h2
        · exact (refuse_ok h2).elim
        next all =>
        cases V.pure_ok h2; cases V.pure_ok h
        exact one c1 hval fun Mm q => hq Mm (by cases known with | true => rfl | false => simp [q] at all)

theorem arrayShown_all {p : Program} (E : Setting ctx p s0) {pl : Place} {env : List (String × SVal)} :
    ∀ (cs : List PlaceArray) {s s' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (arrayShown ctx pl env) s cs items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env → semEnv ctx s0 ρ env = placeVals ctx pl s0 st →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ c ∈ cs, ArraySays ctx pl s0 st c) ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ∀ c ∈ cs, ArrayQuiet ctx pl s0 st c)
  | [], _, _, _, _, ρ, h, H, wf, _, _, _ => by
    simp only [fold] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, (fun _ m => nomatch m), fun _ _ m => nomatch m⟩
  | c :: more, _, _, _, _, _, h, H, wf, envb, envv, env0 => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1, says, q1⟩ := arrayShown_sound E e1 H wf envb envv env0
    obtain ⟨ρ2, c2, rest, q2⟩ := arrayShown_all E more h c1.holds c1.wf (envb.mono c1.mono) (envv.agree envb c1.agree) (by rw [← semEnv_agree envb c1.agree]; exact env0)
    exact ⟨ρ2, c1.then c2, List.forall_mem_cons.mpr ⟨says, rest⟩, fun Mm => List.forall_mem_cons.mpr ⟨q1 Mm, q2 (Mm.carry (arrayShown_shape e1) wf c1.agree)⟩⟩

/-- A piece that has no byte changes nothing of what is known. -/
theorem Holds.write_none {s : Sym} (H : Holds ctx s0 ρ s st) {q : Piece} (no : ∀ a x, ¬ q.has ρ a x) (good : q.good ctx s0 ρ) :
    Holds ctx s0 ρ (s.write q) st :=
  { H with pieces := ⟨fun a x p hp => H.pieces.so a x p (newest_write (no a x) ▸ hp), fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ good) fun hp => H.pieces.good p (List.mem_filter.mp hp).1⟩ }

/-- What a place says an array holds, where it is a list, taken as known in the place's general state: it is so there. (`x`, whose names have the values `vals`:
what is said, or what that is in the end.) -/
private theorem supposeListed_sound {p : Program} (E : Setting ctx p s0) {pl : Place} {env names : List (String × SVal)} {vals : List (String × Val)} {x : SExpr} {c : PlaceArray} {g' : Sym} {items rest : Items}
    (h : (do
      let ((a, o, _), lo, hi, l, by_, g) ← c.said ctx env names x g
      pure (g.write ⟨a, Lin.add (Lin.const o) lo, Lin.sub hi lo, [l.says ctx by_ (Lin.const o)], c.quiet⟩) : V Sym) items = .ok (g', rest))
    (H : Holds ctx s0 ρ g st) (wf : WF ctx g) (envb : EnvB g.nvars env) (envv : EnvV ctx s0 ρ env) (env0 : semEnv ctx s0 ρ env = placeVals ctx pl s0 st)
    (namesb : EnvB g.nvars names) (namesv : EnvV ctx s0 ρ names) (names0 : semEnv ctx s0 ρ names = vals) {ar : Area} {o : Int} {n : RegionLen} {lo hi : Int} (hpl : c.place ctx = some (ar, o, n))
    (va : Value ctx.defs (placeVals ctx pl s0 st) c.lo (.int lo)) (vz : Value ctx.defs (placeVals ctx pl s0 st) c.hi (.int hi)) (lo1 : 0 ≤ lo) (hi1 : hi ≤ n.val s0)
    (all : ∀ j : Nat, lo ≤ j → (j : Int) < hi → ByteOf ctx vals x j (st.mem (ar.addr ctx s0 (o + j))).val) :
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧ (ArrayQuiet ctx pl s0 st c → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ' g'.mem st.marks.mem) := by
  obtain ⟨⟨⟨ar', o', n'⟩, L, M, l, by_, g3⟩, _, eh, h⟩ := V.bind_ok h
  obtain ⟨ρ3, c13, hpl', bL, bM, vlo', vhi', ⟨_, is', _⟩, said⟩ := PlaceArray.said_sound E eh H wf envb envv env0 namesb namesv names0
  have shape := PlaceArray.said_shape eh
  dsimp only at h
  rw [hpl] at hpl'; cases hpl'
  have ek : lo = ev ρ3 L := by have := Value.unique va vlo'; injection this
  have ez : hi = ev ρ3 M := by have := Value.unique vz vhi'; injection this
  subst ek ez
  have pos : 0 < l.eb := by have := said.width; omega
  have ea : ev ρ3 (Lin.add (Lin.const o) L) = o + ev ρ3 L := by rw [ev_add, ev_const]
  have len : ev ρ3 (Lin.sub M L) = ev ρ3 M - ev ρ3 L := ev_sub _ _ _
  have bA : bounded g3.nvars (Lin.add (Lin.const o) L) := bounded_add (bounded_const _ _) bL
  generalize Lin.add (Lin.const o) L = A at h ea bA
  cases V.pure_ok h
  -- a thing of the list, one of whose bytes is said to be there
  have elem : ∀ j r' : Nat, r' < l.eb → ev ρ3 A ≤ o + (l.eb * j + r' : Nat) → ((l.eb * j + r' : Nat) : Int) < ev ρ3 M →
      ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ3 j v ∧ (st.mem (ar.addr ctx s0 (o + (l.eb * j + r' : Nat)))).val = v / 256 ^ r' % 256 := fun j r' hr h1 h2 => by
    have b := (all (l.eb * j + r') (by omega) h2).thing_of is'
    rwa [Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at b
  have good : Piece.good ctx s0 ρ3 ⟨ar, A, Lin.sub M L, [l.says ctx by_ (Lin.const o)], c.quiet⟩ := fun y hy => by
    rw [List.mem_singleton.mp hy, Piece.ev_hi]; dsimp only; rw [len]
    exact said.says_good fun j _ ⟨r', hr, h1, h2⟩ => let ⟨v, small, he, _⟩ := elem j r' hr (by omega) (by omega); ⟨v, small, he⟩
  have wf' : WF ctx (g3.write ⟨ar, A, Lin.sub M L, [l.says ctx by_ (Lin.const o)], c.quiet⟩) :=
    c13.wf.write ⟨bA, bounded_sub bM bL, fun y hy => by rw [List.mem_singleton.mp hy]; exact said.says_wf _ _⟩
  by_cases hl : ev ρ3 L ≤ ev ρ3 M
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ev ρ3 M - ev ρ3 L by omega)
    have hlen : ev ρ3 (Lin.sub M L) = d := by rw [len]; exact hd
    have ins : ∀ j : Nat, j < d → ar.inside ctx s0 (ev ρ3 A + j) := fun j hj => PlaceArray.place_inside hpl s0 (by omega) (by omega)
    refine ⟨ρ3, ⟨c13.agree, c13.mono, Holds.write E c13.holds (mem := st.mem) hlen ins (fun _ _ => rfl) good (fun j hj y hy => ?_), wf', c13.ext⟩,
      fun Q Mm => MemMarksOk.write E c13.holds hlen ins (m := st.marks.mem) (fun _ _ => rfl) (fun q j hj => ?_) (Mm.carry shape wf c13.agree)⟩
    · rw [List.mem_singleton.mp hy]
      refine said.says_so fun j' r' v hj' hr' hx hv => ?_
      dsimp only at hx ⊢
      rw [show ev ρ3 A + (j : Int) = o + (l.eb * j' + r' : Nat) by omega]
      obtain ⟨w, _, he, hb⟩ := elem j' r' hr' (by omega) (by omega)
      have := Value.unique hv he; injection this with this
      rw [hb, Int.ofNat.inj this]
    · refine Q q _ ⟨ar, o, n, _, _, (ev ρ3 L).toNat + j, hpl, vlo', vhi', by omega, by omega, ?_⟩
      dsimp only; congr 1; omega
  · have no : ∀ a x, ¬ Piece.has ρ3 ⟨ar, A, Lin.sub M L, [l.says ctx by_ (Lin.const o)], c.quiet⟩ a x := fun a x hx => by
      obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [len] at h2; omega
    exact ⟨ρ3, ⟨c13.agree, c13.mono, c13.holds.write_none no good, wf', c13.ext⟩, fun _ Mm a x q hq => (Mm.carry shape wf c13.agree) a x q (newest_write (no a x) ▸ hq)⟩

/-- What a place says an array holds, taken as known in the place's general state: it is so there. -/
theorem supposeArray_sound {p : Program} (E : Setting ctx p s0) {pl : Place} {env : List (String × SVal)}
    {c : PlaceArray} {g' : Sym} {items rest : Items} (h : supposeArray ctx env g c items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (envb : EnvB g.nvars env) (envv : EnvV ctx s0 ρ env) (env0 : semEnv ctx s0 ρ env = placeVals ctx pl s0 st) (says : ArraySays ctx pl s0 st c) :
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧ (ArrayQuiet ctx pl s0 st c → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ' g'.mem st.marks.mem) := by
  unfold supposeArray at h
  cases isL : c.isList ctx with
  | false =>
    simp only [isL, Bool.false_eq_true, ↓reduceIte] at h
    cases hwh : c.whole ctx with
    | none => simp only [hwh] at h; exact (refuse_ok h).elim
    | some at_ =>
    obtain ⟨a, o, n⟩ := at_
    simp only [hwh] at h
    obtain ⟨said, lo0, hin, room, hpl, le⟩ := PlaceArray.whole_spec hwh
    obtain ⟨a', o', n', lo, hi, hpl', va, vz, lo1, hi1, all, len⟩ := says
    rw [hpl] at hpl'; cases hpl'
    rw [lo0] at va; rw [hin] at vz
    have := Value.unique va (Value.num (by omega)); injection this with elo
    have := Value.unique vz (Value.num (Int.natCast_nonneg n)); injection this with ehi
    -- all of its bytes are those of the value, which has as many
    have hval : Value ctx.defs (placeVals ctx pl s0 st) c.what (.bytes ((List.range n).map fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val)) := by
      obtain ⟨mem, hv⟩ := len said
      rw [ehi, Int.toNat_natCast] at hv
      rw [List.map_congr_left fun k hk => (all k (by omega) (by have := List.mem_range.mp hk; omega)).unique (.value hv (List.mem_range.mp hk))]; exact hv
    have quiet : ArrayQuiet ctx pl s0 st c → c.quiet = true → ∀ k : Nat, k < n → st.marks.mem (a.addr ctx s0 (o + k)) = false := fun Q q k hk =>
      Q q _ ⟨a, o, .const room, 0, n, k, hpl, by rw [lo0]; exact Value.num (by omega), by rw [hin]; exact Value.num (Int.natCast_nonneg n), by omega, by omega, rfl⟩
    obtain ⟨⟨r, g1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, is⟩ := evalMut_sound E (.place true) MUT_FUEL e1 H wf envb envv
      (fun _ => ⟨_, by rw [List.length_map, List.length_range], fun b mb => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp mb; exact (st.mem (a.addr ctx s0 (o + k))).isLt, by rw [env0]; exact hval⟩)
    rw [← semEnv_agree envb c1.agree, env0] at is
    have marks : MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ1 g1.mem st.marks.mem := fun Mm => Mm.carry (evalMut_shape (.place true) MUT_FUEL e1) wf c1.agree
    cases r with
    | inr l =>
      obtain ⟨names, x⟩ := l
      obtain ⟨namesb, namesv, same⟩ := is
      obtain ⟨ρ2, c2, m2⟩ := supposeListed_sound E h c1.holds c1.wf (envb.mono c1.mono) (envv.agree envb c1.agree) (by rw [← semEnv_agree envb c1.agree]; exact env0) namesb namesv rfl hpl
        (lo := 0) (hi := n) (by rw [lo0]; exact Value.num (by omega)) (by rw [hin]; exact Value.num (Int.natCast_nonneg n)) (by omega) (Int.ofNat_le.mpr le)
        fun j _ hj => .value (mem := fun k : Nat => st.mem (a.addr ctx s0 (o + k))) ((same _).mp hval) (by omega)
      exact ⟨ρ2, c1.then c2, fun Q Mm => m2 Q (marks Mm)⟩
    | inl v =>
    obtain ⟨hbv, hvv, hmlv, hvalv⟩ := is
    have hsem := Value.unique hvalv hval
    have inside : ∀ k : Nat, k < n → a.inside ctx s0 (o + k) := fun k hk => PlaceArray.place_inside hpl s0 (by omega) (by show _ < o + (room : Int); omega)
    have ins : ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ1 (Lin.const o) + k) := fun k hk => by rw [ev_const]; exact inside k hk
    obtain ⟨wf1, nv1⟩ := WF.lay c1.wf (a := a) (lo := Lin.const o) (n := n) (quiet := c.quiet) (bounded_const _ _) v hbv
    -- the array as this value
    obtain ⟨c2, m2⟩ : Carried ctx s0 ρ g ρ1 (g1.lay a (Lin.const o) n c.quiet v) st ∧
        (ArrayQuiet ctx pl s0 st c → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ1 (g1.lay a (Lin.const o) n c.quiet v).mem st.marks.mem) := by
      refine ⟨⟨c1.agree, nv1 ▸ c1.mono, Holds.lay E c1.holds ins v (mem := st.mem) hvv hmlv hsem (fun k hk => ?_) (fun _ _ => rfl), wf1, by rw [Sym.lay_terms]; exact c1.ext⟩, fun Q Mm => ?_⟩
      · rw [ev_const, List.getElem?_map, List.getElem?_range hk]; rfl
      · refine MemMarksOk.lay E c1.holds.pieces ins (m := st.marks.mem) (fun _ _ => rfl) (fun q k hk => ?_) (marks Mm) hvv hmlv
        rw [ev_const]; exact quiet Q q k hk
    dsimp only at h
    generalize g1.lay a (Lin.const o) n c.quiet v = g2 at h c2 m2
    have asValue : ∀ {items : Items}, (pure g2 : V Sym) items = .ok (g', rest) → ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧
        (ArrayQuiet ctx pl s0 st c → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ' g'.mem st.marks.mem) := fun h => by cases V.pure_ok h; exact ⟨ρ1, c2, m2⟩
    generalize hwhat : c.what = what at h
    cases what with
    | call f args =>
      dsimp only at h
      split at h
      · exact asValue h
      next n4 =>
      obtain ⟨words, _, _, h⟩ := V.bind_ok h
      split at h
      · exact asValue h
      -- and by its words
      obtain ⟨ext, ok⟩ := withUnread_table (ctx := ctx) (s := g2) (env := namesOnWords ctx.contract env) (args := args) c2.wf.words.ok
      have CT := Carried.terms c2.holds c2.wf ext ok
      generalize hp : callPromise ctx { g2 with tab := withUnread ctx g2 g2.tab (namesOnWords ctx.contract env) args } (withUnread ctx g2 g2.tab (namesOnWords ctx.contract env) args)
        (namesOnWords ctx.contract env) 0 (n / 4) f args = made at h
      cases made with
      | ok p' =>
        cases V.pure_ok h
        have n4 : n % 4 = 0 := by simpa using n4
        have add : ∀ k : Nat, k < n → a.addr ctx s0 (o + k) = a.addr ctx s0 o + k := fun k hk =>
          E.addr_add (by have := inside 0 (by omega); rwa [Int.ofNat_zero, Int.add_zero] at this)
        have hval' : Value ctx.defs (placeVals ctx pl s0 st) (.call f args) (.bytes ((List.range n).map fun k => (st.mem (a.addr ctx s0 o + 0 + k)).val)) := by
          rw [← hwhat, List.map_congr_left fun k hk => by rw [Nat.add_zero, ← add k (List.mem_range.mp hk)]]; exact hval
        have hkeys : ∀ k ∈ p'.keys, k.wf g2.nvars (withUnread ctx g2 g2.tab (namesOnWords ctx.contract env) args).list.length := by
          obtain ⟨_, _, _, _, _, rfl, _, _, _, hkeys, _⟩ := callPromise_spec hp; exact hkeys
        have envw : EnvDen ctx s0 ρ1 (withUnread ctx g2 g2.tab (namesOnWords ctx.contract env) args).list (namesOnWords ctx.contract env) (placeVals ctx pl s0 st) := by
          rw [← env0, semEnv_agree envb c2.agree]; exact namesOnWords_sound CT.holds env
        have say := promise_says (o := 0) (m := n) (n := n) CT.holds CT.wf envw hp (by decide) n4 (by omega) hval'
        obtain ⟨ρ3, c3, m3⟩ := Sym.nameWords_sound E CT.holds CT.wf n4 inside add (fun p mp k mk => by rw [List.mem_singleton.mp mp] at mk; exact hkeys k mk)
          (fun p mp => by rw [List.mem_singleton.mp mp]; exact say)
        exact ⟨ρ3, (c2.then CT).then c3, fun Q Mm => m3 _ (m2 Q Mm)⟩
      | error _ => cases V.pure_ok h; exact ⟨ρ1, c2.then CT, m2⟩
    | _ => exact asValue h
  | true =>
    simp only [isL, ↓reduceIte] at h
    obtain ⟨_, _, _, _, _, hpl, va, vz, lo1, hi1, all, _⟩ := says
    exact supposeListed_sound E h H wf envb envv env0 envb envv env0 hpl va vz lo1 hi1 all

theorem supposeArray_all {p : Program} (E : Setting ctx p s0) {pl : Place} {env : List (String × SVal)} :
    ∀ (cs : List PlaceArray) {g g' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (supposeArray ctx env) g cs items = .ok (g', rest) → Holds ctx s0 ρ g st → WF ctx g →
    EnvB g.nvars env → EnvV ctx s0 ρ env → semEnv ctx s0 ρ env = placeVals ctx pl s0 st →
    (∀ c ∈ cs, ArraySays ctx pl s0 st c) →
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st ∧ ((∀ c ∈ cs, ArrayQuiet ctx pl s0 st c) → MemMarksOk ctx s0 ρ g.mem st.marks.mem → MemMarksOk ctx s0 ρ' g'.mem st.marks.mem)
  | [], _, _, _, _, ρ, h, H, wf, _, _, _, _ => by
    simp only [fold] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, fun _ => id⟩
  | c :: more, _, _, _, _, _, h, H, wf, envb, envv, env0, says => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1, m1⟩ := supposeArray_sound E e1 H wf envb envv env0 (says c (List.mem_cons_self ..))
    obtain ⟨ρ2, c2, m2⟩ := supposeArray_all E more h c1.holds c1.wf (envb.mono c1.mono) (envv.agree envb c1.agree) (by rw [← semEnv_agree envb c1.agree]; exact env0)
      fun c' m => says c' (List.mem_cons_of_mem _ m)
    exact ⟨ρ2, c1.then c2, fun Q Mm => m2 (fun c' m => Q c' (List.mem_cons_of_mem _ m)) (m1 (Q c (List.mem_cons_self ..)) Mm)⟩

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
  facts : ∀ e ∈ pl.facts, LineSays ctx.defs (placeVals ctx pl s0 st) e
  arrays : ∀ c ∈ pl.arrays, ArraySays ctx pl s0 st c

theorem loadPlaceAt_sound {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {kind : String} {pc : Nat} :
    ∀ (ps : List (String × (String ⊕ Int) × Nat × Nat × Bool)) {s s' : Sym} {left : List (String × SVal)} {items rest : Items} {ρ : Nat → Int},
    loadPlaceAt ctx kind pc ps s items = .ok ((left, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.shape = s.shape ∧ EnvB s'.nvars left ∧ EnvV ctx s0 ρ' left ∧
      semEnv ctx s0 ρ' left = ps.map (placeAtVal ctx s0 st) ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → ∀ x arr off sz q, (x, arr, off, sz, q) ∈ ps → atQuiet ctx q = true →
        ∀ a lo, placeAt ctx arr off sz = some (a, lo) → ∀ j < sz, st.marks.mem (a.addr ctx s0 (lo + j)) = false)
  | [], s, s', left, items, rest, ρ, h, H, wf => by
    have := V.pure_ok h; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
    exact ⟨ρ, Carried.here H wf, rfl, nofun, nofun, rfl, fun _ _ _ _ _ _ m => nomatch m⟩
  | (x, arr, off, sz, quiet) :: more, s, s', left, items, rest, ρ, h, H, wf => by
    unfold loadPlaceAt at h
    cases hpl : placeAt ctx arr off sz with
    | none => simp only [hpl] at h; exact (refuse_ok h).elim
    | some al =>
      obtain ⟨a, lo⟩ := al
      simp only [hpl] at h
      obtain ⟨_, hpos, _, _, hin⟩ := placeAt_inside hpl s0
      obtain ⟨⟨r, s1⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨_, ρ1, c1, br, er⟩ := loadIn_sound E _ h1 H wf (bounded_const _ _) hpos
      have sh1 := loadIn_shape _ h1
      dsimp only at h
      split at h
      · exact (refuse_ok h).elim
      · next hq =>
        obtain ⟨⟨env1, s2⟩, _, h2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h3 _; injection h3 with h3 h4; subst h3 h4
        obtain ⟨ρ2, c2, sh2, b, v, e, hm2⟩ := loadPlaceAt_sound E more h2 c1.holds c1.wf
        refine ⟨ρ2, c1.then c2, sh2.trans sh1, fun nv m => ?_, fun nv m => ?_, ?_, fun Mm x' arr' off' sz' q' hm hqa a' lo' hpl' j hj => ?_⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact bounded_mono c2.mono br
          · exact b nv m
        · rcases List.mem_cons.mp m with rfl | m
          · trivial
          · exact v nv m
        · simp only [List.map_cons, placeAtVal, hpl, ← e]
          show (x, Val.int (ev ρ2 r)) :: semEnv ctx s0 ρ2 env1 = _
          rw [← ev_agree br c2.agree, er, ev_const]
        · have Mm1 := Mm.carry sh1 wf c1.agree
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
            rw [hpl] at hpl'; injection hpl' with e1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
            have hqat : quietAt s1.facts a (Lin.const lo) (Lin.const (lo + (sz : Int))) s1.mem = true := by
              simpa [hqa, Bool.and_eq_true, Bool.not_eq_true'] using hq
            obtain ⟨rq, hrq, hrc⟩ := quietAt_sound hqat c1.holds.facts (lo + j) (by rw [ev_const]; omega) (by rw [ev_const]; omega)
            exact Mm1 _ (lo + j) rq hrq hrc
          · exact hm2 Mm1 x' arr' off' sz' q' hm hqa a' lo' hpl' j hj

/-- What a place says, where it is shown, is so. -/
theorem placeShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {kind : String} {left : List (String × SVal)} {s' : Sym} {items rest : Items}
    (h : placeShown ctx kind pl s items = .ok ((left, s'), rest)) (hfr : frameVarsPresent pl.frameVars s = true)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ PlaceSays ctx pl s0 st ∧ s'.shape = s.shape ∧
      EnvB s'.nvars (left ++ placeEnv ctx pl s) ∧ EnvV ctx s0 ρ' (left ++ placeEnv ctx pl s) ∧
      semEnv ctx s0 ρ' (left ++ placeEnv ctx pl s) = placeVals ctx pl s0 st ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceClean ctx pl s0 st) := by
  unfold placeShown at h
  obtain ⟨⟨left0, s0'⟩, _, el, h⟩ := V.bind_ok h
  obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
  obtain ⟨s2, _, e2, h⟩ := V.bind_ok h
  have hp := V.pure_ok h; injection hp with hp _; injection hp with hleft hs'; subst hleft hs'
  obtain ⟨ρ0, c0, sh0, bl, vl, el0, hqp⟩ := loadPlaceAt_sound E pl.places el H wf
  have envb_r := (placeEnv_bounded pl wf hn hfr).mono c0.mono
  have envb : EnvB s0'.nvars (left ++ placeEnv ctx pl s) := fun nv m => (List.mem_append.mp m).elim (bl nv) (envb_r nv)
  have envv : EnvV ctx s0 ρ0 (left ++ placeEnv ctx pl s) := fun nv m => (List.mem_append.mp m).elim (vl nv) (placeEnv_valid pl s nv)
  have env0 : semEnv ctx s0 ρ0 (left ++ placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    have hr := semEnv_placeEnv E pl H hn hfr
    rw [semEnv_agree (placeEnv_bounded pl wf hn hfr) c0.agree] at hr
    unfold semEnv at el0 hr ⊢
    rw [List.map_append, el0, hr]; rfl
  obtain ⟨ρ1, c1, a1⟩ := establish_all E _ pl.facts e1 c0.holds c0.wf envb envv
  obtain ⟨ρ2, c2, says, qs⟩ := arrayShown_all E pl.arrays e2 c1.holds c1.wf (envb.mono c1.mono) (envv.agree envb c1.agree) (by rw [← semEnv_agree envb c1.agree]; exact env0)
  have sh1 := establish_all_shape pl.facts e1
  have c02 := (c0.then c1).then c2
  refine ⟨ρ2, c02, ⟨fun e m => ?_, says⟩, ((fold_shape arrayShown_shape _ e2).trans sh1).trans sh0,
    envb.mono (c1.then c2).mono, envv.agree envb (c1.then c2).agree,
    by rw [← semEnv_agree envb (c1.then c2).agree]; exact env0,
    fun Mm => ⟨qs ((Mm.carry sh0 wf c0.agree).carry sh1 c0.wf c1.agree), hqp Mm⟩⟩
  have := a1 e m
  rwa [← semEnv_agree envb c1.agree, env0] at this

/-! ### Lists of pieces that say what others say -/

/-- Of its bytes the piece `p` says no more than `q` says of the same bytes. (`T`, `T'`: the tables of terms that they speak of.) -/
structure Piece.Follows (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T T' : List Node) (p q : Piece) : Prop where
  quiet : p.quiet = true → q.quiet = true
  says : ∀ y ∈ p.says, ∃ z ∈ q.says, ∀ x c, z.so ctx s0 ρ T' (ev ρ q.lo) x c → y.so ctx s0 ρ T (ev ρ p.lo) x c

/-- **A list of pieces is right where one that is right says the same**: at every byte the newest piece here tells nothing, or the newest there says all that it
says. What is so of a thing wherever it was written has to be known of each piece, also of one that lies under others. -/
theorem MemOk.follows {T T' : List Node} {ps qs : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T' qs mem)
    (now : ∀ a x p, newest ρ a x ps = some p → ¬ p.tells ∨ ∃ q, newest ρ a x qs = some q ∧ p.Follows ctx s0 ρ T T' q)
    (good : ∀ p ∈ ps, p.good ctx s0 ρ) :
    MemOk ctx s0 ρ T ps mem ∧ ∀ m, MemMarksOk ctx s0 ρ qs m → MemMarksOk ctx s0 ρ ps m := by
  refine ⟨⟨fun a x p hp => ?_, good⟩, fun m Mm a x p hp hq => ?_⟩
  · rcases now a x p hp with no | ⟨q, hq, F⟩
    · exact ⟨fun t => absurd t no, fun y hy => absurd (Or.inl (List.ne_nil_of_mem hy)) no⟩
    · have g := h.so a x q hq
      have area : q.area = p.area := (newest_mem hq).2.1.trans (newest_mem hp).2.1.symm
      refine ⟨fun t => area ▸ g.inside ?_, fun y hy => ?_⟩
      · rcases t with t | t
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ t; obtain ⟨z, hz, _⟩ := F.says y hy; exact Or.inl (List.ne_nil_of_mem hz)
        · exact Or.inr (F.quiet t)
      · obtain ⟨z, hz, i⟩ := F.says y hy
        exact i x _ (area ▸ g.says z hz)
  · rcases now a x p hp with no | ⟨q, hq', F⟩
    · exact absurd (Or.inr hq) no
    · exact Mm a x q hq' (F.quiet hq)

theorem Piece.Follows.refl (T : List Node) (p : Piece) : p.Follows ctx s0 ρ T T p := ⟨id, fun y hy => ⟨y, hy, fun _ _ => id⟩⟩

/-- The pieces of some areas alone. -/
theorem MemOk.areas {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) (keep : Area → Bool) :
    MemOk ctx s0 ρ T (ps.filter fun p => keep p.area) mem ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → MemMarksOk ctx s0 ρ (ps.filter fun p => keep p.area) m := by
  refine h.follows (fun a x p hp => Or.inr ⟨p, ?_, .refl _ _⟩) fun p hp => h.good p (List.mem_filter.mp hp).1
  have hk : keep a = true := (newest_mem hp).2.1 ▸ (List.mem_filter.mp (newest_mem hp).1).2
  rwa [newest_filter fun q _ no hx => by rw [hx.1, hk] at no; cases no] at hp

/-- Of some pieces it is no longer said that they are quiet. -/
theorem MemOk.unquiet {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) (some' : Piece → Bool) :
    MemOk ctx s0 ρ T (ps.map fun q => if some' q then { q with quiet := false } else q) mem ∧
    ∀ m, MemMarksOk ctx s0 ρ ps m → MemMarksOk ctx s0 ρ (ps.map fun q => if some' q then { q with quiet := false } else q) m := by
  have same : ∀ p : Piece, (if some' p then { p with quiet := false } else p).area = p.area ∧ (if some' p then { p with quiet := false } else p).lo = p.lo ∧
      (if some' p then { p with quiet := false } else p).len = p.len ∧ (if some' p then { p with quiet := false } else p).says = p.says ∧
      ((if some' p then { p with quiet := false } else p).quiet = true → p.quiet = true) := fun p => by
    split
    · exact ⟨rfl, rfl, rfl, rfl, nofun⟩
    · exact ⟨rfl, rfl, rfl, rfl, id⟩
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
    obtain ⟨_, e2, e3, e4, e5⟩ := same p
    exact Or.inr ⟨p, hn, e5, fun y hy => ⟨y, e4 ▸ hy, fun _ _ g => by rw [e2]; exact g⟩⟩
  · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, e2, e3, e4, _⟩ := same p
    intro y hy
    rw [Piece.ev_hi, e2, e3, ← Piece.ev_hi]; exact h.good p mp y (e4 ▸ hy)

/-- Pieces that are right by themselves, put in front of a list that is right. -/
theorem MemOk.fronts {T : List Node} {ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) : ∀ {qs : List Piece},
    (∀ q ∈ qs, q.good ctx s0 ρ ∧ ∀ x, q.has ρ q.area x → q.so ctx s0 ρ T mem x) → MemOk ctx s0 ρ T (qs ++ ps) mem
  | [], _ => h
  | q :: qs, all => by
    have ih := MemOk.fronts h (qs := qs) fun q hq => all q (List.mem_cons_of_mem _ hq)
    obtain ⟨good, so⟩ := all q (List.mem_cons_self ..)
    refine ⟨fun a x p hp => ?_, fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ good) (ih.good p)⟩
    rw [List.cons_append] at hp
    by_cases hq : q.has ρ a x
    · rw [newest_cons_has hq] at hp; injection hp with hp; subst hp; exact so x ⟨rfl, hq.2⟩
    · rw [newest_cons_not hq] at hp; exact ih.so a x p hp

theorem MemMarksOk.fronts {ps : List Piece} {m : Nat → Bool} (h : MemMarksOk ctx s0 ρ ps m) : ∀ {qs : List Piece},
    (∀ q ∈ qs, q.quiet = true → ∀ x, q.has ρ q.area x → m (q.area.addr ctx s0 x) = false) → MemMarksOk ctx s0 ρ (qs ++ ps) m
  | [], _ => h
  | q :: qs, all => fun a x p hp hc => by
    rw [List.cons_append] at hp
    by_cases hq : q.has ρ a x
    · rw [newest_cons_has hq] at hp; injection hp with hp; subst hp
      have := all q (List.mem_cons_self ..) hc x ⟨rfl, hq.2⟩; rwa [hq.1] at this
    · rw [newest_cons_not hq] at hp; exact MemMarksOk.fronts h (qs := qs) (fun q hq => all q (List.mem_cons_of_mem _ hq)) a x p hp hc

private theorem newest_append_filter {ρ : Nat → Int} {a : Area} {x : Int} {ps : List Piece} {f : Piece → Bool} :
    ∀ {qs : List Piece}, (∀ p ∈ ps, f p = false → p.has ρ a x → ∃ q ∈ qs, q.has ρ a x) →
    newest ρ a x (qs ++ ps.filter f) = newest ρ a x (qs ++ ps)
  | [], hyp => newest_filter fun p mp hf hp => by
    obtain ⟨q, hq, _⟩ := hyp p mp (by cases fv : f p <;> simp_all) hp; cases hq
  | q :: qs, hyp => by
    simp only [List.cons_append]
    by_cases hq : q.has ρ a x
    · rw [newest_cons_has hq, newest_cons_has hq]
    · rw [newest_cons_not hq, newest_cons_not hq]
      exact newest_append_filter fun p mp hf hp => by
        obtain ⟨r, hr, hrp⟩ := hyp p mp hf hp
        exact (List.mem_cons.mp hr).elim (fun e => absurd (e ▸ hrp) hq) (⟨r, ·, hrp⟩)

theorem newest_fronts_under {ρ : Nat → Int} {a : Area} {x : Int} (qs ps : List Piece) :
    newest ρ a x (qs ++ ps.filter fun p => !qs.any (·.under p)) = newest ρ a x (qs ++ ps) :=
  newest_append_filter fun p _ hf hp => by
    have ha : qs.any (·.under p) = true := by simpa using hf
    obtain ⟨q, hq, hu⟩ := List.any_eq_true.mp ha
    exact ⟨q, hq, Piece.under_sound hu hp⟩

theorem MemOk.filter_under {T : List Node} {qs ps : List Piece} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T (qs ++ ps) mem) :
    MemOk ctx s0 ρ T (qs ++ ps.filter fun p => !qs.any (·.under p)) mem :=
  ⟨fun a x p hp => h.so a x p (by rwa [newest_fronts_under] at hp),
   fun p hp => h.good p ((List.mem_append.mp hp).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_filter.mp m).1)⟩

theorem MemMarksOk.filter_under {qs ps : List Piece} {m : Nat → Bool} (h : MemMarksOk ctx s0 ρ (qs ++ ps) m) :
    MemMarksOk ctx s0 ρ (qs ++ ps.filter fun p => !qs.any (·.under p)) m :=
  fun a x p hp => h a x p (by rwa [newest_fronts_under] at hp)

/-- A piece for eight bytes of the frame that are quiet if they were: what that says of them. -/
theorem slot_quiet {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ) {ps : List Piece} {T : List Node} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) {o : Int}
    (q : quietAt facts .frame (Lin.const o) (Lin.const (o + 8)) ps = true) {x : Int} (h1 : o ≤ x) (h2 : x < o + 8) :
    Area.frame.inside ctx s0 x ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → m (Area.frame.addr ctx s0 x) = false := by
  obtain ⟨r, hr, hq⟩ := quietAt_sound q hf x (by rw [ev_const]; exact h1) (by rw [ev_const]; exact h2)
  exact ⟨(newest_mem hr).2.1 ▸ (h.so _ x r hr).inside (Or.inr hq), fun m Mm => Mm _ x r hr hq⟩

/-- What is known of memory where a place begins is so: of some slots and array places nothing, of the rest what was known, of some of it not that it is quiet. -/
theorem Place.remembers_sound (pl : Place) {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ) {ps : List Piece} {T : List Node} {mem : Nat → Byte} (h : MemOk ctx s0 ρ T ps mem) :
    MemOk ctx s0 ρ T (pl.remembers ctx facts ps) mem ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → MemMarksOk ctx s0 ρ (pl.remembers ctx facts ps) m := by
  have slots : ∀ q ∈ pl.frameDrop.map (fun o => (⟨.frame, Lin.const o, Lin.const 8, [], false⟩ : Piece)) ++
      pl.genFrameVars.map (fun o => ⟨.frame, Lin.const o, Lin.const 8, [], quietAt facts .frame (Lin.const o) (Lin.const (o + 8)) ps⟩),
      q.says = [] ∧ (q.quiet = true → ∀ x, q.has ρ q.area x → q.area.inside ctx s0 x ∧ ∀ m, MemMarksOk ctx s0 ρ ps m → m (q.area.addr ctx s0 x) = false) := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨o, _, rfl⟩ := List.mem_map.mp hq
    · exact ⟨rfl, nofun⟩
    · refine ⟨rfl, fun hq x hx => ?_⟩
      obtain ⟨_, h1, h2⟩ := hx
      rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2
      exact slot_quiet hf h hq h1 h2
  have front := h.fronts fun q hq => by
    obtain ⟨e1, e3⟩ := slots q hq
    refine ⟨(fun y hy => by rw [e1] at hy; cases hy), fun x hx => ⟨fun t => ?_, fun y hy => by rw [e1] at hy; cases hy⟩⟩
    rcases t with t | t
    · exact absurd e1 t
    · exact (e3 t x hx).1
  obtain ⟨g1, g2⟩ := front.unquiet fun q => q.area == .frame && (if ctx.resultPass then pl.markedFrameResult else pl.markedFrame).any fun o => !q.apart {} (Lin.const o) (Lin.const (o + 8))
  have maskOk : ∀ q ∈ pl.places.filterMap (fun (_, arr, off, sz, _) => (placeAt ctx arr off sz).map fun (a, lo) => (⟨a, Lin.const lo, Lin.const (sz : Int), [], false⟩ : Piece)),
      q.says = [] ∧ q.quiet = false := fun q hq => by
    rcases List.mem_filterMap.mp hq with ⟨⟨_, arr, off, sz, _⟩, _, hq⟩
    rcases Option.map_eq_some_iff.mp hq with ⟨⟨_, _⟩, _, rfl⟩
    exact ⟨rfl, rfl⟩
  refine ⟨g1.fronts fun q hq => ?_, fun m Mm => (g2 m (Mm.fronts fun q hq t x hx => ((slots q hq).2 t x hx).2 m Mm)).fronts fun q hq t => ?_⟩
  · obtain ⟨e1, e2⟩ := maskOk q hq
    refine ⟨(fun y hy => by rw [e1] at hy; cases hy), fun x _ => ⟨fun t => ?_, fun y hy => by rw [e1] at hy; cases hy⟩⟩
    rcases t with t | t
    · exact absurd e1 t
    · rw [e2] at t; cases t
  · rw [(maskOk q hq).2] at t; cases t

theorem Place.remembers_wf (pl : Place) {facts : Facts} {ps : List Piece} {n t : Nat} (h : ∀ p ∈ ps, p.wf n t) : ∀ q ∈ pl.remembers ctx facts ps, q.wf n t := fun q hq => by
  unfold Place.remembers at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_filterMap.mp hq with ⟨⟨_, arr, off, sz, _⟩, _, hq⟩
    rcases Option.map_eq_some_iff.mp hq with ⟨⟨_, _⟩, _, rfl⟩
    exact ⟨bounded_const _ _, bounded_const _ _, nofun⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have w : q'.wf n t := by
      rcases List.mem_append.mp hq' with hq' | hq'
      · rcases List.mem_append.mp hq' with hq' | hq' <;> obtain ⟨o, _, rfl⟩ := List.mem_map.mp hq' <;> exact ⟨bounded_const _ _, bounded_const _ _, nofun⟩
      · exact h q' hq'
    cases (q'.area == .frame && (if ctx.resultPass then pl.markedFrameResult else pl.markedFrame).any fun o => !q'.apart {} (Lin.const o) (Lin.const (o + 8)))
    · exact w
    · exact ⟨w.lo, w.len, w.says⟩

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

def generalRho (ctx : Ctx) (nvars : Nat) (pl : Place) (s0 st : State) (ρ : Nat → Int) : Nat → Int :=
  let pBase := nvars + ctx.nreg + pl.genFrameVars.length
  fun k =>
    if nvars ≤ k ∧ k < nvars + ctx.nreg then (st.reg (k - nvars) : Int)
    else if nvars + ctx.nreg ≤ k ∧ k < pBase then
      (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD (k - (nvars + ctx.nreg)) 0).toNat 8 : Int)
    else if pBase ≤ k ∧ k < pBase + pl.places.length then
      match pl.places[k - pBase]? with
      | some (_, arr, off, sz, _) =>
        match placeAt ctx arr off sz with
        | some (a, lo) => (load st.mem (a.addr ctx s0 lo) sz : Int)
        | none => 0
      | none => 0
    else ρ k

private theorem genFrameVars_mem {pl : Place} {k : Nat} (hk : k < pl.genFrameVars.length) :
    ∃ n, (n, pl.genFrameVars.getD k 0) ∈ pl.frameVars := by
  have hm : pl.genFrameVars[k] ∈ pl.genFrameVars := List.getElem_mem hk
  have heq : pl.genFrameVars.getD k 0 = pl.genFrameVars[k] := by simp [List.getD, hk]
  rw [heq]
  unfold Place.genFrameVars at hm
  obtain ⟨⟨n, o⟩, hmf, rfl⟩ := List.mem_map.mp hm
  exact ⟨n, (List.mem_filter.mp hmf).1⟩

theorem general_wf (pl : Place) {first : Sym} (wf : WF ctx first) : WF ctx (first.general ctx pl) := by
  let pBase := first.nvars + ctx.nreg + pl.genFrameVars.length
  let nv := pBase + pl.places.length
  have le : first.nvars ≤ nv := by omega
  refine { regs := Nat.le_trans wf.regs le, reg := ?_, zf := trivial, cf := trivial, facts := ?_,
           spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩,
           spec := fun f m => SFact.bounded_mono le (wf.spec f m),
           words := ⟨wf.words.table, fun j r h => bounded_mono le (wf.words.atoms j r h), wf.words.vec, wf.words.rotrs⟩,
           known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m), choices := fun x m => (wf.choices x m).mono le,
           pieces := ?_ }
  · intro r hr
    show bounded nv (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    split
    · exact bounded_mono le (wf.reg r hr)
    · exact bounded_var (by omega)
  · intro f m
    simp only [Sym.general, Facts.mem_append, List.mem_append] at m
    rcases m with ((m | m) | m) | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := List.mem_range.mp (List.mem_filter.mp hr).1
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show first.nvars + r < nv by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show first.nvars + r < nv by omega))
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      have hk := List.mem_range.mp hk
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show first.nvars + ctx.nreg + k < nv by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show first.nvars + ctx.nreg + k < nv by omega))
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨⟨e, k⟩, hk, rfl⟩ := List.mem_map.mp hl
      have hk := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)).1
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show pBase + k < nv by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show pBase + k < nv by omega))
    · exact bounded_mono le (wf.facts f m)
  · intro q m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨⟨⟨_, arr, off, sz, quiet⟩, k⟩, hk, hq⟩ := List.mem_filterMap.mp m
        have hk := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)).1
        obtain ⟨⟨a, lo⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hq
        refine ⟨bounded_const _ _, bounded_const _ _, fun y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        exact bounded_var (show pBase + k < nv by omega)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp m
        have hk := List.mem_range.mp hk
        refine ⟨bounded_const _ _, bounded_const _ _, fun y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        exact bounded_var (show first.nvars + ctx.nreg + k < nv by omega)
    · exact (wf.pieces q (List.mem_filter.mp m).1).wf_mono le (Nat.le_refl _)

/-- `first` knows of its unknowns what `base` knows of them. -/
structure SameKnown (base first : Sym) : Prop where
  nvars : first.nvars = base.nvars
  facts : first.facts = base.facts
  spans : first.spans = base.spans
  spec : first.spec = base.spec
  known : first.known = base.known
  choices : first.choices = base.choices
  terms : Ext base.terms first.terms

theorem SameKnown.refl (s : Sym) : SameKnown s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Ext.refl _⟩

/-- What the general state says of memory is so: the slots and array places that the place names hold the unknowns made for them. -/
theorem general_mem {p : Program} (E : Setting ctx p s0) (pl : Place) {first : Sym} {st : State}
    (hf : ∀ f ∈ first.facts, f.holds ρ) (h : MemOk ctx s0 ρ first.terms first.mem st.mem)
    (slots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0)
    (val : ∀ k, k < pl.genFrameVars.length → ρ (first.nvars + ctx.nreg + k) = (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int))
    (pval : ∀ k x arr off sz quiet a lo, pl.places[k]? = some (x, arr, off, sz, quiet) → placeAt ctx arr off sz = some (a, lo) →
      ρ (first.nvars + ctx.nreg + pl.genFrameVars.length + k) = (load st.mem (a.addr ctx s0 lo) sz : Int)) :
    MemOk ctx s0 ρ first.terms (first.general ctx pl).mem st.mem ∧
    (PlaceClean ctx pl s0 st → MemMarksOk ctx s0 ρ first.mem st.marks.mem → MemMarksOk ctx s0 ρ (first.general ctx pl).mem st.marks.mem) := by
  have hasSpan : ∀ {a : Area} {o : Int} {sz : Nat} {x : Int} {y : List Says} {q : Bool},
      Piece.has ρ ⟨a, Lin.const o, Lin.const (sz : Int), y, q⟩ a x → o ≤ x ∧ x < o + (sz : Int) := fun hx => by
    obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2; exact ⟨h1, h2⟩
  have gSlotsOk : MemOk ctx s0 ρ first.terms
      ((List.range pl.genFrameVars.length).map (fun k =>
        let o := pl.genFrameVars.getD k 0
        ⟨.frame, Lin.const o, Lin.const 8, [.num (Lin.var (first.nvars + ctx.nreg + k))], quietAt first.facts .frame (Lin.const o) (Lin.const (o + 8)) first.mem⟩) ++ first.mem) st.mem ∧
      (MemMarksOk ctx s0 ρ first.mem st.marks.mem → MemMarksOk ctx s0 ρ
        ((List.range pl.genFrameVars.length).map (fun k =>
          let o := pl.genFrameVars.getD k 0
          ⟨.frame, Lin.const o, Lin.const 8, [.num (Lin.var (first.nvars + ctx.nreg + k))], quietAt first.facts .frame (Lin.const o) (Lin.const (o + 8)) first.mem⟩) ++ first.mem) st.marks.mem) := by
    refine ⟨h.fronts fun q hq => ?_, fun Mm => Mm.fronts fun q hq t x hx => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      have hk := List.mem_range.mp hk
      obtain ⟨nm, hm⟩ := genFrameVars_mem hk
      obtain ⟨s1, s2⟩ := slots nm _ hm
      have e8 : (256 : Nat) ^ 8 = M64 := by decide
      have sm := load_lt st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8
      rw [e8] at sm
      refine ⟨fun y hy => ?_, fun x hx => ⟨fun _ => ?_, fun y hy => ?_⟩⟩
      · rw [List.mem_singleton.mp hy]; simp only [Says.good, ev_var, val k hk]; omega
      · obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2; exact ⟨by omega, by omega⟩
      · obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2
        rw [List.mem_singleton.mp hy]
        simp only [Says.so, ev_var, val k hk, ev_const, Int.toNat_natCast]
        rw [load_byteAt_gen 8 _ _ st.mem (by omega)]
        have := E.addr_add (a := .frame) (x := pl.genFrameVars.getD k 0) (k := (x - pl.genFrameVars.getD k 0).toNat) ⟨s1, by omega⟩
        rw [show pl.genFrameVars.getD k 0 + ((x - pl.genFrameVars.getD k 0).toNat : Int) = x by omega] at this
        rw [this]; rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
      obtain ⟨_, h1, h2⟩ := hx; rw [Piece.ev_hi] at h2; dsimp only at h1 h2; rw [ev_const] at h1 h2; rw [ev_const] at h2
      exact (slot_quiet hf h t h1 h2).2 _ Mm
  let front : List Piece :=
    (pl.places.zipIdx.filterMap fun ((_, arr, off, sz, quiet), k) =>
      (placeAt ctx arr off sz).map fun (a, lo) =>
        ⟨a, Lin.const lo, Lin.const (sz : Int), [.num (Lin.var (first.nvars + ctx.nreg + pl.genFrameVars.length + k))], atQuiet ctx quiet⟩) ++
    (List.range pl.genFrameVars.length).map (fun k =>
      let o := pl.genFrameVars.getD k 0
      ⟨.frame, Lin.const o, Lin.const 8, [.num (Lin.var (first.nvars + ctx.nreg + k))], quietAt first.facts .frame (Lin.const o) (Lin.const (o + 8)) first.mem⟩)
  have rawOk : MemOk ctx s0 ρ first.terms (front ++ first.mem) st.mem ∧
      (PlaceClean ctx pl s0 st → MemMarksOk ctx s0 ρ first.mem st.marks.mem → MemMarksOk ctx s0 ρ (front ++ first.mem) st.marks.mem) := by
    rw [show front ++ first.mem =
        (pl.places.zipIdx.filterMap fun ((_, arr, off, sz, quiet), k) =>
          (placeAt ctx arr off sz).map fun (a, lo) =>
            ⟨a, Lin.const lo, Lin.const (sz : Int), [.num (Lin.var (first.nvars + ctx.nreg + pl.genFrameVars.length + k))], atQuiet ctx quiet⟩) ++
        ((List.range pl.genFrameVars.length).map (fun k =>
          let o := pl.genFrameVars.getD k 0
          ⟨.frame, Lin.const o, Lin.const 8, [.num (Lin.var (first.nvars + ctx.nreg + k))], quietAt first.facts .frame (Lin.const o) (Lin.const (o + 8)) first.mem⟩) ++ first.mem)
        by dsimp only [front]; rw [List.append_assoc]]
    refine ⟨gSlotsOk.1.fronts fun q hq => ?_, fun clean Mm => (gSlotsOk.2 Mm).fronts fun q hq t x hx => ?_⟩
    · obtain ⟨⟨⟨nm, arr, off, sz, quiet⟩, k⟩, hk, hq⟩ := List.mem_filterMap.mp hq
      have hk' := List.mem_zipIdx_iff_getElem?.mp hk
      obtain ⟨⟨a, lo⟩, hpl, rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨_, hpos, _, hpow, hin⟩ := placeAt_inside hpl s0
      have sm := load_lt st.mem (a.addr ctx s0 lo) sz
      have hpv := pval k nm arr off sz quiet a lo hk' hpl
      refine ⟨fun y hy => ?_, fun x hx => ⟨fun _ => ?_, fun y hy => ?_⟩⟩
      · rw [List.mem_singleton.mp hy]; simp only [Says.good, ev_var, hpv]; omega
      · obtain ⟨h1, h2⟩ := hasSpan hx
        have := hin (x - lo).toNat (by omega)
        rwa [show lo + ((x - lo).toNat : Int) = x by omega] at this
      · obtain ⟨h1, h2⟩ := hasSpan hx
        rw [List.mem_singleton.mp hy]
        simp only [Says.so, ev_var, hpv, ev_const, Int.toNat_natCast]
        rw [load_byteAt_gen sz _ _ st.mem (by omega)]
        have := E.addr_add (hin 0 hpos) (k := (x - lo).toNat)
        rw [Int.ofNat_zero, Int.add_zero, show lo + ((x - lo).toNat : Int) = x by omega] at this
        rw [this]
    · obtain ⟨⟨⟨nm, arr, off, sz, quiet⟩, k⟩, hk, hq⟩ := List.mem_filterMap.mp hq
      have hk' := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk)
      obtain ⟨⟨a, lo⟩, hpl, rfl⟩ := Option.map_eq_some_iff.mp hq
      dsimp only at t
      obtain ⟨h1, h2⟩ := hasSpan hx
      have := clean.2 nm arr off sz quiet hk' t a lo hpl (x - lo).toNat (by omega)
      rwa [show lo + ((x - lo).toNat : Int) = x by omega] at this
  change MemOk _ _ _ _ (front ++ first.mem.filter fun q => !front.any (·.under q)) _ ∧
    (_ → _ → MemMarksOk _ _ _ (front ++ first.mem.filter fun q => !front.any (·.under q)) _)
  exact ⟨rawOk.1.filter_under, fun clean Mm => (rawOk.2 clean Mm).filter_under⟩

/-- Of every state of the machine of which the place says what it says, what the general state holds is
so: the registers, frame slots and array places not kept are the unknowns the general state made for them, and what was
so of the unknowns of before, when the path first came there, is so still. -/
theorem general_holds {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place) {base first : Sym}
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first)
    {ρb ρ : Nat → Int} {stb st : State} (Hb : Holds ctx s0 ρb base stb)
    (A : AtPlace ctx pl s0 first ρb ρ st) :
    Holds ctx s0 (generalRho ctx first.nvars pl s0 st ρ)
      (first.general ctx pl) st ∧
    (PlaceClean ctx pl s0 st → MemMarksOk ctx s0 ρ first.mem st.marks.mem →
      MemMarksOk ctx s0 (generalRho ctx first.nvars pl s0 st ρ) (first.general ctx pl).mem st.marks.mem) := by
  let pBase := first.nvars + ctx.nreg + pl.genFrameVars.length
  let ρG := generalRho ctx first.nvars pl s0 st ρ
  have ag : Agree first.nvars ρ ρG := by
    intro k hk
    show ρ k = generalRho ctx first.nvars pl s0 st ρ k
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hbase := wff.regs
  have hentry : ∀ r, r < ctx.nreg → ρG r = s0.reg r := by
    intro r hr
    show generalRho ctx first.nvars pl s0 st ρ r = s0.reg r
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact A.entry r hr
  have agb : Agree base.nvars ρb ρG := by
    rw [← same.nvars]; exact Agree.trans (Nat.le_refl _) A.outer ag
  have Hg := Hb.agree wfb agb
  have O := A.written.mono wff.pieces ag wff.words.table wff.words.atoms (Ext.refl _)
  have val : ∀ k, k < pl.genFrameVars.length → ρG (first.nvars + ctx.nreg + k) = (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int) := fun k hk => by
    show generalRho ctx first.nvars pl s0 st ρ (first.nvars + ctx.nreg + k) = _
    unfold generalRho
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have pval : ∀ k x arr off sz quiet a lo, pl.places[k]? = some (x, arr, off, sz, quiet) → placeAt ctx arr off sz = some (a, lo) →
      ρG (pBase + k) = (load st.mem (a.addr ctx s0 lo) sz : Int) := fun k x arr off sz quiet a lo hk hpl => by
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    show generalRho ctx first.nvars pl s0 st ρ (pBase + k) = _
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hk]
    dsimp only; rw [hpl]
  obtain ⟨pieces, marks⟩ := general_mem E pl (fun f m => by rw [same.facts] at m; exact Hg.facts f m) O A.frameSlots val pval
  refine ⟨{ entry := hentry, reg := ?_, small := A.small, zf := trivial, cf := trivial, facts := ?_, pieces := pieces, mem := A.mem, vecIntact := A.vecIntact,
            spans := by simp only [Sym.general, same.spans]; exact Hg.spans
            spec := by simp only [Sym.general, same.spec]; exact Hg.spec
            choices := by simp only [Sym.general, same.choices]; exact Hg.choices
            words := ⟨fun x ids h j hj => by
              have hlt := (wff.words.vec x ids h).2 _ (List.getElem_mem hj)
              have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
              rw [A.keptVec x ids h j hj, heq]
              exact (den_agree wff.words.table (fun k r hk => (ev_agree (wff.words.atoms k r hk) ag).symm) hlt).symm⟩
            known := fun k mk => by
              simp only [Sym.general, Sym.terms, same.known] at mk ⊢
              exact Known.holds_mono (wfb.known k mk) agb wfb.words.table wfb.words.atoms same.terms (Hb.known k mk) },
          fun clean Mm => marks clean (Mm.agree (fun p hp => ⟨(wff.pieces p hp).lo, (wff.pieces p hp).len⟩) ag)⟩
  · intro r hr
    show (st.reg r : Int) = ev ρG (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    by_cases hk : pl.keep.contains r = true
    · rw [if_pos hk, ← ev_agree (wff.reg r hr) ag]
      exact A.kept r hr hk
    · rw [if_neg hk, ev_var]
      show (st.reg r : Int) = generalRho ctx first.nvars pl s0 st ρ (first.nvars + r)
      unfold generalRho
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · intro f m
    simp only [Sym.general, Facts.mem_append, List.mem_append] at m
    rcases m with ((m | m) | m) | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := List.mem_range.mp (List.mem_filter.mp hr).1
      have sm := A.small r
      unfold M64 at sm
      have val : generalRho ctx first.nvars pl s0 st ρ (first.nvars + r) = st.reg r := by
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
      have val : generalRho ctx first.nvars pl s0 st ρ (first.nvars + ctx.nreg + k) =
          (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int) := by
        unfold generalRho
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · rw [holds_iff, ev_var, val]; omega
      · rw [holds_iff, ev_sub, ev_const, ev_var, val]; simp only [top]; omega
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨⟨⟨nm, arr, off, sz, quiet⟩, k⟩, hk, rfl⟩ := List.mem_map.mp hl
      have hk' := List.mem_zipIdx_iff_getElem?.mp hk
      have hklt := (List.getElem?_eq_some_iff.mp hk').1
      have hv0 : ρG (pBase + k) =
          match placeAt ctx arr off sz with
          | some (a, lo) => (load st.mem (a.addr ctx s0 lo) sz : Int)
          | none => 0 := by
        show generalRho ctx first.nvars pl s0 st ρ (pBase + k) = _
        unfold generalRho
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hk']
      have hbds : 0 ≤ ρG (pBase + k) ∧ ρG (pBase + k) < ((256 ^ sz : Nat) : Int) := by
        rw [hv0]
        cases placeAt ctx arr off sz with
        | none =>
          dsimp only
          have : 0 < 256 ^ sz := Nat.pow_pos (by decide)
          exact ⟨by omega, by omega⟩
        | some al =>
          dsimp only
          have sm := load_lt st.mem (al.1.addr ctx s0 al.2) sz
          exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr sm⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · rw [holds_iff, ev_var]; exact hbds.1
      · rw [holds_iff, ev_sub, ev_const, ev_var]
        change 0 ≤ ((256 ^ sz : Nat) : Int) - 1 - ρG (pBase + k)
        have := hbds.2; omega
    · rw [same.facts] at m; exact Hg.facts f m

theorem evalGeneralDecreases_ok {ctx : Ctx} {pl : Place} {baseNvars : Nat} {g0 g g' : Sym} {d : Row} {it r : Items}
    (h : evalGeneralDecreases ctx pl baseNvars g0 g it = .ok ((g', d), r)) :
    ∃ r1 r2, seval ctx (generalPlaceEnv ctx pl baseNvars g0) g pl.decreases it = .ok ((.val (.lin d), g'), r1) ∧ entail g'.facts d r1 = .ok ((), r2) := by
  unfold evalGeneralDecreases at h
  obtain ⟨⟨x, g1⟩, r1, he, h⟩ := V.bind_ok h
  cases x with
  | list _ | tail _ _ | bit _ => exact (refuse_ok h).elim
  | val v =>
    cases v with
    | lin d =>
      obtain ⟨_, r2, hent, h⟩ := V.bind_ok h
      cases V.pure_ok h
      exact ⟨_, _, he, hent⟩
    | _ => exact (refuse_ok h).elim

private theorem generalPlaceEnv_bounded {ctx : Ctx} (pl : Place) {first : Sym} (wff : WF ctx first)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) (hfr : frameVarsPresent pl.frameVars (first.general ctx pl) = true) :
    EnvB (first.general ctx pl).nvars (generalPlaceEnv ctx pl first.nvars (first.general ctx pl)) := by
  intro nv m
  unfold generalPlaceEnv at m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨⟨⟨x, _⟩, k⟩, hk, rfl⟩ := List.mem_map.mp m
    have hklt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)).1
    exact bounded_var (show first.nvars + ctx.nreg + pl.genFrameVars.length + k < first.nvars + ctx.nreg + pl.genFrameVars.length + pl.places.length by omega)
  · exact placeEnv_bounded pl (general_wf pl wff) hn hfr nv m

private theorem generalPlaceEnv_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (pl : Place) (baseNvars : Nat) (g : Sym) :
    EnvV ctx s0 ρ (generalPlaceEnv ctx pl baseNvars g) := by
  intro nv m
  unfold generalPlaceEnv at m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; trivial
  · exact placeEnv_valid pl g nv m

private theorem semEnv_generalPlaceEnv {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) (pl : Place) {first : Sym} {ρ : Nat → Int}
    (H0 : Holds ctx s0 (generalRho ctx first.nvars pl s0 st ρ) (first.general ctx pl) st)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) (hfr : frameVarsPresent pl.frameVars (first.general ctx pl) = true) :
    semEnv ctx s0 (generalRho ctx first.nvars pl s0 st ρ) (generalPlaceEnv ctx pl first.nvars (first.general ctx pl)) = placeVals ctx pl s0 st := by
  have hr := semEnv_placeEnv E pl H0 hn hfr
  unfold generalPlaceEnv placeVals
  unfold semEnv at hr ⊢
  rw [List.map_append, hr]
  congr 1
  rw [List.map_map]
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < pl.places.length
  · have hget : pl.places[k]? = some pl.places[k] := List.getElem?_eq_getElem hk
    rw [List.getElem?_map, List.getElem?_zipIdx, hget, Option.map_some, Option.map_some, List.getElem?_map, hget, Option.map_some]
    congr 1
    rcases hp : pl.places[k] with ⟨x, arr, off, sz, quiet⟩
    have hget' : pl.places[k]? = some (x, arr, off, sz, quiet) := hget.trans (congrArg some hp)
    dsimp only [Function.comp, semv, placeAtVal]
    rw [ev_var, Nat.zero_add]
    congr 2
    show generalRho ctx first.nvars pl s0 st ρ (first.nvars + ctx.nreg + pl.genFrameVars.length + k) = _
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hget']
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Of every state of the machine of which the place says what it says, the general state holds. -/
theorem buildGeneralPlace_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind : String}
    {base first g0 g : Sym} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (h : buildGeneralPlace ctx kind pl first items = .ok ((g0, g), rest))
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first) (Hb : Holds ctx s0 ρb base stb) (A : AtPlace ctx pl s0 first ρb ρ st) :
    EnvB g0.nvars (generalPlaceEnv ctx pl first.nvars g0) ∧ WF ctx g ∧ g0.nvars ≤ g.nvars ∧ first.nvars ≤ g.nvars ∧
      ∃ ρ', Holds ctx s0 ρ' g st ∧ Agree first.nvars ρ ρ' ∧ semEnv ctx s0 ρ' (generalPlaceEnv ctx pl first.nvars g0) = placeVals ctx pl s0 st ∧
        (PlaceMarksOk ctx pl s0 first ρ st → MemMarksOk ctx s0 ρ' g.mem st.marks.mem) := by
  unfold buildGeneralPlace at h
  split at h
  next => exact (refuse_ok h).elim
  next hfr0 =>
  obtain ⟨ga, _, e2, h⟩ := V.bind_ok h
  obtain ⟨g', _, hfin, h⟩ := V.bind_ok h
  have hp := V.pure_ok h; injection hp with hp _; injection hp with hg0 hg; subst hg0 hg
  have hfr0 : frameVarsPresent pl.frameVars (first.general ctx pl) = true := by simpa using hfr0
  obtain ⟨H0, M0⟩ := general_holds E pl wfb wff same Hb A
  have ag0 : Agree first.nvars ρ (generalRho ctx first.nvars pl s0 st ρ) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have envb0 := generalPlaceEnv_bounded pl wff hnames hfr0
  have envv0 := generalPlaceEnv_valid (ctx := ctx) (s0 := s0) (ρ := generalRho ctx first.nvars pl s0 st ρ) pl first.nvars (first.general ctx pl)
  have env0 := semEnv_generalPlaceEnv E pl H0 hnames hfr0
  obtain ⟨ρa, ca⟩ := suppose_all E _ pl.facts e2 H0 (general_wf pl wff) envb0 envv0 (fun e m => by rw [env0]; exact A.says.facts e m)
  obtain ⟨ρm, cm, hMm⟩ := supposeArray_all E pl.arrays hfin ca.holds ca.wf (envb0.mono ca.mono) (envv0.agree envb0 ca.agree) (by rw [← semEnv_agree envb0 ca.agree]; exact env0) A.says.arrays
  have c := ca.then cm
  have le0 : first.nvars ≤ (first.general ctx pl).nvars := by show first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length + pl.places.length; omega
  exact ⟨envb0, c.wf, c.mono, Nat.le_trans le0 c.mono, ρm, c.holds, Agree.trans le0 ag0 c.agree, by rw [← semEnv_agree envb0 c.agree]; exact env0,
    fun hPm => hMm hPm.1.1 ((M0 hPm.1 hPm.2).carry (suppose_all_shape pl.facts e2) (general_wf pl wff) ca.agree)⟩

/-- What `generalize` asks of a place and of the state in which a path comes there. -/
private theorem generalize_guard {ctx : Ctx} {s : Sym} {pl : Place}
    (h : ¬(!pl.keep.contains RSP || pl.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) || !frameVarsPresent pl.frameVars s || !placesDisjoint ctx pl.frameVars pl.places) = true) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ frameVarsPresent pl.frameVars s = true := by
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at h
  refine ⟨fun nr m => ?_, by simpa using h.1.2⟩
  have := List.any_eq_false.mp h.1.1.2 nr m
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
    {s first g : Sym} {d : Row} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : generalize ctx pl s items = .ok (((g, d), first), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first ∧ ∃ ρ1, Agree s.nvars ρ ρ1 ∧ s.nvars ≤ first.nvars ∧ AtPlace ctx pl s0 first ρ1 ρ1 st ∧
      (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMarksOk ctx pl s0 first ρ1 st) ∧
      ∀ ρ' st', AtPlace ctx pl s0 first ρ1 ρ' st' →
        WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
            (PlaceMarksOk ctx pl s0 first ρ' st' → MemMarksOk ctx s0 ρ'' g.mem st'.marks.mem) ∧
            Agree first.nvars ρ' ρ'' ∧ 0 ≤ ev ρ'' d ∧
            Value ctx.defs (placeVals ctx pl s0 st') pl.decreases (.int (ev ρ'' d)) := by
  unfold generalize at h
  split at h
  next => exact (refuse_ok h).elim
  next hguard =>
  obtain ⟨hnames, hfr⟩ := generalize_guard hguard
  obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
  dsimp only at h
  split at h
  next => exact (refuse_ok h).elim
  next =>
  obtain ⟨⟨g0, gm⟩, _, hbg, h⟩ := V.bind_ok h
  obtain ⟨_, _, hegd, h⟩ := V.bind_ok h
  cases V.pure_ok h
  obtain ⟨ρ1, c1, says, hms, _, _, _, hpm⟩ := placeShown_sound E pl hnames e1 hfr H wf
  have wf0 := pl.keptOf_wf c1.wf
  obtain ⟨H0, M0⟩ := pl.keptOf_sound c1.holds
  refine ⟨hnames, wf0, ρ1, c1.agree, c1.mono, .here H0 (frameSlots_of E H hfr) says, fun Mm => ⟨hpm Mm, M0 _ (Mm.carry hms wf c1.agree)⟩, fun ρ' st' A => ?_⟩
  obtain ⟨envb0, wm, le0, lef, ρm, Hm, agm, env0, hMm⟩ := buildGeneralPlace_sound E pl hnames hbg wf0 wf0 (.refl _) H0 A
  obtain ⟨_, _, he3, he4⟩ := evalGeneralDecreases_ok hegd
  obtain ⟨ρb, cb, sem, bd⟩ := seval_sound E _ pl.decreases he3 Hm wm (envb0.mono le0) (generalPlaceEnv_valid pl _ g0)
  rw [← semEnv_agree (envb0.mono le0) cb.agree, env0] at sem
  exact ⟨cb.wf, Nat.le_trans lef cb.mono, bd, ρb, cb.holds,
    (fun hPm => (hMm hPm).carry (seval_shape he3) wm cb.agree),
    Agree.trans lef agm cb.agree, entail_sound he4 ρb cb.holds.facts, sem⟩

/-- What another piece is seen to say of the same bytes too. -/
theorem Piece.saidBy_sound {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ) {T T' : List Node} (hw : WFT T) (ext : Ext T T') {n : Nat} {p r : Piece} (wp : p.wf n T.length) (h : p.saidBy facts r = true) :
    p.Follows ctx s0 ρ T T' r ∧ (r.good ctx s0 ρ → p.good ctx s0 ρ) := by
  unfold Piece.saidBy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨hq, h⟩ := h
  have quiet : p.quiet = true → r.quiet = true := fun e => by rcases hq with hq | hq; rw [e] at hq; (cases hq); exact hq
  rcases h with h1 | ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨quiet, fun y hy => by rw [h1] at hy; cases hy⟩, fun _ y hy => by rw [h1] at hy; cases hy⟩
  have row : ∀ {a b : Row}, (a == b) = true ∨ plainEq facts a b = true → ev ρ a = ev ρ b := fun h => h.elim (fun h => by rw [beq_iff_eq.mp h]) fun h => plainEq_sound h ρ hf
  have elo := row h1; have elen := row h2
  -- one thing that is seen to be said is the other, or a number that is equal
  have same : ∀ {y z : Says}, y.same facts z = true → y = z ∨ ∃ a b, y = .num a ∧ z = .num b ∧ ev ρ a = ev ρ b := fun {y z} h => by
    unfold Says.same at h
    split at h
    · next a b => exact Or.inr ⟨a, b, rfl, rfl, row (Bool.or_eq_true .. ▸ h)⟩
    · exact Or.inl (beq_iff_eq.mp h)
  have found : ∀ y ∈ p.says, ∃ z ∈ r.says, y.same facts z = true := fun y hy => List.any_eq_true.mp (List.all_eq_true.mp h3 y hy)
  refine ⟨⟨quiet, fun y hy => ?_⟩, fun g y hy => ?_⟩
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
    (ext : Ext first.terms s.terms) (good : ∀ p ∈ first.mem, p.good ctx s0 ρ) :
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
      rcases t with t | t
      · exact t hu.1
      · rw [hu.2] at t; cases t
    | some r =>
      simp only [hr] at hu
      have hn := (now u mu).2.2 r hr x u1 u2
      exact Or.inr ⟨r, area ▸ hn, (Piece.saidBy_sound H.facts wff.words.table ext (wff.pieces p mp) hu).1⟩

private theorem arriveCommon_checks {ctx : Ctx} {kind vecMsg : String} {pl : Place} {first s s1m : Sym} {left : List (String × SVal)} {items rm : Items}
    (hc : arriveCommon ctx kind vecMsg pl first s items = .ok ((left, s1m), rm)) :
    (∀ r, pl.keep.contains r = true → s.reg r = first.reg r) ∧
    writtenMatches first s = true ∧
    frameVarsPresent pl.frameVars s = true ∧
    (∀ r ∈ first.vecIntact, r ∈ s.vecIntact) ∧
    (first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) = true ∧
    tabExtCheck first.tab s.tab = true ∧
    placeShown ctx kind pl s items = .ok ((left, s1m), rm) := by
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
    {first s' : Sym} {left : List (String × SVal)} {items rest : Items} {ρb : Nat → Int}
    (h : arriveCommon ctx kind vecMsg pl first s items = .ok ((left, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first)
    (ha : Agree first.nvars ρb ρ) (good : ∀ p ∈ first.mem, p.good ctx s0 ρ) :
    AtPlace ctx pl s0 first ρb ρ st ∧ (MemMarksOk ctx s0 ρ s.mem st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st) ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnvB s'.nvars (left ++ placeEnv ctx pl s) ∧ EnvV ctx s0 ρ' (left ++ placeEnv ctx pl s) ∧
      semEnv ctx s0 ρ' (left ++ placeEnv ctx pl s) = placeVals ctx pl s0 st := by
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
  obtain ⟨ρ', c, says, _, envb, envv, env1, hpm⟩ := placeShown_sound E pl hn hshown hfr H wf
  obtain ⟨written, Mw⟩ := writtenMatches_sound H wff hout ext good
  exact ⟨⟨ha, H.entry, (fun r hr hk => by rw [← hkeep r hk]; exact H.reg r hr), H.small,
      written, frameSlots_of E H hfr, H.mem, says,
      fun r hr => H.vecIntact r (hvi r hr), hkv⟩,
    fun Mm => ⟨hpm Mm, Mw _ Mm⟩,
    ρ', c, envb, envv, env1⟩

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
  obtain ⟨⟨left, s1⟩, _, hc, h⟩ := V.bind_ok h
  obtain ⟨at_, hpm, ρ1, c1, envb, envv, env1⟩ := arriveCommon_sound E pl hn hc H wf wff (Agree.refl _ _) fun p hp => was.good p hp
  obtain ⟨⟨dres, s2⟩, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨ρ2, c2, sem, bd⟩ := seval_sound E _ pl.decreases e2 c1.holds c1.wf envb envv
  have env2 : semEnv ctx s0 ρ2 (left ++ placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    rw [← semEnv_agree envb c2.agree]; exact env1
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
  | .lin r, h => by simpa [svalScoped, SVal.bounded, bounded] using h
  | .items l, h => svalListScoped_bounded l h
  | .region _, _ => trivial
  | .slice _ o l, h | .inSlice _ o l, h => by
    simp only [svalScoped, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | .bool _, _ => trivial
  | .inRun _, _ => trivial
  | .put base o v, h => by
    simp only [svalScoped, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨svalScoped_bounded base h.1.1, h.1.2, h.2⟩
  | .mutCall _ _ args, h | .made _ args _ _ _ _, h => svalListScoped_bounded args h

theorem svalListScoped_bounded {n : Nat} : ∀ (args : List SVal), svalListScoped n args = true → SVal.boundedList n args
  | [], _ => trivial
  | v :: rest, h => by
    simp only [svalListScoped, Bool.and_eq_true] at h
    exact ⟨svalScoped_bounded v h.1, svalListScoped_bounded rest h.2⟩

end

/-- What is left of a piece in a scope speaks only of what is there. -/
theorem Piece.scoped_wf {n : Nat} (regs : ctx.nreg ≤ n) (t : Nat) (p : Piece) : (p.scoped ctx n t).wf n t := by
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
  · split
    · exact ⟨bounded_const _ _, bounded_const _ _, nofun⟩
    · next w _ =>
      refine ⟨bounded_const _ _, ?_, nofun⟩
      cases ho : ctx.contract.outs[w]? with
      | none => exact bounded_const _ _
      | some o =>
        obtain ⟨_, _, l⟩ := o
        exact RegionLen.row_bounded regs l fun _ _ e => outs_reg_lt (List.mem_of_getElem? ho) e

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
      !frameVarsPresent pl.frameVars s || !placesDisjoint ctx pl.frameVars pl.places then none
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
      have := Piece.scoped_wf (ctx := ctx) wfb.regs firstTab.arr.size
        { q0 with lo := normRow q0.lo, says := q0.says.map fun x => match x with | .num r => if q0.area == .frame then x else .num (normRow r) | x => x }
      exact ⟨this.lo, this.len, fun y hy => Says.wf_mono (Nat.le_refl _) (by simp [Sym.terms, Tab.list]) (this.says y hy)⟩

theorem generalizeJoin_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {base s first g0 g : Sym} {kind : String} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (hj : joinFirst ctx base s pl = some first)
    (h : buildGeneralPlace ctx kind pl first items = .ok ((g0, g), rest))
    (Hb : Holds ctx s0 ρb base stb) (wfb : WF ctx base) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ first.nvars = base.nvars ∧ WF ctx first ∧
    ∀ ρ' st', AtPlace ctx pl s0 first ρb ρ' st' →
      ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
        (PlaceMarksOk ctx pl s0 first ρ' st' → MemMarksOk ctx s0 ρ'' g.mem st'.marks.mem) ∧
        WF ctx g ∧ base.nvars ≤ g.nvars ∧ Agree base.nvars ρ' ρ'' := by
  obtain ⟨same, hnames, wff⟩ := joinFirst_props hj wfb
  refine ⟨hnames, same.nvars, wff, fun ρ' st' A => ?_⟩
  obtain ⟨_, wg, _, lef, ρ'', Hg, ag, _, hM⟩ := buildGeneralPlace_sound E pl hnames h wfb wff same Hb A
  exact ⟨ρ'', Hg, hM, wg, same.nvars ▸ lef, same.nvars ▸ ag⟩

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
      rcases said with e1 | said
      · exact fun y hy => by rw [e1] at hy; cases hy
      · obtain ⟨q, hq, hs⟩ := List.any_eq_true.mp said
        obtain ⟨_, g⟩ := Piece.saidBy_sound (ctx := ctx) (s0 := s0) H.facts wff.words.table ext (wff.pieces p hp) (Bool.and_eq_true .. ▸ hs).2
        exact g (H.pieces.good q hq)
    exact ⟨at_, hpm⟩
  · exact (refuse_ok h).elim

end Ode
