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

theorem semEnv_placeEnv {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (pl : Place)
    (hentry : ∀ r, r < ctx.nreg → ρ r = s0.reg r) (hreg : ∀ r, r < ctx.nreg → (st.reg r : Int) = ev ρ (s.reg r))
    (hframe : ∀ o v, (o, v) ∈ s.frame → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧
      (load st.mem ((s0.reg RSP : Int) + o).toNat 8 : Int) = ev ρ v)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) (hfr : frameVarsPresent pl.frameVars s = true) :
    semEnv ctx s0 ρ (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
  have h2 := semEnv_symEnv ctx s0 ρ hentry
  unfold semEnv at h2 ⊢
  unfold placeEnv placeVals
  rw [List.map_append, List.map_append, List.map_map, List.map_map, h2]
  congr 1
  congr 1
  · apply List.map_congr_left
    intro ⟨n, r⟩ m
    simp only [Function.comp, semv]
    rw [hreg r (hn (n, r) m)]
  · apply List.map_congr_left
    intro ⟨n, o⟩ m
    simp only [Function.comp, semv]
    have hsome : (s.frame.lookup o).isSome = true := List.all_eq_true.mp hfr (n, o) m
    cases hl : s.frame.lookup o with
    | none => simp [hl] at hsome
    | some v =>
      simp only [hl, Option.getD_some]
      rw [(hframe o v (frameLookup_mem hl)).2.2]

theorem placeEnv_bounded {ctx : Ctx} (pl : Place) {s : Sym} (wf : WF ctx s)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) (hfr : frameVarsPresent pl.frameVars s = true) :
    EnvB s.nvars (placeEnv ctx pl s) := by
  intro nv m
  unfold placeEnv at m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨⟨n, r⟩, hm, rfl⟩ := List.mem_map.mp m
      exact wf.reg r (hn (n, r) hm)
    · obtain ⟨⟨n, o⟩, hm, rfl⟩ := List.mem_map.mp m
      have hsome : (s.frame.lookup o).isSome = true := List.all_eq_true.mp hfr (n, o) hm
      cases hl : s.frame.lookup o with
      | none => simp [hl] at hsome
      | some v =>
        show SVal.bounded s.nvars (SVal.lin ((s.frame.lookup o).getD (Lin.const 0)))
        simp only [hl, Option.getD_some]
        exact wf.frame o v (frameLookup_mem hl)
  · exact (symEnv_bounded ctx.contract).mono wf.regs nv m

theorem placeEnv_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (pl : Place) (s : Sym) :
    EnvV ctx s0 ρ (placeEnv ctx pl s) := by
  intro nv m
  unfold placeEnv at m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp m; trivial
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp m; trivial
  · exact symEnv_valid ctx s0 ρ nv m

/-! ## What a place says of vector registers -/

/-- The names of a place as values, for what it says of vector registers: a name the place gives is what its
register holds; the contract's names are what they are for an `ensures` of a whole run of words (`envW`). -/
def placeValsW (ctx : Ctx) (pl : Place) (s0 st : State) : List (String × Val) :=
  pl.names.map (fun nr => (nr.1, Val.int (st.reg nr.2))) ++ ctx.contract.envW s0

/-- What a place says of a cell of the frame, of a state of the machine there: word `i` of the sixty-four
bytes that lie `C.off` bytes above the stack pointer is the word the place's expression gives, with the word's
number under its name. -/
def CellSays (ctx : Ctx) (pl : Place) (s0 st : State) (C : PlaceCell) : Prop :=
  ∀ i : Nat, i < 16 → Value ctx.defs ((C.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st) C.e
      (.word (load st.mem (st.reg RSP + C.off + 4 * i) 4))

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}

theorem namesW_den (H : Holds ctx s0 ρ s st) : ∀ (names : List (String × Nat)), (∀ nr ∈ names, nr.2 < ctx.nreg) →
    EnvDen ctx s0 ρ s.terms (names.map fun nr => (nr.1, WVal.num (s.reg nr.2))) (names.map fun nr => (nr.1, Val.int (st.reg nr.2)))
  | [], _ => by simp [EnvDen]
  | (x, r) :: more, hn => by
    have hd := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (s.reg r)
    rw [← H.reg r (hn (x, r) (List.mem_cons_self ..))] at hd
    exact ⟨rfl, hd, namesW_den H more (fun nr m => hn nr (List.mem_cons_of_mem _ m))⟩

/-- The names at a place on words stand for the names at the place in the account. -/
theorem placeW_den {p : Program} (E : Setting ctx p s0) (pl : Place) (H : Holds ctx s0 ρ s st) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    EnvDen ctx s0 ρ s.terms (placeW ctx pl s) (placeValsW ctx pl s0 st) :=
  EnvDen.append (namesW_den H pl.names hn) (wenv_sound E H)

end

/-! ## Lists by their places -/

theorem mapSome_spec {α β : Type} {f : α → Option β} (d : β) : ∀ {l : List α} {bs : List β},
    mapSome f l = some bs → bs.length = l.length ∧ ∀ k (hk : k < l.length), f l[k] = some (bs.getD k d)
  | [], bs, h => by
    simp only [mapSome, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | i :: more, bs, h => by
    simp only [mapSome] at h
    cases hi : f i with
    | none => simp [hi] at h
    | some b =>
      cases hr : mapSome f more with
      | none => simp [hi, hr] at h
      | some rest =>
        simp only [hi, hr, Option.some.injEq] at h
        subst h
        obtain ⟨len, each⟩ := mapSome_spec d hr
        refine ⟨by simp [len], fun k hk => ?_⟩
        cases k with
        | zero => simpa using hi
        | succ k => simpa using each k (by simpa using hk)

/-! ### What a place says of cells of the frame -/

/-- The terms `cellIds` gives are sixteen, and each is the term, of the table, of the word the place's
expression gives for that word's number. -/
theorem cellIds_spec {s : Sym} {look : Tab} {env : List (String × WVal)} {C : PlaceCell} {ids : List Nat}
    (h : cellIds ctx look env s C = some ids) :
    ids.length = 16 ∧ ∀ i : Nat, i < 16 → ∃ xs, weval ctx look s WFUEL ((C.x, .int i) :: env) C.e = some (.word xs) ∧
      wordId look xs = some (ids.getD i 0) ∧ ids.getD i 0 < s.terms.length := by
  unfold cellIds at h
  obtain ⟨len, each⟩ := mapSome_spec 0 h
  refine ⟨by simpa using len, ?_⟩
  intro i hi
  have e := each i (by simpa using hi)
  rw [List.getElem_range] at e
  cases hw : weval ctx look s WFUEL ((C.x, .int i) :: env) C.e with
  | none => simp [hw] at e
  | some v =>
    cases v with
    | word xs =>
      simp only [hw] at e
      cases hid : wordId look xs with
      | none => simp [hid] at e
      | some a =>
        simp only [hid, Option.filter] at e
        split at e
        next hlt =>
          injection e with e
          subst e
          exact ⟨xs, rfl, hid, by rw [← Tab.size_eq_length]; simpa using hlt⟩
        next => cases e
    | _ => simp [hw] at e

/-- Where the cell lies: `cellRow` is how far it is from where the stack pointer was at entry. -/
theorem cellRow_eval {s : Sym} (H : Holds ctx s0 ρ s st) (C : PlaceCell) :
    (s0.reg RSP : Int) + ev ρ (cellRow s C) = ((st.reg RSP + C.off : Nat) : Int) := by
  have e1 := frameOffset_eval H (s.reg RSP)
  have e2 := H.reg RSP ctx.rsp_lt
  simp only [cellRow, ev_add, ev_const, e1]
  omega

/-- What the verifier has shown of a cell of the frame is so of the machine's state. -/
theorem cellShown_sound {p : Program} {s : Sym} (E : Setting ctx p s0) (pl : Place) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {C : PlaceCell} (h : cellShown ctx pl s C = true) : CellSays ctx pl s0 st C := by
  intro i hi
  unfold cellShown at h
  cases hids : cellIds ctx s.tab (placeW ctx pl s) s C with
  | none => simp [hids] at h
  | some ids =>
    cases hf : s.spill.find? (fun (o, _) => o == cellRow s C) with
    | none => simp [hids, hf] at h
    | some found =>
      obtain ⟨o, held⟩ := found
      simp only [hids, hf, beq_iff_eq] at h
      subst h
      have hs : (o, ids) ∈ s.spill := List.mem_of_find?_eq_some hf
      have heq : o = cellRow s C := by simpa only [beq_iff_eq] using List.find?_some hf
      subst heq
      obtain ⟨len, each⟩ := cellIds_spec hids
      obtain ⟨xs, hw, hid, _⟩ := each i hi
      obtain ⟨B, hB⟩ := held_bound H
      obtain ⟨a, ea, da⟩ := weval_sound H wf hB WFUEL ((C.x, .int i) :: placeW ctx pl s)
        ((C.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st) _ _ hw ⟨rfl, WDen.int i, placeW_den E pl H hn⟩
      cases da
      have ew := (H.words.spill _ ids hs).2 i (by omega)
      rw [cellRow_eval H C, Int.toNat_natCast] at ew
      refine ⟨WFUEL + B, ?_⟩
      rw [ea, ew, wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hid]

/-- What a place says of a cell of the frame, taken as known of the general state: what the state then
holds is so, of every state of the machine of which the place says it. -/
theorem supposeCell_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {g g' : Sym} {C : PlaceCell} {items rest : Items}
    (h : supposeCell ctx pl g C items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (says : CellSays ctx pl s0 st C) : Carried ctx s0 ρ g ρ g' st := by
  unfold supposeCell at h
  cases hids : cellIds ctx g.tab (placeW ctx pl g) g C with
  | none => simp only [hids] at h; exact (refuse_ok h).elim
  | some ids =>
    simp only [hids] at h
    have hp := V.pure_ok h
    injection hp with e1 _
    subst e1
    obtain ⟨len, each⟩ := cellIds_spec hids
    obtain ⟨B, hB⟩ := held_bound H
    have addr := cellRow_eval H C
    have pos : 0 ≤ (s0.reg RSP : Int) + ev ρ (cellRow g C) := by rw [addr]; omega
    have words : ∀ k, k < ids.length →
        load st.mem (((s0.reg RSP : Int) + ev ρ (cellRow g C)).toNat + 4 * k) 4 = den (inpOf ctx s0) ρ g.terms (ids.getD k 0) := by
      intro k hk
      obtain ⟨xs, hw, hid, _⟩ := each k (by omega)
      obtain ⟨a, ea, da⟩ := weval_sound H wf hB WFUEL ((C.x, .int k) :: placeW ctx pl g)
        ((C.x, Val.int (k : Int)) :: placeValsW ctx pl s0 st) _ _ hw ⟨rfl, WDen.int k, placeW_den E pl H hn⟩
      cases da
      obtain ⟨fuel, hv⟩ := says k (by omega)
      have u := Value.unique ⟨_, ea⟩ ⟨fuel, hv⟩
      injection u with u
      rw [addr, Int.toNat_natCast, ← u, wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hid]
    have bd : bounded g.nvars (cellRow g C) :=
      bounded_add (bounded_sub (wf.reg RSP ctx.rsp_lt) (bounded_var (Nat.lt_of_lt_of_le ctx.rsp_lt wf.regs)))
        (bounded_const _ _)
    have lt : ∀ i ∈ ids, i < g.terms.length := by
      intro i mi
      obtain ⟨k, hk, ek⟩ := List.getElem_of_mem mi
      obtain ⟨_, _, _, l⟩ := each k (by omega)
      have eg : ids.getD k 0 = i := by simp [List.getD, List.getElem?_eq_getElem hk, ek]
      rw [eg] at l; exact l
    refine ⟨Agree.refl _ _, Nat.le_refl _, ?_, ?_⟩
    · exact {
        ranges := H.ranges
        entry := H.entry, reg := H.reg, small := H.small, zf := H.zf, cf := H.cf, frame := H.frame, frameW := H.frameW, frameB := H.frameB, frameRuns := H.frameRuns, facts := H.facts,
        bytes := H.bytes, spec := H.spec, mem := H.mem, wrote := H.wrote, known := H.known,
        words := ⟨H.words.vec, H.words.intact, H.words.wrote, fun off ids' m =>
          (List.mem_cons.mp m).elim
            (fun e => by
              injection e with eo ei
              subst eo; subst ei
              exact ⟨pos, words⟩)
            (H.words.spill off ids')⟩,
        vecIntact := H.vecIntact, muts := H.muts, mutBytes := H.mutBytes }
    · exact {
        ranges := wf.ranges
        regs := wf.regs, reg := wf.reg, zf := wf.zf, cf := wf.cf, frame := wf.frame, frameW := wf.frameW, frameB := wf.frameB, frameRuns := wf.frameRuns, facts := wf.facts, bytes := wf.bytes,
        spec := wf.spec, wrote := wf.wrote, known := wf.known,
        words := ⟨wf.words.table, wf.words.atoms, wf.words.vec, wf.words.rotrs, wf.words.wrote, fun off ids' m =>
          (List.mem_cons.mp m).elim
            (fun e => by
              injection e with eo ei
              subst eo; subst ei
              exact ⟨bd, len, lt⟩)
            (wf.words.spill off ids')⟩,
        muts := wf.muts, mutBytes := wf.mutBytes, noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange }

theorem supposeCells_all {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    ∀ (cells : List PlaceCell) {g g' : Sym} {items rest : Items},
    fold (supposeCell ctx pl) g cells items = .ok (g', rest) → Holds ctx s0 ρ g st → WF ctx g →
    (∀ C ∈ cells, CellSays ctx pl s0 st C) → Carried ctx s0 ρ g ρ g' st
  | [], g, g', items, rest, h, H, wf, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact Carried.here H wf
  | C :: more, g, g', items, rest, h, H, wf, says => by
    simp only [fold] at h
    obtain ⟨g1, r1, e1, h⟩ := V.bind_ok h
    have c1 := supposeCell_sound E pl hn e1 H wf (says C (List.mem_cons_self ..))
    exact c1.then (supposeCells_all E pl hn more h c1.holds c1.wf (fun C' m => says C' (List.mem_cons_of_mem _ m)))

/-! ## A place, and the general state -/

/-- What a place says a loop has written of a run, of a state of the machine there: the run is one given to write;
the definition is a list made thing by thing, of no more things than the run has places; and each place
of the run in the prefix (`0..lo`) or suffix (`lo..hi`) holds the list's thing there. -/
def WroteSays (ctx : Ctx) (pl : Place) (s0 st : State) : String × SExpr × String × SExpr × Bool → Prop
  | (run, lo, f, args, fromStart) =>
    ∃ w r n a f' vs params x b hi eb, findOutNamed run ctx.contract.outs 0 = some (w, n) ∧ ctx.contract.outs[w]? = some (run, r, n) ∧
      Value ctx.defs (placeVals ctx pl s0 st) lo (.int a) ∧ 0 ≤ a ∧
      EachResolved ctx.defs (placeVals ctx pl s0 st) (.call f args) f' vs ∧
      eachOfStrided ctx f' vs.length = some (params, x, b, hi, eb) ∧
      (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧ hi * eb ≤ n ∧
      ∀ j : Nat, (if fromStart then (j : Int) < a else a ≤ j) → j < hi →
        Value ctx.defs ((x, .int (j : Int)) :: params.zip vs) b (.int (load st.mem (s0.reg r + j * eb) eb))

theorem rangeBase_bounded {ctx : Ctx} {s : Sym} (wf : WF ctx s) (w : Nat) (f : String) (vs : List SVal) (hi : Nat) (fromStart : Bool) (eb : Nat) :
    bounded s.nvars (rangeBase s w f vs hi fromStart eb) := by
  unfold rangeBase
  split
  · next rg hr => exact (wf.ranges rg (List.mem_of_find?_eq_some hr)).1
  · cases fromStart <;> exact bounded_const _ _

/-- On its side of the boundary already held, the run holds the list. -/
theorem rangeBase_holds (H : Holds ctx s0 ρ s st) {w : Nat} {name : String} {r n : Nat} (hw : ctx.contract.outs[w]? = some (name, r, n))
    {f : String} {vs : List SVal} {params : List String} {x : String} {b : SExpr} {hi eb : Nat}
    (heach : eachOfStrided ctx f vs.length = some (params, x, b, hi, eb)) (fromStart : Bool) :
    0 ≤ ev ρ (rangeBase s w f vs hi fromStart eb) ∧
    ∀ j : Nat, (if fromStart then (j : Int) < ev ρ (rangeBase s w f vs hi fromStart eb) else ev ρ (rangeBase s w f vs hi fromStart eb) ≤ j) → j < hi →
      Value ctx.defs ((x, .int j) :: params.zip (vs.map (semv ctx s0 ρ))) b (.int (load st.mem (s0.reg r + j * eb) eb)) := by
  unfold rangeBase
  split
  · next rg hr =>
    have same := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨⟨⟨⟨hw', hf⟩, hargs⟩, hfs⟩, heb⟩ := same
    obtain ⟨_, _, _, _, _, _, _, q1, q2, _, _, q4, _, q5, _⟩ := H.ranges rg (List.mem_of_find?_eq_some hr)
    rw [hw', hw] at q1; cases q1
    rw [hf, hargs, heach, heb] at q2; cases q2
    rw [hfs, hargs, heb] at q5
    exact ⟨q4, q5⟩
  · cases fromStart
    · exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, ev_const]; omega, fun j h hj => by
        simp only [Bool.false_eq_true, ↓reduceIte, ev_const] at h; omega⟩
    · exact ⟨by simp only [↓reduceIte, ev_const]; omega, fun j h hj => by simp only [↓reduceIte, ev_const] at h; omega⟩

theorem Holds.addRange (H : Holds ctx s0 ρ s st) (rg : RangeF) (h : RangeHolds ctx s0 ρ rg st.mem) :
    Holds ctx s0 ρ { s with ranges := rg :: s.ranges } st :=
  ⟨H.entry, H.reg, H.small, H.zf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns, H.facts, H.bytes, H.spec, H.mem, H.wrote, H.words, H.known,
   List.forall_mem_cons.mpr ⟨h, H.ranges⟩, H.vecIntact, H.muts, H.mutBytes⟩

theorem WF.addRange (wf : WF ctx s) (rg : RangeF) (bl : bounded s.nvars rg.lo) (ba : ∀ v ∈ rg.args, v.bounded s.nvars)
    (hnm : mutRun ctx rg.w = false) :
    WF ctx { s with ranges := rg :: s.ranges } :=
  ⟨wf.regs, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote, wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known,
   List.forall_mem_cons.mpr ⟨⟨bl, ba⟩, wf.ranges⟩, wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW,
   List.forall_mem_cons.mpr ⟨hnm, wf.noMutRange⟩⟩

theorem evalRangeHeader_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {run : String} {lo : SExpr} {f : String} {args : SExpr} {w n : Nat} {L : Row} {f' : String} {vs : List SVal} {s3 : Sym} {items rest : Items}
    (h : evalRangeHeader ctx pl s run lo f args items = .ok ((w, n, L, f', vs, s3), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ3, Carried ctx s0 ρ s ρ3 s3 st ∧
      findOutNamed run ctx.contract.outs 0 = some (w, n) ∧
      bounded s3.nvars L ∧ (∀ v ∈ vs, v.bounded s3.nvars) ∧ (∀ v ∈ vs, v.valid ctx s0 ρ3) ∧
      Value ctx.defs (placeVals ctx pl s0 st) lo (.int (ev ρ3 L)) ∧
      EachResolved ctx.defs (placeVals ctx pl s0 st) (.call f args) f' (vs.map (semv ctx s0 ρ3)) := by
  unfold evalRangeHeader at h
  split at h
  next => exact (refuse_ok h).elim
  next hfr =>
  have hfr : frameVarsPresent pl.frameVars s = true := by simpa using hfr
  cases hfo : findOutNamed run ctx.contract.outs 0 with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some wn =>
    obtain ⟨w0, n0⟩ := wn
    simp only [hfo] at h
    have envb : EnvB s.nvars (placeEnv ctx pl s) := placeEnv_bounded pl wf hn hfr
    have env0 := semEnv_placeEnv (ctx := ctx) pl H.entry H.reg H.frame hn hfr
    obtain ⟨⟨rlo, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨L0, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨f0, vs0, s3'⟩, _, e3, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E _ lo e1 H wf envb (placeEnv_valid pl s)
    obtain ⟨ρ2, c2, vlo, bL⟩ := numberV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
    have c12 := c1.then c2
    obtain ⟨ρ3, c3, bd3, rv3, hres3⟩ := resolveEachCall_sound E DEEP e3 c2.holds c2.wf (envb.mono c12.mono) (placeEnv_valid pl s)
    have c13 := c12.then c3
    have hp := V.pure_ok h
    injection hp with hp _
    injection hp with hw hp; injection hp with hn0 hp; injection hp with hL hp
    injection hp with hf0 hp; injection hp with hvs hs3
    subst hw hn0 hL hf0 hvs hs3
    have eL : ev ρ2 L = ev ρ3 L := ev_agree bL c3.agree
    have vlo' : Value ctx.defs (placeVals ctx pl s0 st) lo (.int (ev ρ3 L)) := by
      rw [← eL, ← env0, semEnv_agree envb c1.agree]; exact vlo
    have hres3' : EachResolved ctx.defs (placeVals ctx pl s0 st) (.call f args) f' (vs.map (semv ctx s0 ρ3)) := by
      rw [← env0, semEnv_agree envb c13.agree]; exact hres3
    exact ⟨ρ3, c13, rfl, bounded_mono c3.mono bL, bd3, rv3, vlo', hres3'⟩

/-- What a place says of a run given to write, where it is shown, is so. -/
theorem wroteShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {clause : String × SExpr × String × SExpr × Bool} {s' : Sym} {items rest : Items}
    (h : wroteShown ctx pl s clause items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ WroteSays ctx pl s0 st clause := by
  obtain ⟨run, lo, f, args, fromStart⟩ := clause
  unfold wroteShown at h
  obtain ⟨⟨w, n, L, fRes, vs, s3⟩, _, eh, h⟩ := V.bind_ok h
  obtain ⟨ρ3, c13, hfo, bL, bvs, rv3, vlo3, hres3⟩ := evalRangeHeader_sound E pl hn eh H wf
  obtain ⟨r, _, hw⟩ := findOutNamed_spec hfo
  simp only [Nat.sub_zero] at hw
  cases heach : eachOfStrided ctx fRes vs.length with
  | none => simp only [heach] at h; exact (refuse_ok h).elim
  | some q =>
    obtain ⟨params, x, b, hi, eb⟩ := q
    simp only [heach] at h
    split at h
    next => exact (refuse_ok h).elim
    next hnhi =>
    obtain ⟨_, _, heb_or, _, _, _, _, _⟩ := eachOfStrided_spec heach
    have heb_pos : eb > 0 := by rcases heb_or with rfl | rfl | rfl | rfl <;> omega
    obtain ⟨_, _, g1, h⟩ := V.bind_ok h
    have g1 : 0 ≤ ev ρ3 L := entail_sound g1 ρ3 c13.holds.facts
    have bbase := rangeBase_bounded c13.wf w fRes vs hi fromStart eb
    have base0 := (rangeBase_holds c13.holds hw heach fromStart).1
    have held := fun ρ' (a : Agree s3.nvars ρ3 ρ') => (rangeBase_holds (c13.holds.agree c13.wf a) hw heach fromStart).2
    generalize rangeBase s3 w fRes vs hi fromStart eb = base at h bbase base0 held
    cases hk : constOf s3.facts (if fromStart = true then Lin.sub L base else Lin.sub base L) with
    | none => simp only [hk] at h; exact (refuse_ok h).elim
    | some k =>
      simp only [hk] at h
      split at h
      next => exact (refuse_ok h).elim
      next hkk =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hkk
      have ek := constOf_sound hk ρ3 c13.holds.facts
      obtain ⟨ρ4, c4, fill⟩ := filled_sound E hw k.toNat 0 h c13.holds c13.wf (EnvB.zip params vs bvs) (EnvV.zip params vs rv3)
        (by cases fromStart <;> first | exact bL | exact bbase) heb_pos (by cases fromStart <;> first | exact g1 | exact base0)
      have eL : ev ρ3 L = ev ρ4 L := ev_agree bL c4.agree
      have eB : ev ρ3 base = ev ρ4 base := ev_agree bbase c4.agree
      have same : vs.map (semv ctx s0 ρ3) = vs.map (semv ctx s0 ρ4) :=
        List.map_congr_left fun v hv => semv_agree (bvs v hv) c4.agree
      refine ⟨ρ4, c13.then c4, w, r, n, ev ρ4 L, fRes, vs.map (semv ctx s0 ρ4), params, x, b, hi, eb, hfo, hw, by rw [← eL]; exact vlo3,
        by rw [← eL]; exact g1, by rw [← same]; exact hres3, by rw [List.length_map]; exact heach, heb_or, by omega, fun j lej hj => ?_⟩
      have held := held ρ4 c4.agree j
      cases fromStart
      · simp only [Bool.false_eq_true, ↓reduceIte, ev_sub] at lej ek fill held
        by_cases near : (j : Int) < ev ρ4 L + k
        · have := fill (j - (ev ρ4 L).toNat) (by omega)
          rw [show ev ρ4 L + ((0 + (j - (ev ρ4 L).toNat) : Nat) : Int) = (j : Int) by omega, semEnv_zip] at this
          simpa using this
        · exact held (by omega) hj
      · simp only [↓reduceIte, ev_sub] at lej ek fill held
        by_cases near : ev ρ4 base ≤ (j : Int)
        · have := fill (j - (ev ρ4 base).toNat) (by omega)
          rw [show ev ρ4 base + ((0 + (j - (ev ρ4 base).toNat) : Nat) : Int) = (j : Int) by omega, semEnv_zip] at this
          simpa using this
        · exact held (by omega) hj

theorem wroteShown_all {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    ∀ (cs : List (String × SExpr × String × SExpr × Bool)) {s s' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (wroteShown ctx pl) s cs items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ c ∈ cs, WroteSays ctx pl s0 st c
  | [], _, _, _, _, ρ, h, H, wf => by
    simp only [fold] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, fun _ m => nomatch m⟩
  | c :: more, _, _, _, _, _, h, H, wf => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1, says⟩ := wroteShown_sound E pl hn e1 H wf
    obtain ⟨ρ2, c2, rest⟩ := wroteShown_all E pl hn more h c1.holds c1.wf
    exact ⟨ρ2, c1.then c2, List.forall_mem_cons.mpr ⟨says, rest⟩⟩

/-- What a place says a loop has written of a run, taken as known in the place's general state: it is so there. -/
theorem supposeWrote_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {clause : String × SExpr × String × SExpr × Bool} {g' : Sym} {items rest : Items}
    (h : supposeWrote ctx pl g clause items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (says : WroteSays ctx pl s0 st clause) : ∃ ρ', Carried ctx s0 ρ g ρ' g' st := by
  obtain ⟨run, lo, f, args, fromStart⟩ := clause
  unfold supposeWrote at h
  obtain ⟨⟨w, n, L, fRes, vs, g3⟩, _, eh, h⟩ := V.bind_ok h
  obtain ⟨ρ3, c13, hfo, bL, bvs, rv3, vlo', hres'⟩ := evalRangeHeader_sound E pl hn eh H wf
  dsimp only at h
  split at h
  · exact (refuse_ok h).elim
  next hnm_ne =>
  cases heach_g : eachOfStrided ctx fRes vs.length with
  | none => simp only [heach_g] at h; exact (refuse_ok h).elim
  | some qg =>
    obtain ⟨pg, xg, bg, hig, ebg⟩ := qg
    simp only [heach_g] at h
    cases V.pure_ok h
    obtain ⟨w', r, n', a, fRes', vsem, params, x, b, hi, eb, hfo', hw, va, a0, hres, heach, heb_or, hin, hall⟩ := says
    rw [hfo] at hfo'; cases hfo'
    have ea : a = ev ρ3 L := by have := Value.unique va vlo'; injection this
    obtain ⟨ef, evs⟩ := EachResolved.unique hres hres'
    subst ef evs
    rw [List.length_map, heach_g] at heach; cases heach
    refine ⟨ρ3, c13.agree, c13.mono, c13.holds.addRange _ ?_, c13.wf.addRange _ bL bvs (Bool.eq_false_iff.mpr hnm_ne)⟩
    exact ⟨run, r, n, _, _, _, _, hw, heach_g, heb_or, hin, by rw [← ea]; exact a0, rv3,
      (fun j lej hj => hall j (by rw [ea]; exact lej) hj), (fun _ _ m => by cases m)⟩

theorem supposeWrote_all {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    ∀ (cs : List (String × SExpr × String × SExpr × Bool)) {g g' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (supposeWrote ctx pl) g cs items = .ok (g', rest) → Holds ctx s0 ρ g st → WF ctx g →
    (∀ c ∈ cs, WroteSays ctx pl s0 st c) → ∃ ρ', Carried ctx s0 ρ g ρ' g' st
  | [], _, _, _, _, ρ, h, H, wf, _ => by
    simp only [fold] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf⟩
  | c :: more, _, _, _, _, _, h, H, wf, says => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1⟩ := supposeWrote_sound E pl hn e1 H wf (says c (List.mem_cons_self ..))
    obtain ⟨ρ2, c2⟩ := supposeWrote_all E pl hn more h c1.holds c1.wf fun c' m => says c' (List.mem_cons_of_mem _ m)
    exact ⟨ρ2, c1.then c2⟩

/-- Steps that leave the mutable runs as they are leave them so one after another. -/
theorem fold_muts {α : Type} {f : Sym → α → V Sym} (each : ∀ {s s' : Sym} {a : α} {items rest : Items}, f s a items = .ok (s', rest) → s'.muts = s.muts) :
    ∀ (l : List α) {s s' : Sym} {items rest : Items}, fold f s l items = .ok (s', rest) → s'.muts = s.muts
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    exact (fold_muts each more h).trans (each e1)

private theorem supposeCell_muts {ctx : Ctx} {pl : Place} {g g' : Sym} {C : PlaceCell} {items rest : Items}
    (h : supposeCell ctx pl g C items = .ok (g', rest)) : g'.muts = g.muts := by
  unfold supposeCell at h
  cases hc : cellIds ctx g.tab (placeW ctx pl g) g C with
  | none => simp only [hc] at h; exact (refuse_ok h).elim
  | some _ => simp only [hc] at h; cases V.pure_ok h; rfl

private theorem resolveEachCall_muts {ctx : Ctx} {msg : String} :
    ∀ (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {f' : String} {vs : List SVal} {items rest : Items},
    resolveEachCall ctx msg fuel env s e items = .ok ((f', vs, s'), rest) → s'.muts = s.muts
  | 0, _, _, _, _, _, _, _, _, h => by simp only [resolveEachCall] at h; exact (refuse_ok h).elim
  | fuel + 1, env, s, s', e, f', vs, items, rest, h => by
    cases e with
    | call f args =>
      simp only [resolveEachCall] at h
      split at h
      · exact (refuse_ok h).elim
      · cases hfd : findDef ctx.defs f with
        | none => simp only [hfd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hfd] at h
          obtain ⟨⟨av, s1⟩, r1, e1, h⟩ := V.bind_ok h
          cases av with
          | list vs0 =>
            dsimp only at h
            split at h
            · exact (refuse_ok h).elim
            · have hrec : ∀ {e0 : SExpr},
                (match e0 with
                  | .each _ _ (.num 0) (.num hi) => if decide (0 ≤ hi) then pure (f, vs0, s1) else refuse msg
                  | .call "le_bytes" (.cons (.num eb) (.cons (.each _ _ (.num 0) (.num hi)) .nil)) =>
                    if (eb == 1 || eb == 2 || eb == 4 || eb == 8) && decide (0 ≤ hi) then pure (f, vs0, s1) else refuse msg
                  | .call _ _ => resolveEachCall ctx msg fuel (d.params.zip vs0) s1 e0
                  | _ => refuse msg) r1 = .ok ((f', vs, s'), rest) → s'.muts = s1.muts := by
                intro e0 hm
                split at hm
                · split at hm
                  · cases V.pure_ok hm; rfl
                  · exact (refuse_ok hm).elim
                · split at hm
                  · cases V.pure_ok hm; rfl
                  · exact (refuse_ok hm).elim
                · exact resolveEachCall_muts fuel hm
                · exact (refuse_ok hm).elim
              exact (hrec h).trans (seval_muts e1)
          | _ => exact (refuse_ok h).elim
    | _ => simp only [resolveEachCall] at h; exact (refuse_ok h).elim

private theorem evalRangeHeader_muts {ctx : Ctx} {pl : Place} {s s3 : Sym} {run : String} {lo : SExpr}
    {f : String} {args : SExpr} {w n : Nat} {L : Row} {f' : String} {vs : List SVal} {items rest : Items}
    (h : evalRangeHeader ctx pl s run lo f args items = .ok ((w, n, L, f', vs, s3), rest)) : s3.muts = s.muts := by
  unfold evalRangeHeader at h
  split at h
  · exact (refuse_ok h).elim
  · cases hfo : findOutNamed run ctx.contract.outs 0 with
    | none => simp only [hfo] at h; exact (refuse_ok h).elim
    | some _ =>
      simp only [hfo] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      obtain ⟨⟨_, _, s3'⟩, _, e3, h⟩ := V.bind_ok h
      cases V.pure_ok h
      exact ((resolveEachCall_muts DEEP e3).trans (numberVWith_muts (opener_muts DEEP) e2)).trans (seval_muts e1)

private theorem filled_muts {ctx : Ctx} {env : List (String × SVal)} {x : String} {b : SExpr}
    {w : Nat} {lo : Row} {eb : Nat} {useSpec : Bool} :
    ∀ (k count : Nat) {s s' : Sym} {items rest : Items},
    filled ctx env x b w lo eb useSpec k count s items = .ok (s', rest) → s'.muts = s.muts
  | _, 0, _, _, _, _, h => by simp only [filled] at h; cases V.pure_ok h; rfl
  | k, count + 1, s, s', items, rest, h => by
    simp only [filled] at h
    cases hw : wroteElemAt s.facts w (if eb == 1 then Lin.add lo (Lin.const (k : Int)) else Lin.scale (eb : Int) (Lin.add lo (Lin.const (k : Int)))) s.wrote eb with
    | none => simp only [hw] at h; exact (refuse_ok h).elim
    | some _ =>
      simp only [hw] at h
      obtain ⟨⟨res, s1⟩, _, e1, h⟩ := V.bind_ok h
      have h1 := seval_muts e1
      dsimp only at h
      cases res with
      | val vv =>
        cases vv with
        | lin _ =>
          simp only at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨s2, _, ep, hf⟩ := V.bind_ok h; cases V.pure_ok ep
          exact (filled_muts (k + 1) count hf).trans h1
        | _ => simp only at h; obtain ⟨_, _, ep, _⟩ := V.bind_ok h; exact (refuse_ok ep).elim
      | tail c hi =>
        simp only at h
        split at h
        · obtain ⟨s2, _, ep, hf⟩ := V.bind_ok h
          exact ((filled_muts (k + 1) count hf).trans (specGoal_muts SPEC_FUEL ep)).trans h1
        · obtain ⟨⟨_, s1'⟩, _, eh, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨s2, _, ep, hf⟩ := V.bind_ok h; cases V.pure_ok ep
          exact ((filled_muts (k + 1) count hf).trans (numberVWith_muts (opener_muts DEEP) eh)).trans h1
      | _ => simp only at h; obtain ⟨_, _, ep, _⟩ := V.bind_ok h; exact (refuse_ok ep).elim

private theorem wroteShown_muts {ctx : Ctx} {pl : Place} {s s' : Sym} {clause : String × SExpr × String × SExpr × Bool} {items rest : Items}
    (h : wroteShown ctx pl s clause items = .ok (s', rest)) : s'.muts = s.muts := by
  obtain ⟨run, lo, f, args, fromStart⟩ := clause
  unfold wroteShown at h
  obtain ⟨⟨w, n, L, f', vs, s1⟩, _, eh, h⟩ := V.bind_ok h
  cases he : eachOfStrided ctx f' vs.length with
  | none => simp only [he] at h; exact (refuse_ok h).elim
  | some q =>
    obtain ⟨params, x, b, hi, eb⟩ := q
    simp only [he] at h
    split at h
    · exact (refuse_ok h).elim
    obtain ⟨_, _, _, h⟩ := V.bind_ok h
    cases hc : constOf s1.facts (if fromStart = true then Lin.sub L (rangeBase s1 w f' vs hi fromStart eb) else Lin.sub (rangeBase s1 w f' vs hi fromStart eb) L) with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some k =>
      simp only [hc] at h
      split at h
      · exact (refuse_ok h).elim
      · exact (filled_muts 0 _ h).trans (evalRangeHeader_muts eh)

private theorem supposeWrote_muts {ctx : Ctx} {pl : Place} {g g' : Sym} {clause : String × SExpr × String × SExpr × Bool} {items rest : Items}
    (h : supposeWrote ctx pl g clause items = .ok (g', rest)) : g'.muts = g.muts := by
  obtain ⟨run, lo, f, args, fromStart⟩ := clause
  unfold supposeWrote at h
  obtain ⟨⟨w, n, L, f', vs, g1⟩, _, eh, h⟩ := V.bind_ok h
  dsimp only at h
  split at h
  · exact (refuse_ok h).elim
  cases he : eachOfStrided ctx f' vs.length with
  | none => simp only [he] at h; exact (refuse_ok h).elim
  | some q => simp only [he] at h; cases V.pure_ok h; have := evalRangeHeader_muts eh; exact this

private theorem mutShownOne_sound {p : Program} (E : Setting ctx p s0) (kind : String) (pl : Place)
    {env : List (String × SVal)} {clause : String × SExpr × Bool} {s s' : Sym} {items rest : Items}
    (h : mutShownOne ctx kind pl env s clause items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = placeVals ctx pl s0 st) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.muts = s.muts ∧
      (∀ w r n, findOutNamed clause.1 ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (clause.1, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) clause.2.1
          (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) ∧
      (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → clause.2.2 = true →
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
      cases hlk : s.muts.lookup (.out w) with
      | none => simp only [hlk] at h; exact (refuse_ok h).elim
      | some pmb =>
        rcases pmb with ⟨mvAct, bcAct⟩
        simp only [hlk] at h
        by_cases hbadq : (quiet && !mutAllClean bcAct mvAct) = true
        · simp only [hbadq, ↓reduceIte] at h; exact (refuse_ok h).elim
        simp only [hbadq, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨mvSpec, s1⟩, _, e1, h⟩ := V.bind_ok h
        have hmut_mem := frameLookup_mem hlk
        obtain ⟨base', n', bsAct, hloc, hmlAct, hvAct, hsemAct, hlenAct, hmemAct⟩ := H.muts (.out w) mvAct bcAct hmut_mem
        obtain ⟨_, nm', r', ho', rfl⟩ := hloc
        rw [hw] at ho'; injection ho' with ho'; injection ho' with _ ho'; injection ho' with hr' hn'; subst hr' hn'
        have hbAct := wf.muts (.out w) mvAct bcAct hmut_mem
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
          exact (hmemAct k (hlenAct ▸ hk1)).symm
        refine ⟨ρ2, c1.then c2, (mutEq_muts h).trans (evalMut_muts (.spec _) MUT_FUEL e1), ?_, ?_⟩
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
          have hall : mutAllClean bcAct mvAct = true := by
            cases hmc : mutAllClean bcAct mvAct with
            | true => rfl
            | false => simp [hq, hmc] at hbadq
          obtain ⟨base2, n2, hloc2, hmk⟩ := Mm (.out w) mvAct bcAct hmut_mem
          obtain ⟨_, nm2, r2, ho2, rfl⟩ := hloc2
          rw [hw] at ho2; injection ho2 with ho2; injection ho2 with _ ho2; injection ho2 with hr2 hn2; subst hr2 hn2
          exact hmk k hk (mutAllClean_sound hall k)
    · simp only [Bool.eq_false_iff.mpr hmr, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim

private theorem mutShown_fold_sound {p : Program} (E : Setting ctx p s0) (kind : String) (pl : Place)
    {env : List (String × SVal)} :
    ∀ (clauses : List (String × SExpr × Bool)) {s s' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (mutShownOne ctx kind pl env) s clauses items = .ok (s', rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = placeVals ctx pl s0 st) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.muts = s.muts ∧
      (∀ nm e q, (nm, e, q) ∈ clauses → ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (nm, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) ∧
      (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → ∀ nm e q, (nm, e, q) ∈ clauses → q = true →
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
      · exact hmk2 (by rw [hm1]; exact Mm.agree wf.muts c1.agree) nm e q m hq

theorem mutShown_sound {p : Program} (E : Setting ctx p s0) (kind : String) (pl : Place)
    {env : List (String × SVal)} {s s' : Sym} {items rest : Items}
    (h : mutShown ctx kind pl env s items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (envb : EnvB s.nvars env) (envv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = placeVals ctx pl s0 st) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ s'.muts = s.muts ∧
      (∀ nm e q, (nm, e, q) ∈ pl.muts → ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (nm, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) ∧
      (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem) := by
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
      (MutsMarksOk ctx s0 ρ g.muts st.marks.mem →
        (clause.2.2 = true → ∀ w r n, findOutNamed clause.1 ctx.contract.outs 0 = some (w, n) →
          ctx.contract.outs[w]? = some (clause.1, r, n) → ∀ k, k < n → st.marks.mem (s0.reg r + k) = false) →
        MutsMarksOk ctx s0 ρ' g'.muts st.marks.mem) := by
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
      have hH1 : Holds ctx s0 ρ1 { g1 with muts := setMut g1.muts (.out w) (setMutPutClean quiet mv) quiet } st :=
        ⟨c1.holds.entry, c1.holds.reg, c1.holds.small, c1.holds.zf, c1.holds.cf,
         c1.holds.frame, c1.holds.frameW, c1.holds.frameB, c1.holds.frameRuns, c1.holds.facts,
         c1.holds.bytes, c1.holds.spec, c1.holds.mem, c1.holds.wrote, c1.holds.words, c1.holds.known,
         c1.holds.ranges, c1.holds.vecIntact,
         (fun k' mv' bc' m' => by
           simp only [setMut, List.mem_cons] at m'
           rcases m' with heq | m'
           · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, hbc⟩ := heq
             refine ⟨s0.reg r, n, (List.range n).map (fun k => (st.mem (s0.reg r + k)).val),
               ⟨hmr, runNm, r, hw, rfl⟩,
               by rw [setMutPutClean_len]; exact hmlmv,
               setMutPutClean_valid quiet hvmv,
               by rw [setMutPutClean_semv]; exact hsem_eq,
               by simp, fun k hk => by simp [hk]⟩
           · exact c1.holds.muts k' mv' bc' (List.mem_filter.mp m').1),
         c1.holds.mutBytes⟩
      have hwf1 : WF ctx { g1 with muts := setMut g1.muts (.out w) (setMutPutClean quiet mv) quiet } :=
        ⟨c1.wf.regs, c1.wf.reg, c1.wf.zf, c1.wf.cf, c1.wf.frame, c1.wf.frameW, c1.wf.frameB, c1.wf.frameRuns,
         c1.wf.facts, c1.wf.bytes, c1.wf.spec, c1.wf.wrote, c1.wf.words.mono rfl rfl rfl (Nat.le_refl _), c1.wf.known, c1.wf.ranges,
         (fun k' mv' bc' m' => by
           simp only [setMut, List.mem_cons] at m'
           rcases m' with heq | m'
           · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, _⟩ := heq
             exact setMutPutClean_bounded quiet hbmv
           · exact c1.wf.muts k' mv' bc' (List.mem_filter.mp m').1),
         c1.wf.mutBytes, c1.wf.noMutWrote, c1.wf.noMutWroteW, c1.wf.noMutRange⟩
      refine ⟨ρ1, ⟨c1.agree, c1.mono, hH1, hwf1⟩, ?_⟩
      intro Mm hqm k' mv' bc' m'
      simp only [setMut, List.mem_cons] at m'
      rcases m' with heq | m'
      · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, hbc⟩ := heq
        refine ⟨s0.reg r, n, ⟨hmr, runNm, r, hw, rfl⟩, fun k hk hcl => ?_⟩
        rw [hbc] at hcl
        cases quiet with
        | false => rw [setMutPutClean_false_clean] at hcl; cases hcl
        | true => exact hqm rfl w r n rfl hw k hk
      · have m1 := (List.mem_filter.mp m').1
        rw [evalMut_muts (.place true) MUT_FUEL e1] at m1
        exact (Mm.agree wf.muts c1.agree) k' mv' bc' m1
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
      (MutsMarksOk ctx s0 ρ g.muts st.marks.mem →
        (∀ nm e q, (nm, e, q) ∈ clauses → q = true →
          ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
            ctx.contract.outs[w]? = some (nm, r, n) → ∀ k, k < n → st.marks.mem (s0.reg r + k) = false) →
        MutsMarksOk ctx s0 ρ' g'.muts st.marks.mem)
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
  cells : ∀ C ∈ pl.cells, CellSays ctx pl s0 st C
  wrote : ∀ c ∈ pl.wrote, WroteSays ctx pl s0 st c
  muts : ∀ nm e q, (nm, e, q) ∈ pl.muts →
    ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (nm, r, n) →
      mutRun ctx w = true ∧
      Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))

/-- What a place says, where it is shown, is so. -/
theorem placeShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind again : String}
    {s' : Sym} {items rest : Items} (h : placeShown ctx kind again pl s items = .ok (s', rest)) (hfr : frameVarsPresent pl.frameVars s = true)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ PlaceSays ctx pl s0 st ∧ s'.muts = s.muts ∧
      (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem) := by
  unfold placeShown at h
  obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
  split at h
  next => exact (refuse_ok h).elim
  next hcells =>
  obtain ⟨s2, _, e2, em⟩ := V.bind_ok h
  have envb := placeEnv_bounded pl wf hn hfr
  have env0 := semEnv_placeEnv (ctx := ctx) pl H.entry H.reg H.frame hn hfr
  obtain ⟨ρ1, c1, a1⟩ := establish_all E _ pl.facts e1 H wf envb (placeEnv_valid pl s)
  obtain ⟨ρ2, c2, says⟩ := wroteShown_all E pl hn pl.wrote e2 c1.holds c1.wf
  have c12 := c1.then c2
  obtain ⟨ρ3, c3, muts3, amuts, hpm⟩ := mutShown_sound E kind pl em c12.holds c12.wf (envb.mono c12.mono) (placeEnv_valid pl s)
    (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans c12.mono c12.agree ag)]; exact env0)
  have muts2 := (fold_muts wroteShown_muts _ e2).trans (establish_all_muts pl.facts e1)
  refine ⟨ρ3, c12.then c3, ⟨fun e m => ?_, fun C mC => ?_, says, amuts⟩, muts3.trans muts2, fun Mm => hpm ?_⟩
  · have := a1 e m
    rwa [← semEnv_agree envb c1.agree, env0] at this
  · exact cellShown_sound E pl c1.holds c1.wf hn (List.all_eq_true.mp (by simpa using hcells) C mC)
  · rw [muts2]; exact Mm.agree wf.muts c12.agree

/-- What the verifier holds of what was written, in the frame and in the runs given to write, is so of memory. -/
structure WrittenHolds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (mem : Nat → Byte) : Prop where
  frame : ∀ o v, (o, v) ∈ s.frame →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧ (load mem ((s0.reg RSP : Int) + o).toNat 8 : Int) = ev ρ v
  frameW : ∀ o i, (o, i) ∈ s.frameW →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 4 ≤ 0 ∧ load mem ((s0.reg RSP : Int) + o).toNat 4 = den (inpOf ctx s0) ρ s.terms i
  frameB : ∀ o v, (o, v) ∈ s.frameB →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 1 ≤ 0 ∧ (load mem ((s0.reg RSP : Int) + o).toNat 1 : Int) = ev ρ v
  frameRuns : ∀ fr ∈ s.frameRuns, fr.holds ctx s0 ρ mem
  wrote : ∀ w o x, (w, o, x) ∈ s.wrote → ∃ name r n, ctx.contract.outs[w]? = some (name, r, n) ∧
    0 ≤ ev ρ o ∧ ev ρ o < n ∧ (mem (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ x
  ranges : ∀ rg ∈ s.ranges, RangeHolds ctx s0 ρ rg mem
  intact : ∀ w ∈ s.intact, ∀ x r n, ctx.contract.outs[w]? = some (x, r, n) → ∀ k, k < n → mem (s0.reg r + k) = s0.mem (s0.reg r + k)
  words : ∀ w j i, (w, j, i) ∈ s.wroteW → ∀ x r n, ctx.contract.outs[w]? = some (x, r, n) →
    4 * j + 4 ≤ n ∧ ∀ b, b < 4 → mem (s0.reg r + 4 * j + b) = den (inpOf ctx s0) ρ s.terms i / 256 ^ b % 256
  muts : ∀ k mv bc, (k, (mv, bc)) ∈ s.muts → ∃ base n bs, k.loc ctx s0 base n ∧ mutValLen ctx mv = some n ∧ mv.valid ctx s0 ρ ∧
    semv ctx s0 ρ mv = .bytes bs ∧ bs.length = n ∧ ∀ i (h : i < bs.length), (mem (base + i)).val = bs[i]

theorem Holds.written (H : Holds ctx s0 ρ s st) : WrittenHolds ctx s0 ρ s st.mem :=
  ⟨H.frame, H.frameW, H.frameB, H.frameRuns, H.wrote, H.ranges, H.words.intact, H.words.wrote, H.muts⟩

theorem WrittenHolds.agree {ρ' : Nat → Int} {mem : Nat → Byte} (h : WrittenHolds ctx s0 ρ s mem) (wf : WF ctx s) (a : Agree s.nvars ρ ρ') :
    WrittenHolds ctx s0 ρ' s mem where
  frame o v m := by rw [← ev_agree (wf.frame o v m) a]; exact h.frame o v m
  frameW o i m := by
    rw [den_agree wf.words.table (fun k r hk => (ev_agree (wf.words.atoms k r hk) a).symm) (wf.frameW o i m)]; exact h.frameW o i m
  frameB o v m := by rw [← ev_agree (wf.frameB o v m) a]; exact h.frameB o v m
  frameRuns fr m := FrameRun.holds_agree (wf.frameRuns fr m) a (h.frameRuns fr m)
  wrote w o x m := by
    obtain ⟨name, r, n, h1, h2, h3, h4⟩ := h.wrote w o x m
    rw [ev_agree (wf.wrote w o x m).1 a] at h2 h3 h4
    rw [ev_agree (wf.wrote w o x m).2 a] at h4
    exact ⟨name, r, n, h1, h2, h3, h4⟩
  ranges rg m := RangeHolds.agree (wf.ranges rg m).1 (wf.ranges rg m).2 a (h.ranges rg m)
  intact := h.intact
  words w j i m x r n ho := by
    obtain ⟨h1, h2⟩ := h.words w j i m x r n ho
    refine ⟨h1, fun b hb => ?_⟩
    rw [h2 b hb, den_agree wf.words.table (fun k r hk => (ev_agree (wf.words.atoms k r hk) a).symm) (wf.words.wrote w j i m)]
  muts k mv bc m := by
    obtain ⟨base, n, bs, hloc, hml, h2, h3, h4, h5⟩ := h.muts k mv bc m
    exact ⟨base, n, bs, hloc, hml, (SVal.valid_agree (wf.muts k mv bc m) a).mp h2,
      (semv_agree (wf.muts k mv bc m) a).symm.trans h3, h4, h5⟩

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
  written : WrittenHolds ctx s0 ρ first st.mem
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
  ⟨Agree.refl _ _, H.entry, fun r hr _ => H.reg r hr, H.small, H.written, slots, H.mem, says, H.vecIntact, H.words.vec⟩

theorem Place.keptOf_wf (pl : Place) (wf : WF ctx s) : WF ctx (pl.keptOf ctx s) :=
  ⟨wf.regs, wf.reg, wf.zf, wf.cf, fun o v m => wf.frame o v (List.mem_filter.mp m).1,
   fun o i m => wf.frameW o i (List.mem_filter.mp m).1, fun o v m => wf.frameB o v (List.mem_filter.mp m).1,
   fun fr m => wf.frameRuns fr (List.mem_filter.mp m).1, wf.facts, wf.bytes, wf.spec, fun w o x m => wf.wrote w o x (List.mem_filter.mp m).1,
   ⟨wf.words.table, wf.words.atoms, fun x ids hlk => by
      have ⟨_, hlen, hlt⟩ := keptVecOf_mem (frameLookup_mem hlk)
      exact ⟨hlen, fun i hi => by simpa [Sym.terms, Tab.list, Place.keptOf, Sym.outputs] using hlt i hi⟩,
    wf.words.rotrs, fun w j i m => wf.words.wrote w j i (List.mem_filter.mp m).1, wf.words.spill⟩,
   wf.known, fun rg m => wf.ranges rg (List.mem_filter.mp m).1, fun k mv bc m => wf.muts k mv bc (List.mem_filter.mp m).1, wf.mutBytes,
   fun w o x m => wf.noMutWrote w o x (List.mem_filter.mp m).1,
   fun w j i m => wf.noMutWroteW w j i (List.mem_filter.mp m).1, fun rg m => wf.noMutRange rg (List.mem_filter.mp m).1⟩

theorem Place.keptOf_holds (pl : Place) (H : Holds ctx s0 ρ s st) : Holds ctx s0 ρ (pl.keptOf ctx s) st :=
  ⟨H.entry, H.reg, H.small, H.zf, H.cf, fun o v m => H.frame o v (List.mem_filter.mp m).1,
   fun o i m => H.frameW o i (List.mem_filter.mp m).1, fun o v m => H.frameB o v (List.mem_filter.mp m).1,
   fun fr m => H.frameRuns fr (List.mem_filter.mp m).1, H.facts, H.bytes, H.spec, H.mem, fun w o x m => H.wrote w o x (List.mem_filter.mp m).1,
   ⟨fun x ids hlk => H.words.vec x ids (keptVecOf_mem (frameLookup_mem hlk)).1, fun w m => H.words.intact w (List.mem_filter.mp m).1,
    fun w j i m => H.words.wrote w j i (List.mem_filter.mp m).1, H.words.spill⟩,
   H.known, fun rg m => H.ranges rg (List.mem_filter.mp m).1, H.vecIntact, fun k mv bc m => H.muts k mv bc (List.mem_filter.mp m).1, H.mutBytes⟩

theorem Place.keptOf_marks {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s s' : Sym} (pl : Place) {m : Nat → Bool} (e : s'.muts = s.muts)
    (hb : ∀ k mv bc, (k, (mv, bc)) ∈ s.muts → mv.bounded s.nvars) (ag : Agree s.nvars ρ ρ') (Mm : MutsMarksOk ctx s0 ρ s.muts m) :
    MutsMarksOk ctx s0 ρ' (pl.keptOf ctx s').muts m :=
  (Mm.agree hb ag).sub fun _ _ _ m => e ▸ (List.mem_filter.mp m).1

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
  refine ⟨Nat.le_trans wf.regs le, ?_, trivial, trivial, ?_, wf.frameW, (fun o v m => bounded_mono le (wf.frameB o v m)),
          (fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)), ?_,
          (fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩),
          (fun f m => SFact.bounded_mono le (wf.spec f m)),
          (fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩),
          ⟨wf.words.table, fun j r h => bounded_mono le (wf.words.atoms j r h), wf.words.vec,
           wf.words.rotrs, wf.words.wrote, fun _ _ h => nomatch h⟩,
          fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
          (fun rg h => ⟨bounded_mono le (wf.ranges rg h).1, fun v hv => SVal.bounded_mono le ((wf.ranges rg h).2 v hv)⟩),
          (fun k mv bc m => SVal.bounded_mono le (wf.muts k mv bc m)),
          (fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩),
          wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩
  · intro r hr
    show bounded (first.nvars + ctx.nreg + pl.genFrameVars.length)
      (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    split
    · exact bounded_mono le (wf.reg r hr)
    · exact bounded_var (by omega)
  · intro o v m
    simp only [Sym.general, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨k, hk, heq⟩ := List.mem_map.mp m
      have hk := List.mem_range.mp hk
      injection heq with _ hv; subst hv
      exact bounded_var (show first.nvars + ctx.nreg + k < first.nvars + ctx.nreg + pl.genFrameVars.length by omega)
    · exact bounded_mono le (wf.frame o v (List.mem_filter.mp m).1)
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

/-- Of every state of the machine of which the place says what it says, what the general state holds is
so: the registers and frame slots not kept are the unknowns the general state made for them, and what was
so of the unknowns of before, when the path first came there, is so still. -/
theorem general_holds {ctx : Ctx} {s0 : State} (pl : Place) {base first : Sym}
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first)
    {ρb ρ : Nat → Int} {stb st : State} (Hb : Holds ctx s0 ρb base stb)
    (A : AtPlace ctx pl s0 first ρb ρ st) :
    Holds ctx s0 (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ)
      (first.general ctx.nreg pl) st := by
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
  have O := A.written.agree wff ag
  refine ⟨hentry, ?_, A.small, trivial, trivial, ?_, O.frameW, O.frameB, O.frameRuns, ?_,
    (by simp only [Sym.general, same.bytes]; exact Hg.bytes), (by simp only [Sym.general, same.spec]; exact Hg.spec),
    A.mem, O.wrote,
    ⟨(fun x ids h j hj => by
        have hlt := (wff.words.vec x ids h).2 _ (List.getElem_mem hj)
        have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
        rw [A.keptVec x ids h j hj, heq]
        exact (den_agree wff.words.table (fun k r hk => (ev_agree (wff.words.atoms k r hk) ag).symm) hlt).symm),
     O.intact, O.words, fun _ _ h => nomatch h⟩,
    (fun k mk => by
      simp only [Sym.general, Sym.terms, same.known] at mk ⊢
      exact Known.holds_mono (wfb.known k mk) agb wfb.words.table wfb.words.atoms same.terms (Hb.known k mk)),
    O.ranges, A.vecIntact,
    O.muts,
    (by simp only [Sym.general, same.mutBytes]; exact Hg.mutBytes)⟩
  · intro r hr
    show (st.reg r : Int) = ev ρG (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    by_cases hk : pl.keep.contains r = true
    · rw [if_pos hk, ← ev_agree (wff.reg r hr) ag]
      exact A.kept r hr hk
    · rw [if_neg hk, ev_var]
      show (st.reg r : Int) = generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ (first.nvars + r)
      unfold generalRho
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · intro o v m
    simp only [Sym.general, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨k, hk, heq⟩ := List.mem_map.mp m
      have hk := List.mem_range.mp hk
      injection heq with ho hv; subst ho hv
      obtain ⟨nm, hmem⟩ := genFrameVars_mem hk
      obtain ⟨h1, h2⟩ := A.frameSlots nm _ hmem
      refine ⟨h1, h2, ?_⟩
      rw [ev_var]
      show (load st.mem ((s0.reg RSP : Int) + pl.genFrameVars.getD k 0).toNat 8 : Int) =
        generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ (first.nvars + ctx.nreg + k)
      unfold generalRho
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · exact O.frame o v (List.mem_filter.mp m).1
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
      | region _ | slice _ _ _ | bool _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h2).elim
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

theorem finishGeneralBranch_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {g0 g gm : Sym} {it rest : Items} {ρ : Nat → Int} {st : State}
    (hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    (h : finishGeneralBranch ctx pl g0 g it = .ok (gm, rest))
    (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (hle : g0.nvars ≤ g.nvars) (envb0 : EnvB g0.nvars (placeEnv ctx pl g0))
    (env0 : semEnv ctx s0 ρ (placeEnv ctx pl g0) = placeVals ctx pl s0 st)
    (says : PlaceSays ctx pl s0 st) :
    ∃ ρm, Carried ctx s0 ρ g ρm gm st ∧
      (MutsMarksOk ctx s0 ρ g.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem → MutsMarksOk ctx s0 ρm gm.muts st.marks.mem) := by
  unfold finishGeneralBranch at h
  obtain ⟨gc, _, ec, h⟩ := V.bind_ok h
  obtain ⟨gr, _, er, emg⟩ := V.bind_ok h
  have hgr_muts : gr.muts = g.muts := (fold_muts supposeWrote_muts _ er).trans (fold_muts supposeCell_muts _ ec)
  have cl' := supposeCells_all E pl hnames pl.cells ec H wf says.cells
  obtain ⟨ρr, cr⟩ := supposeWrote_all E pl hnames pl.wrote er cl'.holds cl'.wf says.wrote
  have clr := cl'.then cr
  obtain ⟨ρm, cm, hMm⟩ := supposeMut_all_sound E pl pl.muts emg clr.holds clr.wf
    (envb0.mono (Nat.le_trans hle clr.mono)) (placeEnv_valid pl g0)
    (fun ρx ag => by
      rw [← semEnv_agree (envb0.mono hle) (Agree.trans clr.mono clr.agree ag)]
      exact env0)
    says.muts
  exact ⟨ρm, clr.then cm, fun Mm hPm => hMm (by rw [hgr_muts]; exact Mm.agree wf.muts clr.agree) hPm⟩

/-- Of every state of the machine of which the place says what it says, one of the general states holds. -/
theorem buildGeneralPlace_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind : String}
    {base first g0 : Sym} {gs : List Sym} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (h : buildGeneralPlace ctx kind pl first items = .ok ((g0, gs), rest))
    (wfb : WF ctx base) (wff : WF ctx first) (same : SameKnown base first) (Hb : Holds ctx s0 ρb base stb) (A : AtPlace ctx pl s0 first ρb ρ st) :
    EnvB g0.nvars (placeEnv ctx pl g0) ∧ ∃ g ∈ gs, WF ctx g ∧ g0.nvars ≤ g.nvars ∧ first.nvars ≤ g.nvars ∧
      ∃ ρ', Holds ctx s0 ρ' g st ∧ Agree first.nvars ρ ρ' ∧ semEnv ctx s0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl s0 st ∧
        (PlaceMarksOk ctx pl s0 first ρ st.marks.mem → MutsMarksOk ctx s0 ρ' g.muts st.marks.mem) := by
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
  have H0 := general_holds pl wfb wff same Hb A
  have ag0 : Agree first.nvars ρ (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have envb0 := placeEnv_bounded pl (general_wf pl wff) hnames hfr0
  have env0 := semEnv_placeEnv (ctx := ctx) pl H0.entry H0.reg H0.frame hnames hfr0
  obtain ⟨ga, mga, ρa, ca⟩ := supposeMany_sound E _ pl.facts e2 (List.mem_singleton_self _) H0 (general_wf pl wff) envb0 (placeEnv_valid pl _)
    (fun e m => by rw [env0]; exact A.says.facts e m)
  obtain ⟨g0m, mg0m, hga_muts⟩ := supposeMany_muts pl.facts e2 mga
  obtain ⟨g, _, _, hfin, mg⟩ := mapV_all hmap ga mga
  obtain ⟨ρm, cm, hMm⟩ := finishGeneralBranch_sound E pl hnames hfin ca.holds ca.wf ca.mono envb0
    (by rw [← semEnv_agree envb0 ca.agree]; exact env0) A.says
  have c := ca.then cm
  have le0 : first.nvars ≤ (first.general ctx.nreg pl).nvars := by show first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length; omega
  exact ⟨envb0, g, mg, c.wf, c.mono, Nat.le_trans le0 c.mono, ρm, c.holds, Agree.trans le0 ag0 c.agree, by rw [← semEnv_agree envb0 c.agree]; exact env0,
    fun hPm => hMm (by rw [hga_muts, List.mem_singleton.mp mg0m]; exact hPm.2.agree wff.muts (Agree.trans le0 ag0 ca.agree)) hPm.1⟩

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
        (PlaceMarksOk ctx pl a0 first ρa sta.marks.mem → MutsMarksOk ctx a0 ρ' g.muts sta.marks.mem)) ∧
      (∃ ρ', Holds ctx b0 ρ' g stb ∧ Agree first.nvars ρb ρ' ∧ semEnv ctx b0 ρ' (placeEnv ctx pl g0) = placeVals ctx pl b0 stb ∧
        (PlaceMarksOk ctx pl b0 first ρb stb.marks.mem → MutsMarksOk ctx b0 ρ' g.muts stb.marks.mem)) := by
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
  have Ha0 := general_holds pl wfb wff same Hba Aa
  have Hb0 := general_holds pl wfb wff same Hbb Ab
  have aga0 : Agree first.nvars ρa (generalRho first.nvars ctx.nreg pl.genFrameVars a0 sta ρa) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have agb0 : Agree first.nvars ρb (generalRho first.nvars ctx.nreg pl.genFrameVars b0 stb ρb) := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have envb0 := placeEnv_bounded pl (general_wf pl wff) hnames hfr0
  have enva0 := semEnv_placeEnv (ctx := ctx) pl Ha0.entry Ha0.reg Ha0.frame hnames hfr0
  have envb0' := semEnv_placeEnv (ctx := ctx) pl Hb0.entry Hb0.reg Hb0.frame hnames hfr0
  obtain ⟨ga, mga, ⟨ρaa, caa⟩, ⟨ρab, cab⟩⟩ := supposeMany_two_sound Ea Eb _ ok pl.facts e2
    (List.mem_singleton_self _) Ha0 Hb0 (general_wf pl wff) envb0 (placeEnv_valid pl _) (placeEnv_valid pl _)
    (fun e m => by rw [enva0]; exact Aa.says.facts e m)
    (fun e m => by rw [envb0']; exact Ab.says.facts e m)
    hclean
    (fun x hx => by rw [enva0, envb0']; exact hag x hx)
  obtain ⟨g0m, mg0m, hga_muts⟩ := supposeMany_muts pl.facts e2 mga
  have hga_muts' : ga.muts = first.muts := by rw [hga_muts, List.mem_singleton.mp mg0m]; rfl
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
      fun hPm => hMma (by rw [hga_muts']; exact hPm.2.agree wff.muts (Agree.trans le0 aga0 caa.agree)) hPm.1⟩,
    ⟨ρbm, cb.holds, Agree.trans le0 agb0 cb.agree, by rw [← semEnv_agree envb0 cb.agree]; exact envb0',
      fun hPm => hMmb (by rw [hga_muts']; exact hPm.2.agree wff.muts (Agree.trans le0 agb0 cab.agree)) hPm.1⟩⟩

/-- What `generalize` asks of a place and of the state in which a path comes there. -/
private theorem generalize_guard {ctx : Ctx} {s : Sym} {pl : Place}
    (h : ¬(!pl.keep.contains RSP || pl.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) || !frameVarsPresent pl.frameVars s) = true) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ frameVarsPresent pl.frameVars s = true := by
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at h
  refine ⟨fun nr m => ?_, by simpa using h.2⟩
  have := List.any_eq_false.mp h.1.2 nr m
  simpa using this

private theorem frameSlots_of {pl : Place} (H : Holds ctx s0 ρ s st) (hfr : frameVarsPresent pl.frameVars s = true) :
    ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
  intro n o hm
  have hsome := List.all_eq_true.mp hfr (n, o) hm
  cases hl : s.frame.lookup o with
  | none => simp [hl] at hsome
  | some v => exact ⟨(H.frame o v (frameLookup_mem hl)).1, (H.frame o v (frameLookup_mem hl)).2.1⟩

/-- The verifier's work when a path first comes to a place: of the state it came in, the place says what
it says; and of every state of which the place says so (the unknowns of before being what they were), at
least one surviving branch `(g, d) ∈ gds` holds, with `d ≥ 0` matching `pl.decreases`. -/
theorem generalize_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {s first : Sym} {gds : List (Sym × Row)} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : generalize ctx pl s items = .ok ((gds, first), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first ∧ ∃ ρ1, Agree s.nvars ρ ρ1 ∧ s.nvars ≤ first.nvars ∧ AtPlace ctx pl s0 first ρ1 ρ1 st ∧
      (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMarksOk ctx pl s0 first ρ1 st.marks.mem) ∧
      ∀ ρ' st', AtPlace ctx pl s0 first ρ1 ρ' st' →
        ∃ g d, (g, d) ∈ gds ∧ WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
            (PlaceMarksOk ctx pl s0 first ρ' st'.marks.mem → MutsMarksOk ctx s0 ρ'' g.muts st'.marks.mem) ∧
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
  have H0 := pl.keptOf_holds c1.holds
  refine ⟨hnames, wf0, ρ1, c1.agree, c1.mono, .here H0 (frameSlots_of H hfr) says, fun Mm => ⟨hpm Mm, pl.keptOf_marks hms wf.muts c1.agree Mm⟩, fun ρ' st' A => ?_⟩
  obtain ⟨envb0, gm, mgm, wm, le0, lef, ρm, Hm, agm, env0, hMm⟩ := buildGeneralPlace_sound E pl hnames hbg wf0 wf0 (.refl _) H0 A
  obtain ⟨g1, d', _, _, _, _, he3, he4, mg1d⟩ := evalGeneralDecreases_all hegd gm mgm
  obtain ⟨ρb, cb, sem, bd⟩ := seval_sound E _ pl.decreases he3 Hm wm (envb0.mono le0) (placeEnv_valid pl g0)
  rw [← semEnv_agree (envb0.mono le0) cb.agree, env0] at sem
  exact ⟨g1, d', mg1d, cb.wf, Nat.le_trans lef cb.mono, bd, ρb, cb.holds,
    (fun hPm => by rw [seval_muts he3]; exact (hMm hPm).agree wm.muts cb.agree),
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
      AtPlace ctx pl a0 first ρa1 ρa1 sta ∧ AtPlace ctx pl b0 first ρb1 ρb1 stb ∧
      (MutsMarksOk ctx a0 ρa s.muts sta.marks.mem → PlaceMarksOk ctx pl a0 first ρa1 sta.marks.mem) ∧
      (MutsMarksOk ctx b0 ρb s.muts stb.marks.mem → PlaceMarksOk ctx pl b0 first ρb1 stb.marks.mem) ∧
      ∀ ρax ρbx stax stbx,
        AtPlace ctx pl a0 first ρa1 ρax stax → AtPlace ctx pl b0 first ρb1 ρbx stbx →
        (∀ x, ok x = true → (placeVals ctx pl a0 stax).lookup x = (placeVals ctx pl b0 stbx).lookup x) →
        ∃ g d, (g, d) ∈ gds ∧ WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          (∃ ρa'', Holds ctx a0 ρa'' g stax ∧
            (PlaceMarksOk ctx pl a0 first ρax stax.marks.mem → MutsMarksOk ctx a0 ρa'' g.muts stax.marks.mem) ∧
            Agree first.nvars ρax ρa'' ∧ 0 ≤ ev ρa'' d ∧
            Value ctx.defs (placeVals ctx pl a0 stax) pl.decreases (.int (ev ρa'' d))) ∧
          (∃ ρb'', Holds ctx b0 ρb'' g stbx ∧
            (PlaceMarksOk ctx pl b0 first ρbx stbx.marks.mem → MutsMarksOk ctx b0 ρb'' g.muts stbx.marks.mem) ∧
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
  have Ha0 := pl.keptOf_holds ca1.holds
  have Hb0 := pl.keptOf_holds cb1.holds
  refine ⟨hnames, wf0, ρa1, ρb1, ca1.agree, cb1.agree, ca1.mono, .here Ha0 (frameSlots_of Ha hfr) saysa, .here Hb0 (frameSlots_of Hb hfr) saysb,
    fun Mm => ⟨hpma Mm, pl.keptOf_marks hms wf.muts ca1.agree Mm⟩, fun Mm => ⟨hpmb Mm, pl.keptOf_marks hms wf.muts cb1.agree Mm⟩,
    fun ρax ρbx stax stbx Aax Abx hag => ?_⟩
  obtain ⟨envb0, gm, mgm, wm, le0, lef, ⟨ρam, Ham, agam, enva0, hMma⟩, ⟨ρbm, Hbm, agbm, envb0', hMmb⟩⟩ :=
    buildGeneralPlace_two_sound Ea Eb pl ok hnames hbg wf0 wf0 (.refl _) Ha0 Hb0 hclean Aax Abx hag
  obtain ⟨g1, d', _, _, _, _, he3, he4, mg1d⟩ := evalGeneralDecreases_all hegd gm mgm
  obtain ⟨ρa'', ca, sema, bd⟩ := seval_sound Ea _ pl.decreases he3 Ham wm (envb0.mono le0) (placeEnv_valid pl g0)
  obtain ⟨ρb'', cb, semb, _⟩ := seval_sound Eb _ pl.decreases he3 Hbm wm (envb0.mono le0) (placeEnv_valid pl g0)
  rw [← semEnv_agree (envb0.mono le0) ca.agree, enva0] at sema
  rw [← semEnv_agree (envb0.mono le0) cb.agree, envb0'] at semb
  exact ⟨g1, d', mg1d, ca.wf, Nat.le_trans lef ca.mono, bd,
    ⟨ρa'', ca.holds, (fun hPm => by rw [seval_muts he3]; exact (hMma hPm).agree wm.muts ca.agree),
     Agree.trans lef agam ca.agree, entail_sound he4 ρa'' ca.holds.facts, sema⟩,
    ⟨ρb'', cb.holds, (fun hPm => by rw [seval_muts he3]; exact (hMmb hPm).agree wm.muts cb.agree),
     Agree.trans lef agbm cb.agree, entail_sound he4 ρb'' cb.holds.facts, semb⟩⟩

private theorem wroteMatches_holds {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) {firstW : List (Nat × Row × Row)}
    (hm : wroteMatches s.facts firstW s.wrote = true) {w : Nat} {o x : Row} (hmem : (w, o, x) ∈ firstW) :
    ∃ name r n, ctx.contract.outs[w]? = some (name, r, n) ∧
      0 ≤ ev ρ o ∧ ev ρ o < n ∧ (st.mem (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ x := by
  have hall := List.all_eq_true.mp hm (w, o, x) hmem
  obtain ⟨⟨w2, o2, x2⟩, hmem2, hcond⟩ := List.any_eq_true.mp hall
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨hw, ho⟩, hx⟩ := hcond
  subst hw
  have heo : ev ρ o = ev ρ o2 := by
    rcases ho with rfl | hp
    · rfl
    · exact plainEq_sound hp ρ H.facts
  have hex : ev ρ x = ev ρ x2 := by
    rcases hx with rfl | hp
    · rfl
    · exact plainEq_sound hp ρ H.facts
  obtain ⟨name, r, n, h1, h2, h3, h4⟩ := H.wrote w o2 x2 hmem2
  exact ⟨name, r, n, h1, heo ▸ h2, heo ▸ h3, heo ▸ hex ▸ h4⟩

/-- What `first` holds of what was written is so, where `s` is seen to hold it too. -/
theorem writtenMatches_sound {first : Sym} (H : Holds ctx s0 ρ s st) (wff : WF ctx first) (hm : writtenMatches first s = true)
    (ext : Ext first.terms s.terms) : WrittenHolds ctx s0 ρ first st.mem := by
  simp only [writtenMatches, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hm
  have inS {α : Type} [BEq α] [LawfulBEq α] {l l' : List α} {a : α} (h : l.all l'.contains = true) (m : a ∈ l) : a ∈ l' :=
    List.contains_iff_mem.mp (List.all_eq_true.mp h a m)
  refine ⟨fun o v m => H.frame o v (inS f1 m), fun o i m => ?_, fun o v m => H.frameB o v (inS f3 m), fun fr m => H.frameRuns fr (inS f4 m),
    fun w o x m => wroteMatches_holds H h1 m, fun rg m => ?_, fun w m => H.words.intact w (inS h4 m),
    fun w j i m x r n ho => ?_, fun k mv bc m => H.muts k mv bc (inS h5 m)⟩
  · obtain ⟨g1, g2, g3⟩ := H.frameW o i (inS f2 m)
    exact ⟨g1, g2, g3.trans (den_ext wff.words.table ext (wff.frameW o i m))⟩
  · obtain ⟨r2, m2, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 rg m)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hw, hf⟩, hargs⟩, hfs⟩, heb⟩, hbounds⟩, hlo⟩ := hc
    have helo : ev ρ rg.lo = ev ρ r2.lo := by
      rcases hlo with heq | hp
      · rw [heq]
      · exact plainEq_sound hp ρ H.facts
    have := H.ranges r2 m2
    unfold RangeHolds at this ⊢
    rw [hw, hf, hargs, hfs, heb, hbounds, helo]
    exact this
  · obtain ⟨g1, g2⟩ := H.words.wrote w j i (inS h3 m) x r n ho
    refine ⟨g1, fun b hb => ?_⟩
    rw [g2 b hb, den_ext wff.words.table ext (wff.words.wrote w j i m)]

private theorem arriveCommon_checks {ctx : Ctx} {kind again vecMsg : String} {pl : Place} {first s s1m : Sym} {items rm : Items}
    (hc : arriveCommon ctx kind again vecMsg pl first s items = .ok (s1m, rm)) :
    (∀ r, pl.keep.contains r = true → s.reg r = first.reg r) ∧
    writtenMatches first s = true ∧
    frameVarsPresent pl.frameVars s = true ∧
    (∀ r ∈ first.vecIntact, r ∈ s.vecIntact) ∧
    (first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) = true ∧
    tabExtCheck first.tab s.tab = true ∧
    placeShown ctx kind again pl s items = .ok (s1m, rm) := by
  unfold arriveCommon at hc
  cases hfind : pl.keep.find? (fun r => s.reg r != first.reg r) with
  | some _ => simp only [hfind] at hc; exact (refuse_ok hc).elim
  | none =>
    simp only [hfind] at hc
    cases h1 : (first.q.regq.all s.q.regq.contains) with
    | false => simp only [h1, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h2 : (first.q.fq.all s.q.fq.contains) with
    | false => simp only [h2, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h2b : (first.q.frq.all s.q.frq.contains) with
    | false => simp only [h2b, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h2b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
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
theorem arriveCommon_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {kind again vecMsg : String}
    {first s' : Sym} {items rest : Items} {ρb : Nat → Int}
    (h : arriveCommon ctx kind again vecMsg pl first s items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first)
    (ha : Agree first.nvars ρb ρ) :
    AtPlace ctx pl s0 first ρb ρ st ∧ (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st.marks.mem) ∧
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
  exact ⟨⟨ha, H.entry, (fun r hr hk => by rw [← hkeep r hk]; exact H.reg r hr), H.small,
      writtenMatches_sound H wff hout ext, frameSlots_of H hfr, H.mem, says,
      fun r hr => H.vecIntact r (hvi r hr), hkv⟩,
    fun Mm => ⟨hpm Mm, Mm.sub fun k mv bc m => List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hout).2 _ m)⟩,
    ρ', c, envb, by rw [← semEnv_agree envb c.agree]; exact semEnv_placeEnv (ctx := ctx) pl H.entry H.reg H.frame hn hfr⟩

/-- The verifier's work when a path comes again to a place: of the state of the machine there the place
says what it says, and the place's number there is less than `d` was. -/
theorem arrive_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {first s : Sym} {d : Row} {items : Items} {r : Unit × Items} {ρ : Nat → Int} {st : State}
    (h : arrive ctx pl first d s items = .ok r) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first) (hd : bounded s.nvars d) :
    AtPlace ctx pl s0 first ρ ρ st ∧
    (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st.marks.mem) ∧
    ∃ n : Int, Value ctx.defs (placeVals ctx pl s0 st) pl.decreases (.int n) ∧ n + 1 ≤ ev ρ d := by
  unfold arrive at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨at_, hpm, ρ1, c1, envb, env1⟩ := arriveCommon_sound E pl hn hc H wf wff (Agree.refl _ _)
  obtain ⟨⟨dres, s2⟩, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨ρ2, c2, sem, bd⟩ := seval_sound E _ pl.decreases e2 c1.holds c1.wf (envb.mono c1.mono) (placeEnv_valid pl s)
  have env2 : semEnv ctx s0 ρ2 (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    rw [← semEnv_agree (envb.mono c1.mono) c2.agree]; exact env1
  refine ⟨at_, hpm, ?_⟩
  cases dres with
  | list _ | tail _ _ | bit _ => exact (refuse_ok h).elim
  | val v =>
    cases v with
    | region _ | slice _ _ _ | bool _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
    | lin d' =>
      simp only at h
      have g := entail_sound h ρ2 c2.holds.facts
      simp only [ev_sub, ev_const] at g
      rw [env2] at sem
      refine ⟨ev ρ2 d', sem, ?_⟩
      rw [ev_agree hd (c1.then c2).agree]
      omega

/-! ## Acyclic mid-function join places -/

mutual
theorem svalScoped_bounded {n : Nat} : ∀ (v : SVal), svalScoped n v = true → v.bounded n
  | .lin r, h => by simpa [svalScoped, SVal.bounded, bounded] using h
  | .region _, _ => trivial
  | .slice _ o l, h => by
    simp only [svalScoped, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | .bool _, _ => trivial
  | .seq _ _ args _, h => svalArgsScoped_bounded args h
  | .inRun _, _ => trivial
  | .put base o v _, h => by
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

theorem frameRunScoped_bounded {n : Nat} {fr : FrameRun} (h : frameRunScoped n fr = true) : fr.bounded n :=
  SVal.boundedArgs_iff.mp (svalArgsScoped_bounded fr.args h)

theorem joinFirst_props {ctx : Ctx} {base s first : Sym} {pl : Place}
    (hj : joinFirst ctx base s pl = some first) (wfb : WF ctx base) :
    SameKnown base first ∧ (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first := by
  unfold joinFirst at hj
  let firstTab := if pl.keepVec.isEmpty then base.tab else tabPrefixBounded base.nvars s.tab
  let keptVec := if pl.keepVec.isEmpty then [] else keptVecOf pl.keepVec firstTab.arr.size s.vec
  let frRuns := s.frameRuns.filter fun r => !pl.isDroppedFrameRun r && frameRunScoped base.nvars r
  let normRow (r : Row) : Row := match constOf s.facts r with | some k => Lin.const k | none => r
  change (if !(pl.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)) ||
      !(pl.frameKeep.all fun o => (s.frame.filter fun c => !pl.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars)).any fun c => c.1 == o) ||
      !(pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) ||
      !(pl.keepVec.all fun r => keptVec.any fun kv => kv.1 == r) ||
      !pl.keep.contains RSP || pl.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
      !frameVarsPresent pl.frameVars s then none
    else some { base with
      reg := fun r => if pl.keep.contains r then s.reg r else base.reg r,
      frame := s.frame.filter fun c => !pl.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars),
      frameW := base.frameW.filter fun c => !pl.isDroppedFrame c.1 && s.frameW.contains c,
      frameB := s.frameB.filter fun c => !pl.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars),
      frameRuns := frRuns,
      wrote := (s.wrote.map fun (w, o, x) => (w, normRow o, normRow x)).filter fun e =>
        pl.carries ctx e.1 && !mutRun ctx e.1 && wroteScoped base.nvars e,
      ranges := (s.ranges.map fun rg => { rg with lo := normRow rg.lo }).filter fun rg =>
        pl.carries ctx rg.w && !mutRun ctx rg.w && rangeScoped base.nvars rg,
      wroteW := base.wroteW.filter fun e => pl.carries ctx e.1 && s.wroteW.contains e,
      intact := base.intact.filter fun w => pl.carries ctx w && s.intact.contains w,
      tab := firstTab,
      vec := keptVec,
      vecIntact := base.vecIntact.filter s.vecIntact.contains,
      muts := s.muts.filter fun m => pl.keepsMut ctx m.1 && svalScoped base.nvars m.2.1,
      q := { regq := placeQuiet ctx pl s.q.regq,
             fq := (placeQuietFrame ctx pl s.q.fq).filter fun o => (s.frame.filter fun c => !pl.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars)).any (fun c => c.1 == o) || pl.hasFrameOff o,
             frq := (placeQuietFrq pl s.q.frq).filter fun (o, len, eb) => frRuns.any fun fr => fr.off == o && fr.len == len && fr.elemBytes == eb } }) = some first at hj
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
    refine ⟨wfb.regs, ?_, wfb.zf, wfb.cf, ?_, fun o i m => Nat.lt_of_lt_of_le (wfb.frameW o i (List.mem_filter.mp m).1) hext.le,
      (fun o v m => by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.2),
      (fun fr m => frameRunScoped_bounded (by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true] at h1
        exact h1.2)), wfb.facts, wfb.bytes, wfb.spec,
      (fun w o x m => by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true, wroteScoped, decide_eq_true_eq] at h1
        exact h1.2),
      ⟨hwft, hatoms, ?_, hrotrs,
       fun w j i m => Nat.lt_of_lt_of_le (wfb.words.wrote w j i (List.mem_filter.mp m).1) hext.le,
       fun off ids m => ⟨(wfb.words.spill off ids m).1, (wfb.words.spill off ids m).2.1,
         fun i hi => Nat.lt_of_lt_of_le ((wfb.words.spill off ids m).2.2 i hi) hext.le⟩⟩,
      fun k m => Known.wf_mono (Nat.le_refl _) hext.le (wfb.known k m),
      (fun rg m => by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true, rangeScoped, decide_eq_true_eq] at h1
        exact ⟨h1.2.1, fun v mv => svalScoped_bounded v (List.all_eq_true.mp h1.2.2 v mv)⟩),
      (fun k mv bc m => svalScoped_bounded mv (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).2), wfb.mutBytes,
      (fun w o x m => by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact h1.1.2),
      (fun w j i m => wfb.noMutWroteW w j i (List.mem_filter.mp m).1),
      fun rg m => by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact h1.1.2⟩
    · intro r hr
      show bounded base.nvars (if pl.keep.contains r = true then s.reg r else base.reg r)
      split
      · next hk => exact (hkept r hk).2
      · exact wfb.reg r hr
    · intro o v m
      have h1 := (List.mem_filter.mp m).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.2
    · intro x ids hlk
      show (ids.length = 4 ∨ ids.length = 16) ∧ ∀ i ∈ ids, i < firstTab.list.length
      cases he : pl.keepVec.isEmpty with
      | true => simp [keptVec, he] at hlk
      | false =>
        simp only [keptVec, he, Bool.false_eq_true, ↓reduceIte] at hlk
        have ⟨_, hlen, hlt⟩ := keptVecOf_mem (frameLookup_mem hlk)
        exact ⟨hlen, fun i hi => by simpa [Tab.list] using hlt i hi⟩

theorem generalizeJoin_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {base s first : Sym} {gs : List Sym} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (hj : joinFirst ctx base s pl = some first)
    (h : generalizeJoin ctx pl first items = .ok (gs, rest))
    (Hb : Holds ctx s0 ρb base stb) (wfb : WF ctx base) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ first.nvars = base.nvars ∧ WF ctx first ∧
    ∀ ρ' st', AtPlace ctx pl s0 first ρb ρ' st' →
      ∃ g ∈ gs, ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
        (PlaceMarksOk ctx pl s0 first ρ' st'.marks.mem → MutsMarksOk ctx s0 ρ'' g.muts st'.marks.mem) ∧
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
          (PlaceMarksOk ctx pl a0 first ρa' sta'.marks.mem → MutsMarksOk ctx a0 ρa'' g.muts sta'.marks.mem) ∧
          WF ctx g ∧ base.nvars ≤ g.nvars ∧ Agree base.nvars ρa' ρa'') ∧
        (∃ ρb'', Holds ctx b0 ρb'' g stb' ∧
          (PlaceMarksOk ctx pl b0 first ρb' stb'.marks.mem → MutsMarksOk ctx b0 ρb'' g.muts stb'.marks.mem) ∧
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
    (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMarksOk ctx pl s0 first ρ st.marks.mem) := by
  unfold arriveJoin at h
  obtain ⟨_, _, hc, _⟩ := V.bind_ok h
  obtain ⟨at_, hpm, _⟩ := arriveCommon_sound E pl hn hc H wf wff ha
  exact ⟨at_, hpm⟩

end Ode
