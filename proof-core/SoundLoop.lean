import SoundCallL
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

/-- What a place says of lane `i` of vector registers, of a state of the machine there: the definition, used
with the place's things (the lane's number under its name), is the list of the words the registers hold in
that lane; and each of those is a word (below 2^32). -/
def LaneSays (ctx : Ctx) (pl : Place) (s0 st : State) (L : PlaceLanes) (i : Nat) : Prop :=
  (∀ r ∈ L.regs, st.vec r i < W32) ∧
  (ctx.contract.preVals ctx.defs s0 →
    Value ctx.defs ((L.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st) (.call L.f L.args)
      (.list (L.regs.map fun r => Val.word (st.vec r i))))

/-- What a place says of a cell of the frame, of a state of the machine there: word `i` of the sixty-four
bytes that lie `C.off` bytes above the stack pointer is the word the place's expression gives, with the word's
number under its name. -/
def CellSays (ctx : Ctx) (pl : Place) (s0 st : State) (C : PlaceCell) : Prop :=
  ctx.contract.preVals ctx.defs s0 →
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

/-- The terms the verifier holds in a lane of vector registers are the words the machine's registers hold there. -/
theorem laneTerms_sound (H : Holds ctx s0 ρ s st) {i : Nat} : ∀ {regs ids : List Nat},
    laneTerms s i regs = some ids → ids.map (den (inpOf ctx s0) ρ s.terms) = regs.map fun r => st.vec r i
  | [], ids, h => by
    simp only [laneTerms, Option.some.injEq] at h
    subst h; rfl
  | r :: more, ids, h => by
    simp only [laneTerms] at h
    cases ha : (s.vec.lookup r).bind (·[i]?) with
    | none => simp [ha] at h
    | some a =>
      cases hr : laneTerms s i more with
      | none => simp [ha, hr] at h
      | some rest =>
        simp only [ha, hr, Option.some.injEq] at h
        subst h
        obtain ⟨lanes, hl, hi⟩ := Option.bind_eq_some_iff.mp ha
        have hlt : i < lanes.length := (List.getElem?_eq_some_iff.mp hi).1
        have e := H.words.vec r lanes hl i hlt
        have ea : lanes.getD i 0 = a := by simp [List.getD, hi]
        simp only [List.map_cons]
        rw [laneTerms_sound H hr, e, ea]

/-- What the verifier has shown of a place's lanes is so of the machine's state. -/
theorem lanesShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {L : PlaceLanes} (h : lanesShown ctx pl s L = true) :
    ∀ i, i < 16 → LaneSays ctx pl s0 st L i := by
  intro i hi
  unfold lanesShown at h
  have hi' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold laneShown at hi'
  cases hw : weval ctx s.tab.find s WFUEL ((L.x, .int i) :: placeW ctx pl s) (.call L.f L.args) with
  | none => simp [hw] at hi'
  | some v =>
    cases v with
    | list l =>
      simp only [hw] at hi'
      cases hids : wordIds s.tab.find l with
      | none => simp [hids] at hi'
      | some ids =>
        cases hheld : laneTerms s i L.regs with
        | none => simp [hids, hheld] at hi'
        | some held =>
          simp only [hids, hheld, beq_iff_eq] at hi'
          subst hi'
          have evec := laneTerms_sound H hheld
          refine ⟨?_, fun hpv => ?_⟩
          · intro r mr
            have m : st.vec r i ∈ ids.map (den (inpOf ctx s0) ρ s.terms) := by
              rw [evec]; exact List.mem_map.mpr ⟨r, mr, rfl⟩
            obtain ⟨id, _, e⟩ := List.mem_map.mp m
            rw [← e]; exact Holds.den_lt wf id
          · obtain ⟨B, hB⟩ := held_bound H hpv
            obtain ⟨a, ea, da⟩ := weval_sound H wf hpv hB WFUEL ((L.x, .int i) :: placeW ctx pl s)
              ((L.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st) _ _ hw ⟨rfl, WDen.int i, placeW_den E pl H hn⟩
            obtain ⟨ws, rfl⟩ := WDen.list_inv da
            have ews := wordIds_den wf da hids
            refine ⟨WFUEL + B, ?_⟩
            have e2 : ids.map (fun i => Val.word (den (inpOf ctx s0) ρ s.terms i)) = L.regs.map (fun r => Val.word (st.vec r i)) := by
              have e3 := congrArg (List.map Val.word) evec
              simp only [List.map_map] at e3
              exact e3
            rw [ea, ews, e2]
    | _ => simp [hw] at hi'

end

/-! ## A use of a definition, turned inside out -/

/-- The value of a use of a definition of the specification is the value of the definition's text, with the
values of the things it is used with under its names. -/
theorem Value.call_inv {defs : List Def} {env : List (String × Val)} {f : String} {args : SExpr} {v : Val}
    (hlen : (f == "len") = false) (hown : own.contains f = false) (h : Value defs env (.call f args) v) :
    ∃ d as fuel, findDef defs f = some d ∧ evalList (evalSpec defs fuel env) args = some as ∧
      d.params.length = as.length ∧ evalSpec defs fuel (d.params.zip as) d.body = some v := by
  obtain ⟨fuel, hf⟩ := h
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ fuel =>
    simp only [evalSpec] at hf
    cases hl : evalList (evalSpec defs fuel env) args with
    | none => simp [hl] at hf
    | some as =>
      simp only [hl, hlen, hown, Bool.false_eq_true, if_false] at hf
      cases hd : findDef defs f with
      | none => simp [hd] at hf
      | some d =>
        simp only [hd] at hf
        split at hf
        next hp => exact ⟨d, as, fuel, rfl, hl, by simpa using hp, hf⟩
        next => simp at hf

/-! ## Lists by their places -/

theorem lookup_map_mem {α : Type} (a : α → Nat) (b : α → List Nat) {x : Nat} {ids : List Nat} : ∀ {xs : List α},
    (xs.map fun k => (a k, b k)).lookup x = some ids → ∃ k ∈ xs, a k = x ∧ b k = ids
  | [], h => by simp at h
  | k :: more, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    cases hx : (x == a k) with
    | true =>
      rw [hx] at h
      injection h with h
      exact ⟨k, List.mem_cons_self .., (by simpa using hx : x = a k).symm, h⟩
    | false =>
      rw [hx] at h
      obtain ⟨k', m, e⟩ := lookup_map_mem a b h
      exact ⟨k', List.mem_cons_of_mem _ m, e⟩

theorem lookup_append_or {β : Type} {x : Nat} {v : β} : ∀ {l l' : List (Nat × β)}, (l ++ l').lookup x = some v →
    l.lookup x = some v ∨ l'.lookup x = some v
  | [], _, h => Or.inr h
  | (k, b) :: more, l', h => by
    simp only [List.cons_append, List.lookup_cons] at h ⊢
    cases hx : (x == k) with
    | true => rw [hx] at h; exact Or.inl h
    | false => rw [hx] at h; exact lookup_append_or h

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

/-- With `m` registers, the word in lane `i` of the `k`-th is the unknown of number `m * i + k` among the new ones. -/
theorem lane_index {m i k : Nat} (hi : i < 16) (hk : k < m) : m * i + k < 16 * m := by
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  omega

theorem lane_mod {m i k : Nat} (hk : k < m) : (m * i + k) % m = k := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem lane_div {m i k : Nat} (hk : k < m) : (m * i + k) / m = i := by
  rw [Nat.mul_add_div (by omega : m > 0), Nat.div_eq_of_lt hk, Nat.add_zero]

/-! ## The general state, with what the place says of vector registers -/

/-- The unknowns with those of a place's lanes given the words the machine's vector registers hold: with `m`
registers, the unknown `n + m * i + k` is the word in lane `i` of the `k`-th of them. -/
def laneRho (ρ : Nat → Int) (n : Nat) (regs : List Nat) (st : State) : Nat → Int := fun u =>
  if n ≤ u ∧ u < n + 16 * regs.length then (st.vec (regs.getD ((u - n) % regs.length) 0) ((u - n) / regs.length) : Int) else ρ u

theorem laneRho_agree (ρ : Nat → Int) (n : Nat) (regs : List Nat) (st : State) : Agree n ρ (laneRho ρ n regs st) := by
  intro u hu
  show ρ u = if n ≤ u ∧ u < n + 16 * regs.length then _ else ρ u
  rw [if_neg (by omega)]

theorem laneRho_new {ρ : Nat → Int} {n : Nat} {regs : List Nat} {st : State} {i k : Nat} (hi : i < 16) (hk : k < regs.length) :
    laneRho ρ n regs st (n + (regs.length * i + k)) = (st.vec (regs.getD k 0) i : Int) := by
  have h1 := lane_index hi hk
  show (if n ≤ n + (regs.length * i + k) ∧ n + (regs.length * i + k) < n + 16 * regs.length then _ else _) = _
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, lane_mod hk, lane_div hk]

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {g : Sym} {st : State}

/-- More known of vector registers and of numbers that are no rows: what the state held stays so, where
what is added is so. -/
theorem Carried.vecKnown (H : Holds ctx s0 ρ g st) (wf : WF ctx g) (vec : List (Nat × List Nat)) (known : List Known)
    (hv : ∀ x ids, vec.lookup x = some ids → ids.length = 16 ∧ (∀ i ∈ ids, i < g.terms.length) ∧
      ∀ k, k < ids.length → st.vec x k = den (inpOf ctx s0) ρ g.terms (ids.getD k 0))
    (hk : ∀ k ∈ known, k.wf g.nvars g.terms.length ∧ k.holds ctx s0 ρ g.terms) :
    Carried ctx s0 ρ g ρ { g with vec := vec ++ g.vec, known := known ++ g.known } st := by
  refine ⟨Agree.refl _ _, Nat.le_refl _, ?_, ?_⟩
  · exact {
      range := H.range
      entry := H.entry, data := H.data, reg := H.reg, small := H.small, zf := H.zf, cf := H.cf, frame := H.frame, frameW := H.frameW, frameB := H.frameB, frameRuns := H.frameRuns, facts := H.facts,
      bytes := H.bytes, spec := H.spec, mem := H.mem, wrote := H.wrote,
      words := ⟨fun x ids hx k hk' => (lookup_append_or hx).elim (fun h => (hv x ids h).2.2 k hk') (fun h => H.words.vec x ids h k hk'),
                H.words.intact, H.words.wrote, H.words.spill⟩,
      known := fun k m => (List.mem_append.mp m).elim (fun m => (hk k m).2) (H.known k),
      vecIntact := H.vecIntact, muts := H.muts, mutBytes := H.mutBytes }
  · exact {
      range := wf.range
      base := wf.base, reg := wf.reg, zf := wf.zf, cf := wf.cf, frame := wf.frame, frameW := wf.frameW, frameB := wf.frameB, frameRuns := wf.frameRuns, facts := wf.facts, bytes := wf.bytes,
      spec := wf.spec, wrote := wf.wrote,
      words := ⟨wf.words.table, wf.words.atoms,
                fun x ids hx => (lookup_append_or hx).elim (fun h => ⟨Or.inr (hv x ids h).1, (hv x ids h).2.1⟩) (wf.words.vec x ids),
                wf.words.rotrs, wf.words.wrote, wf.words.spill⟩,
      known := fun k m => (List.mem_append.mp m).elim (fun m => (hk k m).1) (wf.known k),
      muts := wf.muts, mutBytes := wf.mutBytes, noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange }

/-- What a place says of vector registers, taken as known of the general state: where the definition, used
with each lane's keys, is the list of the words the machine's registers hold in that lane, the new unknowns
can be those words, and what the state then holds is so. -/
theorem withLanes_carried (H : Holds ctx s0 ρ g st) (wf : WF ctx g) (L : PlaceLanes) (keys : List (List Key))
    (hkeys : ∀ i, i < 16 → (∀ k ∈ keys.getD i [], k.wf g.nvars g.terms.length) ∧
      (ctx.contract.preVals ctx.defs s0 →
        ∃ d, findDef ctx.defs L.f = some d ∧ d.params.length = (keys.getD i []).length ∧
          Value ctx.defs (d.params.zip ((keys.getD i []).map (Key.val ctx s0 ρ g.terms))) d.body
            (.list (L.regs.map fun r => Val.word (st.vec r i)))))
    (hsmall : ∀ i, i < 16 → ∀ r ∈ L.regs, st.vec r i < W32) :
    ∃ ρ', Carried ctx s0 ρ g ρ' (g.withLanes L keys) st := by
  have ag := laneRho_agree ρ g.nvars L.regs st
  -- the unknowns
  have c1 := Carried.unknowns H wf (16 * L.regs.length) ag
  -- the terms of the unknowns
  obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := wAtom) (val := fun r => (ev (laneRho ρ g.nvars L.regs st) r % W32i).toNat)
    (inp := inpOf ctx s0) (ρ := laneRho ρ g.nvars L.regs st) (nv := g.nvars + 16 * L.regs.length) (T0 := g.terms)
    ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab
    (fun r mr T _ ok => wAtom_step ok (by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mr
      have := List.mem_range.mp hu
      exact bounded_var (by omega)))
    (Ext.refl _) c1.wf.words.ok
  have c2 := Carried.terms c1.holds c1.wf e ok
  have len' : (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).1.length = 16 * L.regs.length := by
    rw [len]; simp
  -- each new term is the word the machine's register holds
  have dterm : ∀ i k, i < 16 → k < L.regs.length →
      den (inpOf ctx s0) (laneRho ρ g.nvars L.regs st)
        (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).2.list
        ((termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).1.getD (L.regs.length * i + k) 0) =
      st.vec (L.regs.getD k 0) i := by
    intro i k hi hk
    have hlt := lane_index hi hk
    have := dn (L.regs.length * i + k) (by simpa using hlt)
    simp only [List.getElem_map, List.getElem_range, ev_var] at this
    rw [this, laneRho_new hi hk]
    have sm : st.vec (L.regs.getD k 0) i < W32 := hsmall i hi _ (by rw [getD_index hk]; exact List.getElem_mem hk)
    unfold W32 at sm
    unfold W32i
    omega
  have tlt : ∀ i k, i < 16 → k < L.regs.length →
      (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).1.getD (L.regs.length * i + k) 0 <
      (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).2.list.length := by
    intro i k hi hk
    have hlt := lane_index hi hk
    rw [← len'] at hlt
    rw [getD_index hlt]
    exact lt _ (List.getElem_mem hlt)
  -- the registers, and what the definition is known to give
  have c3 := Carried.vecKnown c2.holds c2.wf
    ((List.range L.regs.length).map fun k => (L.regs.getD k 0, (List.range 16).map fun i =>
      (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).1.getD (L.regs.length * i + k) 0))
    ((List.range 16).map fun i => Known.held L.f (keys.getD i []) ((List.range L.regs.length).map fun k =>
      (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).1.getD (L.regs.length * i + k) 0))
    (by
      intro x ids hx
      obtain ⟨k, mk, rfl, rfl⟩ := lookup_map_mem _ _ hx
      have hk := List.mem_range.mp mk
      refine ⟨by simp, ?_, ?_⟩
      · intro id mid
        obtain ⟨i, mi, rfl⟩ := List.mem_map.mp mid
        exact tlt i k (List.mem_range.mp mi) hk
      · intro j hj
        have hj' : j < 16 := by simpa using hj
        rw [getD_index hj, List.getElem_map, List.getElem_range]
        exact (dterm j k hj' hk).symm)
    (by
      intro kn mkn
      obtain ⟨i, mi, rfl⟩ := List.mem_map.mp mkn
      have hi := List.mem_range.mp mi
      obtain ⟨kwf, hval⟩ := hkeys i hi
      have le : g.nvars ≤ g.nvars + 16 * L.regs.length := Nat.le_add_right _ _
      constructor
      · refine ⟨(Known.wf_mono le e.le (show (Known.held L.f (keys.getD i []) []).wf g.nvars g.terms.length from ⟨kwf, fun _ m => nomatch m⟩)).1, ?_⟩
        intro id mid
        obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mid
        exact tlt i k hi (List.mem_range.mp mk)
      · intro hpv
        obtain ⟨d, hd, hlen, val⟩ := hval hpv
        refine ⟨d, hd, hlen, ?_⟩
        have ekeys : (keys.getD i []).map (Key.val ctx s0 (laneRho ρ g.nvars L.regs st)
            (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).2.list) =
            (keys.getD i []).map (Key.val ctx s0 ρ g.terms) :=
          List.map_congr_left fun k mk => Key.val_mono (kwf k mk) ag wf.words.table wf.words.atoms e
        have ewords : ((List.range L.regs.length).map fun k =>
              (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).1.getD (L.regs.length * i + k) 0).map
              (fun id => Val.word (den (inpOf ctx s0) (laneRho ρ g.nvars L.regs st)
                (termsOf wAtom ((List.range (16 * L.regs.length)).map fun u => Lin.var (g.nvars + u)) g.tab).2.list id)) =
            L.regs.map fun r => Val.word (st.vec r i) := by
          apply List.ext_getElem
          · simp
          · intro k h1 h2
            have hk : k < L.regs.length := by simpa using h2
            simp only [List.getElem_map, List.getElem_range]
            rw [dterm i k hi hk, getD_index hk]
        show Value ctx.defs _ d.body _
        rw [ekeys, ewords]
        exact val)
  exact ⟨laneRho ρ g.nvars L.regs st, c1.then (c2.then c3)⟩

/-- The keys of a lane's things stand for the values of those things at the place. -/
theorem laneKey_den {p : Program} (E : Setting ctx p s0) (pl : Place) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) {L : PlaceLanes} {i : Nat} {keys : List Key}
    (h : laneKey ctx g.tab.find (placeW ctx pl g) g L i = some keys) :
    (∀ k ∈ keys, k.wf g.nvars g.terms.length) ∧
    (ctx.contract.preVals ctx.defs s0 →
      ∃ F, evalList (evalSpec ctx.defs F ((L.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st)) L.args =
        some (keys.map (Key.val ctx s0 ρ g.terms))) := by
  unfold laneKey at h
  cases hw : wevalList (weval ctx g.tab.find g WFUEL ((L.x, .int i) :: placeW ctx pl g)) L.args with
  | none => simp [hw] at h
  | some vs =>
    cases hk : flatKeys g.tab.find vs with
    | none => simp [hw, hk] at h
    | some keys' =>
      simp only [hw, hk] at h
      split at h
      next hok =>
        injection h with h
        subst h
        refine ⟨fun k mk => Key.ok_wf (List.all_eq_true.mp hok k mk), fun hpv => ?_⟩
        obtain ⟨B, hB⟩ := held_bound H hpv
        obtain ⟨as, el, dl⟩ := wevalList_sound
          (ev' := evalSpec ctx.defs (WFUEL + B) ((L.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st))
          (fun e v hv => weval_sound H wf hpv hB WFUEL ((L.x, .int i) :: placeW ctx pl g)
            ((L.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st) e v hv ⟨rfl, WDen.int i, placeW_den E pl H hn⟩) L.args vs hw
        refine ⟨WFUEL + B, ?_⟩
        rw [el, flatKeys_den wf dl hk]
      next => cases h

/-- What a place says of vector registers, taken as known of the general state: what the state then holds is
so, of every state of the machine of which the place says it. -/
theorem supposeLanes_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {g' : Sym} {L : PlaceLanes} {items rest : Items}
    (h : supposeLanes ctx pl g L items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (says : ∀ i, i < 16 → LaneSays ctx pl s0 st L i) :
    ∃ ρ', Carried ctx s0 ρ g ρ' g' st := by
  unfold supposeLanes at h
  split at h
  next => exact (refuse_ok h).elim
  next hf =>
    have hlen : (L.f == "len") = false := by
      cases c : (L.f == "len") with
      | true => exact absurd (by simp [c]) hf
      | false => rfl
    have hown : own.contains L.f = false := by
      cases c : own.contains L.f with
      | true => exact absurd (by rw [c, Bool.or_true]) hf
      | false => rfl
    cases hks : mapSome (laneKey ctx g.tab.find (placeW ctx pl g) g L) (List.range 16) with
    | none => simp only [hks] at h; exact (refuse_ok h).elim
    | some keys =>
      simp only [hks] at h
      have hp := V.pure_ok h
      injection hp with e1 _
      subst e1
      refine withLanes_carried H wf L keys ?_ (fun i hi => (says i hi).1)
      intro i hi
      have hkey := (mapSome_spec [] hks).2 i (by simpa using hi)
      rw [List.getElem_range] at hkey
      obtain ⟨kwf, hF0⟩ := laneKey_den E pl H wf hn hkey
      refine ⟨kwf, fun hpv => ?_⟩
      obtain ⟨F, hF⟩ := hF0 hpv
      obtain ⟨d, as, fuel, hd, hargs, hlen', hbody⟩ := Value.call_inv hlen hown ((says i hi).2 hpv)
      have e1 := evalList_mono (fun a v hv => evalSpec_mono ctx.defs F hv (max F fuel) (Nat.le_max_left _ _)) L.args hF
      have e2 := evalList_mono (fun a v hv => evalSpec_mono ctx.defs fuel hv (max F fuel) (Nat.le_max_right _ _)) L.args hargs
      rw [e1] at e2
      injection e2 with e2
      subst e2
      exact ⟨d, hd, by simpa using hlen', fuel, hbody⟩

theorem supposeLanes_all {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg) :
    ∀ (lanes : List PlaceLanes) {g g' : Sym} {items rest : Items} {ρ : Nat → Int},
    fold (supposeLanes ctx pl) g lanes items = .ok (g', rest) → Holds ctx s0 ρ g st → WF ctx g →
    (∀ L ∈ lanes, ∀ i, i < 16 → LaneSays ctx pl s0 st L i) → ∃ ρ', Carried ctx s0 ρ g ρ' g' st
  | [], g, g', items, rest, ρ, h, H, wf, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf⟩
  | L :: more, g, g', items, rest, ρ, h, H, wf, says => by
    simp only [fold] at h
    obtain ⟨g1, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1⟩ := supposeLanes_sound E pl hn e1 H wf (says L (List.mem_cons_self ..))
    obtain ⟨ρ2, c2⟩ := supposeLanes_all E pl hn more h c1.holds c1.wf (fun L' m => says L' (List.mem_cons_of_mem _ m))
    exact ⟨ρ2, c1.then c2⟩

/-! ### What a place says of cells of the frame -/

/-- The terms `cellIds` gives are sixteen, and each is the term, of the table, of the word the place's
expression gives for that word's number. -/
theorem cellIds_spec {s : Sym} {look : Node → Option Nat} {env : List (String × WVal)} {C : PlaceCell} {ids : List Nat}
    (h : cellIds ctx look env s C = some ids) :
    ids.length = 16 ∧ ∀ i : Nat, i < 16 → ∃ xs, weval ctx look s WFUEL ((C.x, .int i) :: env) C.e = some (.word xs) ∧
      idOf look xs = some (ids.getD i 0) ∧ ids.getD i 0 < s.terms.length := by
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
      cases hid : idOf look xs with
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
  intro hpv i hi
  unfold cellShown at h
  cases hids : cellIds ctx s.tab.find (placeW ctx pl s) s C with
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
      obtain ⟨B, hB⟩ := held_bound H hpv
      obtain ⟨a, ea, da⟩ := weval_sound H wf hpv hB WFUEL ((C.x, .int i) :: placeW ctx pl s)
        ((C.x, Val.int (i : Int)) :: placeValsW ctx pl s0 st) _ _ hw ⟨rfl, WDen.int i, placeW_den E pl H hn⟩
      cases da
      have ew := (H.words.spill _ ids hs).2 i (by omega)
      rw [cellRow_eval H C, Int.toNat_natCast] at ew
      refine ⟨WFUEL + B, ?_⟩
      rw [ea, ew, idOf_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hid]

/-- What a place says of a cell of the frame, taken as known of the general state: what the state then
holds is so, of every state of the machine of which the place says it. -/
theorem supposeCell_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {g g' : Sym} {C : PlaceCell} {items rest : Items}
    (h : supposeCell ctx pl g C items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (hpv : ctx.contract.preVals ctx.defs s0)
    (says : CellSays ctx pl s0 st C) : Carried ctx s0 ρ g ρ g' st := by
  unfold supposeCell at h
  cases hids : cellIds ctx g.tab.find (placeW ctx pl g) g C with
  | none => simp only [hids] at h; exact (refuse_ok h).elim
  | some ids =>
    simp only [hids] at h
    have hp := V.pure_ok h
    injection hp with e1 _
    subst e1
    obtain ⟨len, each⟩ := cellIds_spec hids
    obtain ⟨B, hB⟩ := held_bound H hpv
    have addr := cellRow_eval H C
    have pos : 0 ≤ (s0.reg RSP : Int) + ev ρ (cellRow g C) := by rw [addr]; omega
    have words : ∀ k, k < ids.length →
        load st.mem (((s0.reg RSP : Int) + ev ρ (cellRow g C)).toNat + 4 * k) 4 = den (inpOf ctx s0) ρ g.terms (ids.getD k 0) := by
      intro k hk
      obtain ⟨xs, hw, hid, _⟩ := each k (by omega)
      obtain ⟨a, ea, da⟩ := weval_sound H wf hpv hB WFUEL ((C.x, .int k) :: placeW ctx pl g)
        ((C.x, Val.int (k : Int)) :: placeValsW ctx pl s0 st) _ _ hw ⟨rfl, WDen.int k, placeW_den E pl H hn⟩
      cases da
      obtain ⟨fuel, hv⟩ := says hpv k (by omega)
      have u := Value.unique ⟨_, ea⟩ ⟨fuel, hv⟩
      injection u with u
      rw [addr, Int.toNat_natCast, ← u, idOf_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hid]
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
        range := H.range
        entry := H.entry, data := H.data, reg := H.reg, small := H.small, zf := H.zf, cf := H.cf, frame := H.frame, frameW := H.frameW, frameB := H.frameB, frameRuns := H.frameRuns, facts := H.facts,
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
        range := wf.range
        base := wf.base, reg := wf.reg, zf := wf.zf, cf := wf.cf, frame := wf.frame, frameW := wf.frameW, frameB := wf.frameB, frameRuns := wf.frameRuns, facts := wf.facts, bytes := wf.bytes,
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
    (cells ≠ [] → ctx.contract.preVals ctx.defs s0) →
    (∀ C ∈ cells, CellSays ctx pl s0 st C) → Carried ctx s0 ρ g ρ g' st
  | [], g, g', items, rest, h, H, wf, _, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact Carried.here H wf
  | C :: more, g, g', items, rest, h, H, wf, hpv, says => by
    simp only [fold] at h
    obtain ⟨g1, r1, e1, h⟩ := V.bind_ok h
    have hpv' := hpv (List.cons_ne_nil _ _)
    have c1 := supposeCell_sound E pl hn e1 H wf hpv' (says C (List.mem_cons_self ..))
    exact c1.then (supposeCells_all E pl hn more h c1.holds c1.wf (fun _ => hpv') (fun C' m => says C' (List.mem_cons_of_mem _ m)))

end

/-! ## A place, and the general state -/

/-- What a place says a loop has written, of a state of the machine there: the run is one given to write;
the definition is a list made thing by thing, of no more things than the run has places; and each place
of the run in the prefix (`0..lo`) or suffix (`lo..hi`) holds the list's thing there. -/
def RangeSays (ctx : Ctx) (pl : Place) (s0 st : State) : Prop :=
  ∀ run lo f args fromStart, pl.wrote = some (run, lo, f, args, fromStart) →
    ∃ w r n a f' vs params x b hi eb, findOutNamed run ctx.contract.outs 0 = some (w, n) ∧ ctx.contract.outs[w]? = some (run, r, n) ∧
      Value ctx.defs (placeVals ctx pl s0 st) lo (.int a) ∧ 0 ≤ a ∧
      EachResolved ctx.defs (placeVals ctx pl s0 st) (.call f args) f' vs ∧
      eachOfStrided ctx f' vs.length = some (params, x, b, hi, eb) ∧
      (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧ hi * eb ≤ n ∧
      ∀ j : Nat, (if fromStart then (j : Int) < a else a ≤ j) → j < hi →
        Value ctx.defs ((x, .int (j : Int)) :: params.zip vs) b (.int (load st.mem (s0.reg r + j * eb) eb))

theorem rangeBase_bounded {ctx : Ctx} {s : Sym} (wf : WF ctx s) (w : Nat) (f : String) (vs : List SVal) (hi : Nat) (fromStart : Bool) (eb : Nat := 1) :
    bounded s.nvars (rangeBase s w f vs hi fromStart eb) := by
  unfold rangeBase
  cases hr : s.range with
  | none => cases fromStart <;> exact bounded_const _ _
  | some rg =>
    dsimp only
    split
    · exact (wf.range rg hr).1
    · cases fromStart <;> exact bounded_const _ _

theorem Holds.setRange (H : Holds ctx s0 ρ s st) (rg : RangeF) (h : RangeHolds ctx s0 ρ rg st.mem) :
    Holds ctx s0 ρ { s with range := some rg } st :=
  ⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns, H.facts, H.bytes, H.spec, H.mem, H.wrote, H.words, H.known,
   (fun rg' e => by injection e with e; subst e; exact h), H.vecIntact, H.muts, H.mutBytes⟩

theorem WF.setRange (wf : WF ctx s) (rg : RangeF) (bl : bounded s.nvars rg.lo) (ba : ∀ v ∈ rg.args, v.bounded s.nvars)
    (hnm : mutRun ctx rg.w = false) :
    WF ctx { s with range := some rg } :=
  ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote, wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known,
   (fun rg' e => by injection e with e; subst e; exact ⟨bl, ba⟩), wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW,
   fun rg' e => by injection e with e; subst e; exact hnm⟩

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

/-- What the verifier has gone through of what a place says a loop has written is so of the machine's state. -/
theorem rangeShown_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {s' : Sym} {got : Option RangeF} {items rest : Items}
    (h : rangeShown ctx pl s items = .ok ((got, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ RangeSays ctx pl s0 st := by
  unfold rangeShown at h
  cases hpw : pl.wrote with
  | none =>
    simp only [hpw] at h
    obtain ⟨_, rfl⟩ := pure_pair h
    exact ⟨ρ, Carried.here H wf, fun _ _ _ _ _ e => by rw [hpw] at e; cases e⟩
  | some q =>
    obtain ⟨run, lo, f, args, fromStart⟩ := q
    simp only [hpw] at h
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
      obtain ⟨_, r4, g1, h⟩ := V.bind_ok h
      have g1 : 0 ≤ ev ρ3 L := entail_sound g1 ρ3 c13.holds.facts
      let base := rangeBase s3 w fRes vs hi fromStart eb
      let diff := if fromStart = true then Lin.sub L base else Lin.sub base L
      let start := if fromStart = true then base else L
      have bbase : bounded s3.nvars base := rangeBase_bounded c13.wf w fRes vs hi fromStart eb
      have bstart : bounded s3.nvars start := by
        cases fromStart
        · exact bL
        · exact bbase
      have hstart0 : 0 ≤ ev ρ3 start := by
        cases hfs0 : fromStart
        · simp only [start, hfs0, Bool.false_eq_true, ↓reduceIte]; exact g1
        · simp only [start, base, rangeBase, hfs0, ↓reduceIte]
          cases hr : s3.range with
          | none => simp only [↓reduceIte, ev_const]; omega
          | some rg =>
            dsimp only
            split
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, q4, _⟩ := c13.holds.range rg hr
              exact q4
            · simp only [↓reduceIte, ev_const]; omega
      cases hk : constOf s3.facts diff with
      | none =>
        have hk' : constOf s3.facts (if fromStart = true then Lin.sub L (rangeBase s3 w fRes vs hi fromStart eb) else Lin.sub (rangeBase s3 w fRes vs hi fromStart eb) L) = none := hk
        simp only [hk'] at h; exact (refuse_ok h).elim
      | some k =>
        have hk' : constOf s3.facts (if fromStart = true then Lin.sub L (rangeBase s3 w fRes vs hi fromStart eb) else Lin.sub (rangeBase s3 w fRes vs hi fromStart eb) L) = some k := hk
        simp only [hk'] at h
        split at h
        next => exact (refuse_ok h).elim
        next hkk =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hkk
        obtain ⟨s4, r5, e5, h⟩ := V.bind_ok h
        obtain ⟨_, rfl⟩ := pure_pair h
        obtain ⟨ρ4, c4, fill⟩ := filled_sound E hw k.toNat 0 e5 c13.holds c13.wf (EnvB.zip params vs bvs) (EnvV.zip params vs rv3) bstart heb_pos hstart0
        refine ⟨ρ4, c13.then c4, ?_⟩
        intro run' lo' f' args' fs' e
        rw [hpw] at e
        injection e with e
        injection e with e1 e; injection e with e2 e; injection e with e3 e; injection e with e4 e5'
        subst e1 e2 e3 e4 e5'
        have eL : ev ρ3 L = ev ρ4 L := ev_agree bL c4.agree
        have same : vs.map (semv ctx s0 ρ3) = vs.map (semv ctx s0 ρ4) :=
          List.map_congr_left fun v hv => semv_agree (bvs v hv) c4.agree
        have vlo' : Value ctx.defs (placeVals ctx pl s0 st) lo (.int (ev ρ4 L)) := by rw [← eL]; exact vlo3
        have hres4 : EachResolved ctx.defs (placeVals ctx pl s0 st) (.call f args) fRes (vs.map (semv ctx s0 ρ4)) := by rw [← same]; exact hres3
        have g1' : 0 ≤ ev ρ4 L := by rw [← eL]; exact g1
        refine ⟨w, r, n, ev ρ4 L, fRes, vs.map (semv ctx s0 ρ4), params, x, b, hi, eb, hfo, hw, vlo', g1', hres4,
          by rw [List.length_map]; exact heach, heb_or, by omega, ?_⟩
        intro j lej hj
        have bdiff : bounded s3.nvars diff := by
          cases fromStart
          · exact bounded_sub bbase bL
          · exact bounded_sub bL bbase
        have ek : ev ρ4 diff = k := by
          rw [← ev_agree bdiff c4.agree]
          exact constOf_sound hk ρ3 c13.holds.facts
        cases fromStart
        · -- suffix: lo <= j < hi
          simp only [Bool.false_eq_true, ↓reduceIte] at lej
          simp only [diff, start, Bool.false_eq_true, ↓reduceIte, ev_sub] at ek fill
          by_cases near : (j : Int) < ev ρ4 L + k
          · have := fill (j - (ev ρ4 L).toNat) (by omega)
            have e1 : ev ρ4 L + ((0 + (j - (ev ρ4 L).toNat) : Nat) : Int) = (j : Int) := by omega
            rw [e1, semEnv_zip] at this
            simpa using this
          · simp only [base, rangeBase] at ek
            cases hr : s3.range with
            | none => rw [hr] at ek; simp only [Bool.false_eq_true, ↓reduceIte, ev_const] at ek; omega
            | some rg =>
              rw [hr] at ek
              dsimp only at ek
              split at ek
              next hsame =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hsame
                obtain ⟨⟨⟨⟨hw', hf'⟩, hargs⟩, hfs'⟩, heb'⟩ := hsame
                obtain ⟨name', r', n', params', x', b', hi', q1, q2, _, q3, q4, _, q5, _⟩ :=
                  RangeHolds.agree (c13.wf.range rg hr).1 (c13.wf.range rg hr).2 c4.agree (c13.holds.range rg hr)
                rw [hw', hw] at q1
                injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
                subst q1 qn
                rw [hf', hargs, heach] at q2
                injection q2 with q2
                injection q2 with p1 q2; injection q2 with p2 q2; injection q2 with p3 q2; injection q2 with p4 p5
                subst p1 p2 p3 p4
                have := q5 j (by rw [hfs']; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hj
                rw [hargs, heb'] at this
                exact this
              next => simp only [Bool.false_eq_true, ↓reduceIte, ev_const] at ek; omega
        · -- prefix: 0 <= j < lo (and j < hi)
          simp only [↓reduceIte] at lej
          simp only [diff, start, ↓reduceIte, ev_sub] at ek fill
          have hbase0 : 0 ≤ ev ρ4 base := by
            simp only [base, rangeBase]
            cases hr : s3.range with
            | none => simp only [↓reduceIte, ev_const]; omega
            | some rg =>
              dsimp only
              split
              · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, q4, _, _, _⟩ :=
                  RangeHolds.agree (c13.wf.range rg hr).1 (c13.wf.range rg hr).2 c4.agree (c13.holds.range rg hr)
                exact q4
              · simp only [↓reduceIte, ev_const]; omega
          by_cases near : ev ρ4 base ≤ (j : Int)
          · have := fill (j - (ev ρ4 base).toNat) (by omega)
            have e1 : ev ρ4 base + ((0 + (j - (ev ρ4 base).toNat) : Nat) : Int) = (j : Int) := by omega
            rw [e1, semEnv_zip] at this
            simpa using this
          · simp only [base, rangeBase] at near
            cases hr : s3.range with
            | none => rw [hr] at near; simp only [↓reduceIte, ev_const] at near; omega
            | some rg =>
              rw [hr] at near
              dsimp only at near
              split at near
              next hsame =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hsame
                obtain ⟨⟨⟨⟨hw', hf'⟩, hargs⟩, hfs'⟩, heb'⟩ := hsame
                obtain ⟨name', r', n', params', x', b', hi', q1, q2, _, q3, q4, _, q5, _⟩ :=
                  RangeHolds.agree (c13.wf.range rg hr).1 (c13.wf.range rg hr).2 c4.agree (c13.holds.range rg hr)
                rw [hw', hw] at q1
                injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
                subst q1 qn
                rw [hf', hargs, heach] at q2
                injection q2 with q2
                injection q2 with p1 q2; injection q2 with p2 q2; injection q2 with p3 q2; injection q2 with p4 p5
                subst p1 p2 p3 p4
                have := q5 j (by rw [hfs']; simp only [↓reduceIte]; omega) hj
                rw [hargs, heb'] at this
                exact this
              next => simp only [↓reduceIte, ev_const] at near; omega


/-- What a place says a loop has written, taken as known in the place's general state: it is so there. -/
theorem supposeRange_sound {p : Program} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {g' : Sym} {items rest : Items}
    (h : supposeRange ctx pl g items = .ok (g', rest)) (H : Holds ctx s0 ρ g st) (wf : WF ctx g)
    (says : RangeSays ctx pl s0 st) : ∃ ρ', Carried ctx s0 ρ g ρ' g' st := by
  unfold supposeRange at h
  cases hpw : pl.wrote with
  | none =>
    simp only [hpw] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf⟩
  | some q =>
    obtain ⟨run, lo, f, args, fromStart⟩ := q
    simp only [hpw] at h
    obtain ⟨⟨w, n, L, fRes, vs, g3⟩, _, eh, h⟩ := V.bind_ok h
    obtain ⟨ρ3, c13, hfo, bL, bvs, rv3, vlo', hres'⟩ := evalRangeHeader_sound E pl hn eh H wf
    split at h
    · exact (refuse_ok h).elim
    · next hnm_ne =>
      have hnm : mutRun ctx w = false := Bool.eq_false_iff.mpr hnm_ne
      cases heach_g : eachOfStrided ctx fRes vs.length with
      | none => simp only [heach_g] at h; exact (refuse_ok h).elim
      | some qg =>
        obtain ⟨pg, xg, bg, hig, ebg⟩ := qg
        simp only [heach_g] at h
        have := V.pure_ok h
        injection this with h1 _
        subst h1
        obtain ⟨w', r, n', a, fRes', vsem, params, x, b, hi, eb, hfo', hw, va, a0, hres, heach, heb_or, hin, hall⟩ := says run lo f args fromStart hpw
        rw [hfo] at hfo'
        injection hfo' with hfo'
        injection hfo' with hw' hn'
        subst hw' hn'
        have ea : a = ev ρ3 L := by
          have := Value.unique va vlo'
          injection this
        obtain ⟨ef, evs⟩ := EachResolved.unique hres hres'
        subst ef evs
        rw [List.length_map, heach_g] at heach
        injection heach with heach
        injection heach with hp1 heach; injection heach with hp2 heach; injection heach with hp3 heach; injection heach with hp4 hp5
        subst hp1 hp2 hp3 hp4 hp5
        refine ⟨ρ3, c13.agree, c13.mono, c13.holds.setRange ⟨w, L, fRes', vs, fromStart, ebg, []⟩ ?_, c13.wf.setRange ⟨w, L, fRes', vs, fromStart, ebg, []⟩ bL bvs hnm⟩
        exact ⟨run, r, n, pg, xg, bg, hig, hw, heach_g, heb_or, hin, by rw [← ea]; exact a0, rv3,
          (fun j lej hj => hall j (by rw [ea]; exact lej) hj), (fun _ _ m => by cases m)⟩

private theorem supposeLanes_all_muts {ctx : Ctx} (pl : Place) :
    ∀ (lanes : List PlaceLanes) {g g' : Sym} {items rest : Items},
    fold (supposeLanes ctx pl) g lanes items = .ok (g', rest) → g'.muts = g.muts
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | L :: more, g, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨g1, _, e1, h⟩ := V.bind_ok h
    unfold supposeLanes at e1
    split at e1
    · exact (refuse_ok e1).elim
    · cases hmk : mapSome (laneKey ctx g.tab.find (placeW ctx pl g) g L) (List.range 16) with
      | none => simp only [hmk] at e1; exact (refuse_ok e1).elim
      | some _ =>
        simp only [hmk] at e1
        have hp := V.pure_ok e1; injection hp with hg1 _; subst hg1
        exact (supposeLanes_all_muts pl more h).trans rfl

private theorem supposeCells_all_muts {ctx : Ctx} (pl : Place) :
    ∀ (cells : List PlaceCell) {g g' : Sym} {items rest : Items},
    fold (supposeCell ctx pl) g cells items = .ok (g', rest) → g'.muts = g.muts
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | C :: more, g, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨g1, _, e1, h⟩ := V.bind_ok h
    unfold supposeCell at e1
    cases hci : cellIds ctx g.tab.find (placeW ctx pl g) g C with
    | none => simp only [hci] at e1; exact (refuse_ok e1).elim
    | some _ =>
      simp only [hci] at e1
      have hp := V.pure_ok e1; injection hp with hg1 _; subst hg1
      exact (supposeCells_all_muts pl more h).trans rfl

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

private theorem rangeShown_muts {ctx : Ctx} {pl : Place} {s s' : Sym} {got : Option RangeF} {items rest : Items}
    (h : rangeShown ctx pl s items = .ok ((got, s'), rest)) : s'.muts = s.muts := by
  unfold rangeShown at h
  cases hpw : pl.wrote with
  | none => simp only [hpw] at h; cases V.pure_ok h; rfl
  | some q =>
    rcases q with ⟨run, lo, f, args, fromStart⟩
    simp only [hpw] at h
    obtain ⟨⟨w, n, L, f', vs, s1⟩, _, eh, h⟩ := V.bind_ok h
    cases he : eachOfStrided ctx f' vs.length with
    | none => simp only [he] at h; exact (refuse_ok h).elim
    | some q2 =>
      rcases q2 with ⟨params, x, b, hi, eb⟩
      simp only [he] at h; split at h
      · exact (refuse_ok h).elim
      · obtain ⟨_, _, _, h⟩ := V.bind_ok h
        cases hc : constOf s1.facts (if fromStart then Lin.sub L (rangeBase s1 w f' vs hi fromStart eb) else Lin.sub (rangeBase s1 w f' vs hi fromStart eb) L) with
        | none => simp only [hc] at h; exact (refuse_ok h).elim
        | some k =>
          simp only [hc] at h; split at h
          · exact (refuse_ok h).elim
          · obtain ⟨s2, _, ef, h⟩ := V.bind_ok h; cases V.pure_ok h
            exact (filled_muts 0 k.toNat ef).trans (evalRangeHeader_muts eh)

private theorem supposeRange_muts {ctx : Ctx} {pl : Place} {g g' : Sym} {items rest : Items}
    (h : supposeRange ctx pl g items = .ok (g', rest)) : g'.muts = g.muts := by
  unfold supposeRange at h
  cases hpw : pl.wrote with
  | none => simp only [hpw] at h; cases V.pure_ok h; rfl
  | some q =>
    rcases q with ⟨run, lo, f, args, fromStart⟩
    simp only [hpw] at h
    obtain ⟨⟨w, n, L, f', vs, g1⟩, _, eh, h⟩ := V.bind_ok h
    split at h
    · exact (refuse_ok h).elim
    · cases he : eachOfStrided ctx f' vs.length with
      | none => simp only [he] at h; exact (refuse_ok h).elim
      | some _ =>
        simp only [he] at h
        have hp := V.pure_ok h; injection hp with hg' _; subst hg'
        have hm := evalRangeHeader_muts eh
        exact hm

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
        obtain ⟨ρ1, c1, hbSpec, hvSpec, hmlSpec, hvalSpec⟩ := evalMutSpec_sound E MUT_FUEL e1 H wf habB habV habL envb envv
        have hsemAct1 : semv ctx s0 ρ1 mvAct = .bytes bsAct := by rw [← semv_agree hbAct c1.agree, hsemAct]
        have hvAct1 := (SVal.valid_agree hbAct c1.agree).mp hvAct
        obtain ⟨bsSpec, _, _, hsemSpec⟩ := SVal.mut_bytes hmlSpec hvSpec
        obtain ⟨ρ2, c2, hbs_eq⟩ := mutEq_sound E h c1.holds c1.wf
          (SVal.bounded_mono c1.mono hbAct) hbSpec hvAct1 hvSpec hmlAct hsemAct1 hlenAct hsemSpec
        have hbsMem : bsAct = (List.range n).map fun k => (st.mem (s0.reg r + k)).val := by
          refine List.ext_getElem (by simp [hlenAct]) fun k hk1 hk2 => ?_
          rw [List.getElem_map, List.getElem_range]
          exact (hmemAct k (hlenAct ▸ hk1)).symm
        refine ⟨ρ2, c1.then c2, (mutEq_muts h).trans (evalMutSpec_muts MUT_FUEL e1), ?_, ?_⟩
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
      obtain ⟨ρ1, c1, hbmv, hvmv, hmlmv, hvalmv⟩ := evalPlaceMut_sound E true MUT_FUEL e1 H wf envb envv hwit
      rw [henv ρ1 c1.agree] at hvalmv
      have hsem_eq : semv ctx s0 ρ1 mv = .bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val) :=
        Value.unique hvalmv hve0
      have hH1 : Holds ctx s0 ρ1 { g1 with muts := setMut g1.muts (.out w) (setMutPutClean quiet mv) quiet } st :=
        ⟨c1.holds.entry, c1.holds.data, c1.holds.reg, c1.holds.small, c1.holds.zf, c1.holds.cf,
         c1.holds.frame, c1.holds.frameW, c1.holds.frameB, c1.holds.frameRuns, c1.holds.facts,
         c1.holds.bytes, c1.holds.spec, c1.holds.mem, c1.holds.wrote, c1.holds.words, c1.holds.known,
         c1.holds.range, c1.holds.vecIntact,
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
        ⟨c1.wf.base, c1.wf.reg, c1.wf.zf, c1.wf.cf, c1.wf.frame, c1.wf.frameW, c1.wf.frameB, c1.wf.frameRuns,
         c1.wf.facts, c1.wf.bytes, c1.wf.spec, c1.wf.wrote, c1.wf.words.mono rfl rfl rfl (Nat.le_refl _), c1.wf.known, c1.wf.range,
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
        rw [evalPlaceMut_muts true MUT_FUEL e1] at m1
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

/-- What a place says of a state of the machine there, `first` being what the verifier held when a path
first came there and `ρs` what its unknowns then were: those unknowns are still what they were, the
registers kept and the frame are as `first` has them, memory outside the frame is as at entry, the
place's facts are so of what the named registers hold, and the vector registers hold, lane by lane, what
the place says of them. -/
private theorem tabExtCheck_sound {a b : Tab} (h : tabExtCheck a b = true) : Ext a.list b.list := by
  unfold tabExtCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨by simpa [Tab.list] using h.1, fun j hj => ?_⟩
  have h1 := h.2 j (List.mem_range.mpr (by simpa [Tab.list] using hj))
  simp only [beq_iff_eq] at h1
  simpa [Tab.list] using h1

private theorem tabAllOk_sound {n : Nat} {t : Tab} (h : tabAllOk n t = true) :
    WFT t.list ∧ (∀ (j : Nat) (r : Row), t.list[j]? = some (Node.atom r) → bounded n r) ∧
    (∀ (j a k : Nat), t.list[j]? = some (Node.rotr a k) → k ≤ 32) := by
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
    | rotr a k =>
      simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [Node.parts, List.mem_singleton] at mj
      subst mj; exact hok.1
    | add _ | xor _ _ | band _ _ | shl _ _ | shr _ _ | ult _ _ | sel _ _ _ =>
      simp only [nodeOk, List.all_eq_true, decide_eq_true_eq] at hok
      exact hok j mj
  · intro j r hj
    have hok := getOk j (.atom r) hj
    simpa [nodeOk, bounded] using hok
  · intro j a k hj
    have hok := getOk j (.rotr a k) hj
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

structure AtPlace (ctx : Ctx) (pl : Place) (s0 : State) (first : Sym) (ρs ρ : Nat → Int) (st : State) : Prop where
  outer : Agree first.nvars ρs ρ
  entry : ∀ r, r < ctx.nreg → ρ r = s0.reg r
  data : ρ (dataVar ctx) = ctx.own s0 ∧ st.data = s0.data
  kept : ∀ r, r < ctx.nreg → pl.keep.contains r = true → (st.reg r : Int) = ev ρ (first.reg r)
  small : ∀ r, st.reg r < M64
  frame : ∀ o v, (o, v) ∈ first.frame →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧ (load st.mem ((s0.reg RSP : Int) + o).toNat 8 : Int) = ev ρ v
  frameRuns : ∀ fr ∈ first.frameRuns, fr.holds ctx s0 ρ st.mem
  prevWrote : pl.wrote = none → ∀ w o x, (w, o, x) ∈ first.wrote →
    ∃ name r n, ctx.contract.outs[w]? = some (name, r, n) ∧
      0 ≤ ev ρ o ∧ ev ρ o < (n : Int) ∧ (st.mem (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ x
  prevRange : pl.wrote = none → ∀ rg, first.range = some rg → RangeHolds ctx s0 ρ rg st.mem
  frameSlots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0
  mem : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → st.mem a = s0.mem a
  facts : ∀ e ∈ pl.facts, Asserts ctx.defs (placeVals ctx pl s0 st) e
  lanes : ∀ L ∈ pl.lanes, ∀ i, i < 16 → LaneSays ctx pl s0 st L i
  cells : ∀ C ∈ pl.cells, CellSays ctx pl s0 st C
  wrote : RangeSays ctx pl s0 st
  muts : ∀ nm e q, (nm, e, q) ∈ pl.muts →
    ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (nm, r, n) →
      mutRun ctx w = true ∧
      Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))
  vecIntact : ∀ r ∈ first.vecIntact, st.vec r = s0.vec r
  keptVec : ∀ r ids, first.vec.lookup r = some ids → ∀ j, j < ids.length →
    st.vec r j = den (inpOf ctx s0) ρ first.terms (ids.getD j 0)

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
  refine ⟨Nat.le_trans wf.base le, ?_, trivial, trivial, ?_, (fun _ _ m => nomatch m), (fun _ _ m => nomatch m),
          (fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)), ?_,
          (fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩),
          (fun f m => SFact.bounded_mono le (wf.spec f m)),
          (fun w o x m => by
            simp only [Sym.general, Place.carriesOutput] at m
            cases hw : pl.wrote with
            | none =>
              simp only [hw, Option.isNone_none, ↓reduceIte] at m
              exact ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩
            | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at m; nomatch m),
          ⟨wf.words.table, fun j r h => bounded_mono le (wf.words.atoms j r h), wf.words.vec,
           wf.words.rotrs, (fun w j i h => by simp [Sym.general] at h), fun _ _ h => nomatch h⟩,
          fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
          (fun rg h => by
            simp only [Sym.general, Place.carriesOutput] at h
            cases hw : pl.wrote with
            | none =>
              simp only [hw, Option.isNone_none, ↓reduceIte] at h
              exact ⟨bounded_mono le (wf.range rg h).1, fun v hv => SVal.bounded_mono le ((wf.range rg h).2 v hv)⟩
            | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h; cases h),
          (fun _ _ _ m => by simp [Sym.general] at m),
          (fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩),
          (fun w o x m => by
            simp only [Sym.general, Place.carriesOutput] at m
            cases hw : pl.wrote with
            | none => simp only [hw, Option.isNone_none, ↓reduceIte] at m; exact wf.noMutWrote w o x m
            | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at m; nomatch m),
          (fun w j i m => by simp [Sym.general] at m),
          (fun rg h => by
            simp only [Sym.general, Place.carriesOutput] at h
            cases hw : pl.wrote with
            | none => simp only [hw, Option.isNone_none, ↓reduceIte] at h; exact wf.noMutRange rg h
            | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h; cases h)⟩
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

/-- Of every state of the machine of which the place says what it says, what the general state holds is
so: the registers and frame slots not kept are the unknowns the general state made for them, and what was
so of the unknowns of before, when the path first came there, is so still. -/
theorem general_holds {ctx : Ctx} {s0 : State} (pl : Place) {first : Sym} (wf : WF ctx first)
    {ρs ρ : Nat → Int} {stf st : State} (Hf : Holds ctx s0 ρs first stf) (A : AtPlace ctx pl s0 first ρs ρ st) :
    Holds ctx s0 (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ)
      (first.general ctx.nreg pl) st := by
  let ρG := generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ
  have ag : Agree first.nvars ρ ρG := by
    intro k hk
    show ρ k = generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ k
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
  have base := wf.base
  have hentry : ∀ r, r < ctx.nreg → ρG r = s0.reg r := by
    intro r hr
    show generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ r = s0.reg r
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
    exact A.entry r hr
  have hdata : ρG (dataVar ctx) = ctx.own s0 := by
    show generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ ctx.nreg = ctx.own s0
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
    exact A.data.1
  have Hg := Hf.agree wf (Agree.trans (Nat.le_refl _) A.outer ag)
  refine ⟨hentry, ⟨hdata, A.data.2⟩, ?_, A.small, trivial, trivial, ?_, (fun _ _ m => nomatch m), (fun _ _ m => nomatch m),
    (fun fr m => FrameRun.holds_agree (wf.frameRuns fr m) ag (A.frameRuns fr m)), ?_, Hg.bytes, Hg.spec, A.mem,
    (fun w o x m => by
      simp only [Sym.general, Place.carriesOutput] at m
      cases hw : pl.wrote with
      | none =>
        simp only [hw, Option.isNone_none, ↓reduceIte] at m
        obtain ⟨name, r, n, h1, h2, h3, h4⟩ := A.prevWrote hw w o x m
        rw [ev_agree (wf.wrote w o x m).1 ag] at h2 h3 h4
        rw [ev_agree (wf.wrote w o x m).2 ag] at h4
        exact ⟨name, r, n, h1, h2, h3, h4⟩
      | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at m; nomatch m),
    ⟨(fun x ids h j hj => by
        have hlt := (wf.words.vec x ids h).2 _ (List.getElem_mem hj)
        have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
        rw [A.keptVec x ids h j hj, heq]
        exact (den_agree wf.words.table (fun k r hk => (ev_agree (wf.words.atoms k r hk) ag).symm) hlt).symm),
     (fun w m => by simp [Sym.general] at m),
     (fun w j i m => by simp [Sym.general] at m), fun _ _ h => nomatch h⟩,
    Hg.known,
    (fun rg h => by
      simp only [Sym.general, Place.carriesOutput] at h
      cases hw : pl.wrote with
      | none =>
        simp only [hw, Option.isNone_none, ↓reduceIte] at h
        exact RangeHolds.agree (wf.range rg h).1 (wf.range rg h).2 ag (A.prevRange hw rg h)
      | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h; cases h),
    A.vecIntact,
    (fun _ _ _ m => by simp [Sym.general] at m),
    Hg.mutBytes⟩
  · intro r hr
    show (st.reg r : Int) = ev ρG (if pl.keep.contains r = true then first.reg r else Lin.var (first.nvars + r))
    by_cases hk : pl.keep.contains r = true
    · rw [if_pos hk, ← ev_agree (wf.reg r hr) ag]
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
    · have hm := (List.mem_filter.mp m).1
      obtain ⟨h1, h2, h3⟩ := A.frame o v hm
      exact ⟨h1, h2, by rw [← ev_agree (wf.frame o v hm) ag]; exact h3⟩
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
    · exact Hg.facts f m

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
    (hcells_pv : pl.cells ≠ [] → ctx.contract.preVals ctx.defs s0)
    (h : finishGeneralBranch ctx pl g0 g it = .ok (gm, rest))
    (H : Holds ctx s0 ρ g st) (wf : WF ctx g) (hmut0 : g.muts = [])
    (hle : g0.nvars ≤ g.nvars) (envb0 : EnvB g0.nvars (placeEnv ctx pl g0))
    (env0 : semEnv ctx s0 ρ (placeEnv ctx pl g0) = placeVals ctx pl s0 st)
    (hlanes : ∀ L ∈ pl.lanes, ∀ i, i < 16 → LaneSays ctx pl s0 st L i)
    (hcells : ∀ C ∈ pl.cells, CellSays ctx pl s0 st C)
    (hwrote : RangeSays ctx pl s0 st)
    (hmuts : ∀ nm e q, (nm, e, q) ∈ pl.muts →
      ∀ w r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
        ctx.contract.outs[w]? = some (nm, r, n) →
        mutRun ctx w = true ∧
        Value ctx.defs (placeVals ctx pl s0 st) e (.bytes ((List.range n).map fun k => (st.mem (s0.reg r + k)).val))) :
    ∃ ρm, Carried ctx s0 ρ g ρm gm st ∧
      (PlaceMutMarksOk ctx pl s0 st.marks.mem → MutsMarksOk ctx s0 ρm gm.muts st.marks.mem) := by
  unfold finishGeneralBranch at h
  obtain ⟨gl, _, el, h⟩ := V.bind_ok h
  obtain ⟨gc, _, ec, h⟩ := V.bind_ok h
  obtain ⟨gr, _, er, emg⟩ := V.bind_ok h
  have hgr_muts : gr.muts = [] :=
    ((supposeRange_muts er).trans ((supposeCells_all_muts pl pl.cells ec).trans
      ((supposeLanes_all_muts pl pl.lanes el).trans hmut0)))
  obtain ⟨ρl, cl0⟩ := supposeLanes_all E pl hnames pl.lanes el H wf hlanes
  have cl' := cl0.then (supposeCells_all E pl hnames pl.cells ec cl0.holds cl0.wf hcells_pv hcells)
  obtain ⟨ρr, cr⟩ := supposeRange_sound E pl hnames er cl'.holds cl'.wf hwrote
  have clr := cl'.then cr
  obtain ⟨ρm, cm, hMm⟩ := supposeMut_all_sound E pl pl.muts emg clr.holds clr.wf
    (envb0.mono (Nat.le_trans hle clr.mono)) (placeEnv_valid pl g0)
    (fun ρx ag => by
      rw [← semEnv_agree (envb0.mono hle) (Agree.trans clr.mono clr.agree ag)]
      exact env0)
    hmuts
  exact ⟨ρm, clr.then cm, fun hPm => hMm (by rw [hgr_muts]; exact MutsMarksOk.nil) hPm⟩

/-- The verifier's work when a path first comes to a place: of the state it came in, the place says what
it says; and of every state of which the place says so (the unknowns of before being what they were), at
least one surviving branch `(g, d) ∈ gds` holds, with `d ≥ 0` matching `pl.decreases`. -/
theorem generalize_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {s first : Sym} {gds : List (Sym × Row)} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : generalize ctx pl s items = .ok ((gds, first), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first ∧ ∃ ρ1, Agree s.nvars ρ ρ1 ∧ s.nvars ≤ first.nvars ∧ AtPlace ctx pl s0 first ρ1 ρ1 st ∧
      (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem) ∧
      ∀ ρ' st', AtPlace ctx pl s0 first ρ1 ρ' st' →
        ∃ g d, (g, d) ∈ gds ∧ WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
            (PlaceMutMarksOk ctx pl s0 st'.marks.mem → MutsMarksOk ctx s0 ρ'' g.muts st'.marks.mem) ∧
            Agree first.nvars ρ' ρ'' ∧ 0 ≤ ev ρ'' d ∧
            Value ctx.defs (placeVals ctx pl s0 st') pl.decreases (.int (ev ρ'' d)) := by
  unfold generalize at h
  split at h
  next => exact (refuse_ok h).elim
  next hguard =>
    have hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg := by
      intro ⟨n, r⟩ m
      show r < ctx.nreg
      by_cases c : r < ctx.nreg
      · exact c
      · exfalso
        apply hguard
        simp only [Bool.or_eq_true]
        left; left; right
        exact List.any_eq_true.mpr ⟨(n, r), m, by simp only [decide_eq_true_eq]; omega⟩
    have hfr_init : frameVarsPresent pl.frameVars s = true := by
      by_cases c : frameVarsPresent pl.frameVars s = true
      · exact c
      · exfalso; apply hguard
        have hfalse : frameVarsPresent pl.frameVars s = false := by cases hx : frameVarsPresent pl.frameVars s <;> simp_all
        simp [hfalse]
    have hslots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
      intro n o hm
      have hsome := List.all_eq_true.mp hfr_init (n, o) hm
      cases hl : s.frame.lookup o with
      | none => simp [hl] at hsome
      | some v => exact ⟨(H.frame o v (frameLookup_mem hl)).1, (H.frame o v (frameLookup_mem hl)).2.1⟩
    have hcells_pv : pl.cells ≠ [] → ctx.contract.preVals ctx.defs s0 := by
      intro hne x r l ch el mva
      exfalso
      apply hguard
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      right
      exact ⟨by cases h : pl.cells with | nil => exact (hne h).elim | cons _ _ => rfl,
             by cases h : ctx.contract.valArrays with | nil => rw [h] at mva; cases mva | cons _ _ => rfl⟩
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    split at h
    next => exact (refuse_ok h).elim
    next hshown =>
    have shown : ∀ L ∈ pl.lanes, lanesShown ctx pl s1 L = true := by
      intro L mL
      have all : pl.lanes.all (lanesShown ctx pl s1) = true := by simpa using hshown
      exact List.all_eq_true.mp all L mL
    split at h
    next => exact (refuse_ok h).elim
    next hcells =>
    have cshown : ∀ C ∈ pl.cells, cellShown ctx pl s1 C = true := by
      intro C mC
      have all : pl.cells.all (cellShown ctx pl s1) = true := by simpa using hcells
      exact List.all_eq_true.mp all C mC
    obtain ⟨⟨got, s1b⟩, rb, eb, h⟩ := V.bind_ok h
    obtain ⟨s1m, rm, em, h⟩ := V.bind_ok h
    dsimp only at h
    split at h
    next => exact (refuse_ok h).elim
    next =>
    let keptVec := keptVecOf pl.keepVec s1m.tab.arr.size s1m.vec
    let first0 : Sym := { s1m with frame := s1m.frame.filter fun c => !pl.isDroppedFrame c.1,
                                   frameRuns := s1m.frameRuns.filter fun fr => !pl.isDroppedFrameRun fr,
                                   vec := keptVec }
    obtain ⟨⟨g0', gs⟩, _, hbg, h⟩ := V.bind_ok h
    obtain ⟨gds', _, hegd, hpure⟩ := V.bind_ok h
    have hp0 := V.pure_ok hpure
    injection hp0 with hp0 _; injection hp0 with hgds hfeq
    subst hgds hfeq
    unfold buildGeneralPlace at hbg
    let g0 := first0.general ctx.nreg pl
    split at hbg
    next => exact (refuse_ok hbg).elim
    next hfr0 =>
    have hfr0 : frameVarsPresent pl.frameVars g0 = true := by simpa using hfr0
    split at hbg
    next => exact (refuse_ok hbg).elim
    next =>
    obtain ⟨gs1, _, e2, hbg⟩ := V.bind_ok hbg
    obtain ⟨gs2, _, hmap, hbg⟩ := V.bind_ok hbg
    have hp := V.pure_ok hbg
    injection hp with hpair _
    injection hpair with hg0eq hgseq
    subst hg0eq hgseq
    have envb : EnvB s.nvars (placeEnv ctx pl s) := placeEnv_bounded pl wf hnames hfr_init
    have env0_s := semEnv_placeEnv (ctx := ctx) pl H.entry H.reg H.frame hnames hfr_init
    obtain ⟨ρ1, c1', a1⟩ := establish_all E _ pl.facts e1 H wf envb (placeEnv_valid pl s)
    obtain ⟨ρ1b, c1b, says⟩ := rangeShown_sound E pl hnames eb c1'.holds c1'.wf
    have c10 := c1'.then c1b
    obtain ⟨ρ1m, c1m, _, amuts, hpm0⟩ := mutShown_sound E "place" pl em c10.holds c10.wf
      (envb.mono c10.mono) (placeEnv_valid pl s)
      (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans c10.mono c10.agree ag)]; exact env0_s)
    have c1 := c10.then c1m
    have hmut_s1b : s1b.muts = s.muts := (rangeShown_muts eb).trans (establish_all_muts pl.facts e1)
    have hpm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem := fun Mm =>
      hpm0 (by rw [hmut_s1b]; exact Mm.agree wf.muts c10.agree)
    have env1 : semEnv ctx s0 ρ1 (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
      rw [← semEnv_agree envb c1'.agree]; exact env0_s
    have wf_first0 : WF ctx first0 :=
      ⟨c1.wf.base, c1.wf.reg, c1.wf.zf, c1.wf.cf, fun o v m => c1.wf.frame o v (List.mem_filter.mp m).1,
       c1.wf.frameW, c1.wf.frameB, (fun fr m => c1.wf.frameRuns fr (List.mem_filter.mp m).1), c1.wf.facts, c1.wf.bytes, c1.wf.spec, c1.wf.wrote,
       ⟨c1.wf.words.table, c1.wf.words.atoms,
        fun x ids hlk => by
          have ⟨_, hlen, hlt⟩ := keptVecOf_mem (frameLookup_mem hlk)
          exact ⟨hlen, fun i hi => by simpa [Sym.terms, Tab.list] using hlt i hi⟩,
        c1.wf.words.rotrs, c1.wf.words.wrote, c1.wf.words.spill⟩,
       c1.wf.known, c1.wf.range, c1.wf.muts, c1.wf.mutBytes, c1.wf.noMutWrote, c1.wf.noMutWroteW, c1.wf.noMutRange⟩
    have H_first0 : Holds ctx s0 ρ1m first0 st :=
      ⟨c1.holds.entry, c1.holds.data, c1.holds.reg, c1.holds.small, c1.holds.zf, c1.holds.cf,
       fun o v m => c1.holds.frame o v (List.mem_filter.mp m).1, c1.holds.frameW, c1.holds.frameB,
       (fun fr m => c1.holds.frameRuns fr (List.mem_filter.mp m).1), c1.holds.facts,
       c1.holds.bytes, c1.holds.spec, c1.holds.mem, c1.holds.wrote,
       ⟨fun x ids hlk => c1.holds.words.vec x ids (keptVecOf_mem (frameLookup_mem hlk)).1,
        c1.holds.words.intact, c1.holds.words.wrote, c1.holds.words.spill⟩,
       c1.holds.known, c1.holds.range, c1.holds.vecIntact, c1.holds.muts, c1.holds.mutBytes⟩
    have first_at : AtPlace ctx pl s0 first0 ρ1m ρ1m st :=
      ⟨Agree.refl _ _, c1.holds.entry, c1.holds.data, fun r hr _ => c1.holds.reg r hr, c1.holds.small,
       fun o v m => c1.holds.frame o v (List.mem_filter.mp m).1,
       (fun fr m => c1.holds.frameRuns fr (List.mem_filter.mp m).1),
       (fun _ => c1.holds.wrote), (fun _ => c1.holds.range), hslots, c1.holds.mem,
       fun e m => by rw [← env1]; exact a1 e m,
       fun L mL => lanesShown_sound E pl c1'.holds c1'.wf hnames (shown L mL),
       fun C mC => cellShown_sound E pl c1'.holds c1'.wf hnames (cshown C mC), says, amuts, c1.holds.vecIntact,
       fun r ids hlk j hj => c1.holds.words.vec r ids (keptVecOf_mem (frameLookup_mem hlk)).1 j hj⟩
    refine ⟨hnames, wf_first0, ρ1m, c1.agree, c1.mono, first_at, hpm, ?_⟩
    intro ρ' st' A
    have H0 := general_holds pl wf_first0 H_first0 A
    have ag0 : Agree first0.nvars ρ' (generalRho first0.nvars ctx.nreg pl.genFrameVars s0 st' ρ') := by
      intro k hk
      show ρ' k = generalRho first0.nvars ctx.nreg pl.genFrameVars s0 st' ρ' k
      unfold generalRho
      rw [if_neg (by omega), if_neg (by omega)]
    have w0 := general_wf pl wf_first0
    have envb0 : EnvB g0.nvars (placeEnv ctx pl g0) := placeEnv_bounded pl w0 hnames hfr0
    have env0 := semEnv_placeEnv (ctx := ctx) pl H0.entry H0.reg H0.frame hnames hfr0
    obtain ⟨ga, mga, ρa, ca⟩ := supposeMany_sound E _ pl.facts e2 (List.mem_singleton_self g0) H0 w0 envb0 (placeEnv_valid pl g0)
      (fun e m => by rw [env0]; exact A.facts e m)
    obtain ⟨g0m, mg0m, hga_muts⟩ := supposeMany_muts pl.facts e2 mga
    have hga_muts' : ga.muts = [] := by rw [hga_muts, List.mem_singleton.mp mg0m]; rfl
    obtain ⟨gm, _, _, hfin, mgm⟩ := mapV_all hmap ga mga
    obtain ⟨ρm, cm, hMm⟩ := finishGeneralBranch_sound E pl hnames hcells_pv hfin ca.holds ca.wf hga_muts' ca.mono envb0
      (by rw [← semEnv_agree envb0 ca.agree]; exact env0) A.lanes A.cells A.wrote A.muts
    have clm := ca.then cm
    obtain ⟨g1, d', _, _, _, _, he3, he4, mg1d⟩ := evalGeneralDecreases_all hegd gm mgm
    obtain ⟨ρb, cb, sem, bd⟩ := seval_sound E _ pl.decreases he3 clm.holds clm.wf (envb0.mono clm.mono) (placeEnv_valid pl g0)
    have env2 : semEnv ctx s0 ρb (placeEnv ctx pl g0) = placeVals ctx pl s0 st' := by
      rw [← semEnv_agree envb0 (clm.then cb).agree]; exact env0
    rw [env2] at sem
    have le0 : first0.nvars ≤ g0.nvars := by show first0.nvars ≤ first0.nvars + ctx.nreg + pl.genFrameVars.length; omega
    exact ⟨g1, d', mg1d, cb.wf, Nat.le_trans le0 (clm.then cb).mono, bd, ρb, cb.holds,
      (fun hPm => by rw [seval_muts he3]; exact (hMm hPm).agree cm.wf.muts cb.agree),
      Agree.trans le0 ag0 (clm.then cb).agree, entail_sound he4 ρb cb.holds.facts, sem⟩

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
      (MutsMarksOk ctx a0 ρa s.muts sta.marks.mem → PlaceMutMarksOk ctx pl a0 sta.marks.mem) ∧
      (MutsMarksOk ctx b0 ρb s.muts stb.marks.mem → PlaceMutMarksOk ctx pl b0 stb.marks.mem) ∧
      ∀ ρax ρbx stax stbx,
        AtPlace ctx pl a0 first ρa1 ρax stax → AtPlace ctx pl b0 first ρb1 ρbx stbx →
        (∀ x, ok x = true → (placeVals ctx pl a0 stax).lookup x = (placeVals ctx pl b0 stbx).lookup x) →
        ∃ g d, (g, d) ∈ gds ∧ WF ctx g ∧ first.nvars ≤ g.nvars ∧ bounded g.nvars d ∧
          (∃ ρa'', Holds ctx a0 ρa'' g stax ∧
            (PlaceMutMarksOk ctx pl a0 stax.marks.mem → MutsMarksOk ctx a0 ρa'' g.muts stax.marks.mem) ∧
            Agree first.nvars ρax ρa'' ∧ 0 ≤ ev ρa'' d ∧
            Value ctx.defs (placeVals ctx pl a0 stax) pl.decreases (.int (ev ρa'' d))) ∧
          (∃ ρb'', Holds ctx b0 ρb'' g stbx ∧
            (PlaceMutMarksOk ctx pl b0 stbx.marks.mem → MutsMarksOk ctx b0 ρb'' g.muts stbx.marks.mem) ∧
            Agree first.nvars ρbx ρb'' ∧ 0 ≤ ev ρb'' d ∧
            Value ctx.defs (placeVals ctx pl b0 stbx) pl.decreases (.int (ev ρb'' d))) := by
  unfold generalize at h
  split at h
  next => exact (refuse_ok h).elim
  next hguard =>
    have hnames : ∀ nr ∈ pl.names, nr.2 < ctx.nreg := by
      intro ⟨n, r⟩ m
      by_cases c : r < ctx.nreg
      · exact c
      · exfalso; apply hguard
        simp only [Bool.or_eq_true]; left; left; right
        exact List.any_eq_true.mpr ⟨(n, r), m, by simp only [decide_eq_true_eq]; omega⟩
    have hfr_init : frameVarsPresent pl.frameVars s = true := by
      by_cases c : frameVarsPresent pl.frameVars s = true
      · exact c
      · exfalso; apply hguard
        have hfalse : frameVarsPresent pl.frameVars s = false := by cases hx : frameVarsPresent pl.frameVars s <;> simp_all
        simp [hfalse]
    have hslotsa : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt a0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
      intro n o hm
      have hsome := List.all_eq_true.mp hfr_init (n, o) hm
      cases hl : s.frame.lookup o with
      | none => simp [hl] at hsome
      | some v => exact ⟨(Ha.frame o v (frameLookup_mem hl)).1, (Ha.frame o v (frameLookup_mem hl)).2.1⟩
    have hslotsb : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt b0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
      intro n o hm
      have hsome := List.all_eq_true.mp hfr_init (n, o) hm
      cases hl : s.frame.lookup o with
      | none => simp [hl] at hsome
      | some v => exact ⟨(Hb.frame o v (frameLookup_mem hl)).1, (Hb.frame o v (frameLookup_mem hl)).2.1⟩
    have hcells_pv : pl.cells ≠ [] → ∀ s0, ctx.contract.preVals ctx.defs s0 := by
      intro hne s0 x r l ch el mva
      exfalso; apply hguard
      simp only [Bool.or_eq_true, Bool.and_eq_true]; right
      exact ⟨by cases h : pl.cells with | nil => exact (hne h).elim | cons _ _ => rfl,
             by cases h : ctx.contract.valArrays with | nil => rw [h] at mva; cases mva | cons _ _ => rfl⟩
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    split at h
    next => exact (refuse_ok h).elim
    next hshown =>
    have shown : ∀ L ∈ pl.lanes, lanesShown ctx pl s1 L = true := by
      intro L mL; exact List.all_eq_true.mp (by simpa using hshown) L mL
    split at h
    next => exact (refuse_ok h).elim
    next hcells =>
    have cshown : ∀ C ∈ pl.cells, cellShown ctx pl s1 C = true := by
      intro C mC; exact List.all_eq_true.mp (by simpa using hcells) C mC
    obtain ⟨⟨got, s1b⟩, rb, eb, h⟩ := V.bind_ok h
    obtain ⟨s1m, rm, em, h⟩ := V.bind_ok h
    dsimp only at h
    split at h
    next => exact (refuse_ok h).elim
    next =>
    let keptVec := keptVecOf pl.keepVec s1m.tab.arr.size s1m.vec
    let first0 : Sym := { s1m with frame := s1m.frame.filter fun c => !pl.isDroppedFrame c.1,
                                   frameRuns := s1m.frameRuns.filter fun fr => !pl.isDroppedFrameRun fr,
                                   vec := keptVec }
    obtain ⟨⟨g0', gs⟩, _, hbg, h⟩ := V.bind_ok h
    obtain ⟨gds', _, hegd, hpure⟩ := V.bind_ok h
    have hp0 := V.pure_ok hpure
    injection hp0 with hp0 _; injection hp0 with hgds hfeq
    subst hgds hfeq
    unfold buildGeneralPlace at hbg
    let g0 := first0.general ctx.nreg pl
    split at hbg
    next => exact (refuse_ok hbg).elim
    next hfr0 =>
    have hfr0 : frameVarsPresent pl.frameVars g0 = true := by simpa using hfr0
    split at hbg
    next => exact (refuse_ok hbg).elim
    next =>
    obtain ⟨gs1, _, e2, hbg⟩ := V.bind_ok hbg
    obtain ⟨gs2, _, hmap, hbg⟩ := V.bind_ok hbg
    have hp := V.pure_ok hbg
    injection hp with hpair _; injection hpair with hg0eq hgseq
    subst hg0eq hgseq
    have envb : EnvB s.nvars (placeEnv ctx pl s) := placeEnv_bounded pl wf hnames hfr_init
    have env0_a := semEnv_placeEnv (ctx := ctx) pl Ha.entry Ha.reg Ha.frame hnames hfr_init
    have env0_b := semEnv_placeEnv (ctx := ctx) pl Hb.entry Hb.reg Hb.frame hnames hfr_init
    obtain ⟨ρa1', ca1', aa1⟩ := establish_all Ea _ pl.facts e1 Ha wf envb (placeEnv_valid pl s)
    obtain ⟨ρb1', cb1', ab1⟩ := establish_all Eb _ pl.facts e1 Hb wf envb (placeEnv_valid pl s)
    obtain ⟨_, ca1b, saysa⟩ := rangeShown_sound Ea pl hnames eb ca1'.holds ca1'.wf
    obtain ⟨_, cb1b, saysb⟩ := rangeShown_sound Eb pl hnames eb cb1'.holds cb1'.wf
    have ca10 := ca1'.then ca1b
    have cb10 := cb1'.then cb1b
    obtain ⟨ρa1, ca1m, _, amutsa, hpma0⟩ := mutShown_sound Ea "place" pl em ca10.holds ca10.wf
      (envb.mono ca10.mono) (placeEnv_valid pl s)
      (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans ca10.mono ca10.agree ag)]; exact env0_a)
    obtain ⟨ρb1, cb1m, _, amutsb, hpmb0⟩ := mutShown_sound Eb "place" pl em cb10.holds cb10.wf
      (envb.mono cb10.mono) (placeEnv_valid pl s)
      (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans cb10.mono cb10.agree ag)]; exact env0_b)
    have ca1 := ca10.then ca1m
    have cb1 := cb10.then cb1m
    have hmut_s1b : s1b.muts = s.muts := (rangeShown_muts eb).trans (establish_all_muts pl.facts e1)
    have hpma : MutsMarksOk ctx a0 ρa s.muts sta.marks.mem → PlaceMutMarksOk ctx pl a0 sta.marks.mem := fun Mm =>
      hpma0 (by rw [hmut_s1b]; exact Mm.agree wf.muts ca10.agree)
    have hpmb : MutsMarksOk ctx b0 ρb s.muts stb.marks.mem → PlaceMutMarksOk ctx pl b0 stb.marks.mem := fun Mm =>
      hpmb0 (by rw [hmut_s1b]; exact Mm.agree wf.muts cb10.agree)
    have env1a : semEnv ctx a0 ρa1' (placeEnv ctx pl s) = placeVals ctx pl a0 sta := by
      rw [← semEnv_agree envb ca1'.agree]; exact env0_a
    have env1b : semEnv ctx b0 ρb1' (placeEnv ctx pl s) = placeVals ctx pl b0 stb := by
      rw [← semEnv_agree envb cb1'.agree]; exact env0_b
    have wf_first0 : WF ctx first0 :=
      ⟨ca1.wf.base, ca1.wf.reg, ca1.wf.zf, ca1.wf.cf, fun o v m => ca1.wf.frame o v (List.mem_filter.mp m).1,
       ca1.wf.frameW, ca1.wf.frameB, (fun fr m => ca1.wf.frameRuns fr (List.mem_filter.mp m).1), ca1.wf.facts, ca1.wf.bytes, ca1.wf.spec, ca1.wf.wrote,
       ⟨ca1.wf.words.table, ca1.wf.words.atoms,
        fun x ids hlk => by
          have ⟨_, hlen, hlt⟩ := keptVecOf_mem (frameLookup_mem hlk)
          exact ⟨hlen, fun i hi => by simpa [Sym.terms, Tab.list] using hlt i hi⟩,
        ca1.wf.words.rotrs, ca1.wf.words.wrote, ca1.wf.words.spill⟩,
       ca1.wf.known, ca1.wf.range, ca1.wf.muts, ca1.wf.mutBytes, ca1.wf.noMutWrote, ca1.wf.noMutWroteW, ca1.wf.noMutRange⟩
    have Ha_first0 : Holds ctx a0 ρa1 first0 sta :=
      ⟨ca1.holds.entry, ca1.holds.data, ca1.holds.reg, ca1.holds.small, ca1.holds.zf, ca1.holds.cf,
       fun o v m => ca1.holds.frame o v (List.mem_filter.mp m).1, ca1.holds.frameW, ca1.holds.frameB,
       (fun fr m => ca1.holds.frameRuns fr (List.mem_filter.mp m).1), ca1.holds.facts,
       ca1.holds.bytes, ca1.holds.spec, ca1.holds.mem, ca1.holds.wrote,
       ⟨fun x ids hlk => ca1.holds.words.vec x ids (keptVecOf_mem (frameLookup_mem hlk)).1,
        ca1.holds.words.intact, ca1.holds.words.wrote, ca1.holds.words.spill⟩,
       ca1.holds.known, ca1.holds.range, ca1.holds.vecIntact, ca1.holds.muts, ca1.holds.mutBytes⟩
    have Hb_first0 : Holds ctx b0 ρb1 first0 stb :=
      ⟨cb1.holds.entry, cb1.holds.data, cb1.holds.reg, cb1.holds.small, cb1.holds.zf, cb1.holds.cf,
       fun o v m => cb1.holds.frame o v (List.mem_filter.mp m).1, cb1.holds.frameW, cb1.holds.frameB,
       (fun fr m => cb1.holds.frameRuns fr (List.mem_filter.mp m).1), cb1.holds.facts,
       cb1.holds.bytes, cb1.holds.spec, cb1.holds.mem, cb1.holds.wrote,
       ⟨fun x ids hlk => cb1.holds.words.vec x ids (keptVecOf_mem (frameLookup_mem hlk)).1,
        cb1.holds.words.intact, cb1.holds.words.wrote, cb1.holds.words.spill⟩,
       cb1.holds.known, cb1.holds.range, cb1.holds.vecIntact, cb1.holds.muts, cb1.holds.mutBytes⟩
    have first_ata : AtPlace ctx pl a0 first0 ρa1 ρa1 sta :=
      ⟨Agree.refl _ _, ca1.holds.entry, ca1.holds.data, fun r hr _ => ca1.holds.reg r hr, ca1.holds.small,
       fun o v m => ca1.holds.frame o v (List.mem_filter.mp m).1,
       (fun fr m => ca1.holds.frameRuns fr (List.mem_filter.mp m).1),
       (fun _ => ca1.holds.wrote), (fun _ => ca1.holds.range), hslotsa, ca1.holds.mem,
       fun e m => by rw [← env1a]; exact aa1 e m,
       fun L mL => lanesShown_sound Ea pl ca1'.holds ca1'.wf hnames (shown L mL),
       fun C mC => cellShown_sound Ea pl ca1'.holds ca1'.wf hnames (cshown C mC), saysa, amutsa, ca1.holds.vecIntact,
       fun r ids hlk j hj => ca1.holds.words.vec r ids (keptVecOf_mem (frameLookup_mem hlk)).1 j hj⟩
    have first_atb : AtPlace ctx pl b0 first0 ρb1 ρb1 stb :=
      ⟨Agree.refl _ _, cb1.holds.entry, cb1.holds.data, fun r hr _ => cb1.holds.reg r hr, cb1.holds.small,
       fun o v m => cb1.holds.frame o v (List.mem_filter.mp m).1,
       (fun fr m => cb1.holds.frameRuns fr (List.mem_filter.mp m).1),
       (fun _ => cb1.holds.wrote), (fun _ => cb1.holds.range), hslotsb, cb1.holds.mem,
       fun e m => by rw [← env1b]; exact ab1 e m,
       fun L mL => lanesShown_sound Eb pl cb1'.holds cb1'.wf hnames (shown L mL),
       fun C mC => cellShown_sound Eb pl cb1'.holds cb1'.wf hnames (cshown C mC), saysb, amutsb, cb1.holds.vecIntact,
       fun r ids hlk j hj => cb1.holds.words.vec r ids (keptVecOf_mem (frameLookup_mem hlk)).1 j hj⟩
    refine ⟨hnames, wf_first0, ρa1, ρb1, ca1.agree, cb1.agree, ca1.mono, first_ata, first_atb, hpma, hpmb, ?_⟩
    intro ρax ρbx stax stbx Aax Abx hag
    have Ha0 := general_holds pl wf_first0 Ha_first0 Aax
    have Hb0 := general_holds pl wf_first0 Hb_first0 Abx
    have aga0 : Agree first0.nvars ρax (generalRho first0.nvars ctx.nreg pl.genFrameVars a0 stax ρax) := by
      intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
    have agb0 : Agree first0.nvars ρbx (generalRho first0.nvars ctx.nreg pl.genFrameVars b0 stbx ρbx) := by
      intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
    have w0 := general_wf pl wf_first0
    have envb0 : EnvB g0.nvars (placeEnv ctx pl g0) := placeEnv_bounded pl w0 hnames hfr0
    have enva0 := semEnv_placeEnv (ctx := ctx) pl Ha0.entry Ha0.reg Ha0.frame hnames hfr0
    have envb0' := semEnv_placeEnv (ctx := ctx) pl Hb0.entry Hb0.reg Hb0.frame hnames hfr0
    obtain ⟨ga, mga, ⟨ρaa, caa⟩, ⟨ρab, cab⟩⟩ := supposeMany_two_sound Ea Eb _ ok pl.facts e2
      (List.mem_singleton_self g0) Ha0 Hb0 w0 envb0 (placeEnv_valid pl g0) (placeEnv_valid pl g0)
      (fun e m => by rw [enva0]; exact Aax.facts e m)
      (fun e m => by rw [envb0']; exact Abx.facts e m)
      hclean
      (fun x hx => by rw [enva0, envb0']; exact hag x hx)
    obtain ⟨g0m, mg0m, hga_muts⟩ := supposeMany_muts pl.facts e2 mga
    have hga_muts' : ga.muts = [] := by rw [hga_muts, List.mem_singleton.mp mg0m]; rfl
    obtain ⟨gm, _, _, hfin, mgm⟩ := mapV_all hmap ga mga
    obtain ⟨ρam, cam, hMma⟩ := finishGeneralBranch_sound Ea pl hnames (fun hne => hcells_pv hne a0) hfin caa.holds caa.wf hga_muts' caa.mono envb0
      (by rw [← semEnv_agree envb0 caa.agree]; exact enva0) Aax.lanes Aax.cells Aax.wrote Aax.muts
    obtain ⟨ρbm, cbm, hMmb⟩ := finishGeneralBranch_sound Eb pl hnames (fun hne => hcells_pv hne b0) hfin cab.holds cab.wf hga_muts' cab.mono envb0
      (by rw [← semEnv_agree envb0 cab.agree]; exact envb0') Abx.lanes Abx.cells Abx.wrote Abx.muts
    have clma := caa.then cam
    have clmb := cab.then cbm
    obtain ⟨g1, d', _, _, _, _, he3, he4, mg1d⟩ := evalGeneralDecreases_all hegd gm mgm
    obtain ⟨ρa'', cba, sema, bd⟩ := seval_sound Ea _ pl.decreases he3 clma.holds clma.wf (envb0.mono clma.mono) (placeEnv_valid pl g0)
    obtain ⟨ρb'', cbb, semb, _⟩ := seval_sound Eb _ pl.decreases he3 clmb.holds clmb.wf (envb0.mono clmb.mono) (placeEnv_valid pl g0)
    have enva2 : semEnv ctx a0 ρa'' (placeEnv ctx pl g0) = placeVals ctx pl a0 stax := by
      rw [← semEnv_agree envb0 (clma.then cba).agree]; exact enva0
    have envb2 : semEnv ctx b0 ρb'' (placeEnv ctx pl g0) = placeVals ctx pl b0 stbx := by
      rw [← semEnv_agree envb0 (clmb.then cbb).agree]; exact envb0'
    rw [enva2] at sema; rw [envb2] at semb
    have le0 : first0.nvars ≤ g0.nvars := by show first0.nvars ≤ first0.nvars + ctx.nreg + pl.genFrameVars.length; omega
    exact ⟨g1, d', mg1d, cba.wf, Nat.le_trans le0 (clma.then cba).mono, bd,
      ⟨ρa'', cba.holds, (fun hPm => by rw [seval_muts he3]; exact (hMma hPm).agree cam.wf.muts cba.agree),
       Agree.trans le0 aga0 (clma.then cba).agree, entail_sound he4 ρa'' cba.holds.facts, sema⟩,
      ⟨ρb'', cbb.holds, (fun hPm => by rw [seval_muts he3]; exact (hMmb hPm).agree cbm.wf.muts cbb.agree),
       Agree.trans le0 agb0 (clmb.then cbb).agree, entail_sound he4 ρb'' cbb.holds.facts, semb⟩⟩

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

private theorem rangeMatches_holds {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) {firstR : Option RangeF}
    (hm : rangeMatches s.facts firstR s.range = true) {rg : RangeF} (hrg : firstR = some rg) :
    RangeHolds ctx s0 ρ rg st.mem := by
  subst hrg
  cases hsr : s.range with
  | none => simp [rangeMatches, hsr] at hm
  | some r2 =>
    simp only [rangeMatches, hsr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨hw, hf⟩, hargs⟩, hfs⟩, heb⟩, hbounds⟩, hlo⟩ := hm
    have helo : ev ρ rg.lo = ev ρ r2.lo := by
      rcases hlo with heq | hp
      · rw [heq]
      · exact plainEq_sound hp ρ H.facts
    obtain ⟨name, r, n, params, x, b, hi, h1, h2, heb2, h3, h4, hvalid, h5, h6⟩ := H.range r2 hsr
    exact ⟨name, r, n, params, x, b, hi, hw ▸ h1, hf ▸ hargs ▸ heb ▸ h2, heb ▸ heb2, heb ▸ h3, helo ▸ h4,
      hargs ▸ hvalid, (fun j hj1 hj2 => hargs ▸ heb ▸ h5 j (hfs ▸ helo ▸ hj1) hj2),
      (fun o bd hm hon hfs' hle => heb ▸ h6 o bd (hbounds ▸ hm) (heb ▸ hon) (hfs ▸ hfs') (heb ▸ helo ▸ hle))⟩

private theorem arriveCommon_checks {ctx : Ctx} {kind again vecMsg : String} {pl : Place} {first s s1m : Sym} {items rm : Items}
    (hc : arriveCommon ctx kind again vecMsg pl first s items = .ok (s1m, rm)) :
    (∀ r, pl.keep.contains r = true → s.reg r = first.reg r) ∧
    (∀ o v, (o, v) ∈ first.frame → (o, v) ∈ s.frame) ∧
    (∀ fr ∈ first.frameRuns, fr ∈ s.frameRuns) ∧
    (pl.wrote = none → wroteMatches s.facts first.wrote s.wrote = true) ∧
    (pl.wrote = none → rangeMatches s.facts first.range s.range = true) ∧
    frameVarsPresent pl.frameVars s = true ∧
    (∀ r ∈ first.vecIntact, r ∈ s.vecIntact) ∧
    (first.vec.all fun kv => s.vec.lookup kv.1 == some kv.2) = true ∧
    (first.vec.isEmpty = false → tabExtCheck first.tab s.tab = true) ∧
    ∃ (s1 : Sym) (r1 : Items), fold (establish ctx (placeEnv ctx pl s)) s pl.facts items = .ok (s1, r1) ∧
      (∀ L ∈ pl.lanes, lanesShown ctx pl s1 L = true) ∧
      (∀ C ∈ pl.cells, cellShown ctx pl s1 C = true) ∧
      ∃ (got : Option RangeF) (s1b : Sym) (rb : Items),
        rangeShown ctx pl s1 r1 = .ok ((got, s1b), rb) ∧
        mutShown ctx kind pl (placeEnv ctx pl s) s1b rb = .ok (s1m, rm) := by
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
    cases h3 : (first.frame.all fun cell => s.frame.contains cell) with
    | false => simp only [h3, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h4 : (first.frameRuns.all fun fr => s.frameRuns.contains fr) with
    | false => simp only [h4, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    split at hc
    · exact (refuse_ok hc).elim
    next h4w =>
    split at hc
    · exact (refuse_ok hc).elim
    next h4r =>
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
    cases h8 : (!first.vec.isEmpty && !tabExtCheck first.tab s.tab) with
    | true => simp only [h8, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | false =>
    simp only [h8, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨s1, r1, e1, hc⟩ := V.bind_ok hc
    cases h9 : (pl.lanes.all (lanesShown ctx pl s1)) with
    | false => simp only [h9, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h9, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases h10 : (pl.cells.all (cellShown ctx pl s1)) with
    | false => simp only [h10, Bool.not_false, ↓reduceIte] at hc; exact (refuse_ok hc).elim
    | true =>
    simp only [h10, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨⟨got, s1b'⟩, rb', eb, hc⟩ := V.bind_ok hc
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, s1, r1, e1, ?_, ?_, got, s1b', rb', eb, hc⟩
    · intro r hr
      have := List.find?_eq_none.mp hfind r (List.contains_iff_mem.mp hr)
      by_cases c : s.reg r = first.reg r
      · exact c
      · exact absurd (bne_iff_ne.mpr c) this
    · exact fun o v m => List.contains_iff_mem.mp (List.all_eq_true.mp h3 (o, v) m)
    · exact fun fr m => List.contains_iff_mem.mp (List.all_eq_true.mp h4 fr m)
    · intro hwn
      simp only [Place.carriesOutput, hwn] at h4w
      simpa using h4w
    · intro hwn
      simp only [Place.carriesOutput, hwn] at h4r
      simpa using h4r
    · exact fun r m => List.contains_iff_mem.mp (List.all_eq_true.mp h6 r m)
    · intro hne
      cases hx : tabExtCheck first.tab s.tab with
      | true => rfl
      | false => simp [hne, hx] at h8
    · exact fun L mL => List.all_eq_true.mp h9 L mL
    · exact fun C mC => List.all_eq_true.mp h10 C mC

/-- The verifier's work when a path comes again to a place: of the state of the machine there the place
says what it says, and the place's number there is less than `d` was. -/
theorem arrive_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place) (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {first s : Sym} {d : Row} {items : Items} {r : Unit × Items} {ρ : Nat → Int} {st : State}
    (h : arrive ctx pl first d s items = .ok r) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first) (hd : bounded s.nvars d) :
    AtPlace ctx pl s0 first ρ ρ st ∧
    (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem) ∧
    ∃ n : Int, Value ctx.defs (placeVals ctx pl s0 st) pl.decreases (.int n) ∧ n + 1 ≤ ev ρ d := by
  unfold arrive at h
  obtain ⟨s1m, rm, hc, h⟩ := V.bind_ok h
  obtain ⟨hkeep, hfr_mem, hfrun_mem, hw_mem, hrg_mem, hfr_pres, hvi, hveq, htabext, s1, r1, e1, shown, cshown, got, s1b, rb, eb, em⟩ := arriveCommon_checks hc
  have hslots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
    intro n o hm
    have hsome := List.all_eq_true.mp hfr_pres (n, o) hm
    cases hl : s.frame.lookup o with
    | none => simp [hl] at hsome
    | some v => exact ⟨(H.frame o v (frameLookup_mem hl)).1, (H.frame o v (frameLookup_mem hl)).2.1⟩
  have hkv : ∀ r ids, first.vec.lookup r = some ids → ∀ j, j < ids.length →
      st.vec r j = den (inpOf ctx s0) ρ first.terms (ids.getD j 0) := by
    intro r ids hlf j hj
    have hmem := frameLookup_mem hlf
    have hslk : s.vec.lookup r = some ids := beq_iff_eq.mp (List.all_eq_true.mp hveq (r, ids) hmem)
    have hne : first.vec.isEmpty = false := by cases hv : first.vec with | nil => rw [hv] at hmem; cases hmem | cons _ _ => rfl
    have hext : Ext first.terms s.terms := tabExtCheck_sound (htabext hne)
    have hlt := (wff.words.vec r ids hlf).2 _ (List.getElem_mem hj)
    have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
    rw [H.words.vec r ids hslk j hj, heq]
    exact den_ext wff.words.table hext hlt
  obtain ⟨⟨dres, s2⟩, r2, e2, h⟩ := V.bind_ok h
  have envb : EnvB s.nvars (placeEnv ctx pl s) := placeEnv_bounded pl wf hn hfr_pres
  have env0 := semEnv_placeEnv (ctx := ctx) pl H.entry H.reg H.frame hn hfr_pres
  obtain ⟨ρ1, c1', a1⟩ := establish_all E _ pl.facts e1 H wf envb (placeEnv_valid pl s)
  obtain ⟨ρ1b, c1b, says⟩ := rangeShown_sound E pl hn eb c1'.holds c1'.wf
  have c10 := c1'.then c1b
  obtain ⟨ρ1m, c1m, _, amuts, hpm0⟩ := mutShown_sound E "place" pl em c10.holds c10.wf
    (envb.mono c10.mono) (placeEnv_valid pl s)
    (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans c10.mono c10.agree ag)]; exact env0)
  have c1 := c10.then c1m
  have hmut_s1b : s1b.muts = s.muts := (rangeShown_muts eb).trans (establish_all_muts pl.facts e1)
  have hpm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem := fun Mm =>
    hpm0 (by rw [hmut_s1b]; exact Mm.agree wf.muts c10.agree)
  obtain ⟨ρ2, c2, sem, bd⟩ := seval_sound E _ pl.decreases e2 c1.holds c1.wf (envb.mono c1.mono) (placeEnv_valid pl s)
  have env1 : semEnv ctx s0 ρ1 (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    rw [← semEnv_agree envb c1'.agree]; exact env0
  have env2 : semEnv ctx s0 ρ2 (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    rw [← semEnv_agree envb (c1.then c2).agree]; exact env0
  refine ⟨⟨Agree.refl _ _, H.entry, H.data, (fun r hr hk => by rw [← hkeep r hk]; exact H.reg r hr), H.small,
           (fun o v m => H.frame o v (hfr_mem o v m)), (fun fr m => H.frameRuns fr (hfrun_mem fr m)),
           (fun hwn w o x m => wroteMatches_holds H (hw_mem hwn) m),
           (fun hwn rg hrg => rangeMatches_holds H (hrg_mem hwn) hrg), hslots, H.mem, (fun e m => by rw [← env1]; exact a1 e m),
           fun L mL => lanesShown_sound E pl c1'.holds c1'.wf hn (shown L mL),
           fun C mC => cellShown_sound E pl c1'.holds c1'.wf hn (cshown C mC), says, amuts,
           fun r hr => H.vecIntact r (hvi r hr), hkv⟩, hpm, ?_⟩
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
    first.nvars = base.nvars ∧ (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ WF ctx first ∧
    (pl.cells ≠ [] → ∀ s0, ctx.contract.preVals ctx.defs s0) ∧
    first.facts = base.facts ∧ first.bytes = base.bytes ∧ first.spec = base.spec ∧
    Ext base.terms first.terms ∧ first.known = base.known ∧ first.mutBytes = base.mutBytes := by
  unfold joinFirst at hj
  let firstTab := if pl.keepVec.isEmpty then base.tab else tabPrefixBounded base.nvars s.tab
  let keptVec := if pl.keepVec.isEmpty then [] else keptVecOf pl.keepVec firstTab.arr.size s.vec
  let frRuns := s.frameRuns.filter fun r => !pl.isDroppedFrameRun r && frameRunScoped base.nvars r
  let normRow (r : Row) : Row := match constOf s.facts r with | some k => Lin.const k | none => r
  let normRange (rg : RangeF) : RangeF := { rg with lo := normRow rg.lo }
  change (if !(pl.keep.all fun r => decide (r < ctx.nreg) && decide ((s.reg r).coeff.length ≤ base.nvars)) ||
      !(pl.frameKeep.all fun o => (s.frame.filter fun c => !pl.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars)).any fun c => c.1 == o) ||
      !(pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) ||
      !(pl.keepVec.all fun r => keptVec.any fun kv => kv.1 == r) ||
      !pl.keep.contains RSP || pl.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
      !frameVarsPresent pl.frameVars s || (!pl.cells.isEmpty && !ctx.contract.valArrays.isEmpty) then none
    else some { base with
      reg := fun r => if pl.keep.contains r then s.reg r else base.reg r,
      frame := s.frame.filter fun c => !pl.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base.nvars),
      frameRuns := frRuns,
      wrote := if pl.carriesOutput then
        if pl.dropWrote then base.wrote.filter s.wrote.contains
        else (s.wrote.map fun (w, o, x) => (w, normRow o, normRow x)).filter fun e => !mutRun ctx e.1 && wroteScoped base.nvars e
      else [],
      range := if pl.carriesOutput then
        if pl.dropWrote then (if base.range == s.range then base.range else none)
        else match s.range with
          | some rg =>
            let rg' := normRange rg
            if !mutRun ctx rg'.w && rangeScoped base.nvars rg' then some rg' else none
          | none => none
      else none,
      tab := firstTab,
      vec := keptVec,
      vecIntact := base.vecIntact.filter s.vecIntact.contains,
      muts := [],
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
    have hcells_pv : pl.cells ≠ [] → ∀ s0, ctx.contract.preVals ctx.defs s0 := by
      intro hne s0 x r l ch el mva
      exfalso; apply hguard
      have h1 : (!pl.cells.isEmpty) = true := by cases h : pl.cells with | nil => exact (hne h).elim | cons _ _ => rfl
      have h2 : (!ctx.contract.valArrays.isEmpty) = true := by cases h : ctx.contract.valArrays with | nil => rw [h] at mva; cases mva | cons _ _ => rfl
      simp [h1, h2]
    have htabOk : (pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) = true := by
      cases hx : (pl.keepVec.isEmpty || (tabExtCheck base.tab firstTab && tabAllOk base.nvars firstTab)) with
      | true => rfl
      | false => exfalso; apply hguard; simp [hx]
    have htabProps : Ext base.terms firstTab.list ∧ WFT firstTab.list ∧
        (∀ (j : Nat) (r : Row), firstTab.list[j]? = some (Node.atom r) → bounded base.nvars r) ∧
        (∀ (j a k : Nat), firstTab.list[j]? = some (Node.rotr a k) → k ≤ 32) := by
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
    refine ⟨rfl, hnames, ?_, hcells_pv, rfl, rfl, rfl, hext, rfl, rfl⟩
    refine ⟨wfb.base, ?_, wfb.zf, wfb.cf, ?_, fun o i m => Nat.lt_of_lt_of_le (wfb.frameW o i m) hext.le, wfb.frameB,
      (fun fr m => frameRunScoped_bounded (by
        have h1 := (List.mem_filter.mp m).2
        simp only [Bool.and_eq_true] at h1
        exact h1.2)), wfb.facts, wfb.bytes, wfb.spec,
      (fun w o x m => by
        simp only [Place.carriesOutput] at m
        cases hw : pl.wrote with
        | none =>
          simp only [hw, Option.isNone_none, ↓reduceIte] at m
          split at m
          · exact wfb.wrote w o x (List.mem_filter.mp m).1
          · have h1 := (List.mem_filter.mp m).2
            simp only [Bool.and_eq_true, wroteScoped, decide_eq_true_eq] at h1
            exact h1.2
        | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at m; nomatch m),
      ⟨hwft, hatoms, ?_, hrotrs,
       fun w j i m => Nat.lt_of_lt_of_le (wfb.words.wrote w j i m) hext.le,
       fun off ids m => ⟨(wfb.words.spill off ids m).1, (wfb.words.spill off ids m).2.1,
         fun i hi => Nat.lt_of_lt_of_le ((wfb.words.spill off ids m).2.2 i hi) hext.le⟩⟩,
      fun k m => Known.wf_mono (Nat.le_refl _) hext.le (wfb.known k m),
      (fun rg h => by
        dsimp only at h
        split at h
        · split at h
          · split at h
            · exact wfb.range rg h
            · cases h
          · cases hsr : s.range with
            | none => simp [hsr] at h
            | some rg' =>
              simp only [hsr] at h
              split at h
              · next hsc =>
                injection h with h; subst h
                simp only [Bool.and_eq_true, rangeScoped, decide_eq_true_eq] at hsc
                exact ⟨hsc.2.1, fun v mv => svalScoped_bounded v (List.all_eq_true.mp hsc.2.2 v mv)⟩
              · cases h
        · cases h),
      (fun _ _ _ m => nomatch m), wfb.mutBytes,
      (fun w o x m => by
        simp only [Place.carriesOutput] at m
        cases hw : pl.wrote with
        | none =>
          simp only [hw, Option.isNone_none, ↓reduceIte] at m
          split at m
          · exact wfb.noMutWrote w o x (List.mem_filter.mp m).1
          · have h1 := (List.mem_filter.mp m).2
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
            exact h1.1
        | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at m; nomatch m),
      wfb.noMutWroteW,
      fun rg h => by
        dsimp only at h
        split at h
        · split at h
          · split at h
            · exact wfb.noMutRange rg h
            · cases h
          · cases hsr : s.range with
            | none => simp [hsr] at h
            | some rg' =>
              simp only [hsr] at h
              split at h
              · next hsc =>
                injection h with h; subst h
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsc
                exact hsc.1
              · cases h
        · cases h⟩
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

theorem general_holds_join {ctx : Ctx} {s0 : State} (pl : Place) {base first : Sym}
    (wfb : WF ctx base) (wff : WF ctx first)
    (hnv : first.nvars = base.nvars) (hfa : first.facts = base.facts) (hby : first.bytes = base.bytes)
    (hsp : first.spec = base.spec) (htab : Ext base.terms first.terms) (hkn : first.known = base.known)
    (hinb : first.mutBytes = base.mutBytes)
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
  have hbase := wff.base
  have hentry : ∀ r, r < ctx.nreg → ρG r = s0.reg r := by
    intro r hr
    show generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ r = s0.reg r
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
    exact A.entry r hr
  have hdata : ρG (dataVar ctx) = ctx.own s0 := by
    show generalRho first.nvars ctx.nreg pl.genFrameVars s0 st ρ ctx.nreg = ctx.own s0
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
    exact A.data.1
  have agb : Agree base.nvars ρb ρG := by
    rw [← hnv]; exact Agree.trans (Nat.le_refl _) A.outer ag
  have Hg := Hb.agree wfb agb
  refine ⟨hentry, ⟨hdata, A.data.2⟩, ?_, A.small, trivial, trivial, ?_, (fun _ _ m => nomatch m), (fun _ _ m => nomatch m),
    (fun fr m => FrameRun.holds_agree (wff.frameRuns fr m) ag (A.frameRuns fr m)), ?_,
    (by simp only [Sym.general, hby]; exact Hg.bytes), (by simp only [Sym.general, hsp]; exact Hg.spec),
    A.mem,
    (fun w o x m => by
      simp only [Sym.general, Place.carriesOutput] at m
      cases hw : pl.wrote with
      | none =>
        simp only [hw, Option.isNone_none, ↓reduceIte] at m
        obtain ⟨name, r, n, h1, h2, h3, h4⟩ := A.prevWrote hw w o x m
        rw [ev_agree (wff.wrote w o x m).1 ag] at h2 h3 h4
        rw [ev_agree (wff.wrote w o x m).2 ag] at h4
        exact ⟨name, r, n, h1, h2, h3, h4⟩
      | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at m; nomatch m),
    ⟨(fun x ids h j hj => by
        have hlt := (wff.words.vec x ids h).2 _ (List.getElem_mem hj)
        have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
        rw [A.keptVec x ids h j hj, heq]
        exact (den_agree wff.words.table (fun k r hk => (ev_agree (wff.words.atoms k r hk) ag).symm) hlt).symm),
     (fun w m => by simp [Sym.general] at m),
     (fun w j i m => by simp [Sym.general] at m), fun _ _ h => nomatch h⟩,
    (fun k mk => by
      simp only [Sym.general, Sym.terms, hkn] at mk ⊢
      exact Known.holds_mono (wfb.known k mk) agb wfb.words.table wfb.words.atoms htab (Hb.known k mk)),
    (fun rg h => by
      simp only [Sym.general, Place.carriesOutput] at h
      cases hw : pl.wrote with
      | none =>
        simp only [hw, Option.isNone_none, ↓reduceIte] at h
        exact RangeHolds.agree (wff.range rg h).1 (wff.range rg h).2 ag (A.prevRange hw rg h)
      | some _ => simp only [hw, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h; cases h),
    A.vecIntact,
    (fun _ _ _ m => by simp [Sym.general] at m),
    (by simp only [Sym.general, hinb]; exact Hg.mutBytes)⟩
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
    · have hm := (List.mem_filter.mp m).1
      obtain ⟨h1, h2, h3⟩ := A.frame o v hm
      exact ⟨h1, h2, by rw [← ev_agree (wff.frame o v hm) ag]; exact h3⟩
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
    · rw [hfa] at m; exact Hg.facts f m

theorem generalizeJoin_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    {base s first : Sym} {gs : List Sym} {items rest : Items} {ρb : Nat → Int} {stb : State}
    (hj : joinFirst ctx base s pl = some first)
    (h : generalizeJoin ctx pl first items = .ok (gs, rest))
    (Hb : Holds ctx s0 ρb base stb) (wfb : WF ctx base) :
    (∀ nr ∈ pl.names, nr.2 < ctx.nreg) ∧ first.nvars = base.nvars ∧ WF ctx first ∧
    ∀ ρ' st', AtPlace ctx pl s0 first ρb ρ' st' →
      ∃ g ∈ gs, ∃ ρ'', Holds ctx s0 ρ'' g st' ∧
        (PlaceMutMarksOk ctx pl s0 st'.marks.mem → MutsMarksOk ctx s0 ρ'' g.muts st'.marks.mem) ∧
        WF ctx g ∧ base.nvars ≤ g.nvars ∧ Agree base.nvars ρ' ρ'' := by
  obtain ⟨hnv, hnames, wff, hcells_pv, hfa, hby, hsp, htab, hkn, hinb⟩ := joinFirst_props hj wfb
  unfold generalizeJoin at h
  obtain ⟨⟨g0', gs'⟩, _, hbg, hpure⟩ := V.bind_ok h
  have hp1 := V.pure_ok hpure
  injection hp1 with hgeq _
  subst hgeq
  unfold buildGeneralPlace at hbg
  let g0 := first.general ctx.nreg pl
  split at hbg
  next => exact (refuse_ok hbg).elim
  next hfr0 =>
  have hfr0 : frameVarsPresent pl.frameVars g0 = true := by simpa using hfr0
  split at hbg
  next => exact (refuse_ok hbg).elim
  next =>
  obtain ⟨gs1, _, e2, hbg⟩ := V.bind_ok hbg
  obtain ⟨gs2, _, hmap, hbg⟩ := V.bind_ok hbg
  have hp2 := V.pure_ok hbg
  injection hp2 with hpair _
  injection hpair with _ hgseq
  subst hgseq
  refine ⟨hnames, hnv, wff, ?_⟩
  intro ρ' st' A
  have H0 := general_holds_join pl wfb wff hnv hfa hby hsp htab hkn hinb Hb A
  have ag0 : Agree first.nvars ρ' (generalRho first.nvars ctx.nreg pl.genFrameVars s0 st' ρ') := by
    intro k hk
    show ρ' k = generalRho first.nvars ctx.nreg pl.genFrameVars s0 st' ρ' k
    unfold generalRho
    rw [if_neg (by omega), if_neg (by omega)]
  have w0 := general_wf pl wff
  have envb0 : EnvB g0.nvars (placeEnv ctx pl g0) := placeEnv_bounded pl w0 hnames hfr0
  have env0 := semEnv_placeEnv (ctx := ctx) pl H0.entry H0.reg H0.frame hnames hfr0
  obtain ⟨ga, mga, ρa, ca⟩ := supposeMany_sound E _ pl.facts e2 (List.mem_singleton_self g0) H0 w0 envb0 (placeEnv_valid pl g0)
    (fun e m => by rw [env0]; exact A.facts e m)
  obtain ⟨g0m, mg0m, hga_muts⟩ := supposeMany_muts pl.facts e2 mga
  have hga_muts' : ga.muts = [] := by rw [hga_muts, List.mem_singleton.mp mg0m]; rfl
  obtain ⟨gm, _, _, hfin, mgm⟩ := mapV_all hmap ga mga
  obtain ⟨ρm, cm, hMm⟩ := finishGeneralBranch_sound E pl hnames (fun hne => hcells_pv hne s0) hfin ca.holds ca.wf hga_muts' ca.mono envb0
    (by rw [← semEnv_agree envb0 ca.agree]; exact env0) A.lanes A.cells A.wrote A.muts
  have cl := ca.then cm
  have le0 : first.nvars ≤ g0.nvars := by show first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length; omega
  refine ⟨gm, mgm, ρm, cl.holds, hMm, cl.wf, ?_, ?_⟩
  · rw [← hnv]; exact Nat.le_trans le0 cl.mono
  · rw [← hnv]; exact Agree.trans le0 ag0 cl.agree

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
          (PlaceMutMarksOk ctx pl a0 sta'.marks.mem → MutsMarksOk ctx a0 ρa'' g.muts sta'.marks.mem) ∧
          WF ctx g ∧ base.nvars ≤ g.nvars ∧ Agree base.nvars ρa' ρa'') ∧
        (∃ ρb'', Holds ctx b0 ρb'' g stb' ∧
          (PlaceMutMarksOk ctx pl b0 stb'.marks.mem → MutsMarksOk ctx b0 ρb'' g.muts stb'.marks.mem) ∧
          Agree base.nvars ρb' ρb'') := by
  obtain ⟨hnv, hnames, wff, hcells_pv, hfa, hby, hsp, htab, hkn, hinb⟩ := joinFirst_props hj wfb
  unfold generalizeJoin at h
  obtain ⟨⟨g0', gs'⟩, _, hbg, hpure⟩ := V.bind_ok h
  have hp1 := V.pure_ok hpure
  injection hp1 with hgeq _
  subst hgeq
  unfold buildGeneralPlace at hbg
  let g0 := first.general ctx.nreg pl
  split at hbg
  next => exact (refuse_ok hbg).elim
  next hfr0 =>
  have hfr0 : frameVarsPresent pl.frameVars g0 = true := by simpa using hfr0
  split at hbg
  next => exact (refuse_ok hbg).elim
  next =>
  obtain ⟨gs1, _, e2, hbg⟩ := V.bind_ok hbg
  obtain ⟨gs2, _, hmap, hbg⟩ := V.bind_ok hbg
  have hp2 := V.pure_ok hbg
  injection hp2 with hpair _
  injection hpair with _ hgseq
  subst hgseq
  refine ⟨hnames, hnv, wff, ?_⟩
  intro ρa' ρb' sta' stb' Aa Ab hag
  have Ha0 := general_holds_join pl wfb wff hnv hfa hby hsp htab hkn hinb Hba Aa
  have Hb0 := general_holds_join pl wfb wff hnv hfa hby hsp htab hkn hinb Hbb Ab
  have aga0 : Agree first.nvars ρa' (generalRho first.nvars ctx.nreg pl.genFrameVars a0 sta' ρa') := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have agb0 : Agree first.nvars ρb' (generalRho first.nvars ctx.nreg pl.genFrameVars b0 stb' ρb') := by
    intro k hk; unfold generalRho; rw [if_neg (by omega), if_neg (by omega)]
  have w0 := general_wf pl wff
  have envb0 : EnvB g0.nvars (placeEnv ctx pl g0) := placeEnv_bounded pl w0 hnames hfr0
  have enva0 := semEnv_placeEnv (ctx := ctx) pl Ha0.entry Ha0.reg Ha0.frame hnames hfr0
  have envb0' := semEnv_placeEnv (ctx := ctx) pl Hb0.entry Hb0.reg Hb0.frame hnames hfr0
  obtain ⟨ga, mga, ⟨ρaa, caa⟩, ⟨ρab, cab⟩⟩ := supposeMany_two_sound Ea Eb _ ok pl.facts e2
    (List.mem_singleton_self g0) Ha0 Hb0 w0 envb0 (placeEnv_valid pl g0) (placeEnv_valid pl g0)
    (fun e m => by rw [enva0]; exact Aa.facts e m)
    (fun e m => by rw [envb0']; exact Ab.facts e m)
    hclean
    (fun x hx => by rw [enva0, envb0']; exact hag x hx)
  obtain ⟨g0m, mg0m, hga_muts⟩ := supposeMany_muts pl.facts e2 mga
  have hga_muts' : ga.muts = [] := by rw [hga_muts, List.mem_singleton.mp mg0m]; rfl
  obtain ⟨gm, _, _, hfin, mgm⟩ := mapV_all hmap ga mga
  obtain ⟨ρam, cam, hMma⟩ := finishGeneralBranch_sound Ea pl hnames (fun hne => hcells_pv hne a0) hfin caa.holds caa.wf hga_muts' caa.mono envb0
    (by rw [← semEnv_agree envb0 caa.agree]; exact enva0) Aa.lanes Aa.cells Aa.wrote Aa.muts
  obtain ⟨ρbm, cbm, hMmb⟩ := finishGeneralBranch_sound Eb pl hnames (fun hne => hcells_pv hne b0) hfin cab.holds cab.wf hga_muts' cab.mono envb0
    (by rw [← semEnv_agree envb0 cab.agree]; exact envb0') Ab.lanes Ab.cells Ab.wrote Ab.muts
  have cla := caa.then cam
  have clb := cab.then cbm
  have le0 : first.nvars ≤ g0.nvars := by show first.nvars ≤ first.nvars + ctx.nreg + pl.genFrameVars.length; omega
  exact ⟨gm, mgm,
    ⟨ρam, cla.holds, hMma, cla.wf, (by rw [← hnv]; exact Nat.le_trans le0 cla.mono), (by rw [← hnv]; exact Agree.trans le0 aga0 cla.agree)⟩,
    ⟨ρbm, clb.holds, hMmb, (by rw [← hnv]; exact Agree.trans le0 agb0 clb.agree)⟩⟩

theorem arriveJoin_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (pl : Place)
    (hn : ∀ nr ∈ pl.names, nr.2 < ctx.nreg)
    {first s : Sym} {items : Items} {r : Unit × Items} {ρb ρ : Nat → Int} {st : State}
    (h : arriveJoin ctx pl first s items = .ok r) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wff : WF ctx first)
    (ha : Agree first.nvars ρb ρ) :
    AtPlace ctx pl s0 first ρb ρ st ∧
    (MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem) := by
  unfold arriveJoin at h
  obtain ⟨s1m, rm, hc, _⟩ := V.bind_ok h
  obtain ⟨hkeep, hfr_mem, hfrun_mem, hw_mem, hrg_mem, hfr_pres, hvi, hveq, htabext, s1, r1, e1, shown, cshown, got, s1b, rb, eb, em⟩ := arriveCommon_checks hc
  have hslots : ∀ n o, (n, o) ∈ pl.frameVars → -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 := by
    intro n o hm
    have hsome := List.all_eq_true.mp hfr_pres (n, o) hm
    cases hl : s.frame.lookup o with
    | none => simp [hl] at hsome
    | some v => exact ⟨(H.frame o v (frameLookup_mem hl)).1, (H.frame o v (frameLookup_mem hl)).2.1⟩
  have hkv : ∀ r ids, first.vec.lookup r = some ids → ∀ j, j < ids.length →
      st.vec r j = den (inpOf ctx s0) ρ first.terms (ids.getD j 0) := by
    intro r ids hlf j hj
    have hmem := frameLookup_mem hlf
    have hslk : s.vec.lookup r = some ids := beq_iff_eq.mp (List.all_eq_true.mp hveq (r, ids) hmem)
    have hne : first.vec.isEmpty = false := by cases hv : first.vec with | nil => rw [hv] at hmem; cases hmem | cons _ _ => rfl
    have hext : Ext first.terms s.terms := tabExtCheck_sound (htabext hne)
    have hlt := (wff.words.vec r ids hlf).2 _ (List.getElem_mem hj)
    have heq : ids.getD j 0 = ids[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
    rw [H.words.vec r ids hslk j hj, heq]
    exact den_ext wff.words.table hext hlt
  have envb : EnvB s.nvars (placeEnv ctx pl s) := placeEnv_bounded pl wf hn hfr_pres
  have env0 := semEnv_placeEnv (ctx := ctx) pl H.entry H.reg H.frame hn hfr_pres
  obtain ⟨ρ1, c1', a1⟩ := establish_all E _ pl.facts e1 H wf envb (placeEnv_valid pl s)
  obtain ⟨_, c1b, says⟩ := rangeShown_sound E pl hn eb c1'.holds c1'.wf
  have c10 := c1'.then c1b
  obtain ⟨_, _, _, amuts, hpm0⟩ := mutShown_sound E "join place" pl em c10.holds c10.wf
    (envb.mono c10.mono) (placeEnv_valid pl s)
    (fun ρ' ag => by rw [← semEnv_agree envb (Agree.trans c10.mono c10.agree ag)]; exact env0)
  have hmut_s1b : s1b.muts = s.muts := (rangeShown_muts eb).trans (establish_all_muts pl.facts e1)
  have hpm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem → PlaceMutMarksOk ctx pl s0 st.marks.mem := fun Mm =>
    hpm0 (by rw [hmut_s1b]; exact Mm.agree wf.muts c10.agree)
  have env1 : semEnv ctx s0 ρ1 (placeEnv ctx pl s) = placeVals ctx pl s0 st := by
    rw [← semEnv_agree envb c1'.agree]; exact env0
  exact ⟨⟨ha, H.entry, H.data, (fun r hr hk => by rw [← hkeep r hk]; exact H.reg r hr), H.small,
          (fun o v m => H.frame o v (hfr_mem o v m)), (fun fr m => H.frameRuns fr (hfrun_mem fr m)),
          (fun hwn w o x m => wroteMatches_holds H (hw_mem hwn) m),
          (fun hwn rg hrg => rangeMatches_holds H (hrg_mem hwn) hrg), hslots, H.mem, (fun e m => by rw [← env1]; exact a1 e m),
          fun L mL => lanesShown_sound E pl c1'.holds c1'.wf hn (shown L mL),
          fun C mC => cellShown_sound E pl c1'.holds c1'.wf hn (cshown C mC), says, amuts,
          fun r hr => H.vecIntact r (hvi r hr), hkv⟩, hpm⟩

end Ode
