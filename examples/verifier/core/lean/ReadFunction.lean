import ReadParser
/-!
# The contract that both verifiers read in a text

Where `fn_contract` accepts a text, `readFunction` of `proof-core/FnRead.lean` reads a contract in it, and that is the one that the table records.
-/

namespace OdeVerify

open Ode (Contract Def SExpr State Val Value)
open Ode.ExecRead (OExpr OType OSpecFn Defs Scope lower lowerSpecFn defTypes)
open Ode.FnRead (contractOf parseContract readFunction closed expressions)

/-! ## The definitions -/

section
variable {ds : List DefS} {c : List Nat}

theorem fname_own : ∀ k, k < 10 → (fname k == "len") = false ∧ Ode.own.contains (fname k) = false := by decide

/-- What `f3()` is worth, if its definition is found and its value is. -/
theorem call_value {defs : List Def} {k : Nat} (hk : k < 10) {body : SExpr} {v : Val} (found : Ode.findDef defs (fname k) = some ⟨fname k, [], body⟩) (h : Value defs [] body v) (env : List (String × Val)) : Value defs env (.call (fname k) .nil) v := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 1, ?_⟩
  obtain ⟨h1, h2⟩ := fname_own k hk
  simp only [Ode.evalSpec, Ode.evalList, h1, h2, found, Bool.false_eq_true, ite_false]
  exact hf

theorem found_def (tens : ∀ d ∈ ds, d.k < 10) (nd : (ds.map (·.k)).Nodup) {d : DefS} (hd : d ∈ ds) : Ode.findDef (ds.map DefS.made) (fname d.k) = some d.made := by
  induction ds with
  | nil => cases hd
  | cons a ds ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp nd
    unfold Ode.findDef at ih ⊢
    rw [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [show (DefS.made d).name == fname d.k from by simp [DefS.made]]
    · have : ((DefS.made a).name == fname d.k) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        exact n1 (List.mem_map.mpr ⟨d, hd, (fname_inj _ (tens a List.mem_cons_self) _ (tens d (List.mem_cons_of_mem _ hd)) e).symm⟩)
      rw [this]; exact ih (fun d hd => tens d (List.mem_cons_of_mem _ hd)) n2 hd

/-- Each definition is worth what the table says. -/
theorem Defined.worths (D : Defined c ds) : Worth (ds.map DefS.made) (told_def c) (ds.map (·.k)) := by
  have go : ∀ (post pre : List DefS), ds = pre ++ post → Worth (ds.map DefS.made) (told_def c) (pre.map (·.k)) → Worth (ds.map DefS.made) (told_def c) (ds.map (·.k)) := by
    intro post
    induction post with
    | nil => intro pre e W; rw [List.append_nil] at e; rw [e] at W ⊢; exact W
    | cons d post ih =>
      intro pre e W
      refine ih (pre ++ [d]) (by rw [e]; simp) fun k hk env => ?_
      rw [List.map_append, List.mem_append] at hk
      rcases hk with hk | hk
      · exact W k hk env
      · obtain rfl : k = d.k := by simpa using hk
        have hd : d ∈ ds := by rw [e]; simp
        obtain ⟨u1, u2, -⟩ := D.each pre d post e
        exact call_value (D.tens d hd) (found_def D.tens D.distinct hd) (sum_value W u1 u2 []) env
  exact go ds [] rfl fun k hk => by cases hk

/-- Every definition uses only definitions that there are. -/
theorem Defined.uses (D : Defined c ds) {d : DefS} (hd : d ∈ ds) : ∀ k ∈ d.sum.uses, k ∈ ds.map (·.k) := fun k hk => by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hd
  rw [e, List.map_append]; exact List.mem_append_left _ ((D.each pre d post e).1 k hk)
theorem Defined.ten (D : Defined c ds) {k : Nat} (h : k ∈ ds.map (·.k)) : k < 10 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h; exact D.tens d hd

/-- The types of the definitions, as `accord-verify-lean` collects them. -/
def scopeOf (ds : List DefS) : Defs := defTypes (ds.map DefS.parsed)

theorem plainly (ds : List DefS) : Plainly (scopeOf ds) (ds.map (·.k)) := by
  refine ⟨fun k hk => ?_⟩
  unfold scopeOf defTypes
  induction ds with
  | nil => cases hk
  | cons d ds ih =>
    have one : (d.parsed.name, d.parsed.params.map (·.2.value), d.parsed.retTy.value) = (fname d.k, [], if d.nat then .nat else .int 64) := by obtain ⟨k, nat, s⟩ := d; cases nat <;> rfl
    rw [List.map_cons, List.map_cons, one, List.lookup_cons]
    by_cases e : fname k == fname d.k
    · rw [e]; exact ⟨_, by cases d.nat <;> simp, rfl⟩
    · rw [show (fname k == fname d.k) = false by simpa using e]
      refine ih ?_
      rcases List.mem_cons.mp hk with rfl | hk
      · simp at e
      · exact hk

/-- The definitions, translated. -/
theorem defs_lower (D : Defined c ds) : (ds.map DefS.parsed).mapM (lowerSpecFn (scopeOf ds)) = .ok (ds.map DefS.made) := by
  have P := plainly ds
  have each : ∀ d ∈ ds, lowerSpecFn (scopeOf ds) d.parsed = .ok d.made := fun d hd => def_lower P (D.uses hd)
  generalize scopeOf ds = sc at *
  clear D P
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.mapM_cons, each d List.mem_cons_self, ih fun d hd => each d (List.mem_cons_of_mem _ hd)]; rfl

theorem term_closed {names : List String} {s : Sum'} (h : ∀ k ∈ s.uses, fname k ∈ names) : Ode.closedSExpr names s.term = true := by
  have atom : ∀ a : Atom, (∀ k ∈ a.uses, fname k ∈ names) → Ode.closedSExpr names a.term = true := fun a ha => by
    cases a with
    | num v => rfl
    | ref k => simp [Atom.term, Ode.closedSExpr, ha k (by simp [Atom.uses])]
  have go : ∀ (l : List (Bool × Atom)) (x : SExpr), (∀ k ∈ l.flatMap fun a => a.2.uses, fname k ∈ names) → Ode.closedSExpr names x = true → Ode.closedSExpr names (l.foldl (fun e (p, a) => .bin (sign p) e a.term) x) = true := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons a l ih =>
      intro x hl hx
      simp only [List.flatMap_cons, List.mem_append] at hl
      exact ih _ (fun k hk => hl k (.inr hk)) (by simp [Ode.closedSExpr, hx, atom a.2 fun k hk => hl k (.inl hk)])
  exact go _ _ (fun k hk => h k (List.mem_append_right _ hk)) (atom _ fun k hk => h k (List.mem_append_left _ hk))

end

/-! ## The contract -/

section
variable {c : List Nat} {x : ContractS}

def EnsuresS.term : EnsuresS → SExpr
  | .param k => .name (called k)
  | .sum s => s.term

theorem Tells.fine (W : Tells c x) : x.Fine := by
  have ranged : ∀ {y : TypeS} {o : Nat}, TypeAt c o y → Ranged y := fun {y o} h lo hi e => by
    have := h.2; rw [e] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  refine ⟨W.ten, fun d hd => ⟨W.defs.tens d hd, fun k hk => W.defs.ten (W.defs.uses hd k hk), ?_⟩, W.defs.distinct, W.four, fun y hy => ?_, ranged W.result, ?_⟩
  · obtain ⟨pre, post, e⟩ := List.append_of_mem hd
    exact (W.defs.each pre d post e).2.2
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact ranged (W.each k hk)
  · have e := W.ensures; have := W.four
    cases h : x.ensures with
    | param k => rw [h] at e; dsimp only at e ⊢; omega
    | sum s => rw [h] at e; dsimp only at e ⊢; exact ⟨fun k hk => (e.2.2.2.1 k hk).1, e.2.2.2.2⟩

theorem RangeAt.is {o : Nat} {r : Option (Nat × Nat)} (h : RangeAt c o r) : r = none ∧ words.at c (o + 1) = 0 ∨ ∃ lo hi, r = some (lo, hi) ∧ words.at c (o + 1) = 1 ∧ words.at c (o + 2) = lo ∧ words.at c (o + 3) = hi - 1 ∧ lo < hi ∧ hi ≤ 4294967296 := by
  unfold RangeAt at h
  split at h
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨_, _, rfl, h⟩

/-- Which parameter it is, or the number. -/
theorem Tells.result_is (W : Tells c x) : (∃ k, x.ensures = .param k ∧ words.at c 3 = 1 ∧ words.at c 4 = k ∧ k < x.params.length) ∨
    ∃ s, x.ensures = .sum s ∧ words.at c 3 = 0 ∧ s.worth (told_def c) = some (words.at c 4) ∧ words.at c 4 < 4294967296 ∧ ∀ k ∈ s.uses, known_def c k := by
  have e := W.ensures
  cases h : x.ensures with
  | param k => rw [h] at e; exact .inl ⟨k, rfl, e⟩
  | sum s => rw [h] at e; dsimp only at e; exact .inr ⟨s, rfl, e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩

/-- What the table records is a contract that `Keeps` can speak of. -/
theorem Tells.plain (W : Tells c x) : Plain c := by
  have four := W.four
  have count := W.count
  have fits := W.fits
  unfold fn_contract.result_fits fn_contract.in_type at fits
  dsimp only at fits
  refine ⟨by omega, fun k h1 h2 => ⟨W.rest _ (by omega) (by omega), W.rest _ (by omega) (by omega)⟩, fun h => ?_, fun h9 h3 => ?_, fun h9 h3 => ?_, by unfold stack1; rw [W.stack]; omega⟩
  · rcases W.result_is with ⟨k, -, a, b, d⟩ | ⟨s, -, a, -⟩
    · rw [b]; omega
    · exact absurd a h
  · rcases W.result_is with ⟨k, -, a, -⟩ | ⟨s, -, -, -, b, -⟩
    · omega
    · rw [ite_eq_left h3] at fits
      split at fits
      next f => rw [Nat.mod_eq_of_lt (by omega)]; exact f.resolve_left h9
      · exact absurd rfl fits
  · rcases W.result_is with ⟨k, -, a, b, d⟩ | ⟨s, -, a, -⟩
    · rw [ite_eq_right h3, ite_eq_right h9, b, Nat.mod_eq_of_lt (show k < 4 by omega)] at fits
      rw [b, Nat.mod_eq_of_lt (show k < 4 by omega)]
      split at fits
      · exact absurd rfl fits
      split at fits
      next f =>
        rcases (W.each k d).2.is with ⟨-, z⟩ | ⟨lo, hi, -, r1, r2, r3, r4, r5⟩
        · omega
        · rw [r2, r3] at f ⊢; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), r1]; exact ⟨by decide, f.2⟩
      · exact absurd rfl fits
    · exact absurd a h3

/-- The value of a parameter's name. -/
theorem env_called {arm : Bool} {t : List Nat} {e : SExpr} (T : Plain t) {k : Nat} (h : k < words.at t 6) (s : State) :
    ((asContract arm t e).env s).lookup (called k) = some (.int (s.reg (num arm (param (machine arm) k)))) := by
  have few := T.few
  rw [param_num (by omega)]
  have a : words.at t 6 = 1 ∨ words.at t 6 = 2 ∨ words.at t 6 = 3 ∨ words.at t 6 = 4 := by omega
  have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  show (Ode.envIn _ s ((List.range (words.at t 6)).map fun k => (called k, .number)) (if arm then Ode.argRegsArm else Ode.argRegsX86)).lookup (called k) = _
  generalize asContract arm t e = c
  cases arm <;> rcases a with a | a | a | a <;> rw [a] at h ⊢ <;> rcases b with rfl | rfl | rfl | rfl <;> first | omega | rfl

/-- The expression says of the result what the table says. -/
theorem Tells.promises (W : Tells c x) (arm : Bool) : Promises arm c x.ensures.term (x.defs.map DefS.made) := by
  intro s
  unfold worth
  rcases W.result_is with ⟨k, e, a, b, d⟩ | ⟨u, e, a, b, d, f⟩
  · rw [e, ite_eq_right (by omega), b, Nat.mod_eq_of_lt (show k < 4 by have := W.four; omega)]
    exact ⟨1, env_called W.plain (by rw [W.count]; exact d) s⟩
  · rw [e, ite_eq_left a, Nat.mod_eq_of_lt (by omega)]
    exact sum_value W.defs.worths (fun k hk => (W.defs.known k (f k hk).1).mp (f k hk).2) b _

/-- What `accord-verify-lean` makes of the parameters, by the table. -/
theorem params_told : ∀ (ys : List TypeS) (k : Nat), (∀ j (h : j < ys.length), TypeAt c (12 + 4 * (k + j)) ys[j]) →
    (namedFrom k ys).map (fun q => (q.name, Ode.Kind.number)) = (List.range' k ys.length).map (fun k => (called k, .number)) ∧
    highs (namedFrom k ys) = ((List.range' k ys.length).filter fun k => words.at c (12 + 4 * k + 1) != 0).map (fun k => (called k, words.at c (12 + 4 * k + 3) % 1099511627776 + 1)) ∧
    lows (namedFrom k ys) = ((List.range' k ys.length).filter fun k => words.at c (12 + 4 * k + 1) != 0 && words.at c (12 + 4 * k + 2) % 1099511627776 != 0).map (fun k => (called k, words.at c (12 + 4 * k + 2) % 1099511627776)) ∧
    ((namedFrom k ys).filter fun q => !q.vartime).map (·.name) = ((List.range' k ys.length).filter fun k => words.at c (12 + 4 * k) == 0).map called
  | [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | y :: ys, k, h => by
    obtain ⟨h1, h2, h3, h4⟩ := params_told ys (k + 1) fun j hj => by
      have := h (j + 1) (by rw [List.length_cons]; omega)
      rw [List.getElem_cons_succ, show k + (j + 1) = k + 1 + j by omega] at this; exact this
    obtain ⟨v, r⟩ := h 0 (by simp)
    rw [Nat.add_zero, List.getElem_cons_zero] at v r
    rw [namedFrom, List.length_cons, List.range'_succ]
    refine ⟨by rw [List.map_cons, List.map_cons, h1], ?_, ?_, ?_⟩
    · unfold highs at h2 ⊢
      rw [List.flatMap_cons, h2, List.filter_cons]
      rcases r.is with ⟨e, z⟩ | ⟨lo, hi, e, r1, r2, r3, r4, r5⟩
      · simp [e, z]
      · rw [e, r1]; simp [r3, Nat.mod_eq_of_lt (show hi - 1 < 1099511627776 by omega), show hi - 1 + 1 = hi by omega]
    · unfold lows at h3 ⊢
      rw [List.flatMap_cons, h3, List.filter_cons]
      rcases r.is with ⟨e, z⟩ | ⟨lo, hi, e, r1, r2, r3, r4, r5⟩
      · simp [e, z]
      · rw [e, r1, r2, Nat.mod_eq_of_lt (show lo < 1099511627776 by omega)]
        by_cases l0 : lo = 0
        · simp [l0]
        · simp [l0, Nat.pos_of_ne_zero l0, r2, Nat.mod_eq_of_lt (show lo < 1099511627776 by omega)]
    · rw [List.filter_cons, List.filter_cons, v]
      cases y.vartime <;> simp [h4]

theorem of_named : ∀ {ys : List TypeS} {k : Nat} {q : ParamS}, q ∈ namedFrom k ys → q.toTypeS ∈ ys
  | [], _, _, h => by cases h
  | y :: ys, k, q, h => by
    rw [namedFrom] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (of_named h)
theorem to_named : ∀ {ys : List TypeS} {k j : Nat} (h : j < ys.length), ⟨ys[j], called (k + j)⟩ ∈ namedFrom k ys
  | y :: ys, k, 0, _ => by rw [namedFrom]; exact List.mem_cons_self
  | y :: ys, k, j + 1, h => by
    rw [List.length_cons] at h
    rw [namedFrom, List.getElem_cons_succ, show k + (j + 1) = k + 1 + j by omega]; exact List.mem_cons_of_mem _ (to_named (by omega))
theorem names_apart : ∀ n, n < 5 → ((List.range' 0 n).map called).Nodup := by decide
theorem names_not_result : ∀ n, n < 5 → ∀ s ∈ (List.range' 0 n).map called, s ≠ "result" := by decide

theorem called_apart : ∀ j, j < 4 → ∀ k, k < 4 → called j = called k → j = k := by decide

/-- A sum depends on nothing that is given, so on nothing that is kept out of the trace. -/
theorem Sum'.clean (s : Sum') (k : Contract) : k.traceClean s.term = true := by
  have atom : ∀ a : Atom, Ode.traceCleanWith k [] a.term = true := fun a => by
    cases a <;> simp [Atom.term, Ode.traceCleanWith]
  have go : ∀ (l : List (Bool × Atom)) (e : SExpr), Ode.traceCleanWith k [] e = true → Ode.traceCleanWith k [] (l.foldl (fun e (p, a) => .bin (sign p) e a.term) e) = true := by
    intro l; induction l with
    | nil => intro e h; exact h
    | cons a l ih =>
      intro e h; refine ih _ ?_
      show Ode.traceCleanWith k [] (.bin (sign a.1) e a.2.term) = true
      unfold Ode.traceCleanWith; split
      · rfl
      · show (Ode.traceCleanWith k [] e && Ode.traceCleanWith k [] a.2.term) = true
        rw [h, atom]; rfl
  exact go s.more _ (atom s.first)

/-- Where the result is `vartime`, the parameter that it is, is too. -/
theorem Tells.clean (W : Tells c x) (arm : Bool) (v : x.ret.vartime = true) : (asContract arm c x.ensures.term).traceClean x.ensures.term = true := by
  have four := W.four
  rcases W.result_is with ⟨k, e, a, b, d⟩ | ⟨s, e, -⟩
  · have fits := W.fits
    unfold fn_contract.result_fits at fits
    dsimp only at fits
    have own : words.at c (12 + 4 * k) ≠ 0 := fun z => by
      have r8 : words.at c 8 = 1 := by have := W.result.1; rwa [v] at this
      rw [ite_eq_right (by omega), b, Nat.mod_eq_of_lt (show k < 4 by omega), ite_eq_left ⟨r8, z⟩] at fits
      exact fits rfl
    have hid : (asContract arm c x.ensures.term).hidden.contains (called k) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      intro h
      obtain ⟨j, hj, same⟩ := List.mem_map.mp h
      obtain ⟨j1, j2⟩ := List.mem_filter.mp hj
      have := List.mem_range.mp j1
      rw [W.count] at this
      obtain rfl := called_apart j (by omega) k (by omega) same
      exact own (by simpa using j2)
    have given : (asContract arm c x.ensures.term).envArg (called k) = true := by
      have a : words.at c 6 = 1 ∨ words.at c 6 = 2 ∨ words.at c 6 = 3 ∨ words.at c 6 = 4 := by have := W.count; omega
      have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      have h := W.count
      show Ode.envArgIn _ (called k) ((List.range (words.at c 6)).map fun k => (called k, .number)) (if arm then Ode.argRegsArm else Ode.argRegsX86) = _
      generalize asContract arm c x.ensures.term = g
      cases arm <;> rcases a with a | a | a | a <;> rw [a] at h ⊢ <;> rcases b with rfl | rfl | rfl | rfl <;> first | omega | rfl
    rw [e] at hid given ⊢
    unfold Ode.Contract.traceClean Ode.traceCleanWith
    split
    · rfl
    · show ([].contains (called k) || (_ && !_)) = true
      rw [show EnsuresS.term (.param k) = .name (called k) from rfl] at hid given ⊢
      simp only [given, hid]; rfl
  · rw [e]; exact s.clean _

/-- The contract that `accord-verify-lean` reads is the one that the table records. -/
theorem Tells.contract (W : Tells c x) (arm : Bool) : contractOf arm (x.defs.map DefS.parsed) x.parsed = .ok (x.defs.map DefS.made, asContract arm c x.ensures.term) := by
  have P := plainly x.defs
  have F := W.fine
  obtain ⟨a1, a2, a3, a4⟩ := params_told (c := c) x.params 0 fun j hj => by rw [Nat.zero_add]; exact W.each j hj
  have names : (namedFrom 0 x.params).map (·.name) = (List.range' 0 x.params.length).map called := by have := congrArg (List.map Prod.fst) a1; rwa [List.map_map, List.map_map] at this
  have hlen : (namedFrom 0 x.params).length = x.params.length := by have := congrArg List.length names; simp at this; exact this
  have told : contractMade arm (namedFrom 0 x.params) ⟨x.ret, "result"⟩ x.stack x.ensures.term = asContract arm c x.ensures.term := by
    unfold asContract contractMade
    have hr : rangeOf x.ret.range = if words.at c 9 = 0 then {} else ⟨words.at c 10, some (words.at c 11 + 1)⟩ := by
      rcases W.result.2.is with ⟨e, z⟩ | ⟨lo, hi, e, r1, r2, r3, r4, r5⟩
      · rw [e, ite_eq_left z]; rfl
      · rw [e, show words.at c 9 = 1 from r1, show words.at c 10 = lo from r2, show words.at c 11 = hi - 1 from r3, ite_eq_right (by decide), show hi - 1 + 1 = hi by omega]; rfl
    rw [List.range_eq_range', W.count, a1, a2, a3, a4]
    dsimp only
    rw [hr, show stack1 c - 1 = x.stack by unfold stack1; rw [W.stack]; rfl]
  rw [← told]
  exact contractOf_is arm (x.defs.map DefS.parsed) (namedFrom 0 x.params) ⟨x.ret, "result"⟩ x.ensures.expr x.stack
    (by rw [names]; exact names_apart _ (by have := W.four; omega))
    (fun q hq => names_not_result x.params.length (by have := W.four; omega) q.name (by rw [← names]; exact List.mem_map.mpr ⟨q, hq, rfl⟩))
    (by have := W.four; omega)
    (fun q hq => F.params _ (of_named hq)) (fun lo hi h => (F.ret lo hi h).2) x.ensures.term (by cases x.ensures with | param => rfl | sum s => exact s.plain) (fun sc hsc => by
      rcases W.result_is with ⟨k, e, -, -, lt⟩ | ⟨s, e, -, -, -, u⟩
      · rw [e]
        have look := hsc _ (to_named (k := 0) lt)
        rw [Nat.zero_add] at look
        change Ode.ExecRead.lower _ sc none (.ident (called k)) = .ok (.name (called k))
        unfold Ode.ExecRead.lower Ode.ExecRead.lowerP; simp [look, Ode.ExecRead.adaptArr]
      · rw [e]; exact sum_lower P (fun k hk => (W.defs.known k (u k hk).1).mp (u k hk).2) none)
    (fun v => by rw [told]; exact W.clean arm v) (by have := W.small; omega) (fun sc => atom_lower (a := .num x.stack) P (fun k h => by cases h) none) (x.defs.map DefS.made) (defs_lower W.defs)

theorem Tells.closes (W : Tells c x) (arm : Bool) : closed (x.defs.map DefS.made) (asContract arm c x.ensures.term) = true := by
  have have_ : ∀ k, k ∈ x.defs.map (·.k) → fname k ∈ (x.defs.map DefS.made).map Def.name := fun k hk => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map.mpr ⟨d.made, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
  unfold closed
  rw [show expressions (asContract arm c x.ensures.term) = [x.ensures.term] from rfl]
  dsimp only
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro e he
    rw [List.mem_singleton.mp he]
    rcases W.result_is with ⟨k, e, -⟩ | ⟨s, e, -, -, -, u⟩
    · rw [e]; rfl
    · rw [e]; exact term_closed fun k hk => have_ k ((W.defs.known k (u k hk).1).mp (u k hk).2)
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact term_closed fun k hk => have_ k (W.defs.uses hd k hk)

end

/-- **Both verifiers read the same contract.** Where `fn_contract` accepts a text, `accord-verify-lean` reads a contract in it, and that is the one that the table records. -/
theorem read_is {b : ByteArray} (arm : Bool) (h : words.at (fn_contract.read_contract words.clear (nums b)) 0 = 0) : ∃ defs e, readFunction arm b = .ok (defs, asContract arm (fn_contract.read_contract words.clear (nums b)) e) ∧
    Plain (fn_contract.read_contract words.clear (nums b)) ∧ stack1 (fn_contract.read_contract words.clear (nums b)) < 1099511627776 ∧ Promises arm (fn_contract.read_contract words.clear (nums b)) e defs := by
  obtain ⟨t, m, x, T, L, W⟩ := told_is h
  refine ⟨x.defs.map DefS.made, x.ensures.term, ?_, W.plain, by unfold stack1; rw [W.stack]; have := W.small; omega, W.promises arm⟩
  unfold readFunction
  rw [T.text]
  show (do let toks ← Ode.ExecRead.tokenize (String.ofList (chars (nums b) 0)); _) = _
  rw [tokenize_is L]
  show (do let (fns, c) ← parseContract x.toks; _) = _
  rw [contract_parse W.fine]
  show (do let (defs, c) ← contractOf arm (x.defs.map DefS.parsed) x.parsed; _) = _
  rw [W.contract arm]
  show (if (!closed (x.defs.map DefS.made) (asContract arm _ x.ensures.term)) = true then _ else _) = _
  rw [W.closes arm]; rfl

end OdeVerify
