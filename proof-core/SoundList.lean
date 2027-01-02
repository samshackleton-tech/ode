import SoundPlace
/-!
# Why the verifier's yes is right, 5b: a list of the specification, and what an `ensures` says
-/
namespace Ode
open Arithmetic

/-! ## An `ensures`, at the return -/

theorem findOutNamed_spec {name : String} : ∀ {l : List (String × Nat × RegionLen)} {k w : Nat} {n : RegionLen}, findOutNamed name l k = some (w, n) →
    ∃ r, k ≤ w ∧ l[w - k]? = some (name, r, n)
  | [], _, _, _, h => by simp [findOutNamed] at h
  | (x, r, n') :: more, k, w, n, h => by
    simp only [findOutNamed] at h
    split at h
    next hx =>
      injection h with h
      injection h with h1 h2
      subst h1 h2
      have : x = name := by simpa using hx
      subst this
      exact ⟨r, Nat.le_refl _, by simp⟩
    next =>
      obtain ⟨r', hk, hr⟩ := findOutNamed_spec h
      refine ⟨r', by omega, ?_⟩
      have : w - k = (w - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

/-- It is the first run of that name. -/
theorem findOutNamed_first {name : String} : ∀ {l : List (String × Nat × RegionLen)} {k w : Nat} {n : RegionLen}, findOutNamed name l k = some (w, n) →
    ∃ r, l.find? (·.1 == name) = some (name, r, n) ∧ k ≤ w ∧ l[w - k]? = some (name, r, n)
  | [], _, _, _, h => by simp [findOutNamed] at h
  | (x, r, n') :: more, k, w, n, h => by
    simp only [findOutNamed] at h
    split at h
    next hx =>
      injection h with h; injection h with h1 h2; subst h1 h2
      have : x = name := by simpa using hx
      subst this
      exact ⟨r, by simp, Nat.le_refl _, by simp⟩
    next hx =>
      obtain ⟨r', first, hk, hr⟩ := findOutNamed_first h
      refine ⟨r', by simp only [List.find?_cons, Bool.eq_false_iff.mpr hx]; exact first, by omega, ?_⟩
      have : w - k = (w - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

/-- `e` is, the names of `env` having these values, the list of such things that has these parts as one made thing by thing, its names having the values of
`env'`: such a list itself, an array, a list written out, or what comes after a `let` or an `if`, or what the definition or the function of the language's own
that it uses gives, as `eachOf` follows it. -/
inductive IsList (ctx : Ctx) : Nat → List (String × Val) → SExpr → List (String × Val) → String × SExpr × Nat × Nat → Prop where
  | each {of env e parts} : thingsOf of e = some parts → IsList ctx of env e env parts
  | letx {of env x e v rest env' parts} : Value ctx.defs env e v → IsList ctx of ((x, v) :: env) rest env' parts → IsList ctx of env (.letx x e rest) env' parts
  | ifx {of env c t a b env' parts} : Value ctx.defs env c (.bool t) → IsList ctx of env (if t then a else b) env' parts → IsList ctx of env (.ifx c a b) env' parts
  | next {of env f args d vs env' parts} : native f = false → findDef ctx.defs f = some d → d.params.length = vs.length → Values ctx.defs env args vs →
      IsList ctx of (d.params.zip vs) d.body env' parts → IsList ctx of env (.call f args) env' parts
  | given {of given env f args e env' x b n eb} : givenOf of f args = some (given, e) → IsList ctx given env e env' (x, b, n, eb) →
      IsList ctx of env (.call f args) env' (x, b, n, eb)
  | value {of env e things} : (match e with | .letx .. | .ifx .. | .call .. => False | _ => True) → thingsOf of e = none → Value ctx.defs env e (.list things) →
      IsList ctx of env e [("a", .list things)] ("x", .index (.name "a") (.name "x"), things.length, of)

theorem givenOf_native {of given : Nat} {f : String} {args e : SExpr} (h : givenOf of f args = some (given, e)) : native f = true := by
  obtain ⟨_, _, rfl, _⟩ := givenOf_spec h; decide

theorem IsList.unique {ctx : Ctx} {of : Nat} {env : List (String × Val)} {e : SExpr} {env1 env2 : List (String × Val)} {p1 p2 : String × SExpr × Nat × Nat}
    (h1 : IsList ctx of env e env1 p1) (h2 : IsList ctx of env e env2 p2) : env1 = env2 ∧ p1 = p2 := by
  induction h1 with
  | each ht =>
    obtain ⟨he, _⟩ := thingsOf_spec ht
    cases h2 with
    | each ht2 => rw [ht] at ht2; cases ht2; exact ⟨rfl, rfl⟩
    | value _ ht2 _ => rw [ht] at ht2; cases ht2
    | _ => cases he
  | letx hv _ ih =>
    cases h2 with
    | each ht => simp [thingsOf] at ht
    | letx hv2 h2 => cases Value.unique hv hv2; exact ih h2
    | value no _ _ => exact no.elim
  | ifx hv _ ih =>
    cases h2 with
    | each ht => simp [thingsOf] at ht
    | ifx hv2 h2 => cases Value.unique hv hv2; exact ih h2
    | value no _ _ => exact no.elim
  | next hn hd _ hv _ ih =>
    cases h2 with
    | each ht => simp [thingsOf] at ht
    | next _ hd2 _ hv2 h2 => rw [hd] at hd2; cases hd2; cases Values.unique hv hv2; exact ih h2
    | given hg _ => rw [givenOf_native hg] at hn; cases hn
    | value no _ _ => exact no.elim
  | given hg _ ih =>
    cases h2 with
    | each ht => simp [thingsOf] at ht
    | next hn _ _ _ _ => rw [givenOf_native hg] at hn; cases hn
    | given hg2 h2 => rw [hg] at hg2; cases hg2; exact ih h2
    | value no _ _ => exact no.elim
  | value no ht hv =>
    cases h2 with
    | each ht2 => rw [ht] at ht2; cases ht2
    | value _ _ hv2 => cases Value.unique hv hv2; exact ⟨rfl, rfl⟩
    | _ => exact no.elim

/-- Where each thing of the list is the number that stands at its place in memory, the expression's value is things whose bytes are those there. -/
theorem IsList.value_of {ctx : Ctx} {of : Nat} {env : List (String × Val)} {e : SExpr} {env' : List (String × Val)} {parts : String × SExpr × Nat × Nat}
    (h : IsList ctx of env e env' parts) (mem : Nat → Byte) (base : Nat)
    (all : ∀ j : Nat, j < parts.2.2.1 → Value ctx.defs ((parts.1, .int (j : Int)) :: env') parts.2.1 (.int (load mem (base + j * parts.2.2.2) parts.2.2.2))) :
    ∃ l, Value ctx.defs env e (.list l) ∧ ofIntsLE of l = some ((List.range (parts.2.2.1 * parts.2.2.2)).map fun j => Val.int (mem (base + j)).val) := by
  have nat : ∀ {f : String}, native f = false → (f == "len") = false ∧ own.contains f = false := fun h => by simpa only [native, Bool.or_eq_false_iff] using h
  induction h with
  | each ht => exact thingsOf_value ht mem base all
  | letx hv _ ih => obtain ⟨l, v, hl⟩ := ih all; exact ⟨l, (Value.letx_iff hv _).mpr v, hl⟩
  | ifx hv _ ih => obtain ⟨l, v, hl⟩ := ih all; exact ⟨l, (Value.ifx hv _).mpr v, hl⟩
  | next hn hd hp hv _ ih =>
    obtain ⟨n1, n2⟩ := nat hn
    obtain ⟨l, v, hl⟩ := ih all
    exact ⟨l, (Value.call n1 n2 hd (by simp [hp]) hv _).mpr v, hl⟩
  | given hg _ ih => obtain ⟨l, v, hl⟩ := ih all; exact givenOf_value hg v mem base _ hl
  | @value of env e l _ _ hv =>
    refine ⟨l, hv, ?_⟩
    rw [← ofIntsLE_load_range mem of l.length base]
    congr 1
    apply List.ext_getElem?
    intro j
    by_cases hj : j < l.length
    · rw [List.getElem?_map, List.getElem?_range hj]; exact thing_value.mp (all j hj)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]

/-- The other way round: where the bytes of what the expression gives stand in memory, the list has as many, and each thing is the number there. -/
theorem IsList.parts_of {ctx : Ctx} {of : Nat} {env : List (String × Val)} {e : SExpr} {env' : List (String × Val)} {parts : String × SExpr × Nat × Nat}
    (h : IsList ctx of env e env' parts) (mem : Nat → Byte) (base t : Nat) : ∀ {l : List Val}, Value ctx.defs env e (.list l) →
      ofIntsLE of l = some ((List.range t).map fun j => Val.int (mem (base + j)).val) →
      t = parts.2.2.1 * parts.2.2.2 ∧ ∀ k : Nat, k < parts.2.2.1 → Value ctx.defs ((parts.1, .int (k : Int)) :: env') parts.2.1 (.int (load mem (base + k * parts.2.2.2) parts.2.2.2)) := by
  have nat : ∀ {f : String}, native f = false → (f == "len") = false ∧ own.contains f = false := fun h => by simpa only [native, Bool.or_eq_false_iff] using h
  induction h with
  | each ht =>
    intro l hv hb
    obtain ⟨hlen, at_⟩ := thingsOf_parts ht hv hb
    rw [List.length_map, List.length_range] at hlen
    exact ⟨hlen, at_ mem base (by rw [hlen])⟩
  | letx he _ ih => exact fun hv hb => ih ((Value.letx_iff he _).mp hv) hb
  | ifx hc _ ih => exact fun hv hb => ih ((Value.ifx hc _).mp hv) hb
  | next hn hd hp ha _ ih => intro l hv hb; obtain ⟨n1, n2⟩ := nat hn; exact ih ((Value.call n1 n2 hd (by simp [hp]) ha _).mp hv) hb
  | given hg _ ih => intro l hv hb; obtain ⟨_, hv', hb'⟩ := givenOf_back hg hv mem base t hb; exact ih hv' hb'
  | value _ _ hv' =>
    intro l hv hb
    have := Value.unique hv hv'; injection this with this; subst this
    obtain ⟨hlen, back⟩ := ofIntsLE_loads hb
    rw [List.length_map, List.length_range] at hlen
    exact ⟨hlen, fun k hk => thing_value.mpr (by rw [List.getElem?_eq_getElem hk, back mem base (by rw [hlen]) k hk])⟩

/-- `b` is byte number `j` of the array that `e` is. (Of a list made thing by thing only the thing that has this byte needs a value.) -/
inductive ByteOf (ctx : Ctx) (env : List (String × Val)) (e : SExpr) (j : Nat) : Nat → Prop where
  | value {mem : Nat → Byte} {n : Nat} : Value ctx.defs env e (.bytes ((List.range n).map fun k => (mem k).val)) → j < n → ByteOf ctx env e j (mem j).val
  | thing {names x body count eb} {v : Nat} : IsList ctx 1 env e names (x, body, count, eb) → j / eb < count → v < 256 ^ eb →
      Value ctx.defs ((x, .int (j / eb : Nat)) :: names) body (.int v) → ByteOf ctx env e j (v / 256 ^ (j % eb) % 256)

/-- Where the array is a list made thing by thing, its byte is one of the thing that has it. -/
theorem ByteOf.thing_of {ctx : Ctx} {env names : List (String × Val)} {e body : SExpr} {x : String} {j b count eb : Nat} (h : ByteOf ctx env e j b)
    (is : IsList ctx 1 env e names (x, body, count, eb)) :
    ∃ v : Nat, v < 256 ^ eb ∧ Value ctx.defs ((x, .int (j / eb : Nat)) :: names) body (.int v) ∧ b = v / 256 ^ (j % eb) % 256 := by
  cases h with
  | @value mem n hv hj =>
    rw [Val.bytes, List.map_map] at hv
    obtain ⟨hn, things⟩ := is.parts_of mem 0 n (by simp only [Nat.zero_add]; exact hv) (ofIntsLE_one_of ..)
    dsimp only at hn things
    have pos : 0 < eb := Nat.pos_of_ne_zero fun z => by subst z; omega
    refine ⟨_, load_lt_pow256 mem eb _, things (j / eb) ((Nat.div_lt_iff_lt_mul pos).mpr (by omega)), ?_⟩
    rw [load_byteAt_gen eb _ (j % eb) mem (Nat.mod_lt _ pos), Nat.zero_add, Nat.mul_comm, Nat.div_add_mod]
  | thing is' _ small hv =>
    obtain ⟨e1, e2⟩ := IsList.unique is is'
    cases e1; cases e2
    exact ⟨_, small, hv, rfl⟩

theorem ByteOf.unique {ctx : Ctx} {env : List (String × Val)} {e : SExpr} {j b b' : Nat} (h : ByteOf ctx env e j b) (h' : ByteOf ctx env e j b') : b = b' := by
  cases h with
  | thing is _ _ hv =>
    obtain ⟨_, _, hv', e⟩ := h'.thing_of is
    have := Value.unique hv hv'; injection this with this
    rw [e, Int.ofNat.inj this]
  | value hv hj => cases h' with
    | thing is _ _ hv' =>
      obtain ⟨_, _, hv2, e⟩ := (ByteOf.value hv hj).thing_of is
      have := Value.unique hv' hv2; injection this with this
      rw [e, Int.ofNat.inj this]
    | value hv' hj' =>
      have := Value.unique hv hv'
      simp only [Val.bytes, List.map_map, Val.list.injEq] at this
      have := congrArg (·[j]?) this
      exact Int.ofNat_inj.mp (by simpa [hj, hj'] using this)

/-- What is so of a list that an expression was found to be, `by_` the use of a definition that gives its bytes. -/
structure Each.Ok (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (n : Nat) (l : Each) (by_ : Option (String × List SVal)) : Prop where
  width : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8
  bounded : EnvB n l.env
  valid : EnvV ctx s0 ρ l.env
  gives : ∀ f args, by_ = some (f, args) → madeBy ctx f args = some l ∧ ∀ v ∈ args, v.bounded n

/-- A piece may say so where the elements that have a byte in it have a value; and it is so of a byte where that is the element's. -/
theorem Each.Ok.wf {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat} {l : Each} {by_ : Option (String × List SVal)} (h : l.Ok ctx s0 ρ n by_) (o : Int) (t : Nat) :
    (Says.made l by_ (Lin.const o)).wf n t := ⟨h.bounded, fun f args e => (h.gives f args e).2, bounded_const _ _⟩

theorem Each.Ok.good {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat} {l : Each} {by_ : Option (String × List SVal)} (h : l.Ok ctx s0 ρ n by_) {o lo hi : Int}
    (all : ∀ j : Nat, j < l.n → (∃ r : Nat, r < l.eb ∧ lo ≤ o + (l.eb * j + r : Nat) ∧ o + ((l.eb * j + r : Nat) : Int) < hi) → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) :
    (Says.made l by_ (Lin.const o)).good ctx s0 ρ lo hi :=
  ⟨h.valid, h.width, fun f args e => (h.gives f args e).1, fun j hj hr => all j hj (by simpa only [ev_const] using hr)⟩

theorem Each.Ok.so {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {l : Each} {by_ : Option (String × List SVal)} {o : Int} {T : List Node} {lo x : Int} {c : Nat}
    (all : ∀ j r v : Nat, j < l.n → r < l.eb → x = o + (l.eb * j + r : Nat) → l.elem ctx s0 ρ j v → c = v / 256 ^ r % 256) :
    (Says.made l by_ (Lin.const o)).so ctx s0 ρ T lo x c := fun j r v hj hr hx hv => all j r v hj hr (by simpa only [ev_const] using hx) hv

theorem Each.says_or (ctx : Ctx) (l : Each) (by_ : Option (String × List SVal)) (st : Row) :
    l.says ctx by_ st = .made l by_ st ∨ ∃ x v, l.env = [(x, v)] ∧ (Says.value v st).list? ctx = some (l, st) ∧ l.says ctx by_ st = .value v st := by
  unfold Each.says
  split
  · next x v he =>
    split
    · next hc => exact .inr ⟨x, v, he, by simpa using hc, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- The same three of what a piece says where the list is an array. -/
theorem Each.Ok.says_wf {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat} {l : Each} {by_ : Option (String × List SVal)} (h : l.Ok ctx s0 ρ n by_) (o : Int) (t : Nat) :
    (l.says ctx by_ (Lin.const o)).wf n t := by
  rcases l.says_or ctx by_ (Lin.const o) with e | ⟨x, v, he, _, e⟩ <;> rw [e]
  · exact h.wf o t
  · exact ⟨h.bounded (x, v) (by rw [he]; exact List.mem_singleton_self _), bounded_const _ _⟩

theorem Each.Ok.says_good {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat} {l : Each} {by_ : Option (String × List SVal)} (h : l.Ok ctx s0 ρ n by_) {o lo hi : Int}
    (all : ∀ j : Nat, j < l.n → (∃ r : Nat, r < l.eb ∧ lo ≤ o + (l.eb * j + r : Nat) ∧ o + ((l.eb * j + r : Nat) : Int) < hi) → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) :
    (l.says ctx by_ (Lin.const o)).good ctx s0 ρ lo hi := by
  rcases l.says_or ctx by_ (Lin.const o) with e | ⟨x, v, he, _, e⟩ <;> rw [e]
  · exact h.good all
  · exact h.valid (x, v) (by rw [he]; exact List.mem_singleton_self _)

theorem Each.Ok.says_so {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat} {l : Each} {by_ : Option (String × List SVal)} (h : l.Ok ctx s0 ρ n by_) {o : Int} {T : List Node} {lo x : Int} {c : Nat}
    (all : ∀ j r v : Nat, j < l.n → r < l.eb → x = o + (l.eb * j + r : Nat) → l.elem ctx s0 ρ j v → c = v / 256 ^ r % 256) :
    (l.says ctx by_ (Lin.const o)).so ctx s0 ρ T lo x c := by
  rcases l.says_or ctx by_ (Lin.const o) with e | ⟨y, v, he, hl, e⟩ <;> rw [e]
  · exact Each.Ok.so all
  · exact Says.array_so he hl (h.valid (y, v) (by rw [he]; exact List.mem_singleton_self _)) fun j r w hj hr hx hw => all j r w hj hr (by simpa only [ev_const] using hx) hw

/-- `l` stands for the list that `e` gives: that has no more things than `l` counts, and of those that `l` counts only the list's own have a value. (Of an
array whose length is given with it, `l` counts as many as a register can say.) -/
def Each.Is (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (of : Nat) (env : List (String × Val)) (e : SExpr) (l : Each) : Prop :=
  ∃ n, IsList ctx of env e (semEnv ctx s0 ρ l.env) (l.x, l.b, n, l.eb) ∧ n ≤ l.n ∧ ∀ j v : Nat, l.elem ctx s0 ρ j v → j < l.n → j < n

/-- Where each thing that is counted has a value, they are the list's, all of them. -/
theorem Each.Is.all {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {of : Nat} {env : List (String × Val)} {e : SExpr} {l : Each} (h : l.Is ctx s0 ρ of env e)
    (each : ∀ j, j < l.n → ∃ v : Nat, l.elem ctx s0 ρ j v) : IsList ctx of env e (semEnv ctx s0 ρ l.env) (l.x, l.b, l.n, l.eb) := by
  obtain ⟨n, is, le, own⟩ := h
  rcases Nat.eq_or_lt_of_le le with e | lt
  · exact e ▸ is
  · obtain ⟨v, hv⟩ := each n lt; exact absurd (own n v hv lt) (Nat.lt_irrefl _)

/-- An array whose length is given with it, as such a list. -/
theorem ofGiven_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {v : SVal} {l : Each} (h : ofGiven ctx v = some l) :
    ∃ things : List Val, semv ctx s0 ρ v = .list things ∧ things.length ≤ ANY ∧ l = ⟨[("a", v)], "x", .index (.name "a") (.name "x"), ANY, 1⟩ := by
  unfold ofGiven at h
  cases v with
  | inRun w =>
    dsimp only at h
    split at h
    · next hg =>
      cases h
      cases ho : ctx.contract.outs[w]? with
      | none => simp [ho] at hg
      | some o => exact ⟨_, by simp only [semv, ho]; rfl, by
          rw [List.length_map, List.length_map, List.length_range]
          exact Nat.le_trans (Nat.le_add_left ..) (E.out (List.mem_of_getElem? ho)).1, rfl⟩
    · cases h
  | region r =>
    dsimp only at h
    split at h
    · next hg =>
      cases h
      cases ho : ctx.contract.regions[r]? with
      | none => simp [ho] at hg
      | some o => exact ⟨_, by simp only [semv, ho]; rfl, by
          rw [List.length_map, runBytes, List.length_map, List.length_range]
          exact Nat.le_trans (Nat.le_add_left ..) (E.region (List.mem_of_getElem? ho)).1, rfl⟩
    · cases h
  | _ => cases h

/-- The value that an expression is, as a list made thing by thing. -/
theorem valueOf_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {errMsg : String} {of : Nat} {env : List (String × SVal)} {e : SExpr} {s s' : Sym}
    {l : Each} {items rest : Items} {ρ : Nat → Int} {st : State} (h : valueOf ctx errMsg of env s e items = .ok ((l, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnvB s'.nvars l.env ∧ EnvV ctx s0 ρ' l.env ∧ ∃ things, Value ctx.defs (semEnv ctx s0 ρ' env) e (.list things) ∧
      things.length ≤ l.n ∧ semEnv ctx s0 ρ' l.env = [("a", .list things)] ∧ l.x = "x" ∧ l.b = .index (.name "a") (.name "x") ∧ l.eb = of := by
  unfold valueOf at h
  obtain ⟨⟨res, s1⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨ρ1, c1, sem, bd, rv⟩ := seval_sound_v E env e h1 H wf hb hv
  cases res with
  | val v =>
    dsimp only at h
    have is : ∀ {l : Each}, (itself ctx of v <|> if of = 1 then ofGiven ctx v else none) = some l →
        ∃ things : List Val, semv ctx s0 ρ1 v = .list things ∧ things.length ≤ l.n ∧ l = ⟨[("a", v)], "x", .index (.name "a") (.name "x"), l.n, of⟩ := fun {l} hl => by
      cases hi : itself ctx of v with
      | some _ =>
        rw [hi] at hl; cases hl
        obtain ⟨things, hs, e⟩ := itself_sound hi rv
        exact ⟨things, hs, by rw [e]; exact Nat.le_refl _, by rw [e]⟩
      | none =>
        rw [hi] at hl
        change (if of = 1 then ofGiven ctx v else none) = some l at hl
        split at hl
        · next one => subst one; obtain ⟨things, hs, le, e⟩ := ofGiven_sound E hl; exact ⟨things, hs, by rw [e]; exact le, by rw [e]⟩
        · cases hl
    cases hl : (itself ctx of v <|> if of = 1 then ofGiven ctx v else none) with
    | none => simp only [hl] at h; exact (refuse_ok h).elim
    | some l' =>
      simp only [hl] at h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      obtain ⟨things, hs, le, e⟩ := is hl
      obtain ⟨_, _, _, _, _⟩ := l
      cases e
      exact ⟨ρ1, c1, fun nv m => by rw [List.mem_singleton.mp m]; exact bd, fun nv m => by rw [List.mem_singleton.mp m]; exact rv, things, by simpa only [SRes.sem, hs] using sem, le,
        by simp only [semEnv, List.map_cons, List.map_nil, hs], rfl, rfl, rfl⟩
  | _ => exact (refuse_ok h).elim

/-- A text that is a list made thing by thing, or the bytes of one, is followed to that. -/
theorem eachOf_thingByThing {ctx : Ctx} {errMsg : String} {env : List (String × SVal)} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat} (ht : thingByThing body = some (x, b, n, eb)) :
    ∀ {fuel : Nat} {s s' : Sym} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items},
      eachOf ctx errMsg fuel 1 env s body items = .ok ((l, by_, s'), rest) → l = ⟨env, x, b, n, eb⟩
  | 0, _, _, _, _, _, _, h => (refuse_ok h).elim
  | fuel + 1, s, s', l, by_, items, rest, h => by
    have here : ∀ {of : Nat} {e : SExpr}, thingsOf of e = some (x, b, n, eb) → ∀ {fuel : Nat} {s s' : Sym} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items},
        eachOf ctx errMsg fuel of env s e items = .ok ((l, by_, s'), rest) → l = ⟨env, x, b, n, eb⟩ := by
      intro of e hm fuel s s' l by_ items rest h
      cases fuel with
      | zero => exact (refuse_ok h).elim
      | succ fuel =>
        have hm' := hm
        obtain ⟨rfl, _⟩ := thingsOf_spec hm'
        unfold eachOf at h
        simp only [hm] at h
        have := V.pure_ok h; injection this with h2 _; injection h2 with h2 _
    unfold thingByThing at ht
    split at ht
    · obtain ⟨⟨of, e⟩, hg, hm⟩ := Option.bind_eq_some_iff.mp ht
      unfold eachOf at h
      simp only [givenOf_native hg, hg, if_true] at h
      exact here hm h
    · exact here ht h

/-- The list that `eachOf` finds is the one that the expression is. -/
theorem eachOf_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {errMsg : String} :
    ∀ (fuel : Nat) {of : Nat} {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items} {ρ : Nat → Int} {st : State},
    eachOf ctx errMsg fuel of env s e items = .ok ((l, by_, s'), rest) → (of = 1 ∨ of = 2 ∨ of = 4 ∨ of = 8) →
    Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ l.Is ctx s0 ρ' of (semEnv ctx s0 ρ' env) e ∧ l.Ok ctx s0 ρ' s'.nvars by_ := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; exact (refuse_ok h).elim
  | succ fuel ih =>
  intro of env e s s' l by_ items rest ρ st h wide H wf hb hv
  -- such a list itself, or a value used as one
  have here : ∀ {e : SExpr}, (match e with | .letx .. | .ifx .. | .call .. => False | _ => True) →
      (match thingsOf of e with
        | some (x, b, n, eb) => pure (⟨env, x, b, n, eb⟩, none, s)
        | none => do
          let (l, s) ← valueOf ctx errMsg of env s e
          pure (l, none, s) : V (Each × Option (String × List SVal) × Sym)) items = .ok ((l, by_, s'), rest) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ l.Is ctx s0 ρ' of (semEnv ctx s0 ρ' env) e ∧ l.Ok ctx s0 ρ' s'.nvars by_ := fun {e} no h => by
    cases hm : thingsOf of e with
    | some parts =>
      obtain ⟨x, b, n, eb⟩ := parts
      simp only [hm] at h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; injection h3 with h3 h4; subst h2 h3 h4
      obtain ⟨_, same⟩ := thingsOf_spec hm
      exact ⟨ρ, Carried.here H wf, ⟨_, .each hm, Nat.le_refl _, fun _ _ _ lt => lt⟩, ⟨by rw [same]; exact wide, hb, hv, nofun⟩⟩
    | none =>
      simp only [hm] at h
      obtain ⟨⟨l1, s1⟩, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; injection h3 with h3 h4; subst h2 h3 h4
      obtain ⟨ρ1, c1, eb1, ev1, things, val, le, env1, hx, hbody, width⟩ := valueOf_sound E h1 H wf hb hv
      refine ⟨ρ1, c1, ⟨things.length, by rw [env1, hx, hbody, width]; exact .value no hm val, le, fun j v hj _ => ?_⟩, by rw [width]; exact wide, eb1, ev1, nofun⟩
      unfold Each.elem at hj
      rw [env1, hx, hbody] at hj
      exact (List.getElem?_eq_some_iff.mp (thing_value.mp hj)).1
  unfold eachOf at h
  cases e with
  | letx x e1 rest1 =>
    dsimp only at h
    obtain ⟨⟨v, s1⟩, _, e1', h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E env e1 e1' H wf hb hv
    have go : ∀ {i r}, (do let (v, s) ← argumentV ctx (opener ctx DEEP) s1 v; eachOf ctx errMsg fuel of ((x, v) :: env) s rest1 : V (Each × Option (String × List SVal) × Sym)) i = .ok ((l, by_, s'), r) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ l.Is ctx s0 ρ' of (semEnv ctx s0 ρ' env) (.letx x e1 rest1) ∧ l.Ok ctx s0 ρ' s'.nvars by_ := fun h => by
      obtain ⟨⟨av, s2⟩, _, e2, h⟩ := V.bind_ok h
      have hb1 := hb.mono c1.mono
      obtain ⟨ρ2, c2, hve2, bav, vav⟩ := argumentV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
      have hb2 := hb1.mono c2.mono
      obtain ⟨ρ3, c3, ⟨n, is, le, own⟩, ok⟩ := ih h wide c2.holds c2.wf (fun nv m => by cases m with | head => exact bav | tail _ m => exact hb2 nv m)
        (fun nv m => by cases m with | head => exact vav | tail _ m => exact (hv.agree hb (c1.then c2).agree) nv m)
      have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) e1 (semv ctx s0 ρ3 av) := by
        rw [← semEnv_agree hb1 (c2.then c3).agree, ← semv_agree bav c3.agree]; exact hve2
      exact ⟨ρ3, (c1.then c2).then c3, ⟨n, .letx hve3 is, le, own⟩, ok⟩
    cases v with
    | val w => cases w with
      | bool _ => exact (refuse_ok h).elim
      | _ => exact go h
    | _ => exact go h
  | ifx c a b =>
    dsimp only at h
    obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sem, bd⟩ := seval_sound E env c e1 H wf hb hv
    dsimp only at h
    split at h
    · next t =>
      simp only [SRes.sem, semv] at sem
      have hb1 := hb.mono c1.mono
      obtain ⟨ρ2, c2, ⟨n, is, le, own⟩, ok⟩ := ih h wide c1.holds c1.wf hb1 (hv.agree hb c1.agree)
      rw [semEnv_agree hb1 c2.agree] at sem
      exact ⟨ρ2, c1.then c2, ⟨n, .ifx sem is, le, own⟩, ok⟩
    · exact (refuse_ok h).elim
  | call f args =>
    dsimp only at h
    split at h
    · -- a name of the language's own
      cases hg : givenOf of f args with
      | none => simp only [hg] at h; exact (refuse_ok h).elim
      | some given =>
        obtain ⟨given, e⟩ := given
        simp only [hg] at h
        obtain ⟨ρ', c, ⟨n, is, le, own⟩, ok⟩ := ih h (givenOf_size hg) H wf hb hv
        exact ⟨ρ', c, ⟨n, .given hg is, le, own⟩, ok⟩
    · next hn =>
      have hn : native f = false := by simpa using hn
      cases hd : findDef ctx.defs f with
      | none => simp only [hd] at h; exact (refuse_ok h).elim
      | some d =>
        simp only [hd] at h
        obtain ⟨⟨res, s1⟩, r1, e1, h⟩ := V.bind_ok h
        obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E env args e1 H wf hb hv
        cases res with
        | list vs =>
          dsimp only at h
          split at h
          · exact (refuse_ok h).elim
          next hplen =>
          have hplen : d.params.length = vs.length := by simpa using hplen
          obtain ⟨⟨l2, by2, s2⟩, _, h2, h⟩ := V.bind_ok h
          have := V.pure_ok h; injection this with h3 _; injection h3 with h3 h4; injection h4 with h4 h5; subst h3 h4 h5
          obtain ⟨ρ2, c2, ⟨n, is, le, own⟩, ok⟩ := ih h2 wide c1.holds c1.wf (EnvB.zip d.params vs bd1) (EnvV.zip d.params vs rv1)
          have c12 := c1.then c2
          have same12 : vs.map (semv ctx s0 ρ1) = vs.map (semv ctx s0 ρ2) := List.map_congr_left fun v hv => semv_agree (bd1 v hv) c2.agree
          rw [semEnv_zip, ← same12] at is
          have sem1' : Values ctx.defs (semEnv ctx s0 ρ2 env) args (vs.map (semv ctx s0 ρ1)) := by
            rw [← semEnv_agree hb c12.agree, semEnv_agree hb c1.agree]; exact sem1
          refine ⟨ρ2, c12, ⟨n, .next hn hd (by rw [List.length_map]; exact hplen) sem1' is, le, own⟩, ok.width, ok.bounded, ok.valid, fun g as e => ?_⟩
          split at e
          · next hw =>
            injection e with e; injection e with e1 e2; subst e1 e2
            simp only [Bool.and_eq_true, beq_iff_eq] at hw
            obtain ⟨one, some_⟩ := hw
            refine ⟨?_, fun v hv => SVal.bounded_mono c2.mono (bd1 v hv)⟩
            obtain ⟨⟨x, b, n, eb⟩, ht⟩ := Option.isSome_iff_exists.mp some_
            subst one
            rw [eachOf_thingByThing ht h2]
            unfold madeBy
            simp only [hn, hd, Bool.false_eq_true, if_false, hplen, bne_self_eq_false, ht, Option.map_some]
          · exact ok.gives g as e
        | _ => exact (refuse_ok h).elim
  | _ => exact here trivial h

theorem Each.Is.agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {n of : Nat} {env : List (String × Val)} {e : SExpr} {l : Each} (h : l.Is ctx s0 ρ of env e)
    (hb : EnvB n l.env) (a : Agree n ρ ρ') : l.Is ctx s0 ρ' of env e := by
  unfold Each.Is Each.elem at *
  rwa [← semEnv_agree hb a]

/-- A number that a text gives, worked out in a later state. -/
theorem number_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {e : SExpr} {s t t1 t2 : Sym} {r : SRes} {N : Row} {i1 i2 i3 i4 : Items}
    {ρ ρt : Nat → Int} {st : State} (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) (ct : Carried ctx s0 ρ s ρt t st)
    (e1 : seval ctx env t e i1 = .ok ((r, t1), i2)) (e2 : numberV ctx (opener ctx DEEP) t1 r i3 = .ok ((N, t2), i4)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' t2 st ∧ Agree t.nvars ρt ρ' ∧ t.nvars ≤ t2.nvars ∧ bounded t2.nvars N ∧ Value ctx.defs (semEnv ctx s0 ρ env) e (.int (ev ρ' N)) := by
  obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E _ e e1 ct.holds ct.wf (hb.mono ct.mono) (hv.agree hb ct.agree)
  obtain ⟨ρ2, c2, v, b⟩ := numberV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
  exact ⟨ρ2, ct.then (c1.then c2), (c1.then c2).agree, (c1.then c2).mono, b, by rw [semEnv_agree hb (ct.then c1).agree]; exact v⟩

/-- The range of an `ensures` that the verifier has let through: from the number where it begins, so many bytes. -/
theorem evalEnsureBounds_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    (env : List (String × SVal)) {s s' : Sym} {e : Ensure} {len : Int} {o : Nat} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : evalEnsureBounds ctx env s e len items = .ok ((o, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs (semEnv ctx s0 ρ' env) e.lo (.int o) ∧ Value ctx.defs (semEnv ctx s0 ρ' env) e.hi (.int (o + len)) := by
  unfold evalEnsureBounds at h
  obtain ⟨⟨rlo, s2⟩, _, e2, h⟩ := V.bind_ok h
  obtain ⟨⟨lo, s3⟩, _, e3, h⟩ := V.bind_ok h
  obtain ⟨⟨rhi, s4⟩, _, e4, h⟩ := V.bind_ok h
  obtain ⟨⟨hi, s5⟩, _, e5, h⟩ := V.bind_ok h
  dsimp only at h
  cases hlo : Lin.isConst lo with
  | none => simp only [hlo] at h; exact (refuse_ok h).elim
  | some k =>
  simp only [hlo] at h
  cases k with
  | negSucc _ => exact (refuse_ok h).elim
  | ofNat o' =>
    obtain ⟨_, _, g1, h⟩ := V.bind_ok h
    obtain ⟨_, _, g2, h⟩ := V.bind_ok h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with h1 h2; subst h1 h2
    obtain ⟨ρ2, c2, sem2, bd2, rv2⟩ := seval_sound_v E env e.lo e2 H wf hb hv
    obtain ⟨ρ3, c3, vlo, blo⟩ := numberV_sound (opener_sound E DEEP) c2.holds c2.wf e3 sem2 bd2 rv2
    have c23 := c2.then c3
    have hb3 := hb.mono c23.mono
    obtain ⟨ρ4, c4, sem4, bd4, rv4⟩ := seval_sound_v E env e.hi e4 c3.holds c3.wf hb3 (hv.agree hb c23.agree)
    obtain ⟨ρ5, c5, vhi, bhi⟩ := numberV_sound (opener_sound E DEEP) c4.holds c4.wf e5 sem4 bd4 rv4
    have c45 := c4.then c5
    have h1 := entail_sound g1 ρ5 c5.holds.facts; have h2 := entail_sound g2 ρ5 c5.holds.facts
    simp only [ev_sub, ev_const] at h1 h2
    refine ⟨ρ5, c23.then c45, ?_, ?_⟩
    · rw [ev_isConst (ρ := ρ3) hlo, semEnv_agree (hb.mono c2.mono) (Agree.trans c3.mono c3.agree c45.agree)] at vlo; exact vlo
    · rw [show ev ρ5 hi = o + len by omega, semEnv_agree (hb3.mono c4.mono) c5.agree] at vhi; exact vhi

theorem valuesNonneg_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) :
    ∀ {l : List SVal} {it rest : Items}, valuesNonneg s l it = .ok ((), rest) → (∀ v ∈ l, v.valid ctx s0 ρ ∧ ∀ l', v ≠ .items l') → ∀ v ∈ l, (semv ctx s0 ρ v).nonneg
  | [], _, _, _, _, _, m => nomatch m
  | a :: more, it, rest, h, hv, v, m => by
    have both : (semv ctx s0 ρ a).nonneg ∧ ∃ it', valuesNonneg s more it' = .ok ((), rest) := by
      obtain ⟨valid, no⟩ := hv a (List.mem_cons_self ..)
      cases a with
      | lin r =>
        obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
        exact ⟨nonneg_sound H h1, _, h2⟩
      | region _ | slice _ _ _ | inRun _ | inSlice _ _ _ => exact ⟨by simp only [semv]; split <;> exact Val.nonneg_bytes _, _, h⟩
      | bool _ => exact ⟨trivial, _, h⟩
      | made _ _ _ _ _ _ | mutCall _ _ _ => exact ⟨by simp only [semv]; exact Val.nonneg_bytes _, _, h⟩
      | put base pv vv =>
        refine ⟨?_, _, h⟩
        cases hl : mutValLen ctx base with
        | none => simp [SVal.valid, hl] at valid
        | some n => obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes (show mutValLen ctx (.put base pv vv) = some n from hl) valid; rw [hs]; exact Val.nonneg_bytes bs
      | items l' => exact absurd rfl (no l')
    rcases List.mem_cons.mp m with e | m
    · rw [e]; exact both.1
    · obtain ⟨_, h2⟩ := both.2; exact valuesNonneg_sound H h2 (fun x hx => hv x (List.mem_cons_of_mem _ hx)) v m

/-! ### What is owed of a list made thing by thing, and why that is enough -/

/-- What is so of a list that an array is said to hold: its things have so many bytes, and its names stand for values. -/
structure Listed.Ok (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (nvars : Nat) (m : Listed) : Prop where
  width : m.list.eb = 1 ∨ m.list.eb = 2 ∨ m.list.eb = 4 ∨ m.list.eb = 8
  bounded : EnvB nvars m.list.env
  valid : EnvV ctx s0 ρ m.list.env

/-- Element `j` of the list stands at its place. -/
def Listed.right (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (st : State) (m : Listed) (j : Nat) : Prop :=
  ∃ v : Nat, m.list.elem ctx s0 ρ j v ∧ load st.mem (m.a.addr ctx s0 (m.o + (m.list.eb * j : Nat))) m.list.eb = v

theorem Each.array?_spec {l : Each} {v : SVal} (h : l.array? = some v) :
    v.isByteArray = true ∧ ∃ n, l = ⟨[("a", v)], "x", .index (.name "a") (.name "x"), n, 1⟩ := by
  unfold Each.array? at h
  split at h
  · next v' n =>
    split at h
    · next hb => injection h with h; subst h; exact ⟨hb, n, rfl⟩
    · cases h
  · cases h

/-- What a thing owed speaks of is there. -/
def Owed.wf (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (nvars : Nat) (m : Listed) : Owed → Prop
  | .part lo hi => Ode.bounded nvars lo ∧ Ode.bounded nvars hi ∧ ev ρ hi ≤ m.o + (m.list.n * m.list.eb : Nat)
  | .element j => Ode.bounded nvars j
  | .run v j size => Ode.bounded nvars j ∧ 0 < size ∧ m.list.array? = some v
  | .alike l j => Ode.bounded nvars j ∧ EnvB nvars l.env ∧ EnvV ctx s0 ρ l.env ∧ EnvNonneg (semEnv ctx s0 ρ l.env)
  | .fact none goal => goal.bounded nvars ∧ goal.valid ctx s0 ρ
  | .fact (some _) _ => True

/-- What is owed, as a statement. -/
def Owed.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (st : State) (m : Listed) : Owed → Prop
  | .part lo hi => ∀ j : Nat, ev ρ lo ≤ m.o + (m.list.eb * j : Nat) → m.o + ((m.list.eb * j : Nat) : Int) < ev ρ hi → m.right ctx s0 ρ st j
  | .element j => ∀ k : Nat, ev ρ j = k → m.right ctx s0 ρ st k
  | .run _ j size => ∀ i : Nat, i < size → ∀ k : Nat, ev ρ j + i = k → m.right ctx s0 ρ st k
  | .alike l j => ∀ k v : Nat, ev ρ j = k → v < 256 ^ m.list.eb → l.elem ctx s0 ρ k v → m.list.elem ctx s0 ρ k v
  | .fact none goal => goal.holds ctx s0 ρ
  | .fact (some s) goal => ∀ ρ', Holds ctx s0 ρ' s st → WF ctx s → goal.bounded s.nvars → goal.valid ctx s0 ρ' → goal.holds ctx s0 ρ'

theorem Listed.Ok.agree {ρ ρ' : Nat → Int} {n n' : Nat} {ctx : Ctx} {s0 : State} {m : Listed} (a : Agree n ρ ρ') (le : n ≤ n')
    (h : m.Ok ctx s0 ρ n) : m.Ok ctx s0 ρ' n' :=
  ⟨h.width, h.bounded.mono le, h.valid.agree h.bounded a⟩

theorem Listed.right_agree {ρ ρ' : Nat → Int} {n : Nat} {ctx : Ctx} {s0 st : State} {m : Listed} (hb : EnvB n m.list.env) (a : Agree n ρ ρ') {j : Nat} :
    m.right ctx s0 ρ st j ↔ m.right ctx s0 ρ' st j := by
  unfold Listed.right; simp only [Each.elem_agree (ctx := ctx) (s0 := s0) hb a]

theorem Owed.wf_agree {ρ ρ' : Nat → Int} {n n' : Nat} {ctx : Ctx} {s0 : State} {m : Listed} {o : Owed} (a : Agree n ρ ρ') (le : n ≤ n')
    (h : o.wf ctx s0 ρ n m) : o.wf ctx s0 ρ' n' m := by
  cases o with
  | part lo hi => exact ⟨bounded_mono le h.1, bounded_mono le h.2.1, by rw [← ev_agree h.2.1 a]; exact h.2.2⟩
  | element j => exact bounded_mono le h
  | run v j size => exact ⟨bounded_mono le h.1, h.2⟩
  | alike l j => exact ⟨bounded_mono le h.1, h.2.1.mono le, h.2.2.1.agree h.2.1 a, by rw [← semEnv_agree h.2.1 a]; exact h.2.2.2⟩
  | fact within goal =>
    cases within with
    | none => exact ⟨SFact.bounded_mono le h.1, SFact.valid_agree h.1 a h.2⟩
    | some _ => trivial

theorem Owed.holds_agree {ρ ρ' : Nat → Int} {n : Nat} {ctx : Ctx} {s0 st : State} {m : Listed} (hb : EnvB n m.list.env) {o : Owed} (a : Agree n ρ ρ')
    (w : o.wf ctx s0 ρ n m) (h : o.holds ctx s0 ρ st m) : o.holds ctx s0 ρ' st m := by
  cases o with
  | part lo hi => exact fun j h1 h2 => (Listed.right_agree hb a).mp (h j (by rw [ev_agree w.1 a]; exact h1) (by rw [ev_agree w.2.1 a]; exact h2))
  | element j => exact fun k hk => (Listed.right_agree hb a).mp (h k (by rw [ev_agree w a]; exact hk))
  | run v j size => exact fun i hi k hk => (Listed.right_agree hb a).mp (h i hi k (by rw [ev_agree w.1 a]; exact hk))
  | alike l j => exact fun k v hk small e => (Each.elem_agree hb a).mp (h k v (by rw [ev_agree w.1 a]; exact hk) small ((Each.elem_agree w.2.1 a).mpr e))
  | fact within goal =>
    cases within with
    | none => exact SFact.holds_agree w.1 a h
    | some _ => exact h

theorem Owed.wf_back {ρ ρ' : Nat → Int} {n : Nat} {ctx : Ctx} {s0 st : State} {m : Listed} (hb : EnvB n m.list.env) {o : Owed} (a : Agree n ρ ρ')
    (w : o.wf ctx s0 ρ n m) (h : o.holds ctx s0 ρ' st m) : o.holds ctx s0 ρ st m :=
  Owed.holds_agree hb (Agree.symm a) (Owed.wf_agree a (Nat.le_refl _) w) h

/-- All that is owed by a comparison of an element are facts, each in a state of its own. -/
theorem sameElement_facts {ctx : Ctx} {m : Each} {idx : Row} {x : SRes} {s : Sym} {owed : List Owed} {items rest : Items} (h : sameElement ctx m idx x s items = .ok (owed, rest)) :
    ∀ o ∈ owed, ∃ s' g, o = .fact (some s') g := by
  unfold sameElement at h
  obtain ⟨⟨resE, s5⟩, _, _, h⟩ := V.bind_ok h
  dsimp only at h
  vsplit at h
  · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h1 _; subst h1; exact fun _ m => nomatch m
  · have := V.pure_ok h; injection this with h1 _; subst h1; exact fun o m => ⟨_, _, List.mem_singleton.mp m⟩
  · have := V.pure_ok h; injection this with h1 _; subst h1; exact fun o m => ⟨_, _, List.mem_singleton.mp m⟩
  · have := V.pure_ok h; injection this with h1 _; subst h1; exact fun o m => ⟨_, _, List.mem_singleton.mp m⟩
  · exact (refuse_ok h).elim

/-- It is the number `v`: as such, or as what a definition gives. (Anything else is compared with nothing.) -/
def SRes.gives (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (v : Nat) : SRes → Prop
  | .val (.lin a) => ev ρ a = v
  | .tail c _ => CallValue ctx s0 ρ c (.int v)
  | _ => True

/-- What the names in the text of a list stand for, with the number of an element, where there are more unknowns. -/
theorem env_at {ctx : Ctx} {s0 : State} {names : List (String × SVal)} {x : String} {ρ ρ' : Nat → Int} {m n : Nat} {idx : Row} {j : Nat} (a : Agree m ρ ρ') (le : m ≤ n)
    (hb : bounded m idx) (hj : ev ρ idx = j) (h1 : EnvB m names) (h2 : EnvV ctx s0 ρ names) :
    EnvB n ((x, .lin idx) :: names) ∧ EnvV ctx s0 ρ' ((x, .lin idx) :: names) ∧
      semEnv ctx s0 ρ' ((x, .lin idx) :: names) = (x, .int j) :: semEnv ctx s0 ρ names := by
  refine ⟨fun kv hkv => ?_, fun kv hkv => ?_, ?_⟩
  · rcases List.mem_cons.mp hkv with rfl | hkv
    · exact bounded_mono le hb
    · exact h1.mono le kv hkv
  · rcases List.mem_cons.mp hkv with rfl | hkv
    · trivial
    · exact h2.agree h1 a kv hkv
  · show (x, semv ctx s0 ρ' (.lin idx)) :: semEnv ctx s0 ρ' names = _
    rw [← semEnv_agree h1 a]; simp only [semv]
    rw [← ev_agree hb a, hj]

/-- What the text of a list comes to for one of its elements is that element. -/
theorem Each.at_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {l : Each} {idx : Row} {x : SRes} {s s' : Sym} {items rest : Items}
    {ρ : Nat → Int} {st : State} {j v : Nat} (h : l.at ctx idx s items = .ok ((x, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : bounded s.nvars idx) (hj : ev ρ idx = j) (hbR : EnvB s.nvars l.env) (hvR : EnvV ctx s0 ρ l.env) (hnR : EnvNonneg (semEnv ctx s0 ρ l.env))
    (elem : l.elem ctx s0 ρ j v) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ x.bounded s'.nvars ∧ x.valid ctx s0 ρ' ∧ x.gives ctx s0 ρ' v := by
  unfold Each.at at h
  obtain ⟨b1, v1, e1⟩ := env_at (x := l.x) (Agree.refl _ _) (Nat.le_refl _) hb hj hbR hvR
  have nn : EnvNonneg (semEnv ctx s0 ρ ((l.x, .lin idx) :: l.env)) := by
    rw [e1]
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · simp [Val.nonneg]
    · exact hnR kv hkv
  unfold Each.elem at elem
  obtain ⟨ρ', c, sem, bd, rv⟩ := sevalAssume_sound_v E _ l.b h H wf b1 v1 nn ⟨.int v, by rw [e1]; exact elem, trivial⟩
  rw [(env_at (x := l.x) c.agree c.mono hb hj hbR hvR).2.2] at sem
  refine ⟨ρ', c, bd, rv, ?_⟩
  unfold SRes.gives
  split
  · have := Value.unique sem elem; injection this
  · exact (sem.1 _).mp elem
  · trivial

/-- The number `v` stands at the place of element `j`, and what the comparison leaves to be shown is so: then the element is that number. -/
theorem sameElement_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Each} {idx : Row} {x : SRes} {s : Sym} {owed : List Owed} {items rest : Items}
    {ρ : Nat → Int} {st : State} {j v : Nat} (h : sameElement ctx m idx x s items = .ok (owed, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : bounded s.nvars idx) (hj : ev ρ idx = j) (bd : x.bounded s.nvars) (rv : x.valid ctx s0 ρ) (is : x.gives ctx s0 ρ v)
    (hbE : EnvB s.nvars m.env) (hvE : EnvV ctx s0 ρ m.env) (small : v < 256 ^ m.eb)
    {ρ0 : Nat → Int} {m0 : Listed} (all : ∀ o ∈ owed, o.holds ctx s0 ρ0 st m0) : m.elem ctx s0 ρ j v := by
  unfold sameElement at h
  obtain ⟨⟨resE, s5⟩, _, erE, h⟩ := V.bind_ok h
  obtain ⟨b2, v2, _⟩ := env_at (x := m.x) (Agree.refl _ _) (Nat.le_refl _) hb hj hbE hvE
  obtain ⟨ρ6, c6, semE, bdE, rvE⟩ := seval_sound_v E _ m.b erE H wf b2 v2
  rw [(env_at (x := m.x) c6.agree c6.mono hb hj hbE hvE).2.2] at semE
  unfold Each.elem
  dsimp only at h
  cases x with
  | val sv =>
    cases sv with
    | lin a =>
      have ea : ev ρ6 a = v := by rw [← ev_agree bd c6.agree]; exact is
      cases resE with
      | val sv' =>
        cases sv' with
        | lin b =>
          dsimp only at h
          obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, _⟩ := V.bind_ok h
          have p1 := entail_sound g1 ρ6 c6.holds.facts; have p2 := entail_sound g2 ρ6 c6.holds.facts
          rw [ev_sub] at p1 p2
          simp only [SRes.sem, semv] at semE
          rw [show ev ρ6 b = v by omega] at semE; exact semE
        | _ => exact (refuse_ok h).elim
      | tail c hi =>
        dsimp only at h
        have := V.pure_ok h; injection this with h1 _; subst h1
        have g := all _ (List.mem_singleton.mpr rfl) ρ6 c6.holds c6.wf ⟨bdE, bounded_mono c6.mono bd⟩ rvE
        have g2 := g.2; rw [ea] at g2
        exact (semE.1 _).mpr g2
      | _ => exact (refuse_ok h).elim
    | _ => cases resE <;> exact (refuse_ok h).elim
  | tail c hi =>
    have bc := SCall.bounded_mono c6.mono bd
    have vc := (SCall.valid_agree bd c6.agree).mp rv
    have cv := (CallValue_agree bd c6.agree _).mp is
    cases resE with
    | val sv' =>
      cases sv' with
      | lin a =>
        dsimp only at h
        have := V.pure_ok h; injection this with h1 _; subst h1
        have g := all _ (List.mem_singleton.mpr rfl) ρ6 c6.holds c6.wf ⟨bc, bdE⟩ vc
        have ea : ev ρ6 a = v := by have := CallValue.unique g.2 cv; injection this
        simp only [SRes.sem, semv, ea] at semE; exact semE
      | _ => exact (refuse_ok h).elim
    | tail d hi' =>
      dsimp only at h
      have := V.pure_ok h; injection this with h1 _; subst h1
      have new : ev (fun k => if k = s5.nvars then (v : Int) else ρ6 k) (Lin.var s5.nvars) = v := by rw [ev_var]; simp
      have bv : bounded (s5.nvars + 1) (Lin.var s5.nvars) := bounded_var (Nat.lt_succ_self _)
      have ag' : Agree s5.nvars ρ6 (fun k => if k = s5.nvars then (v : Int) else ρ6 k) := fun k hk => by simp [Nat.ne_of_lt hk]
      have vc := (SCall.valid_agree bc ag').mp vc
      have cv := (CallValue_agree bc ag' _).mp cv
      obtain ⟨ag, H7, wf7⟩ := bumpFresh c6.holds c6.wf (v : Int)
        [Lin.var s5.nvars, Lin.sub (Lin.const (((256 ^ m.eb : Nat) : Int) - 1)) (Lin.var s5.nvars)] [.value c (Lin.var s5.nvars), .definedNat c (some (256 ^ m.eb))]
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact bv
          · rw [List.mem_singleton.mp hm]; exact bounded_sub (bounded_const _ _) bv)
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨SCall.bounded_mono (Nat.le_succ _) bc, bv⟩
          · rw [List.mem_singleton.mp hm]; exact SCall.bounded_mono (Nat.le_succ _) bc)
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · rw [holds_iff, new]; exact Int.natCast_nonneg _
          · rw [List.mem_singleton.mp hm, holds_iff, ev_sub, ev_const, new]; omega)
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨vc, by rw [new]; exact cv⟩
          · rw [List.mem_singleton.mp hm]; exact ⟨vc, v, fun b hb => by injection hb with hb; subst hb; exact small, cv⟩)
      have g := all _ (List.mem_singleton.mpr rfl) _ H7 wf7 ⟨SCall.bounded_mono (Nat.le_succ _) bdE, bv⟩ ((SCall.valid_agree bdE ag).mp rvE)
      have g2 := g.2; rw [new] at g2
      exact (semE.1 _).mpr ((CallValue_agree bdE ag _).mpr g2)
    | _ => exact (refuse_ok h).elim
  | _ => cases resE <;> exact (refuse_ok h).elim

/-- What `f` gives of each of a list. -/
theorem mapV_ok {α β : Type} {f : α → V β} : ∀ {l : List α} {items rest : Items} {bs : List β}, mapV f l items = .ok (bs, rest) →
    ∀ a ∈ l, ∃ b ∈ bs, ∃ i r, f a i = .ok (b, r)
  | [], _, _, _, _, _, m => nomatch m
  | a :: l, items, rest, bs, h, x, m => by
    simp only [mapV] at h
    obtain ⟨b, _, h1, h⟩ := V.bind_ok h
    obtain ⟨bs', _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h3 _; subst h3
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, List.mem_cons_self .., _, _, h1⟩
    · obtain ⟨b', mb, g⟩ := mapV_ok h2 x m
      exact ⟨b', List.mem_cons_of_mem _ mb, g⟩

theorem mapV_from {α β : Type} {f : α → V β} : ∀ {l : List α} {items rest : Items} {bs : List β}, mapV f l items = .ok (bs, rest) →
    ∀ b ∈ bs, ∃ a ∈ l, ∃ i r, f a i = .ok (b, r)
  | [], _, _, _, h, b, m => by simp only [mapV] at h; have := V.pure_ok h; injection this with h1 _; subst h1; cases m
  | a :: l, items, rest, bs, h, x, m => by
    simp only [mapV] at h
    obtain ⟨b, _, h1, h⟩ := V.bind_ok h
    obtain ⟨bs', _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h3 _; subst h3
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a, List.mem_cons_self .., _, _, h1⟩
    · obtain ⟨a', ma, g⟩ := mapV_from h2 x m
      exact ⟨a', List.mem_cons_of_mem _ ma, g⟩

/-- The bytes of an element of which each is the element's own: together they are the element. -/
theorem Listed.right_of {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {st : State} {m : Listed} {j v : Nat} (pos : 0 < m.list.eb) (small : v < 256 ^ m.list.eb)
    (elem : m.list.elem ctx s0 ρ j v) (ins : m.a.inside ctx s0 (m.o + (m.list.eb * j : Nat)))
    (bytes : ∀ r : Nat, r < m.list.eb → (st.mem (m.a.addr ctx s0 (m.o + (m.list.eb * j : Nat) + r))).val = v / 256 ^ r % 256) : m.right ctx s0 ρ st j := by
  refine ⟨v, elem, ?_⟩
  rw [load_bytes st.mem m.list.eb _ v fun k hk => ?_, Nat.mod_eq_of_lt small]
  rw [← E.addr_add ins]; exact bytes k hk

/-- A place is where so many elements of the list end, and so many bytes. -/
theorem Listed.before_spec {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {m : Listed} {s : Sym} {st : State} {t q : Row} {k : Nat} (h : m.before s t = some (q, k))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bt : bounded s.nvars t) :
    bounded s.nvars q ∧ k < m.list.eb ∧ ev ρ t = m.o + (m.list.eb * ev ρ q + k) := by
  have own : ∀ {e : Row}, inElements s.facts m.list.eb (Lin.sub e (Lin.const m.o)) = some (q, k) → bounded s.nvars e →
      bounded s.nvars q ∧ k < m.list.eb ∧ ev ρ e = m.o + (m.list.eb * ev ρ q + k) := fun {e} h be => by
    unfold inElements at h
    have split := ev_splitMod ρ (Lin.sub e (Lin.const m.o)) (m.list.eb : Int)
    have b : bounded s.nvars (Lin.splitMod (Lin.sub e (Lin.const m.o)) (m.list.eb : Int)).1 :=
      Nat.le_trans (strip_length _) (by rw [List.length_map]; exact bounded_sub be (bounded_const _ _))
    generalize Lin.splitMod (Lin.sub e (Lin.const m.o)) (m.list.eb : Int) = qr at h split b
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hk =>
      injection h with h; injection h with e1 e2; subst e1 e2
      have := constOf_sound hc ρ H.facts
      rw [ev_sub, ev_const] at split
      exact ⟨b, by omega, by omega⟩
    · cases h
  unfold Listed.before at h
  dsimp only at h
  split at h
  · next hq => cases h; exact own hq bt
  · obtain ⟨e, me, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · next same =>
      have z := constOf_sound (beq_iff_eq.mp same) ρ H.facts
      rw [ev_sub] at z
      have be : bounded s.nvars e := by
        rcases List.mem_append.mp me with me | me
        · obtain ⟨p, mp, me⟩ := List.mem_flatMap.mp me
          have g := wf.pieces p (List.mem_filter.mp mp).1
          rcases List.mem_cons.mp me with rfl | me
          · exact g.lo
          · rw [List.mem_singleton.mp me]; exact bounded_add g.lo g.len
        · obtain ⟨f, mf, rfl⟩ := List.mem_map.mp me; exact bounded_sub bt (wf.facts f mf)
      obtain ⟨b, lt, e'⟩ := own h be
      exact ⟨b, lt, by omega⟩
    · cases h

private theorem semEnv_lookup (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (v : String) :
    ∀ (env : List (String × SVal)), (semEnv ctx s0 ρ env).lookup v = (env.lookup v).map (semv ctx s0 ρ)
  | [] => rfl
  | (k, val) :: rest => by
    simp only [semEnv, List.map_cons, List.lookup]
    split
    · rfl
    · exact semEnv_lookup ctx s0 ρ v rest

private theorem SVal.sameAs_sem {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts} {a b : SVal}
    (hf : ∀ f ∈ facts, f.holds ρ) (hs : a.sameAs facts b = true) : semv ctx s0 ρ a = semv ctx s0 ρ b := by
  cases a with
  | lin r1 =>
    cases b with
    | lin r2 => simp only [SVal.sameAs] at hs; simp only [semv, plainEq_sound hs ρ hf]
    | _ => simp [SVal.sameAs] at hs
  | _ =>
    cases b with
    | lin _ => simp [SVal.sameAs] at hs
    | _ => simp only [SVal.sameAs, beq_iff_eq] at hs; rw [hs]

private theorem lookup_sameAs {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts}
    (hf : ∀ f ∈ facts, f.holds ρ) {senv1 senv2 : List (String × SVal)} :
    ∀ (b : List (String × String × Val)) (x y : String),
      (match (b.map fun t => (t.1, t.2.1)).find? fun p => p.1 == x || p.2 == y with
        | some (a, c) => a == x && c == y
        | none => match senv1.lookup x, senv2.lookup y with
          | some v1, some v2 => v1.sameAs facts v2
          | none, none => true
          | _, _ => false) = true →
      ((b.map fun t => (t.1, t.2.2)) ++ semEnv ctx s0 ρ senv1).lookup x =
      ((b.map fun t => (t.2.1, t.2.2)) ++ semEnv ctx s0 ρ senv2).lookup y
  | [], x, y, h => by
    simp only [List.map_nil, List.find?_nil, List.nil_append, semEnv_lookup] at h ⊢
    cases h1 : senv1.lookup x <;> cases h2 : senv2.lookup y <;> simp only [h1, h2] at h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (SVal.sameAs_sem hf h)
  | (a, c, v) :: rest, x, y, h => by
    simp only [List.map_cons, List.find?_cons, List.cons_append, List.lookup] at h ⊢
    cases hcond : (a == x || c == y) with
    | true =>
      rw [hcond] at h; dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [beq_self_eq_true]
    | false =>
      rw [hcond] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcond
      have h1 : (x == a) = false := beq_false_of_ne (Ne.symm hcond.1)
      have h2 : (y == c) = false := beq_false_of_ne (Ne.symm hcond.2)
      simp only [h1, h2]
      exact lookup_sameAs hf rest x y h

private theorem evalEach_congr {f g : Int → Option Val} (h : ∀ i, f i = g i) :
    ∀ (n : Nat) (lo : Int), evalEach f n lo = evalEach g n lo
  | 0, _ => rfl
  | n + 1, lo => by simp only [evalEach, h lo, evalEach_congr h n (lo + 1)]

private theorem evalSpec_sameAs {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts}
    (hf : ∀ f ∈ facts, f.holds ρ) {senv1 senv2 : List (String × SVal)} :
    ∀ (fuel : Nat) (b : List (String × String × Val)) (e1 e2 : SExpr),
      SExpr.sameAs facts senv1 senv2 (b.map fun t => (t.1, t.2.1)) e1 e2 = true →
      evalSpec ctx.defs fuel ((b.map fun t => (t.1, t.2.2)) ++ semEnv ctx s0 ρ senv1) e1 =
      evalSpec ctx.defs fuel ((b.map fun t => (t.2.1, t.2.2)) ++ semEnv ctx s0 ρ senv2) e2 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    have ihList : ∀ (b : List (String × String × Val)) (a1 a2 : SExpr),
        SExpr.sameAs facts senv1 senv2 (b.map fun t => (t.1, t.2.1)) a1 a2 = true →
        evalList (evalSpec ctx.defs fuel ((b.map fun t => (t.1, t.2.2)) ++ semEnv ctx s0 ρ senv1)) a1 =
        evalList (evalSpec ctx.defs fuel ((b.map fun t => (t.2.1, t.2.2)) ++ semEnv ctx s0 ρ senv2)) a2 := by
      intro b a1
      induction a1 with
      | nil =>
        intro a2 h; cases a2 <;> first | (simp [SExpr.sameAs] at h; done) | rfl
      | cons x1 r1 _ ihr =>
        intro a2 h; cases a2 <;> first | (simp [SExpr.sameAs] at h; done) | simp only [SExpr.sameAs] at h
        simp only [Bool.and_eq_true] at h
        simp only [evalList, ih b x1 _ h.1, ihr _ h.2]
      | _ =>
        intro a2 h; cases a2 <;> first | (simp [SExpr.sameAs] at h; done) | rfl
    intro b e1 e2 h
    cases e1 <;> cases e2 <;> first | (simp [SExpr.sameAs] at h; done) | simp only [SExpr.sameAs] at h
    case num.num n1 n2 => simp only [beq_iff_eq] at h; subst h; rfl
    case nil.nil => rfl
    case name.name x y => exact lookup_sameAs hf b x y h
    case bin.bin o1 a1 b1 o2 a2 b2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      simp only [evalSpec, ih b a1 a2 ha, ih b b1 b2 hb]
    case ifx.ifx c1 a1 b1 c2 a2 b2 =>
      simp only [Bool.and_eq_true] at h
      simp only [evalSpec, ih b c1 c2 h.1.1, ih b a1 a2 h.1.2, ih b b1 b2 h.2]
    case index.index a1 i1 a2 i2 =>
      simp only [Bool.and_eq_true] at h
      simp only [evalSpec, ih b a1 a2 h.1, ih b i1 i2 h.2]
    case call.call f1 a1 f2 a2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ha⟩ := h
      simp only [evalSpec, ihList b a1 a2 ha]
    case list.list a1 a2 => simp only [evalSpec, ihList b a1 a2 h]
    case cons.cons => rfl
    case letx.letx x1 r1 bd1 x2 r2 bd2 =>
      simp only [Bool.and_eq_true] at h
      simp only [evalSpec, ih b r1 r2 h.1]
      cases evalSpec ctx.defs fuel ((b.map fun t => (t.2.1, t.2.2)) ++ semEnv ctx s0 ρ senv2) r2 with
      | none => rfl
      | some v => exact ih ((x1, x2, v) :: b) bd1 bd2 h.2
    case each.each bd1 x1 lo1 hi1 bd2 x2 lo2 hi2 =>
      simp only [Bool.and_eq_true] at h
      simp only [evalSpec, ih b lo1 lo2 h.1.1, ih b hi1 hi2 h.1.2]
      cases evalSpec ctx.defs fuel ((b.map fun t => (t.2.1, t.2.2)) ++ semEnv ctx s0 ρ senv2) lo2 with
      | none => rfl
      | some vlo =>
        cases vlo with
        | int lo =>
          cases evalSpec ctx.defs fuel ((b.map fun t => (t.2.1, t.2.2)) ++ semEnv ctx s0 ρ senv2) hi2 with
          | none => rfl
          | some vhi =>
            cases vhi with
            | int hi =>
              exact congrArg (Option.map Val.list) (evalEach_congr (fun i => ih ((x1, x2, .int i) :: b) bd1 bd2 h.2) _ _)
            | _ => rfl
        | _ => rfl
    case slice.slice a1 lo1 hi1 a2 lo2 hi2 =>
      simp only [Bool.and_eq_true] at h
      simp only [evalSpec, ih b a1 a2 h.1.1, ih b lo1 lo2 h.1.2, ih b hi1 hi2 h.2]
    case withx.withx a1 p1 a2 p2 =>
      simp only [Bool.and_eq_true] at h
      simp only [evalSpec, ih b a1 a2 h.1, ihList b p1 p2 h.2]

private theorem Each.sameAs_elem {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts} {l m : Each}
    (hf : ∀ f ∈ facts, f.holds ρ) (hs : l.sameAs facts m = true) {j v : Nat} :
    l.elem ctx s0 ρ j v → m.elem ctx s0 ρ j v := by
  simp only [Each.sameAs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  intro ⟨fuel, hev⟩
  refine ⟨fuel, ?_⟩
  have hag := evalSpec_sameAs (ctx := ctx) (s0 := s0) (ρ := ρ) hf fuel [(l.x, m.x, .int j)] l.b m.b hs.2
  exact hag.symm.trans hev

/-- One stretch: what is left owed speaks of what is there, and where it is so, the elements that begin in the stretch stand at their places. -/
theorem Listed.stretch_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Listed} {s : Sym} {t : Stretch} {owed : List Owed}
    {items rest : Items} {ρ : Nat → Int} {st : State} (h : m.stretch ctx s t items = .ok (owed, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ok : m.Ok ctx s0 ρ s.nvars)
    (blo : bounded s.nvars t.lo) (bhi : bounded s.nvars t.hi) (fit : ev ρ t.hi ≤ m.o + (m.list.n * m.list.eb : Nat)) (from_ : ∀ q, t.piece = some q → q ∈ s.mem ∧ q.area = m.a)
    (new : ∀ q, t.piece = some q → ∀ x, ev ρ t.lo ≤ x → x < ev ρ t.hi → newest ρ m.a x s.mem = some q) :
    (∀ o ∈ owed, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ owed, o.holds ctx s0 ρ st m) →
      ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) → m.o + ((m.list.eb * j : Nat) : Int) < ev ρ t.hi → m.right ctx s0 ρ st j) := by
  have pos : 0 < m.list.eb := by have := ok.width; omega
  have ipos : (0 : Int) < (m.list.eb : Int) := by omega
  unfold Listed.stretch at h
  cases hp : t.piece with
  | none =>
    rw [hp] at h; dsimp only at h
    split at h
    · exact (refuse_ok h).elim
    obtain ⟨_, _, g, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h1 _; subst h1
    have e := (tightenRow_holds_iff _ ρ).mp (entail_sound g ρ H.facts)
    rw [holds_iff, ev_sub] at e
    exact ⟨fun _ m => (nomatch m), fun _ j h1 h2 => by omega⟩
  | some pc =>
    have from_ := from_ pc hp; have new := new pc hp
    rw [hp] at h
    cases hr : m.before s t.lo with
    | none => rw [hr] at h; dsimp only at h; exact (refuse_ok h).elim
    | some lo =>
    cases ho : m.before s t.hi with
    | none => rw [hr, ho] at h; dsimp only at h; exact (refuse_ok h).elim
    | some hi =>
    obtain ⟨q, rk⟩ := lo; obtain ⟨z, ok'⟩ := hi
    rw [hr, ho] at h; dsimp only at h
    obtain ⟨blq, r2, slo⟩ := m.before_spec hr H wf blo; obtain ⟨bz, o2, shi⟩ := m.before_spec ho H wf bhi
    -- the first element that begins in the stretch
    have bf : bounded s.nvars (if rk = 0 then q else Lin.add q (Lin.const 1)) := by split; · exact blq
                                                                                    · exact bounded_add blq (bounded_const _ _)
    have ef : ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) → ev ρ (if rk = 0 then q else Lin.add q (Lin.const 1)) ≤ j := fun j hj => by
      rw [slo, Int.natCast_mul] at hj
      split
      · next h0 => subst h0; exact Int.le_of_mul_le_mul_left (by omega) ipos
      · next h0 =>
        rw [ev_add, ev_const]
        have : ev ρ q < j := Int.lt_of_mul_lt_mul_left (a := (m.list.eb : Int)) (by omega) (by omega)
        omega
    generalize (if rk = 0 then q else Lin.add q (Lin.const 1)) = first at h bf ef
    have ez : ∀ j : Nat, m.o + ((m.list.eb * j : Nat) : Int) < ev ρ t.hi → (j : Int) < ev ρ z ∨ ((j : Int) = ev ρ z ∧ ok' ≠ 0) := fun j hj => by
      rw [shi, Int.natCast_mul] at hj
      by_cases g : (j : Int) < ev ρ z
      · exact Or.inl g
      · right
        have : (j : Int) < ev ρ z + 1 := Int.lt_of_mul_lt_mul_left (a := (m.list.eb : Int)) (by rw [Int.mul_add]; omega) (by omega)
        have e : (j : Int) = ev ρ z := by omega
        exact ⟨e, by rintro rfl; rw [e] at hj; omega⟩
    -- the one that reaches beyond is shown by itself
    have last : ∀ {l : List Owed}, l = (if (decide (ok' = 0) || (constOf s.facts (Lin.sub z first)).any fun x => decide (x < 0)) = true then [] else [Owed.element z]) →
        (∀ o ∈ l, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ l, o.holds ctx s0 ρ st m) → ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) → (j : Int) = ev ρ z → ok' ≠ 0 → m.right ctx s0 ρ st j) := by
      rintro l rfl
      split
      · next hc =>
        refine ⟨fun _ m => (nomatch m), fun _ j h1 h2 h3 => ?_⟩
        rcases Bool.or_eq_true .. ▸ hc with hc | hc
        · exact absurd (of_decide_eq_true hc) h3
        · cases hco : constOf s.facts (Lin.sub z first) with
          | none => rw [hco] at hc; cases hc
          | some d =>
            rw [hco] at hc
            have := constOf_sound hco ρ H.facts; rw [ev_sub] at this
            have := of_decide_eq_true hc; have := ef j h1; omega
      · refine ⟨fun o hm => by rw [List.mem_singleton.mp hm]; exact bz, fun all j _ h2 _ => ?_⟩
        exact all _ (List.mem_singleton.mpr rfl) j (by omega)
    generalize hl : (if (decide (ok' = 0) || (constOf s.facts (Lin.sub z first)).any fun x => decide (x < 0)) = true then [] else [Owed.element z]) = l at h
    obtain ⟨lw, lh⟩ := last hl.symm
    -- so it is enough to show those that end in the stretch too
    have rest_ : ∀ {l' : List Owed}, (∀ o ∈ l', o.wf ctx s0 ρ s.nvars m) → ((∀ o ∈ l', o.holds ctx s0 ρ st m) → ∀ j : Nat, ev ρ first ≤ j → (j : Int) < ev ρ z →
          j < m.list.n → (∀ r : Nat, r < m.list.eb → ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) + r ∧ m.o + ((m.list.eb * j : Nat) : Int) + r < ev ρ t.hi) → m.right ctx s0 ρ st j) →
        (∀ o ∈ l' ++ l, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ l' ++ l, o.holds ctx s0 ρ st m) →
          ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) → m.o + ((m.list.eb * j : Nat) : Int) < ev ρ t.hi → m.right ctx s0 ρ st j) := fun {l'} w g => by
      refine ⟨fun o ho => (List.mem_append.mp ho).elim (w o) (lw o), fun all j h1 h2 => ?_⟩
      have lt : j < m.list.n := by
        have : m.list.eb * j < m.list.eb * m.list.n := by rw [Nat.mul_comm m.list.eb m.list.n]; omega
        exact Nat.lt_of_mul_lt_mul_left this
      rcases ez j h2 with g1 | ⟨g1, g2⟩
      · refine g (fun o ho => all o (List.mem_append_left _ ho)) j (ef j h1) g1 lt fun r hr => ⟨by omega, ?_⟩
        have : (m.list.eb : Int) * (j + 1) ≤ m.list.eb * ev ρ z := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_add, Int.mul_one] at this
        rw [shi, Int.natCast_mul]; omega
      · exact lh (fun o ho => all o (List.mem_append_right _ ho)) j h1 g1 g2
    have good := H.pieces.good pc from_.1
    -- what a list says of an element that lies in the stretch
    have said : ∀ {y : Says} {l : Each} {st' : Row}, y ∈ pc.says → y.list? ctx = some (l, st') → st' = Lin.const m.o → l.eb = m.list.eb → ∀ j : Nat, j < l.n →
        (∀ r : Nat, r < m.list.eb → ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) + r ∧ m.o + ((m.list.eb * j : Nat) : Int) + r < ev ρ t.hi) →
        ∃ v, v < 256 ^ m.list.eb ∧ l.elem ctx s0 ρ j v ∧ m.a.inside ctx s0 (m.o + (m.list.eb * j : Nat)) ∧
          ∀ r : Nat, r < m.list.eb → (st.mem (m.a.addr ctx s0 (m.o + (m.list.eb * j : Nat) + r))).val = v / 256 ^ r % 256 := fun {y l st'} my hy h0 he j hj hin => by
      subst h0
      obtain ⟨_, _, _, elems⟩ := Says.list?_sound my hy good
      rw [he] at elems
      have b0 := hin 0 pos
      have n0 := new _ b0.1 b0.2
      have hh := (newest_mem n0).2.2
      obtain ⟨v, small, ev', bytes⟩ := elems j hj ⟨0, pos, by rw [ev_const]; omega, by rw [ev_const]; omega⟩
      have so := fun r hr => H.pieces.so m.a (m.o + (m.list.eb * j : Nat) + (r : Nat)) pc (new _ (hin r hr).1 (hin r hr).2)
      refine ⟨v, small, ev', ?_, fun r hr => ?_⟩
      · have := (so 0 pos).inside (Or.inl (List.ne_nil_of_mem my)); rwa [from_.2, Int.ofNat_zero, Int.add_zero] at this
      · have := bytes (T := s.terms) (lo := ev ρ pc.lo) (c := (st.mem (pc.area.addr ctx s0 (m.o + (m.list.eb * j : Nat) + (r : Nat)))).val) hr (by rw [ev_const]; omega) (so r hr).says
        rwa [from_.2] at this
    -- one unknown that stands for each of those that end in the stretch too
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have own := fun (k : Nat) (g1 : ev ρ first ≤ k) (g2 : (k : Int) < ev ρ z) (lt : k < m.list.n) =>
      have new' : ev (fun i => if i = s.nvars then (k : Int) else ρ i) (Lin.var s.nvars) = k := by rw [ev_var]; simp
      have ag' : Agree s.nvars ρ (fun i => if i = s.nvars then (k : Int) else ρ i) := fun i hi => by simp [Nat.ne_of_lt hi]
      bumpFresh H wf (k : Int)
        [Lin.var s.nvars, Lin.sub (Lin.const ((m.list.n : Int) - 1)) (Lin.var s.nvars), Lin.sub (Lin.var s.nvars) first, Lin.sub (Lin.sub z (Lin.var s.nvars)) (Lin.const 1)] []
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact bv
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact bounded_sub (bounded_const _ _) bv
            · rcases List.mem_cons.mp hf with rfl | hf
              · exact bounded_sub bv (bounded_mono le bf)
              · rw [List.mem_singleton.mp hf]; exact bounded_sub (bounded_sub (bounded_mono le bz) bv) (bounded_const _ _))
        (fun _ hf => nomatch hf)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · rw [holds_iff, new']; exact Int.natCast_nonneg _
          · rcases List.mem_cons.mp hf with rfl | hf
            · rw [holds_iff, ev_sub, ev_const, new']; omega
            · rcases List.mem_cons.mp hf with rfl | hf
              · rw [holds_iff, ev_sub, new', ← ev_agree bf ag']; omega
              · rw [List.mem_singleton.mp hf, holds_iff, ev_sub, ev_sub, ev_const, new', ← ev_agree bz ag']; omega)
        (fun _ hf => nomatch hf)
    have one_ : ∀ {x : SRes} {s' : Sym} {one : List Owed} {i i' : Items}, sameElement ctx m.list (Lin.var s.nvars) x s' i = .ok (one, i') →
        (∀ k : Nat, ev ρ first ≤ k → (k : Int) < ev ρ z → k < m.list.n →
          (∀ r : Nat, r < m.list.eb → ev ρ t.lo ≤ m.o + (m.list.eb * k : Nat) + r ∧ m.o + ((m.list.eb * k : Nat) : Int) + r < ev ρ t.hi) →
          ∃ (v : Nat) (ρ' : Nat → Int), v < 256 ^ m.list.eb ∧ (m.list.elem ctx s0 ρ k v → m.right ctx s0 ρ st k) ∧ Agree s.nvars ρ ρ' ∧ s.nvars + 1 ≤ s'.nvars ∧
            ev ρ' (Lin.var s.nvars) = k ∧ Holds ctx s0 ρ' s' st ∧ WF ctx s' ∧ x.bounded s'.nvars ∧ x.valid ctx s0 ρ' ∧ x.gives ctx s0 ρ' v) →
        (∀ o ∈ one ++ l, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ one ++ l, o.holds ctx s0 ρ st m) →
          ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.list.eb * j : Nat) → m.o + ((m.list.eb * j : Nat) : Int) < ev ρ t.hi → m.right ctx s0 ρ st j) := fun h1 g => by
      have facts := sameElement_facts h1
      refine rest_ (fun o ho => by obtain ⟨_, _, rfl⟩ := facts o ho; trivial) fun all k g1 g2 lt hin => ?_
      obtain ⟨v, ρ', small, right, ag, mono, ek, H', wf', bd, rv, is⟩ := g k g1 g2 lt hin
      exact right ((Each.elem_agree ok.bounded ag).mpr (sameElement_sound E h1 H' wf' (bounded_mono mono bv) ek bd rv is
        (ok.bounded.mono (Nat.le_trans le mono)) (ok.valid.agree ok.bounded ag) small all))
    vsplit at h
    · next hc =>
      have := V.pure_ok h; injection this with h1 _; subst h1
      refine rest_ (l' := []) (fun _ m => (nomatch m)) fun _ j _ _ lt hin => ?_
      obtain ⟨y, my, hy⟩ := List.any_eq_true.mp hc
      cases hyl : y.list? ctx with
      | none => simp [hyl] at hy
      | some pair =>
        obtain ⟨ly, sty⟩ := pair
        simp only [hyl, Option.any_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hy
        rcases hy.1 with rfl | ⟨_, hsame⟩
        · obtain ⟨v, small, el, ins, bytes⟩ := said my hyl hy.2 rfl j lt hin
          exact Listed.right_of E pos small el ins bytes
        · have hmeta := hsame
          simp only [Each.sameAs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmeta
          obtain ⟨v, small, el, ins, bytes⟩ := said my hyl hy.2 hmeta.1.1 j (Nat.lt_of_lt_of_le lt hmeta.1.2) hin
          exact Listed.right_of E pos small (Each.sameAs_elem H.facts hsame el) ins bytes
    · vsplit at h
      · next n _ hn =>
          have en := constOf_sound hn ρ H.facts; rw [ev_sub] at en
          vsplit at h
          · next v _ ha _ hw =>
            have := V.pure_ok h; injection this with h1 _; subst h1
            have pn : 0 < n.toNat := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw; omega
            refine rest_ (l' := [Owed.run v first n.toNat]) (fun o ho => ?_) fun all j h1 h2 _ _ => ?_
            · rw [List.mem_singleton.mp ho]; exact ⟨bf, pn, ha⟩
            · obtain ⟨k, hk⟩ : ∃ k : Nat, (j : Int) = ev ρ first + k := ⟨(j - ev ρ first).toNat, by omega⟩
              exact all _ (List.mem_singleton.mpr rfl) k (by omega) j hk.symm
          have := V.pure_ok h; injection this with h1 _; subst h1
          refine rest_ (fun o ho => ?_) fun all j h1 h2 _ _ => ?_
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho; exact bounded_add bf (bounded_const _ _)
          · -- element `first + k`
            by_cases f0 : 0 ≤ ev ρ first
            · obtain ⟨k, hk⟩ : ∃ k : Nat, (j : Int) = ev ρ first + k := ⟨(j - ev ρ first).toNat, by omega⟩
              exact all _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩) j (by rw [ev_add, ev_const]; omega)
            · obtain ⟨k, hk⟩ : ∃ k : Nat, (j : Int) = ev ρ first + k := ⟨(j - ev ρ first).toNat, by omega⟩
              exact all _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩) j (by rw [ev_add, ev_const]; omega)
      · -- the number that is read there
        obtain ⟨⟨x, s'⟩, _, hx, h⟩ := V.bind_ok h
        obtain ⟨one, _, h1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h2 _; subst h2
        refine one_ h1 fun k g1 g2 lt hin => ?_
        obtain ⟨ag, H1, wf1⟩ := own k g1 g2 lt
        have eo : ev (fun i => if i = s.nvars then (k : Int) else ρ i) (Lin.add (Lin.const m.o) (Lin.scale (m.list.eb : Int) (Lin.var s.nvars))) = m.o + (m.list.eb * k : Nat) := by
          rw [ev_add, ev_const, ev_scale, ev_var, Int.natCast_mul]; simp
        obtain ⟨_, ρ', c, bd, e⟩ := Piece.read_sound (a := m.a) E hx H1 wf1 (bounded_add (bounded_const _ _) (bounded_scale _ bv)) pos fun r hr => by
          rw [eo, newest_agree ag fun q hq => ⟨(wf.pieces q hq).lo, (wf.pieces q hq).len⟩]; exact new _ (hin r hr).1 (hin r hr).2
        refine ⟨_, ρ', load_lt .., fun el => ⟨_, el, rfl⟩, Agree.trans le ag c.agree, c.mono, ?_, c.holds, c.wf, bd, trivial, ?_⟩
        · rw [← ev_agree bv c.agree, ev_var]; simp
        · show ev ρ' x = _; rw [e, eo]
      · next _ l st' hh =>
          obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hh
          obtain ⟨hy, hc⟩ := Option.filter_eq_some_iff.mp hy
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨he, hn⟩, h0⟩, wr⟩, _⟩ := hc
          obtain ⟨_, va, wb, _⟩ := Says.list?_sound my hy good
          have ba := (wb (wf.pieces pc from_.1)).1
          obtain ⟨_, _, hck, h⟩ := V.bind_ok h
          have nn : EnvNonneg (semEnv ctx s0 ρ l.env) := fun kv hkv => by
            obtain ⟨nv, hm, rfl⟩ := List.mem_map.mp hkv
            exact valuesNonneg_sound H hck (fun v hv => by
              obtain ⟨⟨x, v'⟩, m, rfl⟩ := List.mem_map.mp hv
              refine ⟨va _ m, fun l' e => ?_⟩
              have := List.any_eq_false.mp wr _ m
              dsimp only at e this; subst e; exact this rfl) nv.2 (List.mem_map.mpr ⟨nv, hm, rfl⟩)
          obtain ⟨each, _, _, h⟩ := V.bind_ok h
          have done : ∀ {j v : Nat}, v < 256 ^ m.list.eb → m.list.elem ctx s0 ρ j v → m.a.inside ctx s0 (m.o + (m.list.eb * j : Nat)) →
              (∀ r : Nat, r < m.list.eb → (st.mem (m.a.addr ctx s0 (m.o + (m.list.eb * j : Nat) + r))).val = v / 256 ^ r % 256) → m.right ctx s0 ρ st j := fun small el ins bytes => Listed.right_of E pos small el ins bytes
          vsplit at h
          · vsplit at h
            · next n hk =>
              have := V.pure_ok h; injection this with h1 _; subst h1
              have en := constOf_sound (Option.filter_eq_some_iff.mp hk).1 ρ H.facts; rw [ev_sub] at en
              refine rest_ (fun o ho => ?_) fun all k h1 h2 lt hin => ?_
              · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
                exact ⟨bounded_add bf (bounded_const _ _), ba, va, nn⟩
              · obtain ⟨v, small, el, ins, bytes⟩ := said my hy h0 he k (by omega) hin
                obtain ⟨d, hd⟩ : ∃ d : Nat, (k : Int) = ev ρ first + d := ⟨(k - ev ρ first).toNat, by omega⟩
                have g := all _ (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩)
                exact done small (g k v (by rw [ev_add, ev_const]; omega) small el) ins bytes
            · exact (refuse_ok h).elim
          · obtain ⟨⟨x, s'⟩, _, hx, h⟩ := V.bind_ok h
            obtain ⟨one, _, h1, h⟩ := V.bind_ok h
            have := V.pure_ok h; injection this with h2 _; subst h2
            refine one_ h1 fun k g1 g2 lt hin => ?_
            obtain ⟨v, small, el, ins, bytes⟩ := said my hy h0 he k (by omega) hin
            obtain ⟨ag, H1, wf1⟩ := own k g1 g2 lt
            obtain ⟨ρ', c, bd, rv, is⟩ := Each.at_sound E hx H1 wf1 bv (by rw [ev_var]; simp) (ba.mono le) (va.agree ba ag) (by rw [← semEnv_agree ba ag]; exact nn)
              ((Each.elem_agree ba ag).mp el)
            exact ⟨v, ρ', small, fun e => done small e ins bytes, Agree.trans le ag c.agree, c.mono, by rw [← ev_agree bv c.agree, ev_var]; simp, c.holds, c.wf, bd, rv, is⟩

private theorem peelPuts_mutValLen (ctx : Ctx) : ∀ (mv : SVal), mutValLen ctx (peelPuts mv).1 = mutValLen ctx mv
  | .put base _ _ => by simp only [peelPuts]; exact peelPuts_mutValLen ctx base
  | .lin _ | .region _ | .slice _ _ _ | .bool _ | .made _ _ _ _ _ _ | .inRun _ | .inSlice _ _ _ | .mutCall _ _ _ | .items _ => rfl

private theorem peelPuts_props {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv n : Nat} :
    ∀ {mv : SVal} {bs : List Nat},
    mv.bounded nv → mv.valid ctx s0 ρ → mutValLen ctx mv = some n →
    semv ctx s0 ρ mv = .bytes bs → (hblen : bs.length = n) →
    ∃ bs0 : List Nat, ∃ (hlen0 : bs0.length = n), semv ctx s0 ρ (peelPuts mv).1 = .bytes bs0 ∧
      (∀ p ∈ (peelPuts mv).2, bounded nv p.1 ∧ bounded nv p.2 ∧ 0 ≤ ev ρ p.1 ∧ ev ρ p.1 < n) ∧
      (∀ (k : Nat) (hk : k < n), (∀ p ∈ (peelPuts mv).2, (ev ρ p.1).toNat ≠ k) →
        bs[k]'(by rw [hblen]; exact hk) = bs0[k]'(by rw [hlen0]; exact hk))
  | .put baseRow pv vv, bs, hbmv, hval, hml, hsem, hblen => by
    simp only [mutValLen] at hml
    simp only [SVal.valid, hml] at hval
    obtain ⟨hvbase, hp0, hplt, hvv0, hvvlt⟩ := hval
    obtain ⟨bs1, hlen1, _, hsem1⟩ := SVal.mut_bytes hml hvbase
    have hsem_eq : semv ctx s0 ρ (.put baseRow pv vv) = .bytes (bs1.set (ev ρ pv).toNat (ev ρ vv).toNat) := by
      simp only [semv, hsem1, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg hvv0]
    rw [hsem_eq] at hsem
    have hbs : bs1.set (ev ρ pv).toNat (ev ρ vv).toNat = bs := Val.bytes_inj hsem
    obtain ⟨bs0, hlen0, hsem0, hmem0, hunt0⟩ := peelPuts_props hbmv.1 hvbase hml hsem1 hlen1
    refine ⟨bs0, hlen0, by simp only [peelPuts]; exact hsem0, ?_, ?_⟩
    · intro p mp
      simp only [peelPuts, List.mem_cons] at mp
      rcases mp with rfl | mp
      · exact ⟨hbmv.2.1, hbmv.2.2, hp0, hplt⟩
      · exact hmem0 p mp
    · intro k hk hmiss
      have hne : (ev ρ pv).toNat ≠ k := hmiss (pv, vv) (by simp [peelPuts])
      have hmiss' : ∀ p ∈ (peelPuts baseRow).2, (ev ρ p.1).toNat ≠ k :=
        fun p mp => hmiss p (by simp [peelPuts, mp])
      subst hbs
      rw [List.getElem_set_ne hne]
      exact hunt0 k hk hmiss'
  | .inRun w, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩
  | .mutCall _ _ _, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩
  | .region _, bs, _, _, _, hsem, hblen | .slice _ _ _, bs, _, _, _, hsem, hblen | .inSlice _ _ _, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩
  | .lin _, _, _, _, hml, _, _ | .bool _, _, _, _, hml, _, _
  | .items _, _, _, _, hml, _, _ => by cases hml
  | .made _ _ _ _ _ _, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩

/-- What nothing was put into is what is left when what was put is peeled off. -/
private theorem peelPuts_none {v : SVal} (h : (peelPuts v).2 = []) : (peelPuts v).1 = v := by
  cases v <;> first | rfl | simp [peelPuts] at h

private theorem peelPuts_linear_eq (ctx : Ctx) (s0 : State) {ρ : Nat → Int} {facts : Facts}
    (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {mv1 mv2 : SVal} {items rest : Items},
    (peelPuts mv1).1 = (peelPuts mv2).1 →
    mutLinearMatch facts (peelPuts mv1).2 (peelPuts mv2).2 = true →
    entailPutPairs facts (peelPuts mv1).2 (peelPuts mv2).2 items = .ok ((), rest) →
    semv ctx s0 ρ mv1 = semv ctx s0 ρ mv2
  | .put b1 o1 v1, mv2, items, rest, hbase, hlm, hep => by
    cases mv2 with
    | put b2 o2 v2 =>
      simp only [peelPuts] at hbase hlm hep
      simp only [mutLinearMatch, Bool.and_eq_true] at hlm
      obtain ⟨⟨h1, h2⟩, hlm'⟩ := hlm
      simp only [entailPutPairs] at hep
      obtain ⟨_, _, g1, hep⟩ := V.bind_ok hep
      obtain ⟨_, _, g2, hep⟩ := V.bind_ok hep
      have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf
      have e1 := entail_sound g1 ρ hf; have e2 := entail_sound g2 ρ hf
      simp only [ev_sub] at p1 p2 e1 e2
      have ho : ev ρ o1 = ev ρ o2 := by omega
      have hv : ev ρ v1 = ev ρ v2 := by omega
      have ih := peelPuts_linear_eq ctx s0 hf hbase hlm' hep
      simp only [semv, ih, ho, hv]
    | _ => simp [peelPuts, mutLinearMatch] at hlm
  | .lin _, v, _, _, hb, hl, _ | .region _, v, _, _, hb, hl, _ | .slice _ _ _, v, _, _, hb, hl, _ | .bool _, v, _, _, hb, hl, _
  | .made _ _ _ _ _ _, v, _, _, hb, hl, _ | .inRun _, v, _, _, hb, hl, _ | .inSlice _ _ _, v, _, _, hb, hl, _ | .mutCall _ _ _, v, _, _, hb, hl, _
  | .items _, v, _, _, hb, hl, _ => by
    have none : (peelPuts v).2 = [] := by
      cases hp : (peelPuts v).2 with
      | nil => rfl
      | cons _ _ => rw [hp] at hl; simp [peelPuts, mutLinearMatch] at hl
    rw [peelPuts_none none] at hb
    exact congrArg _ hb

private theorem mutEq_fold_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {mv1 mv2 : SVal} {n : Nat} {bs1 bs2 : List Nat}
    (hml1 : mutValLen ctx mv1 = some n) (hml2 : mutValLen ctx mv2 = some n)
    (hlen1 : bs1.length = n) (hlen2 : bs2.length = n) :
    ∀ (ps : List Row) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (fun sCur idx => do
      let (v1, s1) ← readByte ctx (opener ctx DEEP) sCur mv1 idx
      let (v2, s2) ← readByte ctx (opener ctx DEEP) s1 mv2 idx
      entail s2.facts (Lin.sub v1 v2)
      entail s2.facts (Lin.sub v2 v1)
      pure s2) s ps items = .ok (s', rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    mv1.bounded s.nvars → mv2.bounded s.nvars →
    mv1.valid ctx s0 ρ → mv2.valid ctx s0 ρ →
    semv ctx s0 ρ mv1 = .bytes bs1 → semv ctx s0 ρ mv2 = .bytes bs2 →
    (∀ idx ∈ ps, bounded s.nvars idx ∧ 0 ≤ ev ρ idx ∧ ev ρ idx < n) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
      ∀ idx ∈ ps, bs1[(ev ρ idx).toNat]? = bs2[(ev ρ idx).toNat]?
  | [], s, s', items, rest, ρ, st, h, H, wf, _, _, _, _, _, _, _ => by
    simp only [fold] at h
    have hp := V.pure_ok h; injection hp with hs _; subst hs
    exact ⟨ρ, Carried.here H wf, fun _ m => nomatch m⟩
  | idx :: ps, s, s', items, rest, ρ, st, h, H, wf, hb1, hb2, hv1, hv2, hsem1, hsem2, hps => by
    simp only [fold] at h
    obtain ⟨s2, r2, estep, hrest⟩ := V.bind_ok h
    obtain ⟨⟨v1, s1⟩, r1, e1, estep⟩ := V.bind_ok estep
    obtain ⟨⟨v2, s2'⟩, r2', e2, estep⟩ := V.bind_ok estep
    obtain ⟨_, _, g1, estep⟩ := V.bind_ok estep
    obtain ⟨_, _, g2, estep⟩ := V.bind_ok estep
    have hp := V.pure_ok estep; injection hp with hs2 _; subst hs2
    obtain ⟨hbidx, hi0, hilt⟩ := hps idx (List.mem_cons_self ..)
    obtain ⟨bs1', x1, hs1, _, hx1, ρ1, c1, hbv1, hv1_ev⟩ := (readByte_sound E (opener_sound E DEEP) e1 H wf hb1 hbidx hv1 nofun).byte
    have := Val.bytes_inj (hsem1.symm.trans hs1); subst this
    have hb2_1 := SVal.bounded_mono c1.mono hb2
    have hv2_1 := (SVal.valid_agree hb2 c1.agree).mp hv2
    have hsem2_1 : semv ctx s0 ρ1 mv2 = .bytes bs2 := by rw [← semv_agree hb2 c1.agree, hsem2]
    have eidx1 : ev ρ1 idx = ev ρ idx := (ev_agree hbidx c1.agree).symm
    obtain ⟨bs2', x2, hs2, _, hx2, ρ2, c2, hbv2, hv2_ev⟩ := (readByte_sound E (opener_sound E DEEP) e2 c1.holds c1.wf hb2_1 (bounded_mono c1.mono hbidx) hv2_1 nofun).byte
    have := Val.bytes_inj (hsem2_1.symm.trans hs2); subst this
    have p1 := entail_sound g1 ρ2 c2.holds.facts
    have p2 := entail_sound g2 ρ2 c2.holds.facts
    simp only [ev_sub] at p1 p2
    have ev1_2 : ev ρ2 v1 = ev ρ1 v1 := (ev_agree hbv1 c2.agree).symm
    rw [eidx1] at hx2
    have hbit : bs1[(ev ρ idx).toNat]? = bs2[(ev ρ idx).toNat]? := by rw [hx1, hx2]; congr 1; omega
    have c12 := c1.then c2
    have hps' : ∀ q ∈ ps, bounded s2.nvars q ∧ 0 ≤ ev ρ2 q ∧ ev ρ2 q < n := by
      intro q mq
      obtain ⟨hbq, hq0, hqlt⟩ := hps q (List.mem_cons_of_mem _ mq)
      have eq2 : ev ρ2 q = ev ρ q := (ev_agree hbq c12.agree).symm
      exact ⟨bounded_mono c12.mono hbq, by rw [eq2]; exact hq0, by rw [eq2]; exact hqlt⟩
    obtain ⟨ρ3, c3, hrest_eq⟩ := mutEq_fold_sound E hml1 hml2 hlen1 hlen2 ps hrest c2.holds c2.wf
      (SVal.bounded_mono c12.mono hb1) (SVal.bounded_mono c12.mono hb2)
      ((SVal.valid_agree hb1 c12.agree).mp hv1) ((SVal.valid_agree hb2 c12.agree).mp hv2)
      (by rw [← semv_agree hb1 c12.agree, hsem1]) (by rw [← semv_agree hb2 c12.agree, hsem2]) hps'
    refine ⟨ρ3, c12.then c3, fun q mq => ?_⟩
    rcases List.mem_cons.mp mq with rfl | mq
    · exact hbit
    · have hq := hrest_eq q mq
      have eq2 : ev ρ2 q = ev ρ q := (ev_agree (hps q (List.mem_cons_of_mem _ mq)).1 c12.agree).symm
      simpa only [eq2] using hq

theorem mutEq_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {mv1 mv2 : SVal} {n : Nat} {bs1 bs2 : List Nat} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : mutEq ctx s mv1 mv2 items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb1 : mv1.bounded s.nvars) (hb2 : mv2.bounded s.nvars)
    (hv1 : mv1.valid ctx s0 ρ) (hv2 : mv2.valid ctx s0 ρ)
    (hml1 : mutValLen ctx mv1 = some n)
    (hsem1 : semv ctx s0 ρ mv1 = .bytes bs1) (hlen1 : bs1.length = n)
    (hsem2 : semv ctx s0 ρ mv2 = .bytes bs2) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bs1 = bs2 := by
  unfold mutEq at h
  dsimp only at h
  split at h
  · exact (refuse_ok h).elim
  · next hbase_ne =>
    have hbase : (peelPuts mv1).1 = (peelPuts mv2).1 := by
      simpa [bne_iff_ne] using hbase_ne
    have hml2 : mutValLen ctx mv2 = some n := by
      rw [← peelPuts_mutValLen ctx mv2, ← hbase, peelPuts_mutValLen ctx mv1, hml1]
    obtain ⟨bs2', hlen2', _, hsem2'⟩ := SVal.mut_bytes hml2 hv2
    rw [hsem2'] at hsem2
    have hlen2 : bs2.length = n := by rw [← Val.bytes_inj hsem2]; exact hlen2'
    split at h
    · next hlm =>
      obtain ⟨_, _, hep, hpure⟩ := V.bind_ok h
      have hp := V.pure_ok hpure; injection hp with hs _; subst hs
      have hseq := peelPuts_linear_eq ctx s0 H.facts hbase hlm hep
      rw [hsem1, hsem2', Val.bytes_inj hsem2] at hseq
      exact ⟨ρ, Carried.here H wf, Val.bytes_inj hseq⟩
    · next _ =>
      obtain ⟨bs0_1, hlen0_1, hsem0_1, hmem1, hunt1⟩ := peelPuts_props hb1 hv1 hml1 hsem1 hlen1
      obtain ⟨bs0_2, hlen0_2, hsem0_2, hmem2, hunt2⟩ := peelPuts_props hb2 hv2 hml2 (by rw [← Val.bytes_inj hsem2]; exact hsem2') hlen2
      rw [← hbase, hsem0_1] at hsem0_2
      have hbs0_eq : bs0_1 = bs0_2 := Val.bytes_inj hsem0_2
      subst hbs0_eq
      have hps : ∀ idx ∈ (peelPuts mv1).2.map Prod.fst ++ (peelPuts mv2).2.map Prod.fst,
          bounded s.nvars idx ∧ 0 ≤ ev ρ idx ∧ ev ρ idx < n := by
        intro idx midx
        rcases List.mem_append.mp midx with m | m
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp m
          exact ⟨(hmem1 q mq).1, (hmem1 q mq).2.2.1, (hmem1 q mq).2.2.2⟩
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp m
          exact ⟨(hmem2 q mq).1, (hmem2 q mq).2.2.1, (hmem2 q mq).2.2.2⟩
      obtain ⟨ρ', c', heq_touched⟩ := mutEq_fold_sound E hml1 hml2 hlen1 hlen2 _ h H wf hb1 hb2 hv1 hv2 hsem1
        (by rw [← Val.bytes_inj hsem2]; exact hsem2') hps
      refine ⟨ρ', c', ?_⟩
      refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
      by_cases hhit : ∃ idx ∈ (peelPuts mv1).2.map Prod.fst ++ (peelPuts mv2).2.map Prod.fst, (ev ρ idx).toNat = k
      · obtain ⟨idx, midx, hkidx⟩ := hhit
        have hteq := heq_touched idx midx
        rw [hkidx, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hteq
        exact Option.some.inj hteq
      · have hmiss1 : ∀ q ∈ (peelPuts mv1).2, (ev ρ q.1).toNat ≠ k := fun q mq heq =>
          hhit ⟨q.1, List.mem_append_left _ (List.mem_map.mpr ⟨q, mq, rfl⟩), heq⟩
        have hmiss2 : ∀ q ∈ (peelPuts mv2).2, (ev ρ q.1).toNat ≠ k := fun q mq heq =>
          hhit ⟨q.1, List.mem_append_right _ (List.mem_map.mpr ⟨q, mq, rfl⟩), heq⟩
        have e1 := hunt1 k (by omega) hmiss1
        have e2 := hunt2 k (by omega) hmiss2
        exact e1.trans e2.symm

theorem peelPuts_base_props {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv n : Nat} :
    ∀ {mv : SVal}, mv.bounded nv → mv.valid ctx s0 ρ → mutValLen ctx mv = some n →
      (peelPuts mv).1.bounded nv ∧ (peelPuts mv).1.valid ctx s0 ρ ∧ mutValLen ctx (peelPuts mv).1 = some n
  | .put base _ _, hb, hv, hml => peelPuts_base_props (mv := base) hb.1 hv.1 hml
  | .lin _, hb, hv, hml | .region _, hb, hv, hml | .slice _ _ _, hb, hv, hml
  | .bool _, hb, hv, hml | .made _ _ _ _ _ _, hb, hv, hml | .inRun _, hb, hv, hml | .inSlice _ _ _, hb, hv, hml
  | .mutCall _ _ _, hb, hv, hml => ⟨hb, hv, hml⟩

private theorem mutCall_semv_of_args {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {len : Nat} {f : String} {vs' vs : List SVal}
    (hv' : (SVal.mutCall len f vs').valid ctx s0 ρ)
    (heq : semvList ctx s0 ρ vs' = semvList ctx s0 ρ vs) :
    CallValue ctx s0 ρ ⟨f, vs⟩ (semv ctx s0 ρ (.mutCall len f vs')) := by
  simp only [SVal.valid] at hv'
  obtain ⟨_, hfd⟩ := hv'
  cases hd : findDef ctx.defs f with
  | none => simp [hd] at hfd
  | some d =>
    simp only [hd] at hfd
    obtain ⟨_, bs, _, _, hval⟩ := hfd
    unfold CallValue
    rw [hd, ← semvList_eq, ← heq]
    simp only [semv, mutCallBytes_eq hd hval]
    exact hval

/-- What `arg` makes a value of has that value, where the array `base` is as said. -/
private def ArgOk (ctx : Ctx) (s0 : State) (base : SVal) (arg : Sym → SRes → V (SVal × Sym)) : Prop :=
  ∀ {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items} {env : List (String × Val)} {e : SExpr} {ρ : Nat → Int} {st : State},
    arg s res items = .ok ((v, s'), rest) → Holds ctx s0 ρ s st → WF ctx s → base.bounded s.nvars → base.valid ctx s0 ρ →
    res.sem ctx s0 ρ env e → res.bounded s.nvars → res.valid ctx s0 ρ →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs env e (semv ctx s0 ρ' v) ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ'

private theorem throughLets_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {base : SVal} {arg : Sym → SRes → V (SVal × Sym)} (A : ArgOk ctx s0 base arg) :
    ∀ {e : SExpr} {env : List (String × SVal)} {s s' : Sym} {v : SVal} {items rest : Items} {ρ : Nat → Int} {st : State},
    throughLets ctx arg env s e items = .ok ((v, s'), rest) → Holds ctx s0 ρ s st → WF ctx s → base.bounded s.nvars → base.valid ctx s0 ρ → EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs (semEnv ctx s0 ρ' env) e (semv ctx s0 ρ' v) ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' := by
  intro e
  -- one part: worked out, and made a value
  have one : ∀ {e : SExpr} {env : List (String × SVal)} {s s1 s' : Sym} {r : SRes} {v : SVal} {items i1 rest : Items} {ρ : Nat → Int} {st : State},
      seval ctx env s e items = .ok ((r, s1), i1) → arg s1 r i1 = .ok ((v, s'), rest) → Holds ctx s0 ρ s st → WF ctx s → base.bounded s.nvars → base.valid ctx s0 ρ →
      EnvB s.nvars env → EnvV ctx s0 ρ env →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs (semEnv ctx s0 ρ' env) e (semv ctx s0 ρ' v) ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' :=
    fun h1 h2 H wf bB bV hb hv => by
      obtain ⟨ρ1, c1, sem, bd, vd⟩ := seval_sound_v E _ _ h1 H wf hb hv
      obtain ⟨ρ2, c2, val, b, v⟩ := A h2 c1.holds c1.wf (SVal.bounded_mono c1.mono bB) ((SVal.valid_agree bB c1.agree).mp bV) sem bd vd
      exact ⟨ρ2, c1.then c2, by rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact val, b, v⟩
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  subst hn
  intro env s s' v items rest ρ st h H wf bB bV hb hv
  cases e with
  | letx x a body =>
    unfold throughLets at h
    obtain ⟨⟨r, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨w, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ2, c2, val, bw, vw⟩ := one e1 e2 H wf bB bV hb hv
    have hb2 : EnvB s2.nvars ((x, w) :: env) := fun nv m => by cases m with | head => exact bw | tail _ m => exact hb.mono c2.mono nv m
    have hv2 : EnvV ctx s0 ρ2 ((x, w) :: env) := fun nv m => by cases m with | head => exact vw | tail _ m => exact hv.agree hb c2.agree nv m
    obtain ⟨ρ3, c3, val3, b3, v3⟩ := ih (sizeOf body) (by simp only [SExpr.letx.sizeOf_spec]; omega) rfl h c2.holds c2.wf
      (SVal.bounded_mono c2.mono bB) ((SVal.valid_agree bB c2.agree).mp bV) hb2 hv2
    refine ⟨ρ3, c2.then c3, (Value.letx_iff ?_ _).mpr val3, b3, v3⟩
    rw [← semEnv_agree (hb.mono c2.mono) c3.agree, ← semv_agree bw c3.agree]; exact val
  | _ =>
    unfold throughLets at h
    obtain ⟨⟨r, s1⟩, _, e1, h⟩ := V.bind_ok h
    exact one e1 h H wf bB bV hb hv

private theorem evalMutArg_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {actBase : SVal} : ∀ (fuel : Nat), ArgOk ctx s0 actBase (evalMutArg ctx actBase fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' res v items rest env e ρ st h H wf _ _ sem bd rv
    unfold evalMutArg at h
    exact argumentV_sound (opener_sound E DEEP) H wf h sem bd rv
  | succ fuel ih =>
    intro s s' res v items rest env e ρ st h H wf habB habV sem bd rv
    cases res with
    | list _ | bit _ | val _ => unfold evalMutArg at h; exact argumentV_sound (opener_sound E DEEP) H wf h sem bd rv
    | tail c hi =>
      simp only [evalMutArg] at h
      cases hfm : findAnyMutCallIn s.facts c.f c.args actBase with
      | some m =>
        simp only [hfm] at h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
        obtain ⟨_, vs', rfl, hmB, hmV, ha⟩ := findAnyMutCallIn_sound hfm habB habV
        have hcv := mutCall_semv_of_args hmV (mutArgsPlainEq_sound H.facts ha)
        exact ⟨ρ, Carried.here H wf, (sem.1 _).mpr hcv, hmB, hmV⟩
      | none =>
        simp only [hfm] at h
        revert h; generalize hd : Option.filter _ _ = o; intro h
        cases o with
        | none => exact argumentV_sound (opener_sound E DEEP) H wf h sem bd rv
        | some d =>
          obtain ⟨hd, _⟩ := Option.filter_eq_some_iff.mp hd
          obtain ⟨ρ1, c1, val, b, v1⟩ := throughLets_sound E ih h H wf habB habV (fun nv m => bd nv.2 (mem_zip_right m)) (fun nv m => rv nv.2 (mem_zip_right m))
          refine ⟨ρ1, c1, (sem.1 _).mpr ((CallValue_agree bd c1.agree _).mpr ?_), b, v1⟩
          unfold CallValue; rw [hd]; simpa only [semEnv_zip] using val

private theorem evalMutArgList_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {actBase : SVal} {env : List (String × SVal)} :
    ∀ {args : SExpr} {s s' : Sym} {vs : List SVal} {items rest : Items} {ρ : Nat → Int} {st : State},
      evalMutArgList ctx actBase env s args items = .ok ((vs, s'), rest) →
      Holds ctx s0 ρ s st → WF ctx s →
      actBase.bounded s.nvars → actBase.valid ctx s0 ρ →
      EnvB s.nvars env → EnvV ctx s0 ρ env →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
        Values ctx.defs (semEnv ctx s0 ρ' env) args (vs.map (semv ctx s0 ρ')) ∧
        (∀ v ∈ vs, v.bounded s'.nvars) ∧ (∀ v ∈ vs, v.valid ctx s0 ρ')
  | .nil, s, s', vs, items, rest, ρ, st, h, H, wf, _, _, _, _ => by
    unfold evalMutArgList at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
    exact ⟨ρ, Carried.here H wf, ⟨1, rfl⟩, (fun _ m => nomatch m), (fun _ m => nomatch m)⟩
  | .cons a restE, s, s', vs, items, rest, ρ, st, h, H, wf, habB, habV, hb, hv => by
    unfold evalMutArgList at h
    obtain ⟨⟨va, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨vs', s3⟩, _, e3, h⟩ := V.bind_ok h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hvs hs; subst hvs hs
    obtain ⟨ρ1, c1, sa1, ba1, va1⟩ := seval_sound_v E env a e1 H wf hb hv
    have habB1 := SVal.bounded_mono c1.mono habB
    have habV1 := (SVal.valid_agree habB c1.agree).mp habV
    obtain ⟨ρ2, c2, hve2, bv2, vv2⟩ := evalMutArg_sound E DEEP e2 c1.holds c1.wf habB1 habV1 sa1 ba1 va1
    have c12 := c1.then c2
    have hb2 := hb.mono c12.mono
    have hv2 := hv.agree hb c12.agree
    obtain ⟨ρ3, c3, svs3, bvs3, vvs3⟩ := evalMutArgList_sound E e3 c2.holds c2.wf
      (SVal.bounded_mono c2.mono habB1) ((SVal.valid_agree habB1 c2.agree).mp habV1) hb2 hv2
    refine ⟨ρ3, c12.then c3, ?_, ?_, ?_⟩
    · have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) a (semv ctx s0 ρ3 v) := by
        rw [← semEnv_agree (hb.mono c1.mono) (c2.then c3).agree, ← semv_agree bv2 c3.agree]; exact hve2
      obtain ⟨fa, hfa⟩ := hve3; obtain ⟨fr, hfr⟩ := svs3
      refine ⟨max fa fr, ?_⟩
      simp only [List.map_cons, evalList,
        evalSpec_mono ctx.defs fa hfa (max fa fr) (Nat.le_max_left _ _),
        Values.at_least hfr (Nat.le_max_right _ _)]
    · intro x mx; rcases List.mem_cons.mp mx with rfl | mx
      · exact SVal.bounded_mono c3.mono bv2
      · exact bvs3 x mx
    · intro x mx; rcases List.mem_cons.mp mx with rfl | mx
      · exact (SVal.valid_agree bv2 c3.agree).mp vv2
      · exact vvs3 x mx
  | .num _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .name _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .bin _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .ifx _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .index _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .call _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .list _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .letx _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .each _ _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .slice _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .withx _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    unfold evalMutArgList at h; exact (refuse_ok h).elim

/-- Mode-indexed soundness precondition for the shared lazy mutable byte-list evaluator `evalMut`. -/
def MutMode.Ok (ctx : Ctx) (s0 : State) (n : Nat) (ρ : Nat → Int) (s : Sym)
    (env : List (String × SVal)) (e : SExpr) : MutMode → Prop
  | .spec actBase => actBase.bounded s.nvars ∧ actBase.valid ctx s0 ρ ∧ mutValLen ctx actBase = some n
  | .place allowCall =>
    allowCall = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
      Value ctx.defs (semEnv ctx s0 ρ env) e (.bytes bs)

/-- What `evalMut` gives is what the expression `e` is, whose names have the values of `env`: a value of `n` bytes; or a list by its text, which has the
values that `e` has. -/
def Followed.Is (ctx : Ctx) (s0 : State) (n : Nat) (ρ : Nat → Int) (nv : Nat) (env : List (String × Val)) (e : SExpr) : Followed → Prop
  | .inl v => v.bounded nv ∧ v.valid ctx s0 ρ ∧ mutValLen ctx v = some n ∧ Value ctx.defs env e (semv ctx s0 ρ v)
  | .inr (names, x) => EnvB nv names ∧ EnvV ctx s0 ρ names ∧ ∀ v, Value ctx.defs env e v ↔ Value ctx.defs (semEnv ctx s0 ρ names) x v

/-- So it is of another expression with the same values. -/
theorem Followed.Is.of {ctx : Ctx} {s0 : State} {n : Nat} {ρ : Nat → Int} {nv : Nat} {env env1 : List (String × Val)} {e e1 : SExpr} {r : Followed}
    (h : r.Is ctx s0 n ρ nv env1 e1) (same : ∀ v, Value ctx.defs env e v ↔ Value ctx.defs env1 e1 v) : r.Is ctx s0 n ρ nv env e := by
  cases r with
  | inl _ => obtain ⟨b, v, l, val⟩ := h; exact And.intro b (And.intro v (And.intro l ((same _).mpr val)))
  | inr _ => obtain ⟨b, v, val⟩ := h; exact And.intro b (And.intro v fun x => (same x).trans (val x))

/-- `evalMut` is sound: what it gives is what the expression is. -/
theorem evalMut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {n : Nat} :
    ∀ (mode : MutMode) (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {r : Followed}
      {items rest : Items} {ρ : Nat → Int} {st : State},
    evalMut ctx n mode fuel env s e items = .ok ((r, s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    mode.Ok ctx s0 n ρ s env e →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ r.Is ctx s0 n ρ' s'.nvars (semEnv ctx s0 ρ' env) e
  | _, 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp only [evalMut] at h; exact (refuse_ok h).elim
  | mode, fuel + 1, env, s, s', e, r, items, rest, ρ, st, h, H, wf, hb, hv, hok => by
    -- a list by its text
    have aList : (pure (.inr (env, e), s) : V (Followed × Sym)) items = .ok ((r, s'), rest) → ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ r.Is ctx s0 n ρ' s'.nvars (semEnv ctx s0 ρ' env) e := fun h => by
      cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, And.intro hb (And.intro hv fun _ => Iff.rfl)⟩
    cases e with
    | name _ | slice _ _ _ =>
      simp only [evalMut] at h
      obtain ⟨⟨res, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sem, bd, vd⟩ := seval_sound_v E env _ e1 H wf hb hv
      cases res with
      | val v =>
        dsimp only at h
        split at h
        · next hml =>
          have hp := V.pure_ok h; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
          exact ⟨ρ1, c1, And.intro bd (And.intro vd (And.intro (by simpa using hml) sem))⟩
        · exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | letx x rhs body =>
      simp only [evalMut] at h
      obtain ⟨⟨rv, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sr1, br1, vr1⟩ := seval_sound_v E env rhs e1 H wf hb hv
      cases mode with
      | spec actBase =>
        obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
        obtain ⟨habB, habV, habL⟩ := hok
        have habB1 := SVal.bounded_mono c1.mono habB
        have habV1 := (SVal.valid_agree habB c1.agree).mp habV
        obtain ⟨ρ2, c2, hve2, bv2, vv2⟩ := evalMutArg_sound E DEEP e2 c1.holds c1.wf habB1 habV1 sr1 br1 vr1
        have c12 := c1.then c2
        have hb2 := hb.mono c12.mono
        have hv2 := hv.agree hb c12.agree
        have hb2' : EnvB s2.nvars ((x, v) :: env) := fun nv m => by
          cases m with | head => exact bv2 | tail _ m => exact hb2 nv m
        have hv2' : EnvV ctx s0 ρ2 ((x, v) :: env) := fun nv m => by
          cases m with | head => exact vv2 | tail _ m => exact hv2 nv m
        obtain ⟨ρ3, c3, is⟩ := evalMut_sound E (.spec actBase) fuel h c2.holds c2.wf hb2' hv2'
          ⟨SVal.bounded_mono c2.mono habB1, (SVal.valid_agree habB1 c2.agree).mp habV1, habL⟩
        have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) rhs (semv ctx s0 ρ3 v) := by
          rw [← semEnv_agree (hb.mono c1.mono) (c2.then c3).agree, ← semv_agree bv2 c3.agree]; exact hve2
        exact ⟨ρ3, c12.then c3, is.of fun x => Value.letx_iff hve3 x⟩
      | place allowCall =>
        obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
        obtain ⟨ρ2, c2, hve2, bv2, vv2⟩ := argumentV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sr1 br1 vr1
        have c12 := c1.then c2
        have hb2 := hb.mono c12.mono
        have hv2 := hv.agree hb c12.agree
        have hb2' : EnvB s2.nvars ((x, v) :: env) := fun nv m => by
          cases m with | head => exact bv2 | tail _ m => exact hb2 nv m
        have hv2' : EnvV ctx s0 ρ2 ((x, v) :: env) := fun nv m => by
          cases m with | head => exact vv2 | tail _ m => exact hv2 nv m
        have hve2' : Value ctx.defs (semEnv ctx s0 ρ2 env) rhs (semv ctx s0 ρ2 v) := by
          rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact hve2
        have hok2 : (MutMode.place allowCall).Ok ctx s0 n ρ2 s2 ((x, v) :: env) body := fun ha => by
          obtain ⟨bs, hlen, hlt, hv0⟩ := hok ha
          rw [semEnv_agree hb c12.agree] at hv0
          exact ⟨bs, hlen, hlt, (Value.letx_iff hve2' _).mp hv0⟩
        obtain ⟨ρ3, c3, is⟩ := evalMut_sound E (.place allowCall) fuel h c2.holds c2.wf hb2' hv2' hok2
        have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) rhs (semv ctx s0 ρ3 v) := by
          rw [← semEnv_agree hb2 c3.agree, ← semv_agree bv2 c3.agree]; exact hve2'
        exact ⟨ρ3, c12.then c3, is.of fun x => Value.letx_iff hve3 x⟩
    | ifx c a b =>
      simp only [evalMut] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sc1, bc1, vc1⟩ := seval_sound_v E env c e1 H wf hb hv
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      have hokBr : ∀ (t : Bool), Value ctx.defs (semEnv ctx s0 ρ1 env) c (.bool t) →
          mode.Ok ctx s0 n ρ1 s1 env (if t = true then a else b) := fun t hct => by
        cases mode with
        | spec actBase =>
          obtain ⟨habB, habV, habL⟩ := hok
          exact ⟨SVal.bounded_mono c1.mono habB, (SVal.valid_agree habB c1.agree).mp habV, habL⟩
        | place allowCall =>
          intro ha
          obtain ⟨bs, hlen, hlt, hv0⟩ := hok ha
          rw [semEnv_agree hb c1.agree] at hv0
          exact ⟨bs, hlen, hlt, (Value.ifx hct _).mp hv0⟩
      cases cv with
      | list _ | tail _ _ => exact (refuse_ok h).elim
      | val cv =>
        cases cv with
        | bool t =>
          simp only at h
          obtain ⟨ρ2, c2, is⟩ := evalMut_sound E mode fuel h c1.holds c1.wf hb1 hv1 (hokBr t sc1)
          have sc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool t) := by
            rw [← semEnv_agree hb1 c2.agree]; exact sc1
          exact ⟨ρ2, c1.then c2, is.of fun x => Value.ifx sc2 x⟩
        | _ => exact (refuse_ok h).elim
      | bit r =>
        simp only at h
        obtain ⟨lt, _, e2, h⟩ := V.bind_ok h
        have hlt := isBelow_sound e2 ρ1 c1.holds.facts
        rw [ev_const] at hlt
        obtain ⟨hr0, hr1, hvc⟩ := sc1
        have hcond_eq : decide (ev ρ1 r = 1) = !lt := by
          cases lt <;> simp at hlt ⊢ <;> omega
        rw [hcond_eq] at hvc
        have hbr : (if lt = true then b else a) = (if (!lt) = true then a else b) := by cases lt <;> rfl
        have hok1 : mode.Ok ctx s0 n ρ1 s1 env (if lt = true then b else a) := hbr ▸ hokBr (!lt) hvc
        obtain ⟨ρ2, c2, is⟩ := evalMut_sound E mode fuel h c1.holds c1.wf hb1 hv1 hok1
        have hvc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool (!lt)) := by
          rw [← semEnv_agree hb1 c2.agree]; exact hvc
        exact ⟨ρ2, c1.then c2, is.of fun x => by cases lt <;> simpa using Value.ifx hvc2 x⟩
    | withx a puts =>
      simp only [evalMut] at h
      obtain ⟨⟨base, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      have hokBase : (match mode with | .spec ab => MutMode.spec ab | .place _ => MutMode.place false).Ok ctx s0 n ρ s env a := by
        cases mode with
        | spec _ => exact hok
        | place _ => intro hc; cases hc
      obtain ⟨ρ1, c1, is⟩ := evalMut_sound E _ fuel e1 H wf hb hv hokBase
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      obtain ⟨ρ2, c2, sp2, bp2, vp2⟩ := seval_sound_v E env puts e2 c1.holds c1.wf hb1 hv1
      cases base with
      | inr _ => exact (refuse_ok h).elim
      | inl base =>
      obtain ⟨bb1, vb1, hml1, hva1⟩ := is
      cases pv with
      | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
      | list ps =>
        simp only at h
        obtain ⟨⟨mv', s3⟩, _, e3, h⟩ := V.bind_ok h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with hm hs; subst hm hs
        have bb2 := SVal.bounded_mono c2.mono bb1
        have vb2 := (SVal.valid_agree bb1 c2.agree).mp vb1
        obtain ⟨bs, hblen, _, hsem⟩ := SVal.mut_bytes hml1 vb2
        obtain ⟨ρ3, bs', c3, hpa, hsem', _, hbm', hvm', hml'⟩ :=
          applyPuts_sound _ ps (Nat.le_refl _) e3 c2.holds c2.wf hml1 bb2 vb2 hsem hblen bp2
        refine ⟨ρ3, (c1.then c2).then c3, And.intro hbm' (And.intro hvm' (And.intro hml' ?_))⟩
        rw [← semEnv_agree (hb1.mono c2.mono) c3.agree]
        have hva2 : Value ctx.defs (semEnv ctx s0 ρ2 env) a (.list (bs.map fun b : Nat => Val.int b)) := by
          rw [semEnv_agree hb1 c2.agree, semv_agree bb1 c2.agree] at hva1
          simpa only [hsem, Val.bytes] using hva1
        simp only [hsem', Val.bytes]
        exact Value.withx hva2 sp2 hpa
    | call f args =>
      simp only [evalMut] at h
      by_cases hbad : ((f == "len") || own.contains f) = true
      · simp only [hbad, ↓reduceIte] at h; exact aList h
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      have hfl : (f == "len") = false := by cases h1 : (f == "len") <;> simp_all
      have hown : own.contains f = false := by cases h2 : own.contains f <;> simp_all
      cases mode with
      | place allowCall =>
        cases allowCall with
        | false => exact (refuse_ok h).elim
        | true =>
          cases hfd : findDef ctx.defs f with
          | none => simp only [hfd] at h; exact (refuse_ok h).elim
          | some d =>
            simp only [hfd] at h
            obtain ⟨⟨av, s1⟩, _, e1, h⟩ := V.bind_ok h
            obtain ⟨ρ1, c1, sv1, bv1, vv1⟩ := seval_sound_v E env args e1 H wf hb hv
            cases av with
            | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
            | list vs =>
              simp only at h
              by_cases hne : (d.params.length != vs.length) = true
              · simp only [hne, ↓reduceIte] at h; exact (refuse_ok h).elim
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
              have hlen : d.params.length = vs.length := by simpa [bne_iff_ne] using hne
              have hp := V.pure_ok h; injection hp with hp _; injection hp with hm hs; subst hm hs
              obtain ⟨bs, hbs_len, hbs_lt, hv_call⟩ := hok rfl
              rw [semEnv_agree hb c1.agree] at hv_call
              cases hsa : (sameArray d vs).filter fun v => mutValLen ctx v == some n with
              | some w =>
                obtain ⟨hsa, hl⟩ := Option.filter_eq_some_iff.mp hsa
                obtain ⟨m, plen, val⟩ := sameArray_sound (ctx := ctx) (s0 := s0) (ρ := ρ1) hsa
                exact ⟨ρ1, c1, And.intro (bv1 w m) (And.intro (vv1 w m) (And.intro (beq_iff_eq.mp hl) ((Value.call hfl hown hfd (by simp [hlen]) sv1 _).mpr val)))⟩
              | none =>
              have hv_body := (Value.call hfl hown hfd (by simp [hlen]) sv1 (.bytes bs)).mp hv_call
              have hmc_val : (SVal.mutCall n f vs).valid ctx s0 ρ1 := by
                simp only [SVal.valid, hfd]
                refine ⟨SVal.validList_iff.mpr vv1, hlen, bs, hbs_len, hbs_lt, ?_⟩
                rw [semvList_eq]; exact hv_body
              have hmc_sem : semv ctx s0 ρ1 (.mutCall n f vs) = .bytes bs := by
                simp only [semv, semvList_eq, mutCallBytes_eq hfd hv_body]
              refine ⟨ρ1, c1, And.intro (SVal.boundedList_iff.mpr bv1) (And.intro hmc_val (And.intro rfl ?_))⟩
              show Value _ _ _ (semv ctx s0 ρ1 (.mutCall n f vs))
              rw [hmc_sem]; exact hv_call
      | spec actBase =>
        obtain ⟨habB, habV, habL⟩ := hok
        cases hfd : findDef ctx.defs f with
        | none => simp only [hfd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hfd] at h
          obtain ⟨⟨vs, s1⟩, _, e1, h1⟩ := V.bind_ok h
          clear h
          obtain ⟨ρ1, c1, sv1, bv1, vv1⟩ := evalMutArgList_sound E e1 H wf habB habV hb hv
          have habB1 := SVal.bounded_mono c1.mono habB
          have habV1 := (SVal.valid_agree habB c1.agree).mp habV
          by_cases hne : (d.params.length != vs.length) = true
          · simp only [hne, ↓reduceIte] at h1; exact (refuse_ok h1).elim
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
          have hlen : d.params.length = vs.length := by simpa [bne_iff_ne] using hne
          have hunfold : ∀ {it}, evalMut ctx n (.spec actBase) fuel (d.params.zip vs) s1 d.body it = .ok ((r, s'), rest) →
              ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ r.Is ctx s0 n ρ' s'.nvars (semEnv ctx s0 ρ' env) (.call f args) := by
            intro it hu
            have hb_d : EnvB s1.nvars (d.params.zip vs) := fun nv m => bv1 nv.2 (mem_zip_right m)
            have hv_d : EnvV ctx s0 ρ1 (d.params.zip vs) := fun nv m => vv1 nv.2 (mem_zip_right m)
            obtain ⟨ρ2, c2, is⟩ := evalMut_sound E (.spec actBase) fuel hu c1.holds c1.wf hb_d hv_d ⟨habB1, habV1, habL⟩
            have sv2 : Values ctx.defs (semEnv ctx s0 ρ2 env) args (vs.map (semv ctx s0 ρ2)) := by
              have hmap : vs.map (semv ctx s0 ρ2) = vs.map (semv ctx s0 ρ1) :=
                List.map_congr_left fun a ha => (semv_agree (bv1 a ha) c2.agree).symm
              rw [hmap, ← semEnv_agree (hb.mono c1.mono) c2.agree]
              exact sv1
            rw [semEnv_zip] at is
            exact ⟨ρ2, c1.then c2, is.of fun x => Value.call hfl hown hfd (by simp [hlen]) sv2 x⟩
          cases actBase with
          | mutCall n' f' vs' =>
            dsimp only at h1
            by_cases hmatch : (n' == n && f' == f && (vs'.length == vs.length)) = true
            · simp only [hmatch, ↓reduceIte] at h1
              simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨rfl, rfl⟩, _⟩ := hmatch
              by_cases hpe : mutArgsPlainEq s1.facts vs' vs = true
              · simp only [hpe, ↓reduceIte] at h1
                have hp := V.pure_ok h1; injection hp with hp _; injection hp with hm hs; subst hm hs
                have hcv := mutCall_semv_of_args habV1 (mutArgsPlainEq_sound c1.holds.facts hpe)
                unfold CallValue at hcv; rw [hfd] at hcv
                exact ⟨ρ1, c1, And.intro habB1 (And.intro habV1 (And.intro habL ((Value.call hfl hown hfd (by simp [hlen]) sv1 _).mpr hcv)))⟩
              simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h1
              by_cases hpn : mutArgsPlainNeq s1.facts vs' vs = true
              · simp only [hpn, ↓reduceIte] at h1; exact hunfold h1
              simp only [hpn, Bool.false_eq_true, ↓reduceIte] at h1
              obtain ⟨tk, _, _, h2⟩ := V.bind_ok h1
              cases tk with
              | none => cases h2
              | some tok =>
                cases tok with
                | tag tnm k =>
                  cases k with
                  | zero =>
                    change ((if (tnm == "held") = true then _ else if (tnm == "open") = true then _ else _) : V _) _ = _ at h2
                    by_cases ht1 : (tnm == "held") = true
                    · simp only [ht1, ↓reduceIte] at h2
                      obtain ⟨_, _, heq, h3⟩ := V.bind_ok h2
                      have hp := V.pure_ok h3; injection hp with hp _; injection hp with hm hs; subst hm hs
                      have hcv := mutCall_semv_of_args habV1 (mutArgsEq_sound c1.holds.facts heq)
                      unfold CallValue at hcv; rw [hfd] at hcv
                      exact ⟨ρ1, c1, And.intro habB1 (And.intro habV1 (And.intro habL ((Value.call hfl hown hfd (by simp [hlen]) sv1 _).mpr hcv)))⟩
                    simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h2
                    by_cases ht2 : (tnm == "open") = true
                    · simp only [ht2, ↓reduceIte] at h2; exact hunfold h2
                    simp only [ht2, Bool.false_eq_true, ↓reduceIte] at h2; exact (refuse_ok h2).elim
                  | succ _ => exact (refuse_ok h2).elim
                | proof _ | know _ | clear => exact (refuse_ok h2).elim
            · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h1; exact hunfold h1
          | _ => exact hunfold h1
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ =>
      simp only [evalMut] at h; exact aList h

/-- A fact about an element, shown in a state of its own, holds there. -/
theorem showOwn_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {w w' : Sym} {goal : SFact} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : showOwn ctx w goal items = .ok (w', rest)) (H : Holds ctx s0 ρ w st) (wf : WF ctx w) (gb : goal.bounded w.nvars) (gv : goal.valid ctx s0 ρ) :
    goal.holds ctx s0 ρ := by
  unfold showOwn at h
  split at h
  next hs => exact holdsSpec_sound hs H.spec gv
  next =>
    obtain ⟨_, _, g⟩ := byCases_sound (row := none) (G := goal.holds ctx s0 ρ) E (fun _ h => by simp [noRow] at h; exact (refuse_ok h).elim) (fun c h => by
      obtain ⟨ρ2, c2, g⟩ := specGoal_sound E SPEC_FUEL h c.holds c.wf (SFact.bounded_mono c.mono gb) (SFact.valid_agree gb c.agree gv)
      exact ⟨ρ2, c2, SFact.holds_agree gb (Agree.symm (Agree.trans c.mono c.agree c2.agree)) g⟩) CASES_DEPTH (Carried.here H wf) h
    exact g

/-- One thing owed is shown: what is left of it speaks of what is there, and where that is so, it is so itself. -/
theorem Listed.show1_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Listed} {s s' : Sym} {o : Owed} {owed : List Owed}
    {items rest : Items} {ρ : Nat → Int} {st : State} (h : m.show1 ctx s o items = .ok ((owed, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ok : m.Ok ctx s0 ρ s.nvars)
    (ow : o.wf ctx s0 ρ s.nvars m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ o' ∈ owed, o'.wf ctx s0 ρ' s'.nvars m) ∧ ((∀ o' ∈ owed, o'.holds ctx s0 ρ' st m) → o.holds ctx s0 ρ' st m) := by
  have pos : 0 < m.list.eb := by have := ok.width; omega
  cases o with
  | part lo hi =>
    simp only [Listed.show1] at h
    obtain ⟨blo, bhi, fit⟩ := ow
    vsplit at h
    · next t q hf =>
      obtain ⟨_, _, e1, h⟩ := V.bind_ok h
      obtain ⟨_, _, e2, h⟩ := V.bind_ok h
      obtain ⟨t', mt, hq⟩ := List.exists_of_findSome?_eq_some hf
      split at hq
      · cases hq
      obtain ⟨q', found, e⟩ := Option.map_eq_some_iff.mp hq
      injection e with e3 e4; subst e3 e4
      have wq := wf.pieces q' (List.mem_of_find?_eq_some found)
      have ⟨b1, b2, _⟩ := stretches_from (facts := s.facts) (a := m.a) (P := bounded s.nvars) s.mem blo bhi (fun p hp => ⟨(wf.pieces p hp).lo, bounded_add (wf.pieces p hp).lo (wf.pieces p hp).len⟩) t' mt
      have hfin : ∀ {more : List Row} {it' : Items}, (∀ f ∈ more, f.holds ρ ∧ bounded s.nvars f) →
          ((do let m ← pure more; pure ([Owed.part lo hi], { s with facts := [Lin.sub t'.lo q'.lo, Lin.sub q'.hi t'.hi] ++ m ++ s.facts })) : V (List Owed × Sym)) it' = .ok ((owed, s'), rest) →
          ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ o' ∈ owed, o'.wf ctx s0 ρ' s'.nvars m) ∧ ((∀ o' ∈ owed, o'.holds ctx s0 ρ' st m) → (Owed.part lo hi).holds ctx s0 ρ' st m) := by
        intro more it' hmore h'
        obtain ⟨_, _, hm', h'⟩ := V.bind_ok h'; cases V.pure_ok hm'
        have := V.pure_ok h'; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
        have c := carried_addFacts (rows := [Lin.sub t'.lo q'.lo, Lin.sub q'.hi t'.hi] ++ more) (Carried.here H wf)
          (fun f hf => by
            rcases List.mem_append.mp hf with hf | hf
            · exact (List.mem_cons.mp hf).elim (fun e => e ▸ entail_sound e1 ρ H.facts) fun hf => List.mem_singleton.mp hf ▸ entail_sound e2 ρ H.facts
            · exact (hmore f hf).1)
          (fun f hf => by
            rcases List.mem_append.mp hf with hf | hf
            · exact (List.mem_cons.mp hf).elim (fun e => e ▸ bounded_sub b1 wq.lo) fun hf => List.mem_singleton.mp hf ▸ bounded_sub (bounded_add wq.lo wq.len) b2
            · exact (hmore f hf).2)
        exact ⟨ρ, c, fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨blo, bhi, fit⟩, fun all => all _ (List.mem_singleton.mpr rfl)⟩
      split at h
      · exact hfin (more := []) (fun _ m => nomatch m) h
      · obtain ⟨_, _, e3, h⟩ := V.bind_ok h
        exact hfin (fun f hf => by rw [List.mem_singleton.mp hf]; exact ⟨entail_sound e3 ρ H.facts, bounded_sub b2 b1⟩) h
    obtain ⟨parts, _, h1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
    have from_ := stretches_from (facts := s'.facts) (a := m.a) (P := bounded s'.nvars) s'.mem blo bhi fun p hp => ⟨(wf.pieces p hp).lo, bounded_add (wf.pieces p hp).lo (wf.pieces p hp).len⟩
    obtain ⟨s1, s2⟩ := stretches_sound (a := m.a) H.facts s'.mem lo hi
    have each := fun {t : Stretch} {owed : List Owed} {i r' : Items} (mt : t ∈ stretches s'.facts m.a s'.mem lo hi) (ht : m.stretch ctx s' t i = .ok (owed, r')) =>
      Listed.stretch_sound E ht H wf ok (from_ t mt).1 (from_ t mt).2.1 (Int.le_trans (s1 t mt).2.1 fit) (from_ t mt).2.2 (s1 t mt).2.2
    refine ⟨ρ, Carried.here H wf, fun o ho => ?_, fun all j g1 g2 => ?_⟩
    · obtain ⟨l, hl, ho⟩ := List.mem_flatten.mp ho
      obtain ⟨t, mt, i, r', ht⟩ := mapV_from h1 l hl
      exact (each mt ht).1 o ho
    · obtain ⟨t, mt, k1, k2⟩ := s2 _ g1 g2
      obtain ⟨l, hl, i, r', ht⟩ := mapV_ok h1 t mt
      exact (each mt ht).2 (fun o ho => all o (List.mem_flatten.mpr ⟨l, hl, ho⟩)) j k1 k2
  | alike l j =>
    simp only [Listed.show1] at h
    obtain ⟨⟨x, own⟩, _, hx, h⟩ := V.bind_ok h
    obtain ⟨owed', _, h1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
    have facts := sameElement_facts h1
    refine ⟨ρ, Carried.here H wf, fun o ho => by obtain ⟨_, _, rfl⟩ := facts o ho; trivial, fun all k v hk small el => ?_⟩
    obtain ⟨ρ', c, bd, rv, is⟩ := Each.at_sound E hx H wf ow.1 hk ow.2.1 ow.2.2.1 ow.2.2.2 el
    exact (Each.elem_agree ok.bounded c.agree).mpr (sameElement_sound E h1 c.holds c.wf (bounded_mono c.mono ow.1) (by rw [← ev_agree ow.1 c.agree]; exact hk) bd rv is
      (ok.bounded.mono c.mono) (ok.valid.agree ok.bounded c.agree) small all)
  | fact within goal =>
    cases within with
    | some w =>
      simp only [Listed.show1] at h
      obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      refine ⟨ρ, Carried.here H wf, (fun _ m => nomatch m), fun _ ρ' Hw Ww gb gv => ?_⟩
      exact showOwn_sound E h1 Hw Ww gb gv
    | none =>
      simp only [Listed.show1] at h
      obtain ⟨s1, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      obtain ⟨ρ', c, g⟩ := specGoal_sound E SPEC_FUEL h1 H wf ow.1 ow.2
      exact ⟨ρ', c, (fun _ m => nomatch m), fun _ => g⟩
  | element j =>
    simp only [Listed.show1] at h
    obtain ⟨⟨n0, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨res, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨ins, ρ1, c1, bn, en⟩ := loadIn_sound E _ h1 H wf (bounded_add (bounded_const _ _) (bounded_scale _ ow)) pos
    rw [ev_add, ev_const, ev_scale] at en
    have hb : EnvB s1.nvars ((m.list.x, .lin j) :: m.list.env) := fun kv hkv => by
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact bounded_mono c1.mono ow
      · exact ok.bounded.mono c1.mono kv hkv
    have hv : EnvV ctx s0 ρ1 ((m.list.x, .lin j) :: m.list.env) := fun kv hkv => by
      rcases List.mem_cons.mp hkv with rfl | hkv
      · trivial
      · exact ok.valid.agree ok.bounded c1.agree kv hkv
    obtain ⟨ρ2, c2, sem, bd, rv⟩ := seval_sound_v E _ m.list.b h2 c1.holds c1.wf hb hv
    have c12 := c1.then c2
    -- where the element's value is what was read, it stands there
    have done : ∀ {ρ3 : Nat → Int} {s3 : Sym}, Carried ctx s0 ρ2 s2 ρ3 s3 st → Value ctx.defs (semEnv ctx s0 ρ2 ((m.list.x, .lin j) :: m.list.env)) m.list.b (.int (ev ρ1 n0)) →
        ∀ k : Nat, ev ρ3 j = k → m.right ctx s0 ρ3 st k := fun {ρ3 s3} c3 val k hk => by
      have c13 := c12.then c3
      rw [← ev_agree ow c13.agree] at hk
      refine ⟨_, ?_, rfl⟩
      unfold Each.elem
      rw [en, hk, ← Int.natCast_mul] at val
      have e : semEnv ctx s0 ρ2 ((m.list.x, .lin j) :: m.list.env) = (m.list.x, .int k) :: semEnv ctx s0 ρ3 m.list.env := by
        show (m.list.x, semv ctx s0 ρ2 (.lin j)) :: semEnv ctx s0 ρ2 m.list.env = _
        simp only [semv]
        rw [← ev_agree ow c12.agree, hk, ← semEnv_agree ok.bounded c12.agree, semEnv_agree ok.bounded c13.agree]
      rw [e] at val; exact val
    have bn2 := bounded_mono c2.mono bn
    cases res with
    | tail c hi =>
      dsimp only at h
      vsplit at h
      · have := V.pure_ok h; injection this with h3 _; injection h3 with h3 h4; subst h3 h4
        refine ⟨ρ2, c12, fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨⟨bd, bn2⟩, rv⟩, fun all => ?_⟩
        have g := (all _ (List.mem_singleton.mpr rfl)).2
        rw [← ev_agree bn c2.agree] at g
        exact done (Carried.here c2.holds c2.wf) ((sem.1 _).mpr g)
      · obtain ⟨⟨v, s3⟩, _, h3, h⟩ := V.bind_ok h
        dsimp only at h
        obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h4 _; injection h4 with h4 h5; subst h4 h5
        obtain ⟨ρ3, c3, val, bv⟩ := numberV_sound (opener_sound E DEEP) c2.holds c2.wf h3 sem bd rv
        have p1 := entail_sound g1 ρ3 c3.holds.facts; have p2 := entail_sound g2 ρ3 c3.holds.facts
        rw [ev_sub] at p1 p2
        have same : ev ρ3 n0 = ev ρ3 v := by omega
        refine ⟨ρ3, c12.then c3, (fun _ m => nomatch m), fun _ => done c3 ?_⟩
        rw [ev_agree bn c2.agree, ev_agree bn2 c3.agree, same]; exact val
    | val sv =>
      cases sv with
      | lin v =>
        dsimp only at h
        obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h4 _; injection h4 with h4 h5; subst h4 h5
        have p1 := entail_sound g1 ρ2 c2.holds.facts; have p2 := entail_sound g2 ρ2 c2.holds.facts
        rw [ev_sub] at p1 p2
        refine ⟨ρ2, c12, (fun _ m => nomatch m), fun _ => done (Carried.here c2.holds c2.wf) ?_⟩
        rw [ev_agree bn c2.agree, show ev ρ2 n0 = ev ρ2 v by omega]; exact sem
      | _ => exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim
  | run v j size =>
    simp only [Listed.show1] at h
    obtain ⟨⟨n0, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨x0, s2⟩, _, h2, h⟩ := V.bind_ok h
    dsimp only at h
    obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h4 _; injection h4 with h4 h5; subst h4 h5
    obtain ⟨bj, ps, ha⟩ := ow
    obtain ⟨hba, n, hl⟩ := Each.array?_spec ha
    have hm : ("a", v) ∈ m.list.env := by rw [hl]; exact List.mem_singleton.mpr rfl
    have bv := ok.bounded _ hm
    obtain ⟨ins, ρ1, c1, bn, en⟩ := loadIn_sound E _ h1 H wf (bounded_add (bounded_const _ _) bj) ps
    obtain ⟨bs, hs, j0, ρ2, c2, bx, w, small, ew, bytes⟩ := readArray_le E (opener_sound E DEEP) h2 c1.holds c1.wf ps hba (SVal.bounded_mono c1.mono bv)
      (bounded_mono c1.mono bj) ((SVal.valid_agree bv c1.agree).mp (ok.valid _ hm)) nofun
    have p1 := entail_sound g1 ρ2 c2.holds.facts; have p2 := entail_sound g2 ρ2 c2.holds.facts
    have c12 := c1.then c2
    rw [ev_sub, ew, ← ev_agree bn c2.agree, en, ev_add, ev_const] at p1 p2
    have ej1 : ev ρ1 j = ev ρ j := (ev_agree bj c1.agree).symm
    rw [ej1] at j0 bytes
    refine ⟨ρ2, c12, (fun _ m => nomatch m), fun _ i hi k hk => ?_⟩
    rw [← ev_agree bj c12.agree] at hk
    have at_ : (ev ρ j).toNat + i = k := by omega
    have hb := bytes i hi
    rw [at_] at hb
    have ld : load st.mem (m.a.addr ctx s0 (m.o + ev ρ j)) size = w := by omega
    have ins0 := ins 0 ps
    rw [ev_add, ev_const, Int.ofNat_zero, Int.add_zero] at ins0
    unfold Listed.right Each.elem
    rw [hl]
    refine ⟨w / 256 ^ i % 256, ?_, ?_⟩
    · show Value ctx.defs [("x", .int (k : Int)), ("a", semv ctx s0 ρ2 v)] _ _
      rw [← semv_agree bv c12.agree, semv_agree bv c1.agree, hs]
      exact thing_value.mpr (by rw [List.getElem?_map, hb]; rfl)
    · rw [show m.o + ((1 * k : Nat) : Int) = m.o + ev ρ j + (i : Nat) by omega, E.addr_add ins0]
      simp only [load, Nat.mul_zero, Nat.add_zero]
      rw [← load_byteAt_gen size _ i st.mem hi, ld]

/-- All that is owed is shown, and is so. -/
theorem showsIn_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Listed} {st : State} : ∀ (fuel : Nat) {owed : List Owed} {s s' : Sym}
    {items rest : Items} {ρ : Nat → Int}, showsIn ctx m fuel owed s items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → m.Ok ctx s0 ρ s.nvars →
    (∀ o ∈ owed, o.wf ctx s0 ρ s.nvars m) → ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ o ∈ owed, o.holds ctx s0 ρ' st m
  | 0, owed, s, s', items, rest, ρ, h, H, wf, _, _ => by
    simp only [showsIn] at h
    split at h
    next e =>
      have := V.pure_ok h; injection this with h1 _; subst h1
      exact ⟨ρ, Carried.here H wf, fun _ m => by rw [List.isEmpty_iff.mp e] at m; exact nomatch m⟩
    next => exact (refuse_ok h).elim
  | fuel + 1, owed, s, s', items, rest, ρ, h, H, wf, ok, hw => by
    simp only [showsIn] at h
    induction owed generalizing s items ρ with
    | nil =>
      simp only [fold] at h
      have := V.pure_ok h; injection this with h1 _; subst h1
      exact ⟨ρ, Carried.here H wf, fun _ m => nomatch m⟩
    | cons o more ih =>
      simp only [fold] at h
      obtain ⟨s2, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨new, s1⟩, _, h1, h2⟩ := V.bind_ok h1
      have wo := hw o (List.mem_cons_self ..)
      obtain ⟨ρ1, c1, w1, g1⟩ := Listed.show1_sound E h1 H wf ok wo
      have ok1 := ok.agree c1.agree c1.mono
      obtain ⟨ρ2, c2, g2⟩ := showsIn_sound E fuel h2 c1.holds c1.wf ok1 w1
      have c12 := c1.then c2
      have ok2 := ok.agree c12.agree c12.mono
      obtain ⟨ρ3, c3, g3⟩ := ih _ _ _ h c12.holds c12.wf ok2 fun o' ho' => Owed.wf_agree c12.agree c12.mono (hw o' (List.mem_cons_of_mem _ ho'))
      refine ⟨ρ3, c12.then c3, List.forall_mem_cons.mpr ⟨?_, g3⟩⟩
      have now := Owed.holds_agree ok1.bounded c2.agree (Owed.wf_agree c1.agree c1.mono wo) (g1 fun x hx => Owed.wf_back ok1.bounded c2.agree (w1 x hx) (g2 x hx))
      exact Owed.holds_agree ok2.bounded c3.agree (Owed.wf_agree c12.agree c12.mono wo) now

/-- Where every element stands at its place, the run holds the bytes that the expression gives. -/
theorem Listed.value {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {st : State} {m : Listed} {name : String} {w r : Nat} {n : RegionLen} {env : List (String × Val)} {e : SExpr}
    (is : m.list.Is ctx s0 ρ 1 env e) (ha : m.a = .out w) (ho : 0 ≤ m.o)
    (hw : ctx.contract.outs[w]? = some (name, r, n)) (all : ∀ j, j < m.list.n → m.right ctx s0 ρ st j) :
    Value ctx.defs env e (.bytes ((List.range (m.list.n * m.list.eb)).map fun j => (st.mem (s0.reg r + m.o.toNat + j)).val)) := by
  obtain ⟨l, val, hl⟩ := (is.all fun j hj => by obtain ⟨v, el, _⟩ := all j hj; exact ⟨v, el⟩).value_of st.mem (s0.reg r + m.o.toNat) fun j hj => by
    obtain ⟨v, el, hv⟩ := all j hj
    have : m.a.addr ctx s0 (m.o + (m.list.eb * j : Nat)) = s0.reg r + m.o.toNat + j * m.list.eb := by
      simp only [ha, Area.addr, Area.base, hw]; rw [Nat.mul_comm]; omega
    rw [this] at hv
    dsimp only
    rw [hv]; exact el
  cases ofIntsLE_one hl
  rw [Val.bytes, List.map_map]; exact val

/-! ### What an array holds, as one value -/

theorem Piece.num?_mem {p : Piece} {r : Row} (h : p.num? = some r) : Says.num r ∈ p.says := by
  obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some h
  cases y with
  | num _ => injection hy with hy; subst hy; exact my
  | _ => cases hy

/-- The value that some bytes are said to be: each of its bytes is the one that the newest piece there says. (That is said of the pieces and not of memory,
because the value under a byte written later is no longer what memory holds.) -/
theorem Piece.wholeVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ)
    {p : Piece} {lo : Row} {n : Nat} {one : Bool} {v : SVal} {nv t : Nat}
    (hv : p.wholeVal ctx facts lo n one = some v) (gp : p.good ctx s0 ρ) (wp : p.wf nv t) :
    p.says ≠ [] ∧ v.valid ctx s0 ρ ∧ v.bounded nv ∧ mutValLen ctx v = some n ∧
      ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ bs.length = n ∧
        ∀ {T : List Node} {k : Nat} {c : Nat}, k < n → (∀ y ∈ p.says, y.so ctx s0 ρ T (ev ρ p.lo) (ev ρ lo + k) c) → bs[k]? = some c := by
  unfold Piece.wholeVal at hv
  have mv : v ∈ (p.values facts one).filterMap fun (v, st) => if st == lo && mutValLen ctx v == some n then some v else none := by
    have pick : ∀ {x y : Option SVal}, (x <|> y) = some v → x = some v ∨ y = some v := fun {x y} h => by cases x with | none => exact Or.inr h | some _ => exact Or.inl h
    have seen : ∀ {c : Bool} {f : SVal → Bool} {l : List SVal}, (if c = true then l.find? f else none) = some v → v ∈ l := fun {c f l} h => by
      split at h
      · exact List.mem_of_find?_eq_some h
      · cases h
    rcases pick hv with h | h
    · exact List.mem_of_find?_eq_some h
    · exact seen h
  obtain ⟨⟨v1, st⟩, m1, h1⟩ := List.mem_filterMap.mp mv
  dsimp only at h1
  split at h1
  · next hl =>
    injection h1 with h1; subst h1
    obtain ⟨l1, l2⟩ := Bool.and_eq_true .. ▸ hl
    have est : st = lo := beq_iff_eq.mp l1
    have len := beq_iff_eq.mp l2
    obtain ⟨ne, valid, w, says⟩ := Piece.values_sound m1 hf gp
    obtain ⟨bs, hbl, _, hbs⟩ := SVal.mut_bytes len valid
    refine ⟨ne, valid, (w wp).1, len, bs, hbs, hbl, fun {T k c} hk hc => ?_⟩
    have := says hc bs hbs k (by rw [est]; omega) _ (List.getElem?_eq_getElem (by omega))
    rw [this]; exact List.getElem?_eq_getElem (by omega)
  · cases h1

theorem Piece.numIn_sound {ρ : Nat → Int} {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ)
    {p : Piece} {lo hi r : Row} {k : Nat} (h : p.numIn facts lo hi = some (r, k)) :
    Says.num r ∈ p.says ∧ ev ρ p.len = k ∧ 0 < k ∧ ev ρ lo ≤ ev ρ p.lo ∧ ev ρ p.hi ≤ ev ρ hi := by
  unfold Piece.numIn at h
  cases hr : p.num? with
  | none => simp only [hr] at h; cases h
  | some r' =>
    cases hl : Lin.isConst p.len with
    | none => simp only [hr, hl] at h; cases h
    | some k' =>
      simp only [hr, hl] at h
      split at h
      · next hc =>
        injection h with h; injection h with h1 h2; subst h1 h2
        obtain ⟨hc, c3⟩ := Bool.and_eq_true .. ▸ hc; obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ hc
        have o1 := atOnce_sound c2 hf; have o2 := atOnce_sound c3 hf; rw [ev_sub] at o1 o2
        have elen := ev_isConst (ρ := ρ) hl
        have hk : k' = 1 ∨ k' = 2 ∨ k' = 4 ∨ k' = 8 := by simp only [Bool.or_eq_true, beq_iff_eq] at c1; omega
        exact ⟨Piece.num?_mem hr, by omega, by omega, by omega, by omega⟩
      · cases h

theorem baseAt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} (hf : ∀ f ∈ s.facts, f.holds ρ) {a : Area} {lo : Row} {n : Nat} {one : Bool} {nv t : Nat} :
    ∀ {ps : List Piece} {v : SVal}, baseAt ctx s a lo n one ps = some v → (∀ p ∈ ps, p.good ctx s0 ρ) → (∀ p ∈ ps, p.wf nv t) →
    v.valid ctx s0 ρ ∧ v.bounded nv ∧ mutValLen ctx v = some n
  | [], _, h, _, _ => nomatch h
  | p :: older, v, h, good, wf => by
    have goodO : ∀ p ∈ older, p.good ctx s0 ρ := fun p hp => good p (List.mem_cons_of_mem _ hp)
    have wfO : ∀ p ∈ older, p.wf nv t := fun p hp => wf p (List.mem_cons_of_mem _ hp)
    unfold baseAt at h; dsimp only at h
    split at h
    · exact baseAt_sound hf h goodO wfO
    · split at h
      · obtain ⟨_, v1, v2, v3, _⟩ := Piece.wholeVal_sound hf h (good p (List.mem_cons_self ..)) (wf p (List.mem_cons_self ..))
        exact ⟨v1, v2, v3⟩
      · split at h
        · exact baseAt_sound hf h goodO wfO
        · cases h

theorem valueAt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} (hf : ∀ f ∈ s.facts, f.holds ρ) {a : Area} {lo : Row} {n : Nat} {one : Bool} {T : List Node} {nv t : Nat}
    (blo : bounded nv lo) : ∀ {ps : List Piece} {v : SVal} {q : Bool}, valueAt ctx s a lo n one ps = some (v, q) → (∀ p ∈ ps, p.good ctx s0 ρ) → (∀ p ∈ ps, p.wf nv t) →
    v.valid ctx s0 ρ ∧ v.bounded nv ∧ mutValLen ctx v = some n ∧ ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ bs.length = n ∧
      ∀ k : Nat, k < n → ∃ p, newest ρ a (ev ρ lo + k) ps = some p ∧ p.says ≠ [] ∧ (q = true → p.quiet = true) ∧
        ∀ c, (∀ y ∈ p.says, y.so ctx s0 ρ T (ev ρ p.lo) (ev ρ lo + k) c) → bs[k]? = some c
  | [], _, _, h, _, _ => nomatch h
  | p :: older, v, q, h, good, wf => by
    have goodO : ∀ p ∈ older, p.good ctx s0 ρ := fun p hp => good p (List.mem_cons_of_mem _ hp)
    have wfO : ∀ p ∈ older, p.wf nv t := fun p hp => wf p (List.mem_cons_of_mem _ hp)
    have gp := good p (List.mem_cons_self ..); have wp := wf p (List.mem_cons_self ..)
    unfold valueAt at h
    dsimp only at h
    split at h
    · next hno =>
      obtain ⟨g1, g2, g3, bs, g4, g5, g6⟩ := valueAt_sound hf blo h goodO wfO
      refine ⟨g1, g2, g3, bs, g4, g5, fun k hk => ?_⟩
      obtain ⟨p', e, g⟩ := g6 k hk
      have no : ¬ p.has ρ a (ev ρ lo + k) := fun hx => by
        rcases Bool.or_eq_true .. ▸ hno with h1 | h1
        · exact absurd hx.1 (by simpa using h1)
        · exact Piece.apart_sound h1 hf (by omega) (by rw [ev_add, ev_const]; omega) hx
      exact ⟨p', by rw [newest_cons_not no]; exact e, g⟩
    · next hno =>
      have area : p.area = a := by simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at hno; exact hno.1
      split at h
      · next hc =>
        obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ hc
        have elo : p.lo = lo := beq_iff_eq.mp c1
        have elen := ev_isConst (ρ := ρ) (beq_iff_eq.mp c2)
        obtain ⟨v', hv', h⟩ := Option.map_eq_some_iff.mp h
        injection h with e1 e2; subst e1 e2
        obtain ⟨ne, valid, vb, len, bs, hbs, hbl, says⟩ := Piece.wholeVal_sound hf hv' gp wp
        exact ⟨valid, vb, len, bs, hbs, hbl, fun k hk => ⟨p, newest_cons_has ⟨area, by rw [elo]; omega, by rw [Piece.ev_hi, elo, elen]; omega⟩, ne, id, fun c hc => says hk hc⟩⟩
      · split at h
        · next hc =>
          obtain ⟨hc, c3⟩ := Bool.and_eq_true .. ▸ hc; obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ hc
          have elen := ev_isConst (ρ := ρ) (beq_iff_eq.mp c1)
          have o1 := atOnce_sound c2 hf; have o2 := atOnce_sound c3 hf
          rw [ev_sub] at o1 o2; rw [Piece.ev_hi, elen, ev_add, ev_const] at o2
          split at h
          · next r base q' hr hv =>
            split at h
            · next hp255 =>
              injection h with h; injection h with e1 e2; subst e1 e2
              have mr := Piece.num?_mem hr
              have r255 := plain_sound hp255 ρ hf; rw [ev_sub, ev_const] at r255
              have r0 : 0 ≤ ev ρ r := (gp _ mr).1
              obtain ⟨g1, g2, g3, bs, g4, g5, g6⟩ := valueAt_sound hf blo hv goodO wfO
              have eo : ev ρ (Lin.sub p.lo lo) = ev ρ p.lo - ev ρ lo := ev_sub ..
              refine ⟨by simp only [SVal.valid, g3]; exact ⟨g1, by omega, by omega, r0, by omega⟩, ⟨g2, bounded_sub wp.lo blo, wp.says _ mr⟩, by simp only [mutValLen]; exact g3,
                bs.set (ev ρ (Lin.sub p.lo lo)).toNat (ev ρ r).toNat, by simp only [semv, g4, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg r0],
                by rw [List.length_set]; exact g5, fun k hk => ?_⟩
              by_cases hx : ev ρ lo + k = ev ρ p.lo
              · refine ⟨p, newest_cons_has ⟨area, by omega, by rw [Piece.ev_hi, elen]; omega⟩, List.ne_nil_of_mem mr, fun h => (Bool.and_eq_true .. ▸ h).1, fun c hc => ?_⟩
                have := hc _ mr
                simp only [Says.so] at this
                rw [this, show (ev ρ lo + (k : Int) - ev ρ p.lo).toNat = 0 by omega, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega),
                  show (ev ρ (Lin.sub p.lo lo)).toNat = k by omega, List.getElem?_set_self (by omega)]
              · obtain ⟨p', e, ne, hq, g⟩ := g6 k hk
                refine ⟨p', by rw [newest_cons_not fun h => hx (by have h1 := h.2.1; have h2 := h.2.2; rw [Piece.ev_hi, elen] at h2; omega)]; exact e, ne, fun h => hq (Bool.and_eq_true .. ▸ h).2, fun c hc => ?_⟩
                rw [List.getElem?_set_ne (by omega)]; exact g c hc
            · cases h
          · cases h
        · cases h

/-- The value that some bytes of an area are said to be is what memory holds there. -/
theorem Holds.valueAt {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {a : Area} {lo : Row}
    {n : Nat} {one : Bool} (blo : bounded s.nvars lo) {v : SVal} {q : Bool} (h : valueAt ctx s a lo n one s.mem = some (v, q)) :
    v.valid ctx s0 ρ ∧ v.bounded s.nvars ∧ mutValLen ctx v = some n ∧ ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ bs.length = n ∧
      ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ lo + k) ∧ bs[k]? = some (st.mem (a.addr ctx s0 (ev ρ lo + k))).val := by
  obtain ⟨g1, g2, g3, bs, g4, g5, g6⟩ := valueAt_sound (T := s.terms) H.facts blo h H.pieces.good wf.pieces
  refine ⟨g1, g2, g3, bs, g4, g5, fun k hk => ?_⟩
  obtain ⟨p', e, ne, _, g⟩ := g6 k hk
  have so := H.pieces.so a _ p' e
  have area := (newest_mem e).2.1
  exact ⟨area ▸ so.inside (Or.inl ne), g _ (area ▸ so.says)⟩

theorem Sym.putBytes_shape : ∀ (m : Nat) (s : Sym) (base : SVal) (o x : Row), (s.putBytes base o x m).2.shape = s.shape
  | 0, _, _, _, _ => rfl
  | m + 1, s, base, o, x => by
    have sh := symDivByte_shape s x
    unfold Sym.putBytes
    generalize symDivByte s x = d at sh ⊢
    obtain ⟨q, r, s1⟩ := d
    dsimp only at sh ⊢
    split
    · exact sh
    · exact (Sym.putBytes_shape m s1 _ _ q).trans sh

theorem Sym.putBytes_sound {ctx : Ctx} {s0 : State} {total : Nat} : ∀ (m : Nat) {ρ : Nat → Int} {s : Sym} {st : State} {base : SVal} {o x : Row} {X : Nat} {bs : List Nat},
    Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars o → bounded s.nvars x → ev ρ x = X →
    base.bounded s.nvars → base.valid ctx s0 ρ → mutValLen ctx base = some total →
    semv ctx s0 ρ base = .bytes bs → bs.length = total → 0 ≤ ev ρ o → ev ρ o + m ≤ total →
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.putBytes base o x m).2 st ∧
      (s.putBytes base o x m).1.valid ctx s0 ρ' ∧ (s.putBytes base o x m).1.bounded (s.putBytes base o x m).2.nvars ∧
      mutValLen ctx (s.putBytes base o x m).1 = some total ∧
      ∃ bs', semv ctx s0 ρ' (s.putBytes base o x m).1 = .bytes bs' ∧ bs'.length = total ∧
        ∀ k : Nat, k < total →
          if ev ρ o ≤ k ∧ k < ev ρ o + m then bs'[k]? = some (X / 256 ^ (k - (ev ρ o).toNat) % 256)
          else bs'[k]? = bs[k]?
  | 0, ρ, s, st, base, o, x, X, bs, H, wf, _, _, _, hb, hv, hl, hs, hbl, _, _ =>
    ⟨ρ, Carried.here H wf, hv, hb, hl, bs, hs, hbl, fun k _ => by rw [ite_eq_right (by omega)]⟩
  | m + 1, ρ, s, st, base, o, x, X, bs, H, wf, ho, hx, ex, hb, hv, hl, hs, hbl, ho0, hon => by
    obtain ⟨ρ1, c1, eq, er, bq, br⟩ := symDivByte_sound H wf hx (by rw [ex]; exact Int.natCast_nonneg _)
    unfold Sym.putBytes
    generalize symDivByte s x = d at c1 eq er bq br ⊢
    obtain ⟨q, r, s1⟩ := d
    dsimp only at c1 eq er bq br ⊢
    have bo := bounded_mono c1.mono ho
    have eo : ev ρ1 o = ev ρ o := (ev_agree ho c1.agree).symm
    have er' : ev ρ1 r = ((X % 256 : Nat) : Int) := by rw [er, ex]; rfl
    have hb1 : (SVal.put base o r).bounded s1.nvars := ⟨SVal.bounded_mono c1.mono hb, bo, br⟩
    have hv1 : (SVal.put base o r).valid ctx s0 ρ1 := by
      simp only [SVal.valid, hl]; exact ⟨(SVal.valid_agree hb c1.agree).mp hv, by omega, by omega, by omega, by omega⟩
    have hs1 : semv ctx s0 ρ1 (.put base o r) = .bytes (bs.set (ev ρ o).toNat (X % 256)) := by
      simp only [semv, ← semv_agree hb c1.agree, hs, Val.bytes, eo, er', Int.toNat_natCast]
      congr 1; rw [List.map_set]
    have hbl1 : (bs.set (ev ρ o).toNat (X % 256)).length = total := by rw [List.length_set]; exact hbl
    split
    · next h0 =>
      subst h0
      refine ⟨ρ1, c1, hv1, hb1, hl, _, hs1, hbl1, fun k hk => ?_⟩
      split
      · next hlt =>
        have hk' : k = (ev ρ o).toNat := by omega
        rw [hk', Nat.sub_self, Nat.pow_zero, Nat.div_one, List.getElem?_set_self (by omega)]
      · next hlt => rw [List.getElem?_set_ne (by omega)]
    · obtain ⟨ρ2, c2, hv2, hb2, hl2, bs', hs', hbl', hget⟩ :=
        Sym.putBytes_sound m c1.holds c1.wf (bounded_add bo (bounded_const s1.nvars 1)) bq (by rw [eq, ex]; rfl)
          hb1 hv1 hl hs1 hbl1 (by rw [ev_add, ev_const, eo]; omega) (by rw [ev_add, ev_const, eo]; omega)
      refine ⟨ρ2, c1.then c2, hv2, hb2, hl2, bs', hs', hbl', fun k hk => ?_⟩
      have g := hget k hk
      rw [ev_add, ev_const, eo] at g
      split
      · next hlt =>
        by_cases h0 : (k : Int) = ev ρ o
        · rw [ite_eq_right (by omega)] at g
          have hk' : k = (ev ρ o).toNat := by omega
          rw [g, hk', Nat.sub_self, Nat.pow_zero, Nat.div_one, List.getElem?_set_self (by omega)]
        · rw [ite_eq_left (by omega)] at g
          have hsub : k - (ev ρ o).toNat = (k - (ev ρ o + 1).toNat) + 1 := by omega
          rw [g, hsub, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      · next hlt =>
        rw [ite_eq_right (by omega)] at g
        rw [g, List.getElem?_set_ne (by omega)]

private theorem symDivByte_mt (s : Sym) (x : Row) : (symDivByte s x).2.2.mem = s.mem ∧ (symDivByte s x).2.2.terms = s.terms := by
  unfold symDivByte
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, _, _, e⟩ := symDivide_same s x 256; rw [e]; exact ⟨rfl, rfl⟩

private theorem putBytes_mt : ∀ (m : Nat) (s : Sym) (base : SVal) (o x : Row),
    (s.putBytes base o x m).2.mem = s.mem ∧ (s.putBytes base o x m).2.terms = s.terms
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | m + 1, s, base, o, x => by
    have mt := symDivByte_mt s x
    unfold Sym.putBytes
    generalize symDivByte s x = d at mt ⊢
    obtain ⟨q, r, s1⟩ := d; dsimp only at mt ⊢
    split
    · exact mt
    · have ih := putBytes_mt m s1 (.put base o r) (Lin.add o (Lin.const 1)) q; exact ⟨ih.1.trans mt.1, ih.2.trans mt.2⟩

theorem valueAtBytes_shape {ctx : Ctx} {a : Area} {lo : Row} {n : Nat} {one : Bool} :
    ∀ {ps : List Piece} {s s' : Sym} {v : SVal} {q : Bool}, valueAtBytes ctx s a lo n one ps = some (v, q, s') → s'.shape = s.shape
  | [], _, _, _, _, h => nomatch h
  | p :: older, s, s', v, q, h => by
    unfold valueAtBytes at h; dsimp only at h
    split at h
    · exact valueAtBytes_shape h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; injection h with h1 h2; injection h2 with _ h3; subst h3; rfl
      · split at h
        · next r k base q' s1 _ hv =>
          injection h with h; injection h with _ h2; injection h2 with _ h3; subst h3
          exact (Sym.putBytes_shape k s1 base (Lin.sub p.lo lo) r).trans (valueAtBytes_shape hv)
        · cases h

private theorem valueAtBytes_mt {ctx : Ctx} {a : Area} {lo : Row} {n : Nat} {one : Bool} :
    ∀ {ps : List Piece} {s s' : Sym} {v : SVal} {q : Bool}, valueAtBytes ctx s a lo n one ps = some (v, q, s') → s'.mem = s.mem ∧ s'.terms = s.terms
  | [], _, _, _, _, h => nomatch h
  | p :: older, s, s', v, q, h => by
    unfold valueAtBytes at h; dsimp only at h
    split at h
    · exact valueAtBytes_mt h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; injection h with _ h2; injection h2 with _ h3; subst h3; exact ⟨rfl, rfl⟩
      · split at h
        · next r k base q' s1 _ hv =>
          injection h with h; injection h with _ h2; injection h2 with _ h3; subst h3
          have h1 := putBytes_mt k s1 base (Lin.sub p.lo lo) r; have h2 := valueAtBytes_mt hv
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        · cases h

theorem valueAtBytes_sound {ctx : Ctx} {s0 : State} {a : Area} {lo : Row} {n : Nat} {one : Bool} :
    ∀ {ps : List Piece} {ρ : Nat → Int} {s s' : Sym} {st : State} {v : SVal} {q : Bool},
    valueAtBytes ctx s a lo n one ps = some (v, q, s') → Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars lo →
    (∀ p ∈ ps, p.good ctx s0 ρ) → (∀ p ∈ ps, p.wf s.nvars s.terms.length) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ v.valid ctx s0 ρ' ∧ v.bounded s'.nvars ∧ mutValLen ctx v = some n ∧
      ∃ bs, semv ctx s0 ρ' v = .bytes bs ∧ bs.length = n ∧
        ∀ k : Nat, k < n → ∃ p, newest ρ' a (ev ρ' lo + k) ps = some p ∧ p.says ≠ [] ∧ (q = true → p.quiet = true) ∧
          ∀ c, (∀ y ∈ p.says, y.so ctx s0 ρ' s'.terms (ev ρ' p.lo) (ev ρ' lo + k) c) → bs[k]? = some c
  | [], _, _, _, _, _, _, h, _, _, _, _, _ => nomatch h
  | p :: older, ρ, s, s', st, v, q, h, H, wf, blo, good, wfP => by
    have goodO : ∀ p ∈ older, p.good ctx s0 ρ := fun p hp => good p (List.mem_cons_of_mem _ hp)
    have wfO : ∀ p ∈ older, p.wf s.nvars s.terms.length := fun p hp => wfP p (List.mem_cons_of_mem _ hp)
    have gp := good p (List.mem_cons_self ..); have wp := wfP p (List.mem_cons_self ..)
    unfold valueAtBytes at h; dsimp only at h
    split at h
    · next hno =>
      obtain ⟨ρ', c', g1, g2, g3, bs, g4, g5, g6⟩ := valueAtBytes_sound h H wf blo goodO wfO
      refine ⟨ρ', c', g1, g2, g3, bs, g4, g5, fun k hk => ?_⟩
      obtain ⟨p', e, g⟩ := g6 k hk
      have no : ¬ p.has ρ' a (ev ρ' lo + k) := fun hx => by
        have hlo : ev ρ' lo = ev ρ lo := (ev_agree blo c'.agree).symm
        have hplo : ev ρ' p.lo = ev ρ p.lo := (ev_agree wp.lo c'.agree).symm
        have hplen : ev ρ' p.len = ev ρ p.len := (ev_agree wp.len c'.agree).symm
        have hpx : p.has ρ a (ev ρ lo + k) := ⟨hx.1, by have := hx.2.1; omega, by have := hx.2.2; simp only [Piece.ev_hi] at this ⊢; omega⟩
        rcases Bool.or_eq_true .. ▸ hno with h1 | h1
        · exact absurd hpx.1 (by simpa using h1)
        · exact Piece.apart_sound h1 H.facts (by omega) (by rw [ev_add, ev_const]; omega) hpx
      exact ⟨p', by rw [newest_cons_not no]; exact e, g⟩
    · next hno =>
      have area : p.area = a := by simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at hno; exact hno.1
      split at h
      · next hc =>
        obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ hc
        have elo : p.lo = lo := beq_iff_eq.mp c1
        have elen := ev_isConst (ρ := ρ) (beq_iff_eq.mp c2)
        obtain ⟨v', hv', h⟩ := Option.map_eq_some_iff.mp h
        injection h with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
        obtain ⟨ne, valid, vb, len, bs, hbs, hbl, says⟩ := Piece.wholeVal_sound H.facts hv' gp wp
        exact ⟨ρ, Carried.here H wf, valid, vb, len, bs, hbs, hbl, fun k hk => ⟨p, newest_cons_has ⟨area, by rw [elo]; omega, by rw [Piece.ev_hi, elo, elen]; omega⟩, ne, id, fun c hc => says hk hc⟩⟩
      · split at h
        · next r sz base q' s1 hni hv =>
          injection h with h; injection h with e1 h2; injection h2 with e2 e3; subst e1 e2 e3
          obtain ⟨mr, elen, hsz, hlo1, hhi1⟩ := Piece.numIn_sound H.facts hni
          rw [Piece.ev_hi, elen, ev_add, ev_const] at hhi1
          have r0 : 0 ≤ ev ρ r := (gp _ mr).1
          obtain ⟨ρ1, c1, hv1, hb1, hl1, bs1, hs1, hbl1, g1⟩ := valueAtBytes_sound hv H wf blo goodO wfO
          have e_lo : ev ρ1 lo = ev ρ lo := (ev_agree blo c1.agree).symm
          have e_plo : ev ρ1 p.lo = ev ρ p.lo := (ev_agree wp.lo c1.agree).symm
          have e_plen : ev ρ1 p.len = ev ρ p.len := (ev_agree wp.len c1.agree).symm
          have e_r : ev ρ1 r = ev ρ r := (ev_agree (wp.says _ mr) c1.agree).symm
          obtain ⟨ρ2, c2, hv2, hb2, hl2, bs2, hs2, hbl2, hget⟩ :=
            Sym.putBytes_sound sz c1.holds c1.wf (bounded_sub (bounded_mono c1.mono wp.lo) (bounded_mono c1.mono blo)) (bounded_mono c1.mono (wp.says _ mr))
              (X := (ev ρ r).toNat) (by rw [e_r, Int.toNat_of_nonneg r0]) hb1 hv1 hl1 hs1 hbl1
              (by rw [ev_sub, e_plo, e_lo]; omega) (by rw [ev_sub, e_plo, e_lo]; omega)
          have c12 := c1.then c2
          have e2_lo : ev ρ2 lo = ev ρ lo := (ev_agree blo c12.agree).symm
          have e2_plo : ev ρ2 p.lo = ev ρ p.lo := (ev_agree wp.lo c12.agree).symm
          have e2_plen : ev ρ2 p.len = ev ρ p.len := (ev_agree wp.len c12.agree).symm
          have e2_r : ev ρ2 r = ev ρ r := (ev_agree (wp.says _ mr) c12.agree).symm
          refine ⟨ρ2, c12, hv2, hb2, hl2, bs2, hs2, hbl2, fun k hk => ?_⟩
          have gk := hget k hk
          rw [ev_sub, e_plo, e_lo] at gk
          by_cases hx : ev ρ p.lo ≤ ev ρ lo + k ∧ ev ρ lo + k < ev ρ p.lo + sz
          · rw [ite_eq_left (by omega)] at gk
            refine ⟨p, newest_cons_has ⟨area, by omega, by rw [Piece.ev_hi, e2_plen, e2_plo, elen]; omega⟩, List.ne_nil_of_mem mr, fun h => (Bool.and_eq_true .. ▸ h).1, fun c hc => ?_⟩
            have hso := hc _ mr; simp only [Says.so] at hso
            rw [gk, hso, e2_r, e2_lo, e2_plo, show (ev ρ lo + (k : Int) - ev ρ p.lo).toNat = k - (ev ρ p.lo - ev ρ lo).toNat by omega]
          · rw [ite_eq_right (by omega)] at gk
            obtain ⟨p', e', ne', hq', gp'⟩ := g1 k hk
            have hT : (s1.putBytes base (Lin.sub p.lo lo) r sz).2.terms = s1.terms := (putBytes_mt ..).2
            have he2 : newest ρ2 a (ev ρ2 lo + k) older = some p' := by
              rw [e2_lo, ← e_lo, newest_agree c2.agree fun q hq => ⟨bounded_mono c1.mono (wfO q hq).lo, bounded_mono c1.mono (wfO q hq).len⟩]
              exact e'
            have mp' := newest_mem he2
            refine ⟨p', by rw [newest_cons_not fun h => hx ⟨by have := h.2.1; omega, by have := h.2.2; rw [Piece.ev_hi, e2_plen, e2_plo, elen] at this; omega⟩]; exact he2,
              ne', fun h => hq' (Bool.and_eq_true .. ▸ h).2, fun c hc => ?_⟩
            rw [gk, gp' c fun y hy => ?_]
            have hsy := hc y hy
            have hplo' : ev ρ2 p'.lo = ev ρ1 p'.lo := (ev_agree (bounded_mono c1.mono (wfO p' mp'.1).lo) c2.agree).symm
            rw [hT, hplo', e2_lo, ← e_lo] at hsy
            have hT1 : s1.terms = s.terms := (valueAtBytes_mt hv).2
            have wfy : y.wf s1.nvars s1.terms.length := hT1 ▸ Says.wf_mono c1.mono (Nat.le_refl _) ((wfO p' mp'.1).says y hy)
            exact Says.so_mono wfy c2.agree.symm c1.wf.words.table c1.wf.words.atoms (Ext.refl _) hsy
        · cases h

private theorem valueOf_shape {ctx : Ctx} {msg : String} {of : Nat} {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {l : Each} {items rest : Items}
    (h : valueOf ctx msg of env s e items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  unfold valueOf at h
  obtain ⟨⟨res, s1⟩, _, e1, h⟩ := V.bind_ok h
  refine Eq.trans ?_ (seval_shape e1)
  cases res with
  | val v =>
    dsimp only at h
    cases hl : (itself ctx of v <|> if of = 1 then ofGiven ctx v else none) with
    | none => simp only [hl] at h; exact (refuse_ok h).elim
    | some _ => simp only [hl] at h; cases V.pure_ok h; rfl
  | _ => exact (refuse_ok h).elim

theorem eachOf_shape {ctx : Ctx} {msg : String} :
    ∀ (fuel : Nat) {of : Nat} {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {l : Each} {by_ : Option (String × List SVal)} {items rest : Items},
    eachOf ctx msg fuel of env s e items = .ok ((l, by_, s'), rest) → s'.shape = s.shape := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; exact (refuse_ok h).elim
  | succ fuel ih =>
    intro of env s s' e l by_ items rest h
    unfold eachOf at h
    have last : (match e with | .letx .. | .ifx .. | .call .. => False | _ => True) → s'.shape = s.shape := fun no => by
      have h : (match thingsOf of e with
          | some (x, b, n, eb) => pure (⟨env, x, b, n, eb⟩, none, s)
          | none => do
            let (l, s) ← valueOf ctx msg of env s e
            pure (l, none, s) : V (Each × Option (String × List SVal) × Sym)) items = .ok ((l, by_, s'), rest) := by
        cases e <;> first | exact no.elim | exact h
      cases hm : thingsOf of e with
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
      · cases hg : givenOf of f args with
        | none => simp only [hg] at h; exact (refuse_ok h).elim
        | some given =>
          simp only [hg] at h; exact ih h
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

private theorem throughLets_shape {ctx : Ctx} {arg : Sym → SRes → V (SVal × Sym)} (A : ∀ {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items}, arg s res items = .ok ((v, s'), rest) → s'.shape = s.shape) :
    ∀ {e : SExpr} {env : List (String × SVal)} {s s' : Sym} {v : SVal} {items rest : Items}, throughLets ctx arg env s e items = .ok ((v, s'), rest) → s'.shape = s.shape := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  subst hn
  intro env s s' v items rest h
  cases e with
  | letx x a body =>
    unfold throughLets at h
    obtain ⟨⟨_, _⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, _⟩, _, e2, h⟩ := V.bind_ok h
    exact ((ih (sizeOf body) (by simp only [SExpr.letx.sizeOf_spec]; omega) rfl h).trans (A e2)).trans (seval_shape e1)
  | _ =>
    unfold throughLets at h
    obtain ⟨⟨_, _⟩, _, e1, h⟩ := V.bind_ok h; exact (A h).trans (seval_shape e1)

private theorem evalMutArg_shape {ctx : Ctx} {actBase : SVal} : ∀ (fuel : Nat) {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items},
    evalMutArg ctx actBase fuel s res items = .ok ((v, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, h => by unfold evalMutArg at h; exact argumentV_shape (opener_shape DEEP) h
  | fuel + 1, s, _, res, _, _, _, h => by
    cases res with
    | list _ | bit _ | val _ => unfold evalMutArg at h; exact argumentV_shape (opener_shape DEEP) h
    | tail c hi =>
      simp only [evalMutArg] at h
      cases hfm : findAnyMutCallIn s.facts c.f c.args actBase with
      | some _ => simp only [hfm] at h; cases V.pure_ok h; rfl
      | none =>
        simp only [hfm] at h
        revert h; generalize Option.filter _ _ = o; intro h
        cases o with
        | some _ => exact throughLets_shape (evalMutArg_shape fuel) h
        | none => exact argumentV_shape (opener_shape DEEP) h

private theorem evalMutArgList_shape {ctx : Ctx} {actBase : SVal} {env : List (String × SVal)} :
    ∀ {args : SExpr} {s s' : Sym} {vs : List SVal} {items rest : Items},
    evalMutArgList ctx actBase env s args items = .ok ((vs, s'), rest) → s'.shape = s.shape
  | .nil, _, _, _, _, _, h => by unfold evalMutArgList at h; cases V.pure_ok h; rfl
  | .cons a restE, _, _, _, _, _, h => by
    unfold evalMutArgList at h
    obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s3⟩, _, e3, h⟩ := V.bind_ok h
    cases V.pure_ok h
    exact ((evalMutArgList_shape e3).trans (evalMutArg_shape DEEP e2)).trans (seval_shape e1)
  | .num _, _, _, _, _, _, h | .name _, _, _, _, _, _, h | .bin _ _ _, _, _, _, _, _, h
  | .ifx _ _ _, _, _, _, _, _, h | .index _ _, _, _, _, _, _, h | .call _ _, _, _, _, _, _, h
  | .list _, _, _, _, _, _, h | .letx _ _ _, _, _, _, _, _, h | .each _ _ _ _, _, _, _, _, _, h
  | .slice _ _ _, _, _, _, _, _, h | .withx _ _, _, _, _, _, _, h => by
    unfold evalMutArgList at h; exact (refuse_ok h).elim

theorem evalMut_shape {ctx : Ctx} {n : Nat} :
    ∀ (mode : MutMode) (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {r : Followed} {items rest : Items},
    evalMut ctx n mode fuel env s e items = .ok ((r, s'), rest) → s'.shape = s.shape
  | _, 0, _, _, _, _, _, _, _, h => by simp only [evalMut] at h; exact (refuse_ok h).elim
  | mode, fuel + 1, env, s, s', e, r, items, rest, h => by
    cases e with
    | name _ | slice _ _ _ =>
      simp only [evalMut] at h
      obtain ⟨⟨res, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases res with
      | val v =>
        dsimp only at h
        split at h
        · cases V.pure_ok h; exact seval_shape e1
        · exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | letx x rhs body =>
      simp only [evalMut] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases mode with
      | spec _ =>
        obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
        exact ((evalMut_shape (.spec _) fuel h).trans (evalMutArg_shape DEEP e2)).trans (seval_shape e1)
      | place _ =>
        obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
        exact ((evalMut_shape (.place _) fuel h).trans (argumentV_shape (opener_shape DEEP) e2)).trans (seval_shape e1)
    | ifx c a b =>
      simp only [evalMut] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases cv with
      | val vv =>
        cases vv with
        | bool _ => exact (evalMut_shape mode fuel h).trans (seval_shape e1)
        | _ => exact (refuse_ok h).elim
      | bit _ =>
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact (evalMut_shape mode fuel h).trans (seval_shape e1)
      | _ => exact (refuse_ok h).elim
    | withx a puts =>
      simp only [evalMut] at h
      obtain ⟨⟨base, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      cases base with
      | inr _ => exact (refuse_ok h).elim
      | inl _ => cases pv with
        | list _ =>
          obtain ⟨⟨_, _⟩, _, e3, h⟩ := V.bind_ok h; cases V.pure_ok h
          exact (applyPuts_shape _ (Nat.le_refl _) e3).trans ((seval_shape e2).trans (evalMut_shape _ fuel e1))
        | _ => exact (refuse_ok h).elim
    | call f args =>
      simp only [evalMut] at h
      split at h
      · cases V.pure_ok h; rfl
      · cases mode with
        | place allowCall =>
          cases allowCall with
          | false => exact (refuse_ok h).elim
          | true =>
            cases hfd : findDef ctx.defs f with
            | none => simp only [hfd] at h; exact (refuse_ok h).elim
            | some d =>
              simp only [hfd] at h
              obtain ⟨⟨av, s1⟩, _, e1, h⟩ := V.bind_ok h
              cases av with
              | list _ =>
                dsimp only at h
                split at h
                · exact (refuse_ok h).elim
                · cases V.pure_ok h; exact seval_shape e1
              | _ => exact (refuse_ok h).elim
        | spec actBase =>
          cases hfd : findDef ctx.defs f with
          | none => simp only [hfd] at h; exact (refuse_ok h).elim
          | some d =>
            simp only [hfd] at h
            obtain ⟨⟨vs, s1⟩, _, e1, h1⟩ := V.bind_ok h; clear h
            have hm1 := evalMutArgList_shape e1
            split at h1
            · exact (refuse_ok h1).elim
            · cases actBase with
              | mutCall _ _ _ =>
                dsimp only at h1
                split at h1
                · split at h1
                  · cases V.pure_ok h1; exact hm1
                  · split at h1
                    · exact (evalMut_shape (.spec _) fuel h1).trans hm1
                    · obtain ⟨tk, _, _, h2⟩ := V.bind_ok h1
                      cases tk with
                      | none => cases h2
                      | some tok =>
                        cases tok with
                        | tag tnm k =>
                          cases k with
                          | zero =>
                            change ((if (tnm == "held") = true then _ else if (tnm == "open") = true then _ else _) : V _) _ = _ at h2
                            split at h2
                            · obtain ⟨_, _, _, h3⟩ := V.bind_ok h2; cases V.pure_ok h3; exact hm1
                            · split at h2
                              · exact (evalMut_shape (.spec _) fuel h2).trans hm1
                              · exact (refuse_ok h2).elim
                          | succ _ => exact (refuse_ok h2).elim
                        | proof _ | know _ | clear => exact (refuse_ok h2).elim
                · exact (evalMut_shape (.spec _) fuel h1).trans hm1
              | _ => exact (evalMut_shape (.spec _) fuel h1).trans hm1
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ =>
      simp only [evalMut] at h; cases V.pure_ok h; rfl

theorem mutEq_shape {ctx : Ctx} {s s' : Sym} {mv1 mv2 : SVal} {items rest : Items}
    (h : mutEq ctx s mv1 mv2 items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold mutEq at h; dsimp only at h
  split at h
  · exact (refuse_ok h).elim
  · split at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
    · have hfold : ∀ (ps : List Row) {s0 s1 : Sym} {it0 it1 : Items},
          fold (fun sCur idx => do
            let (v1, s1) ← readByte ctx (opener ctx DEEP) sCur mv1 idx
            let (v2, s2) ← readByte ctx (opener ctx DEEP) s1 mv2 idx
            entail s2.facts (Lin.sub v1 v2)
            entail s2.facts (Lin.sub v2 v1)
            pure s2) s0 ps it0 = .ok (s1, it1) → s1.shape = s0.shape := by
        intro ps
        induction ps with
        | nil => intro s0 s1 it0 it1 hf; simp only [fold] at hf; cases V.pure_ok hf; rfl
        | cons idx ps ih =>
          intro s0 s1 it0 it1 hf
          simp only [fold] at hf
          obtain ⟨s2, _, estep, hrest⟩ := V.bind_ok hf
          obtain ⟨⟨_, sa⟩, _, e1, estep⟩ := V.bind_ok estep
          obtain ⟨⟨_, sb⟩, _, e2, estep⟩ := V.bind_ok estep
          obtain ⟨_, _, _, estep⟩ := V.bind_ok estep
          obtain ⟨_, _, _, estep⟩ := V.bind_ok estep
          cases V.pure_ok estep
          exact ((ih hrest).trans (readByte_shape (opener_shape DEEP) e2)).trans (readByte_shape (opener_shape DEEP) e1)
      exact hfold _ h

theorem opened_shape {ctx : Ctx} {n : Nat} {s s' : Sym} {whole v : SVal} {e : SExpr} {items rest : Items}
    (h : opened ctx n s whole e items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  cases whole with
  | mutCall len f vs =>
    simp only [opened] at h
    cases hq : (findDef ctx.defs f).filter fun d => d.body.isReplaced && !comesTo ctx f e with
    | some d =>
      simp only [hq] at h
      obtain ⟨⟨r, s1⟩, _, h1, h⟩ := V.bind_ok h
      cases r <;> (cases V.pure_ok h; exact evalMut_shape (.place true) MUT_FUEL h1)
    | none => simp only [hq] at h; cases V.pure_ok h; rfl
  | _ => cases V.pure_ok h; rfl

/-- The array is the same bytes, whichever way it is said. -/
theorem opened_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {n : Nat} {s s' : Sym} {whole v : SVal} {e : SExpr} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : opened ctx n s whole e items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : whole.bounded s.nvars) (hv : whole.valid ctx s0 ρ) (hl : mutValLen ctx whole = some n) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' ∧ mutValLen ctx v = some n ∧ semv ctx s0 ρ' v = semv ctx s0 ρ whole := by
  have same : ∀ {items : Items}, (pure (whole, s) : V (SVal × Sym)) items = .ok ((v, s'), rest) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' ∧ mutValLen ctx v = some n ∧ semv ctx s0 ρ' v = semv ctx s0 ρ whole := fun h => by
    cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, hb, hv, hl, rfl⟩
  cases whole with
  | mutCall len f vs =>
    simp only [opened] at h
    cases hq : (findDef ctx.defs f).filter fun d => d.body.isReplaced && !comesTo ctx f e with
    | some d =>
      simp only [hq] at h
      have hd : findDef ctx.defs f = some d := (Option.filter_eq_some_iff.mp hq).1
      have hv' := hv
      simp only [SVal.valid, hd] at hv'
      obtain ⟨va, plen, bs, hbl, hbs, body⟩ := hv'
      have sv : semv ctx s0 ρ (.mutCall len f vs) = .bytes bs := by simp only [semv, mutCallBytes_eq hd body]
      have hln : len = n := by simpa only [mutValLen, Option.some.injEq] using hl
      have hbz := EnvB.zip d.params vs (SVal.boundedList_iff.mp hb)
      have body' : Value ctx.defs (semEnv ctx s0 ρ (d.params.zip vs)) d.body (.bytes bs) := by rw [semEnv_zip, ← semvList_eq]; exact body
      obtain ⟨⟨r, s1⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, is⟩ := evalMut_sound E (.place true) MUT_FUEL h1 H wf hbz (EnvV.zip d.params vs (SVal.validList_iff.mp va)) (fun _ => ⟨bs, by omega, hbs, body'⟩)
      cases r with
      | inl w =>
        cases V.pure_ok h
        obtain ⟨b, v, l, val⟩ := is
        rw [← semEnv_agree hbz c1.agree] at val
        exact ⟨ρ1, c1, b, v, l, by rw [sv]; exact Value.unique val body'⟩
      | inr _ =>
        cases V.pure_ok h
        exact ⟨ρ1, c1, SVal.bounded_mono c1.mono hb, (SVal.valid_agree hb c1.agree).mp hv, hl, (semv_agree hb c1.agree).symm⟩
    | none => simp only [hq] at h; exact same h
  | _ => exact same h

theorem sameAt_shape {ctx : Ctx} {env : List (String × SVal)} {s s' : Sym} {a : Area} {o : Int} {n : Nat} {e : SExpr}
    {res : Option (Bool × Option (List (String × SVal) × SExpr))} {items rest : Items}
    (h : sameAt ctx env s a o n e items = .ok ((res, s'), rest)) : s'.shape = s.shape := by
  unfold sameAt at h
  cases hba : baseAt ctx s a (Lin.const o) n false s.mem with
  | none => simp only [hba] at h; cases V.pure_ok h; rfl
  | some base =>
    simp only [hba] at h
    obtain ⟨⟨_, s0⟩, _, e0, h⟩ := V.bind_ok h
    obtain ⟨⟨r, s1⟩, _, e1, h⟩ := V.bind_ok h
    have to1 := (evalMut_shape _ MUT_FUEL e1).trans (opened_shape e0)
    cases r with
    | inr _ => cases V.pure_ok h; exact to1
    | inl _ =>
      cases hva : valueAtBytes ctx s1 a (Lin.const o) n false s1.mem with
      | none => simp only [hva] at h; cases V.pure_ok h; exact to1
      | some triple =>
        simp only [hva] at h
        obtain ⟨_, _, h2, h⟩ := V.bind_ok h; cases V.pure_ok h
        exact ((mutEq_shape h2).trans (valueAtBytes_shape hva)).trans to1

/-- Where the value that some bytes are known to be is shown to be that of an expression, they are its bytes; and where nothing of them may be kept out of the
trace, none has a mark. Or the expression is a list in the end, and nothing is shown yet. -/
theorem sameAt_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {e : SExpr} {a : Area} {o : Int} {n : Nat}
    {s s' : Sym} {res : Option (Bool × Option (List (String × SVal) × SExpr))} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : sameAt ctx env s a o n e items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ match res with
      | none => True
      | some (known, none) => Value ctx.defs (semEnv ctx s0 ρ env) e (.bytes ((List.range n).map fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val)) ∧
          (MemMarksOk ctx s0 ρ s.mem st.marks.mem → known = true → ∀ k : Nat, k < n → st.marks.mem (a.addr ctx s0 (o + k)) = false)
      | some (_, some (names, x)) => EnvB s'.nvars names ∧ EnvV ctx s0 ρ' names ∧ ∀ v, Value ctx.defs (semEnv ctx s0 ρ env) e v ↔ Value ctx.defs (semEnv ctx s0 ρ' names) x v := by
  unfold sameAt at h
  cases hba : baseAt ctx s a (Lin.const o) n false s.mem with
  | none => simp only [hba] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, trivial⟩
  | some base =>
    simp only [hba] at h
    obtain ⟨hvB, hbB, hmlB⟩ := baseAt_sound H.facts hba H.pieces.good wf.pieces
    obtain ⟨⟨open_, s0'⟩, _, e0, h⟩ := V.bind_ok h
    obtain ⟨ρ0, c0, hbO, hvO, hmlO, semO⟩ := opened_sound E e0 H wf hbB hvB hmlB
    obtain ⟨habB, habV, habL⟩ := peelPuts_base_props hbO hvO hmlO
    obtain ⟨⟨r, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1', is⟩ := evalMut_sound E (.spec _) MUT_FUEL e1 c0.holds c0.wf (hb.mono c0.mono) (hv.agree hb c0.agree) ⟨habB, habV, habL⟩
    have c1 := c0.then c1'
    cases r with
    | inr l =>
      obtain ⟨names, x⟩ := l
      cases V.pure_ok h
      obtain ⟨b, v, same⟩ := is
      exact ⟨ρ1, c1, b, v, by rw [semEnv_agree hb c1.agree]; exact same⟩
    | inl spec =>
      cases hva : valueAtBytes ctx s1 a (Lin.const o) n false s1.mem with
      | none => simp only [hva] at h; cases V.pure_ok h; exact ⟨ρ1, c1, trivial⟩
      | some triple =>
        obtain ⟨held, known, s2⟩ := triple
        simp only [hva] at h
        obtain ⟨_, _, h2, h'⟩ := V.bind_ok h
        cases V.pure_ok h'
        obtain ⟨hbSpec, hvSpec, hmlSpec, hval⟩ := is
        obtain ⟨bsSpec, _, _, hsemSpec⟩ := SVal.mut_bytes hmlSpec hvSpec
        obtain ⟨ρ2, c2, hvAct, hbAct, hmlAct, bsAct, hsemAct, hlenAct, gAct⟩ :=
          valueAtBytes_sound hva c1.holds c1.wf (bounded_const _ _) c1.holds.pieces.good c1.wf.pieces
        -- the array as it was opened is the same bytes
        have c12 := c1'.then c2
        have act : ∀ v, v = (if held = base then open_ else held) → v.bounded s2.nvars ∧ v.valid ctx s0 ρ2 ∧ mutValLen ctx v = some n ∧ semv ctx s0 ρ2 v = .bytes bsAct := fun v ev => by
          split at ev
          next eq =>
            subst ev eq
            exact ⟨SVal.bounded_mono c12.mono hbO, (SVal.valid_agree hbO c12.agree).mp hvO, hmlO, by
              rw [← semv_agree hbO c12.agree, semO, semv_agree hbB (c0.then c12).agree]; exact hsemAct⟩
          · subst ev; exact ⟨hbAct, hvAct, hmlAct, hsemAct⟩
        obtain ⟨hbA, hvA, hmlA, hsemA⟩ := act _ rfl
        obtain ⟨ρ3, c3, same⟩ := mutEq_sound E h2 c2.holds c2.wf hbA (SVal.bounded_mono c2.mono hbSpec) hvA
          ((SVal.valid_agree hbSpec c2.agree).mp hvSpec) hmlA hsemA hlenAct (by rw [← semv_agree hbSpec c2.agree, hsemSpec])
        have hmemAct : ∀ k : Nat, k < n → bsAct[k]? = some (st.mem (a.addr ctx s0 (o + k))).val := fun k hk => by
          obtain ⟨p', e', ne', _, gp'⟩ := gAct k hk
          have hm : s2.mem = s1.mem := (valueAtBytes_mt hva).1
          have so := c2.holds.pieces.so a _ p' (hm ▸ e')
          have area := (newest_mem e').2.1
          rw [ev_const] at e'
          have hso := gp' _ (area ▸ so.says)
          rw [ev_const] at hso
          exact hso
        have inMem : bsAct = (List.range n).map fun k : Nat => (st.mem (a.addr ctx s0 (o + k))).val := by
          refine List.ext_getElem (by simp [hlenAct]) fun k hk1 hk2 => ?_
          rw [List.getElem_map, List.getElem_range]
          have := hmemAct k (hlenAct ▸ hk1); rw [List.getElem?_eq_getElem hk1] at this; injection this
        refine ⟨ρ3, (c1.then c2).then c3, by rw [← inMem, same, ← hsemSpec, semEnv_agree hb c1.agree]; exact hval, fun Mm q k hk => ?_⟩
        obtain ⟨p', e', _, q', _⟩ := gAct k hk
        have hsh : s2.shape = s.shape := ((valueAtBytes_shape hva).trans (evalMut_shape _ MUT_FUEL e1)).trans (opened_shape e0)
        have Mm2 := MemMarksOk.carry hsh wf (c1.then c2).agree Mm
        have hm2 : s2.mem = s1.mem := (valueAtBytes_mt hva).1
        rw [ev_const] at e'; exact Mm2 _ _ p' (hm2 ▸ e') (q' q)

/-- What is so when an `ensures` is begun: nothing is owed, and it holds; or something is owed of a list, and it holds where all of that is so. -/
def EnsureLeft (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (nvars : Nat) (st st' : State) (e : Ensure) : Option (Listed × List Owed) → Prop
  | none => e.holds ctx.contract ctx.defs s0 st'
  | some (m, owed) => m.Ok ctx s0 ρ nvars ∧ (∀ o ∈ owed, o.wf ctx s0 ρ nvars m) ∧
      ((∀ o ∈ owed, o.holds ctx s0 ρ st m) → e.holds ctx.contract ctx.defs s0 st')

/-- Rows that the facts were asked for, but for those that need no asking. -/
theorem each_entail_sound {facts : Facts} {keep : Row → Bool} {rows : List Row} {items rest : Items} {ρ : Nat → Int} (h : each (entail facts) (rows.filter keep) items = .ok ((), rest))
    (hf : ∀ f ∈ facts, f.holds ρ) (no : ∀ r, keep r = false → 0 ≤ ev ρ r) : ∀ r ∈ rows, 0 ≤ ev ρ r := fun r m => by
  cases hk : keep r with
  | false => exact no r hk
  | true => obtain ⟨_, ⟨_, _⟩, h⟩ := each_mem h r (List.mem_filter.mpr ⟨m, hk⟩); exact entail_sound h ρ hf

/-- Where the numbers of the list `[b for x in first..last]` stand in memory, `of` bytes for each, `e` is the bytes that are there. -/
theorem SExpr.each?_value {e b first last : SExpr} {of : Nat} {x : String} (h : e.each? = some (of, b, x, first, last)) :
    (of = 1 ∨ of = 2 ∨ of = 4 ∨ of = 8) ∧ ∀ {defs : List Def} {env : List (String × Val)} {mem : Nat → Byte} {base n : Nat},
      Value defs env (.each b x first last) (.list ((List.range n).map fun k => Val.int (load mem (base + k * of) of))) →
      Value defs env e (.list ((List.range (n * of)).map fun j => Val.int (mem (base + j)).val)) := by
  unfold SExpr.each? at h
  split at h
  · cases h; exact ⟨.inl rfl, fun {_ _ mem base n} v => by simpa [load] using v⟩
  · split at h
    · rename_i hg
      cases h
      refine ⟨(givenOf_spec hg).2.1, fun {_ _ mem base n} v => ?_⟩
      obtain ⟨_, v, bytes⟩ := givenOf_value hg v mem base _ (ofIntsLE_load_range mem of n base)
      cases ofIntsLE_one bytes
      exact v
    · cases h
  · cases h

/-- An `ensures` of an array whose length is given with it, begun. -/
theorem ensureGiven_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym} {e : Ensure} {w r : Nat} {len : RegionLen}
    {res : Option (Listed × List Owed)} {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (h : ensureGiven ctx env s e w len.row items = .ok ((res, s'), rest)) (hw : ctx.contract.outs[w]? = some (e.run, r, len))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) (henv : semEnv ctx s0 ρ env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnsureLeft ctx s0 ρ' s'.nvars st st' e res := by
  unfold ensureGiven at h
  cases heach : e.value.each? with
  | none => simp only [heach] at h; exact (refuse_ok h).elim
  | some parts =>
    obtain ⟨of, b, x, first, last⟩ := parts
    simp only [heach] at h
    obtain ⟨width, bytes⟩ := SExpr.each?_value heach
    have pos : 0 < of := by omega
    obtain ⟨⟨lo, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨hi, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨⟨fi, s3⟩, _, h3, h⟩ := V.bind_ok h
    obtain ⟨⟨la, s4⟩, _, h4, h⟩ := V.bind_ok h
    obtain ⟨_, _, g1, h⟩ := V.bind_ok h
    obtain ⟨_, _, g2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h5 _; injection h5 with h5 h6; subst h5 h6
    obtain ⟨⟨_, _⟩, _, a1, b1⟩ := V.bind_ok h1
    obtain ⟨⟨_, _⟩, _, a2, b2⟩ := V.bind_ok h2
    obtain ⟨⟨_, _⟩, _, a3, b3⟩ := V.bind_ok h3
    obtain ⟨⟨_, _⟩, _, a4, b4⟩ := V.bind_ok h4
    obtain ⟨ρ1, c1, _, _, bl, vl⟩ := number_sound E hb hv (Carried.here H wf) a1 b1
    obtain ⟨ρ2, c2, ag2, le2, bh, vh⟩ := number_sound E hb hv c1 a2 b2
    obtain ⟨ρ3, c3, ag3, le3, bf, vf⟩ := number_sound E hb hv c2 a3 b3
    obtain ⟨ρ4, c4, ag4, le4, _, vz⟩ := number_sound E hb hv c3 a4 b4
    have to4 := Agree.trans le3 ag3 ag4
    rw [ev_agree bl (Agree.trans le2 ag2 to4), henv] at vl; rw [ev_agree bh to4, henv] at vh; rw [ev_agree bf ag4, henv] at vf; rw [henv] at vz
    -- what was asked of the facts: the list goes from the place where the `ensures` begins to where it ends, and that is in the array
    have r1 := each_entail_sound g1 c4.holds.facts fun r hr => by rw [ev_isConst (k := 0) (by simpa using hr)]; exact Int.le_refl _
    have r2 := each_entail_sound g2 c4.holds.facts fun r hr => by
      cases hc : Lin.isConst r with
      | none => simp [hc] at hr
      | some k => rw [ev_isConst hc]; simpa [hc] using hr
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ev_sub, ev_scale] at r1 r2
    obtain ⟨p1, p2, p3, p4⟩ := r1
    obtain ⟨q1, q2, q3⟩ := r2
    rw [RegionLen.ev_row c4.holds.entry len fun r _ e => outs_reg_lt (List.mem_of_getElem? hw) e] at q3
    have inside : len.val s0 ≤ M64 := Nat.le_trans (Nat.le_add_left ..) (E.out (List.mem_of_getElem? hw)).1
    obtain ⟨f, hf⟩ : ∃ f : Nat, ev ρ4 fi = f := ⟨_, (Int.toNat_of_nonneg (Int.nonneg_of_mul_nonneg_right (by omega) (Int.natCast_pos.mpr pos))).symm⟩
    obtain ⟨n, hn⟩ : ∃ n : Nat, ev ρ4 la = (f + n : Nat) := ⟨(ev ρ4 la - f).toNat, by
      have : (of : Int) * f ≤ of * ev ρ4 la := by rw [← hf]; omega
      have := Int.le_of_mul_le_mul_left this (Int.natCast_pos.mpr pos)
      omega⟩
    have hL : ev ρ4 lo = (of * f : Nat) := by rw [Int.natCast_mul, ← hf]; omega
    have hH : ev ρ4 hi = (of * f + n * of : Nat) := by
      rw [hn] at p3 p4
      have : (of : Int) * ((f + n : Nat) : Int) = (of * f + n * of : Nat) := by rw [← Int.natCast_mul, Nat.mul_add, Nat.mul_comm of n]
      omega
    rw [hf] at vf; rw [hn] at vz; rw [hL] at vl; rw [hH] at vh
    refine ⟨ρ4, c4, ⟨width, hb.mono c4.mono, hv.agree hb c4.agree⟩, fun o ho => ?_, fun all => ?_⟩
    · rw [List.mem_singleton.mp ho]
      refine ⟨bounded_mono (Nat.le_trans le2 (Nat.le_trans le3 le4)) bl, bounded_mono (Nat.le_trans le3 le4) bh, ?_⟩
      show ev ρ4 hi ≤ 0 + ((ANY / of * of : Nat) : Int)
      have : ANY / of * of = M64 := by rcases width with rfl | rfl | rfl | rfl <;> rfl
      omega
    · have right := all _ (List.mem_singleton.mpr rfl)
      have ad : ∀ j : Nat, (Area.out w).addr ctx s0 (0 + ((of * j : Nat) : Int)) = s0.reg r + of * j := fun j => by simp only [Area.addr, Area.base, hw]; omega
      have val := Value.each_from (fun j => .int (load st.mem (s0.reg r + of * j) of)) vf vz fun j h1 h2 => by
        obtain ⟨v, he, hl⟩ := right j (by
          show ev ρ4 lo ≤ 0 + ((of * j : Nat) : Int)
          have := Nat.mul_le_mul_left of h1; omega) (by
          show 0 + ((of * j : Nat) : Int) < ev ρ4 hi
          have := Nat.mul_lt_mul_of_pos_left h2 pos
          rw [Nat.mul_add, Nat.mul_comm of n] at this; omega)
        dsimp only at hl
        rw [ad] at hl
        rw [hl, ← henv, semEnv_agree hb c4.agree]; exact he
      have same : (List.range' f n).map (fun j => Val.int (load st.mem (s0.reg r + of * j) of)) = (List.range n).map fun k => Val.int (load st.mem (s0.reg r + of * f + k * of) of) := by
        rw [List.range'_eq_map_range, List.map_map]
        exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.mul_add, Nat.mul_comm of i, Nat.add_assoc]
      refine ⟨r, len, (of * f : Nat), (of * f + n * of : Nat), (List.range (n * of)).map fun j => (st.mem (s0.reg r + of * f + j)).val, List.mem_of_getElem? hw, vl, vh, ?_, by omega, by simp, by omega, fun i hi => ?_⟩
      · rw [Val.bytes, List.map_map]
        exact bytes (same ▸ val)
      · rw [hmem, List.getElem_map, List.getElem_range, Int.toNat_natCast]

/-- **An `ensures`, begun.** Either it is shown and holds of the state at the return (`st'`, whose memory is that of the state `st` the verifier is at), or it is said
what is still owed, and it holds where all of that is so. -/
theorem ensureStart_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym} {e : Ensure} {res : Option (Listed × List Owed)}
    {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (h : ensureStart ctx env s e items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnsureLeft ctx s0 ρ' s'.nvars st st' e res := by
  unfold ensureStart at h
  cases hfo : findOutNamed e.run ctx.contract.outs 0 with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some wn =>
    obtain ⟨w, len⟩ := wn
    simp only [hfo] at h
    obtain ⟨r, _, hw⟩ := findOutNamed_spec hfo
    simp only [Nat.sub_zero] at hw
    cases len with
    | reg n each => exact ensureGiven_sound E h hw H wf hb hv (henv ρ (Agree.refl _ _)) hmem
    | const n =>
    dsimp only at h
    -- a list: the `ensures` itself, or what it is in the end
    have list : ∀ {names : List (String × SVal)} {x : SExpr} {s0' : Sym} {items0 : Items} {ρ0 : Nat → Int}, (do
        let (l, _, s) ← eachOf ctx NO_LIST LIST 1 names s0' x
        let (o, s) ← evalEnsureBounds ctx env s e (l.n * l.eb)
        if n < o + l.n * l.eb then refuse "an `ensures`: list longer than the run"
        else pure (some ((⟨.out w, o, l, hasSeqHeld s.spec⟩ : Listed), [Owed.part (Lin.const o) (Lin.const (o + l.n * l.eb : Nat))]), s) : V (Option (Listed × List Owed) × Sym)) items0 = .ok ((res, s'), rest) →
        Carried ctx s0 ρ s ρ0 s0' st → EnvB s0'.nvars names → EnvV ctx s0 ρ0 names →
        (∀ v, Value ctx.defs (semEnv ctx s0 ρ env) e.value v ↔ Value ctx.defs (semEnv ctx s0 ρ0 names) x v) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnsureLeft ctx s0 ρ' s'.nvars st st' e res := fun {names x s0' items0 ρ0} h c0 hbn hvn same => by
      obtain ⟨⟨l, by_, s1⟩, _, eres, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, is, said⟩ := eachOf_sound E LIST eres (.inl rfl) c0.holds c0.wf hbn hvn
      dsimp only at h
      obtain ⟨⟨o, s5⟩, _, ebd, h⟩ := V.bind_ok h
      vsplit at h
      · exact (refuse_ok h).elim
      · next hn =>
          have := V.pure_ok h; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
          have c01 := c0.then c1
          obtain ⟨ρ5, c5, vlo, vhi⟩ := evalEnsureBounds_sound E env ebd c1.holds c1.wf (hb.mono c01.mono) (hv.agree hb c01.agree)
          have c15 := c01.then c5
          rw [henv ρ5 c15.agree] at vlo vhi
          have be := said.bounded; have ve := said.valid
          have ok : (⟨.out w, o, l, hasSeqHeld s'.spec⟩ : Listed).Ok ctx s0 ρ5 s'.nvars := ⟨said.width, be.mono c5.mono, ve.agree be c5.agree⟩
          refine ⟨ρ5, c15, ok, fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨bounded_const _ _, bounded_const _ _, by rw [ev_const]; dsimp only; omega⟩, fun all => ?_⟩
          have pos : 0 < l.eb := by have := said.width; omega
          have right := all _ (List.mem_singleton.mpr rfl)
          have val := Listed.value (m := ⟨.out w, o, l, hasSeqHeld s'.spec⟩) (is.agree be c5.agree) rfl (Int.natCast_nonneg _) hw fun j hj => right j (by rw [ev_const]; dsimp only; omega) (by
            rw [ev_const]
            have : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ hj
            rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at this
            show (o : Int) + ((l.eb * j : Nat) : Int) < _; omega)
          dsimp only at val; rw [Int.toNat_natCast, ← semEnv_agree hbn c1.agree] at val
          have val := (same _).mpr val
          rw [henv ρ (Agree.refl _ _)] at val
          unfold Ensure.holds
          refine ⟨r, .const n, o, (o : Int) + ((l.n * l.eb : Nat) : Int), (List.range (l.n * l.eb)).map fun j => st.mem (s0.reg r + o + j), List.mem_of_getElem? hw,
            vlo, vhi, ?_, by omega, by simp only [List.length_map, List.length_range], by show _ ≤ (n : Int); omega, fun k hk => ?_⟩
          · simpa only [List.map_map, Function.comp_def] using val
          · rw [hmem]; simp [Int.toNat_natCast]
    split at h
    · next whole =>
      simp only [Bool.and_eq_true, beq_iff_eq] at whole
      obtain ⟨⟨left, s1⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨ρ', c, is⟩ := sameAt_sound E h1 H wf hb hv
      cases left with
      | none => exact list h c (hb.mono c.mono) (hv.agree hb c.agree) fun _ => by rw [semEnv_agree hb c.agree]
      | some pair =>
        obtain ⟨known, mlist⟩ := pair
        cases mlist with
        | some l => obtain ⟨names, x⟩ := l; exact list h c is.1 is.2.1 is.2.2
        | none =>
          have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
          obtain ⟨hval, _⟩ := is
          rw [henv ρ (Agree.refl _ _)] at hval
          have ad : ∀ k : Nat, (Area.out w).addr ctx s0 (0 + (k : Int)) = s0.reg r + k := fun k => by simp only [Area.addr, Area.base, hw]; omega
          simp only [ad] at hval
          have len : ((List.range n).map fun k => (st.mem (s0.reg r + k)).val).length = n := by rw [List.length_map, List.length_range]
          refine ⟨ρ', c, r, .const n, 0, (n : Int), _, List.mem_of_getElem? hw, by rw [whole.1.2]; exact Value.num (by omega), by rw [whole.2]; exact Value.num (Int.natCast_nonneg n), hval,
            by omega, by omega, Int.le_refl _, fun k hk => ?_⟩
          rw [hmem, Int.toNat_zero, Nat.add_zero, List.getElem_map, List.getElem_range]
    · exact list h (Carried.here H wf) hb hv fun _ => Iff.rfl


end Ode
