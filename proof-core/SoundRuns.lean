import Contract
/-!
# The arrays that a function is given

What is so of each of `Contract.runs`, and of the three lists that are taken from it.
-/
namespace Ode

/-- What the registers of `reg` say that an array has. -/
def RegionLen.by (reg : Nat → Nat) : RegionLen → Nat
  | .reg r w => reg r * w
  | .const n => n

/-- The same as `Contract.regions`, `Contract.outs`, `Contract.inouts` and `Contract.bufSpan`, of some of the arguments. -/
abbrev regionsIn (c : Contract) (args : List (String × Kind)) (regs : List Nat) : List (Nat × RegionLen) := regionsOf (runsIn c args regs)
abbrev outsIn (c : Contract) (args : List (String × Kind)) (regs : List Nat) : List (String × Nat × RegionLen) := outsOf (runsIn c args regs)
abbrev inoutsIn (c : Contract) (args : List (String × Kind)) (regs : List Nat) : List (String × Nat × RegionLen) := inoutsOf (runsIn c args regs)
def bufSpanIn (c : Contract) (reg : Nat → Nat) (name : String) (args : List (String × Kind)) (regs : List Nat) : Option (Nat × Nat) :=
  ((runsIn c args regs).find? (·.name == name)).map fun a => (reg a.base, a.len.by reg)

section
variable {c : Contract} {args : List (String × Kind)} {regs : List Nat} {x : String} {r : Nat} {m : Mode} {e : Extent} {l : RegionLen}

@[simp] theorem runsIn_nil : runsIn c [] regs = [] := by cases regs <;> rfl
@[simp] theorem runsIn_nil' : runsIn c args [] = [] := by
  cases args with
  | nil => rfl
  | cons a args => obtain ⟨x, k⟩ := a; cases k <;> rfl
@[simp] theorem runsIn_number : runsIn c ((x, .number) :: args) (r :: regs) = runsIn c args regs := rfl
theorem runsIn_some (h : c.lenOf e = some l) : runsIn c ((x, .array m e) :: args) (r :: regs) = ⟨x, r, m, l⟩ :: runsIn c args regs := by simp only [runsIn, h]
theorem len_given {len : String} {w : Nat} (h : c.regOf len = some r) : c.lenOf (.given len w) = some (.reg r w) := by simp only [Contract.lenOf, h, Option.map_some]
theorem len_const {n : Nat} : c.lenOf (.const n) = some (.const n) := rfl
theorem runsIn_none (h : c.lenOf e = none) : runsIn c ((x, .array m e) :: args) (r :: regs) = runsIn c args regs := by simp only [runsIn, h]

variable {a : Run} {runs : List Run}
@[simp] theorem regionsOf_nil : regionsOf [] = [] := rfl
@[simp] theorem outsOf_nil : outsOf [] = [] := rfl
@[simp] theorem inoutsOf_nil : inoutsOf [] = [] := rfl
@[simp] theorem regionsOf_read : regionsOf (⟨x, r, .read, l⟩ :: runs) = (r, l) :: regionsOf runs := by simp [regionsOf]
@[simp] theorem regionsOf_out : regionsOf (⟨x, r, .out, l⟩ :: runs) = regionsOf runs := by simp [regionsOf]
@[simp] theorem regionsOf_inout : regionsOf (⟨x, r, .inout, l⟩ :: runs) = regionsOf runs := by simp [regionsOf]
@[simp] theorem outsOf_read : outsOf (⟨x, r, .read, l⟩ :: runs) = outsOf runs := by simp [outsOf]
@[simp] theorem outsOf_out : outsOf (⟨x, r, .out, l⟩ :: runs) = (x, r, l) :: outsOf runs := by simp [outsOf]
@[simp] theorem outsOf_inout : outsOf (⟨x, r, .inout, l⟩ :: runs) = (x, r, l) :: outsOf runs := by simp [outsOf]
@[simp] theorem inoutsOf_read : inoutsOf (⟨x, r, .read, l⟩ :: runs) = inoutsOf runs := by simp [inoutsOf]
@[simp] theorem inoutsOf_out : inoutsOf (⟨x, r, .out, l⟩ :: runs) = inoutsOf runs := by simp [inoutsOf]
@[simp] theorem inoutsOf_inout : inoutsOf (⟨x, r, .inout, l⟩ :: runs) = (x, r, l) :: inoutsOf runs := by simp [inoutsOf]

theorem mem_regionsOf : (r, l) ∈ regionsOf runs ↔ ∃ x, ⟨x, r, .read, l⟩ ∈ runs := by
  simp only [regionsOf, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨⟨x, _, _, _⟩, h, hm, h1, h2⟩ => ⟨x, by subst hm h1 h2; exact h⟩, fun ⟨x, h⟩ => ⟨_, h, rfl, rfl, rfl⟩⟩
theorem mem_outsOf : (x, r, l) ∈ outsOf runs ↔ ∃ m, m ≠ .read ∧ ⟨x, r, m, l⟩ ∈ runs := by
  simp only [outsOf, List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, _, m, _⟩, h, hm, h0, h1, h2⟩ => ⟨m, hm, by subst h0 h1 h2; exact h⟩, fun ⟨m, hm, h⟩ => ⟨_, h, hm, rfl, rfl, rfl⟩⟩
theorem mem_inoutsOf : (x, r, l) ∈ inoutsOf runs ↔ ⟨x, r, .inout, l⟩ ∈ runs := by
  simp only [inoutsOf, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, _, _, _⟩, h, hm, h0, h1, h2⟩ => by subst hm h0 h1 h2; exact h, fun h => ⟨_, h, rfl, rfl, rfl, rfl⟩⟩
end

theorem apart_of_bytes {b n d m : Nat} (h : ∀ a, b ≤ a → a < b + n → ¬ (d ≤ a ∧ a < d + m)) : Apart b n d m := by
  unfold Apart
  rcases Nat.eq_zero_or_pos n with e | n0
  · exact .inl e
  rcases Nat.eq_zero_or_pos m with e | m0
  · exact .inr (.inl e)
  have := h (max b d)
  omega

/-- The names of the arrays are names of arguments, in their order. -/
theorem runs_names (c : Contract) : ∀ (args : List (String × Kind)) (regs : List Nat), ((runsIn c args regs).map (·.name)).Sublist (args.map (·.1))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | (x, k) :: args, r :: regs => by
    have ih := runs_names c args regs
    cases k with
    | number => exact ih.cons _
    | array m e =>
      cases hl : c.lenOf e with
      | none => rw [runsIn_none hl]; exact ih.cons _
      | some l => rw [runsIn_some hl]; exact ih.cons_cons _

/-- Where no two arguments have one name, an array is found by its name. -/
theorem Contract.bufSpan_of {c : Contract} (once : (c.args.map (·.1)).Nodup) {s : State} {a : Run} (h : a ∈ c.runs) : c.bufSpan s a.name = some (s.reg a.base, a.len.val s) := by
  have find : ∀ {l : List Run}, (l.map (·.name)).Nodup → a ∈ l → l.find? (·.name == a.name) = some a := fun {l} nd h => by
    induction l with
    | nil => cases h
    | cons b l ih =>
      simp only [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have : b.name ≠ a.name := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
        rw [List.find?_cons_of_neg (by simpa using this)]; exact ih nd.2 h
  unfold Contract.bufSpan Contract.runs; rw [find ((runs_names c _ _).nodup once) h]; rfl

/-- Each is an argument: the array of that name, whose address is in the register of that argument. -/
theorem mem_runsIn {c : Contract} {a : Run} : ∀ {args : List (String × Kind)} {regs : List Nat}, a ∈ runsIn c args regs →
    ∃ e, ((a.name, Kind.array a.mode e), a.base) ∈ args.zip regs ∧ c.lenOf e = some a.len
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (x, k) :: args, r :: regs, h => by
    have later (h : a ∈ runsIn c args regs) : ∃ e, ((a.name, Kind.array a.mode e), a.base) ∈ ((x, k) :: args).zip (r :: regs) ∧ c.lenOf e = some a.len := by
      obtain ⟨e, m, h⟩ := mem_runsIn h; exact ⟨e, List.mem_cons_of_mem _ m, h⟩
    cases k with
    | number => exact later h
    | array m e =>
      cases hl : c.lenOf e with
      | none => exact later (by rwa [runsIn_none hl] at h)
      | some l =>
        rw [runsIn_some hl] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨e, by simp, hl⟩
        · exact later h

/-- The names of arrays that may be written are names of arguments, each once. -/
theorem outs_names {c : Contract} : ∀ (args : List (String × Kind)) (regs : List Nat), ((outsIn c args regs).map (·.1)).Sublist (args.map (·.1))
  | [], _ => by simp [outsIn]
  | _ :: _, [] => by simp [outsIn]
  | (x, k) :: args, r :: regs => by
    have ih := outs_names (c := c) args regs
    cases k with
    | number => exact ih.cons _
    | array m e =>
      cases hl : c.lenOf e with
      | none => rw [outsIn, runsIn_none hl]; exact ih.cons _
      | some l =>
        rw [outsIn, runsIn_some hl]
        cases m with
        | read => rw [outsOf_read]; exact ih.cons _
        | out => rw [outsOf_out]; exact ih.cons_cons _
        | inout => rw [outsOf_inout]; exact ih.cons_cons _

theorem runsIn_base {c : Contract} {a : Run} {args : List (String × Kind)} {regs : List Nat} (h : a ∈ runsIn c args regs) : a.base ∈ regs := by
  obtain ⟨_, m, _⟩ := mem_runsIn h; exact (List.of_mem_zip m).2

/-- What is so of an array among the later arguments is so of it among all. -/
theorem runsIn_tail {c : Contract} {a : Run} {args : List (String × Kind)} {regs : List Nat} (k : String × Kind) (r : Nat) (h : a ∈ runsIn c args regs) : a ∈ runsIn c (k :: args) (r :: regs) := by
  obtain ⟨_, k⟩ := k
  cases k with
  | number => exact h
  | array m e =>
    cases hl : c.lenOf e with
    | none => rw [runsIn_none hl]; exact h
    | some l => rw [runsIn_some hl]; exact List.mem_cons_of_mem _ h

theorem envIn_cons_lookup_ne {c : Contract} {s : State} {x y : String} {k : Kind} {r : Nat} {args : List (String × Kind)} {regs : List Nat} (hne : x ≠ y) :
    (envIn c s ((y, k) :: args) (r :: regs)).lookup x = (envIn c s args regs).lookup x := by
  cases k with
  | number => simp only [envIn, List.lookup_cons, beq_false_of_ne hne]
  | array m e => cases m <;> simp only [envIn] <;> cases c.lenOf e <;> simp only [List.lookup_cons, beq_false_of_ne hne]

/-- The address of an array that is given may show in the trace, and so may how long it is. -/
theorem mem_cleanIn {c : Contract} {x : String} {m : Mode} {e : Extent} {r : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, ((x, Kind.array m e), r) ∈ args.zip regs → r ∈ cleanIn c args regs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (_, _) :: _, _ :: _, h => by
    rcases List.mem_cons.mp (List.zip_cons_cons .. ▸ h) with e | h
    · cases e; exact List.mem_append_left _ (List.mem_cons_self ..)
    · exact List.mem_append_right _ (mem_cleanIn h)

theorem mem_cleanIn_len {c : Contract} {x : String} (len : c.isRegionLen x = true) {r : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, regOfIn x args regs = some r → r ∈ cleanIn c args regs
  | [], _, h => by simp [regOfIn] at h
  | _ :: _, [], h => by simp [regOfIn] at h
  | (y, k) :: args, r' :: regs, h => by
    unfold regOfIn at h
    split at h
    · next e => cases h; cases eq_of_beq e; refine List.mem_append_left _ ?_; cases k <;> simp [len]
    · exact List.mem_append_right _ (mem_cleanIn_len len h)

theorem run_clean {c : Contract} {a : Run} (h : a ∈ c.runs) : a.base ∈ c.cleanAtEntry ∧ ∀ r w, a.len = .reg r w → r ∈ c.cleanAtEntry := by
  obtain ⟨e, m, hl⟩ := mem_runsIn h
  refine ⟨List.mem_cons_of_mem _ (mem_cleanIn m), fun r w hr => List.mem_cons_of_mem _ ?_⟩
  cases e with
  | const _ => rw [hr] at hl; cases hl
  | given len =>
    obtain ⟨r', h', e⟩ := Option.map_eq_some_iff.mp (hr ▸ hl)
    cases e
    exact mem_cleanIn_len (List.any_eq_true.mpr ⟨_, (List.of_mem_zip m).1, beq_self_eq_true _⟩) h'

/-- It is as long in both of two states, where what may show in the trace is the same in both. -/
theorem run_len_same {c : Contract} {s t : State} (clean : ∀ r ∈ c.cleanAtEntry, s.reg r = t.reg r) {a : Run} (h : a ∈ c.runs) : a.len.val s = a.len.val t := by
  cases hl : a.len with
  | const _ => rfl
  | reg r w => simp only [RegionLen.val, clean r ((run_clean h).2 r w hl)]

end Ode
