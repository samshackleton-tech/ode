import SoundAccord1Arrays
import SoundSpecW
/-!
# What is passed, here and there

`sameArgs` matches the parameters of a contract of Accord 1 with the arguments of the restated contract. This file says what
follows of a call: each name of the restated contract stands for what the parameter is (`Related`).
-/
namespace Ode

/-! ## Arguments with their registers -/

section
variable {c : Contract} {s : State} {reg : Nat → Nat}

/-- The register of the argument with this name. -/
theorem regOfIn_of_mem {x : String} {k : Kind} {r : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, (args.map (·.1)).Nodup → ((x, k), r) ∈ args.zip regs → regOfIn x args regs = some r
  | [], _, _, m => by simp at m
  | _ :: _, [], _, m => by simp at m
  | (y, j) :: args, r' :: regs, nd, m => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at m
    unfold regOfIn
    rcases m with ⟨⟨rfl, _⟩, rfl⟩ | m
    · simp
    · have : y ≠ x := fun e => nd.1 (e ▸ List.mem_map_of_mem (List.of_mem_zip m).1)
      simp only [beq_iff_eq, this, ite_false]
      exact regOfIn_of_mem nd.2 m

theorem mem_of_regionsIn {r : Nat} {l : RegionLen} : ∀ {args : List (String × Kind)} {regs : List Nat}, (r, l) ∈ regionsIn c args regs →
    (∃ x len lr, ((x, Kind.bytes len), r) ∈ args.zip regs ∧ c.regOf len = some lr ∧ l = .reg lr) ∨ ∃ x n, ((x, Kind.bytesConst n), r) ∈ args.zip regs ∧ l = .const n
  | [], _, h => by simp [regionsIn] at h
  | _ :: _, [], h => by simp [regionsIn] at h
  | (y, j) :: args, r' :: regs, h => by
    have later (h : (r, l) ∈ regionsIn c args regs) : (∃ x len lr, ((x, Kind.bytes len), r) ∈ ((y, j) :: args).zip (r' :: regs) ∧ c.regOf len = some lr ∧ l = .reg lr) ∨
        ∃ x n, ((x, Kind.bytesConst n), r) ∈ ((y, j) :: args).zip (r' :: regs) ∧ l = .const n := by
      rcases mem_of_regionsIn h with ⟨x, len, lr, m, h⟩ | ⟨x, n, m, h⟩
      · exact .inl ⟨x, len, lr, by simp [m], h⟩
      · exact .inr ⟨x, n, by simp [m], h⟩
    cases j with
    | number | out _ | inout _ => exact later (by simpa only [regionsIn] using h)
    | bytesConst n =>
      simp only [regionsIn, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact .inr ⟨y, n, by simp, rfl⟩
      · exact later h
    | bytes len =>
      simp only [regionsIn] at h
      split at h
      · rename_i lr hl
        simp only [List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact .inl ⟨y, len, lr, by simp, hl, rfl⟩
        · exact later h
      · exact later h

theorem mem_of_outsIn {x : String} {r n : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, (x, r, n) ∈ outsIn args regs →
    ((x, Kind.out n), r) ∈ args.zip regs ∨ ((x, Kind.inout n), r) ∈ args.zip regs
  | [], _, h => by simp [outsIn] at h
  | _ :: _, [], h => by simp [outsIn] at h
  | (y, j) :: args, r' :: regs, h => by
    have later (h : (x, r, n) ∈ outsIn args regs) : ((x, Kind.out n), r) ∈ ((y, j) :: args).zip (r' :: regs) ∨ ((x, Kind.inout n), r) ∈ ((y, j) :: args).zip (r' :: regs) := by
      rcases mem_of_outsIn h with m | m <;> simp [m]
    cases j with
    | number | bytes _ | bytesConst _ => exact later (by simpa only [outsIn] using h)
    | out m | inout m =>
      simp only [outsIn, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · simp
      · exact later h

theorem mem_of_inoutsIn {x : String} {r n : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, (x, r, n) ∈ inoutsIn args regs → ((x, Kind.inout n), r) ∈ args.zip regs
  | [], _, h => by simp [inoutsIn] at h
  | _ :: _, [], h => by simp [inoutsIn] at h
  | (y, j) :: args, r' :: regs, h => by
    cases j with
    | number | bytes _ | bytesConst _ | out _ => simp [mem_of_inoutsIn (by simpa only [inoutsIn] using h)]
    | inout m =>
      simp only [inoutsIn, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · simp
      · simp [mem_of_inoutsIn h]

/-- Runs that may be written have different names, so two of them are two arguments. -/
theorem outsIn_pairwise {R : String × Nat × Nat → String × Nat × Nat → Prop} : ∀ {args : List (String × Kind)} {regs : List Nat}, (args.map (·.1)).Nodup →
    (∀ a ∈ outsIn args regs, ∀ b ∈ outsIn args regs, a.1 ≠ b.1 → R a b) → (outsIn args regs).Pairwise R
  | [], _, _, _ => by simp [outsIn]
  | _ :: _, [], _, _ => by simp [outsIn]
  | (y, j) :: args, r' :: regs, nd, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have name {a : String × Nat × Nat} (m : a ∈ outsIn args regs) : y ≠ a.1 := fun e => by
      obtain ⟨x, r, n⟩ := a
      rcases mem_of_outsIn m with m | m <;> exact nd.1 (by rw [e]; exact List.mem_map_of_mem (List.of_mem_zip m).1)
    cases j with
    | number | bytes _ | bytesConst _ => simp only [outsIn] at h ⊢; exact outsIn_pairwise nd.2 h
    | out m | inout m =>
      simp only [outsIn] at h ⊢
      exact List.pairwise_cons.mpr ⟨fun b hb => h _ (by simp) b (by simp [hb]) (name hb), outsIn_pairwise nd.2 fun a ha b hb => h a (by simp [ha]) b (by simp [hb])⟩

/-- What an argument is in a state, as a value of the specification. -/
def argValue (c : Contract) (s : State) (r : Nat) : Kind → Option Val
  | .number => some (.int (s.reg r))
  | .bytes len => (c.regOf len).map fun l => .bytes ((List.range (s.reg l)).map fun k => (s.mem (s.reg r + k)).val)
  | .bytesConst n | .inout n => some (.bytes ((List.range n).map fun k => (s.mem (s.reg r + k)).val))
  | .out _ => none

theorem envIn_lookup {x : String} {k : Kind} {r : Nat} {v : Val} : ∀ {args : List (String × Kind)} {regs : List Nat}, (args.map (·.1)).Nodup → ((x, k), r) ∈ args.zip regs →
    argValue c s r k = some v → (envIn c s args regs).lookup x = some v
  | [], _, _, m, _ => by simp at m
  | _ :: _, [], _, m, _ => by simp at m
  | (y, j) :: args, r' :: regs, nd, m, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at m
    rcases m with ⟨⟨rfl, rfl⟩, rfl⟩ | m
    · cases k with
      | number | bytesConst _ | inout _ => cases h; simp [envIn]
      | out _ => cases h
      | bytes len =>
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [envIn, hl]
    · have ne : (x == y) = false := by simpa using fun e : x = y => nd.1 (e ▸ List.mem_map_of_mem (List.of_mem_zip m).1)
      have ih := envIn_lookup nd.2 m h
      cases j with
      | number | bytesConst _ | inout _ => simp only [envIn, List.lookup_cons, ne]; exact ih
      | out _ => simp only [envIn]; exact ih
      | bytes len =>
        simp only [envIn]
        split
        · simp only [List.lookup_cons, ne]; exact ih
        · exact ih

theorem mem_of_bufSpanIn {x : String} {b m : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, bufSpanIn c reg x args regs = some (b, m) →
    ∃ k r, ((x, k), r) ∈ args.zip regs ∧ b = reg r ∧ ((∃ len l, k = .bytes len ∧ c.regOf len = some l ∧ m = reg l) ∨ k = .bytesConst m ∨ k = .out m ∨ k = .inout m)
  | [], _, h => by simp [bufSpanIn] at h
  | _ :: _, [], h => by simp [bufSpanIn] at h
  | (y, j) :: args, r' :: regs, h => by
    unfold bufSpanIn at h
    split at h
    · rename_i e; cases eq_of_beq e
      cases j with
      | number => simp at h
      | bytesConst n | out n | inout n => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, r', List.mem_cons_self, rfl, by simp⟩
      | bytes len =>
        obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        exact ⟨_, r', List.mem_cons_self, rfl, .inl ⟨len, l, rfl, hl, rfl⟩⟩
    · obtain ⟨k, r, m, rest⟩ := mem_of_bufSpanIn h; exact ⟨k, r, by simp [m], rest⟩

theorem mem_of_cleanIn {r : Nat} : ∀ {args : List (String × Kind)} {regs : List Nat}, r ∈ cleanIn c args regs →
    ∃ x k, ((x, k), r) ∈ args.zip regs ∧ (k = .number → ¬ (c.hidden.contains x = true ∧ c.isRegionLen x = false))
  | [], _, h => by simp [cleanIn] at h
  | _ :: _, [], h => by simp [cleanIn] at h
  | (y, j) :: args, r' :: regs, h => by
    simp only [cleanIn, List.mem_append] at h
    rcases h with h | h
    · cases j with
      | number =>
        simp only at h
        split at h
        · simp at h
        · rename_i hc; cases List.mem_singleton.mp h; exact ⟨y, _, List.mem_cons_self, fun _ hh => hc (by rw [hh.1, hh.2]; rfl)⟩
      | _ => cases List.mem_singleton.mp h; exact ⟨y, _, List.mem_cons_self, fun e => by cases e⟩
    · obtain ⟨x, k, m, rest⟩ := mem_of_cleanIn h; exact ⟨x, k, by simp [m], rest⟩
end

end Ode

namespace Accord

open Ode (State Contract SExpr Def)
open Same

/-! ## Parameters, matched -/

/-- A parameter of a contract of Accord 1, and what it is given in by the restated contract: its name there, and that of its length, and
its registers. -/
inductive Arg where
  | slice (x l : String) (r rl : Nat)
  | fixed (x : String) (changed : Bool) (n w r : Nat)
  | number (x : String) (w r : Nat)
  | signed (x : String) (w r : Nat)
  | flag (x : String) (r : Nat)

def Arg.name : Arg → String
  | .slice x .. | .fixed x .. | .number x .. | .signed x .. | .flag x .. => x

/-- What its names stand for, where it is parameter `k`. -/
def Arg.means (k : Nat) : Arg → List (String × Means)
  | .slice x l .. => [(x, .array (.old k) 1), (l, .value (.len (.old k)) 0)]
  | .fixed x _ _ w _ => [(x, .array (.old k) w)]
  | .number x w _ => [(x, if w == 8 then .value (.old k) 0 else .low (.old k) w)]
  | .signed x w _ => [(x, .signed (.old k) w)]
  | .flag x _ => [(x, .flag (.old k))]

/-- As `places` has it. -/
def Arg.place : Arg → Kind × Nat × Option Nat
  | .slice _ _ r rl => (.list none (.unsigned 1), r, some rl)
  | .fixed _ _ n w r => (.list (some n) (.unsigned w), r, none)
  | .number _ w r => (.unsigned w, r, none)
  | .signed _ w r => (.signed w, r, none)
  | .flag _ r => (.bool, r, none)

/-- The arguments of the restated contract, each with its register. -/
def Arg.given : Arg → List ((String × Ode.Kind) × Nat)
  | .slice x l r rl => [((x, .bytes l), r), ((l, .number), rl)]
  | .fixed x changed n w r => [((x, if changed then .inout (n * w) else .bytesConst (n * w)), r)]
  | .number x _ r | .signed x _ r | .flag x r => [((x, .number), r)]

/-- It may be changed there where it may be changed here. -/
def Arg.Fits (p : Procedure) (k : Nat) : Arg → Prop
  | .slice .. => p.mayChange.contains k = false
  | .fixed _ changed n w _ => 0 < w ∧ 0 < n ∧ p.mayChange.contains k = changed
  | .signed _ w _ => 0 < w
  | _ => True

theorem sameArgs_args {p : Procedure} {k : Nat} {ks : List Kind} {as : List (String × Ode.Kind)} : ∀ {ns : List (String × Means)} {rs : List Nat} {there : List (Kind × Nat × Option Nat)},
    sameArgs p k ks as = some ns → places ks rs = some there →
    ∃ ms : List Arg, there = ms.map Arg.place ∧ ks = ms.map (fun m => m.place.1) ∧ as.zip rs = ms.flatMap Arg.given ∧ (as.zip rs).map Prod.fst = as ∧
      ns = (ms.zipIdx k).flatMap (fun x => x.1.means x.2) ∧ ∀ x ∈ ms.zipIdx k, x.1.Fits p x.2 := by
  fun_induction sameArgs p k ks as with
  | case1 k =>
    intro ns rs there h hp
    cases h; cases hp
    exact ⟨[], by simp⟩
  | case2 k ks x l l' as c ih =>
    intro ns rs there h hp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
    obtain ⟨rfl, c⟩ := c
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | a :: n :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.slice x l a n :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c
      · exact fits x hx
    | [_], hp => simp [places] at hp
    | [], hp => simp [places] at hp
  | case4 k n w ks x a as c ih =>
    intro ns rs there h hp
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨w0, n0⟩, c⟩ := c
    have : ∃ ch, a = (if ch then .inout (n * w) else .bytesConst (n * w)) ∧ p.mayChange.contains k = ch := by
      split at c
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c; exact ⟨false, by rw [c.1]; rfl, c.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at c; exact ⟨true, by rw [c.1]; rfl, c.2⟩
      · cases c
    obtain ⟨ch, rfl, hch⟩ := this
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.fixed x ch n w r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w0, n0, hch⟩
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case6 k w ks x as ih =>
    intro ns rs there h hp
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.number x w r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case7 k w ks x as w0 ih =>
    intro ns rs there h hp
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.signed x w r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact w0
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case9 k ks x as ih =>
    intro ns rs there h hp
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.flag x r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case3 | case5 | case8 | case10 => intro _ _ _ h; cases h

/-! ## What is known of a call -/

/-- What `restates` has found of the arguments. -/
structure Passed (p : Procedure) (c : Contract) (arm : Bool) (names : List (String × Means)) (ms : List Arg) : Prop where
  there : places p.takes (argRegs arm) = some (ms.map Arg.place)
  kinds : p.takes = ms.map fun m => m.place.1
  given : c.args.zip c.argRegs = ms.flatMap Arg.given
  all : (c.args.zip c.argRegs).map Prod.fst = c.args
  once : (c.args.map (·.1)).Nodup
  names_eq : names = (ms.zipIdx 0).flatMap fun x => x.1.means x.2
  fits : ∀ {k : Nat} {m : Arg}, ms[k]? = some m → m.Fits p k

section
variable {p : Procedure} {c : Contract} {arm : Bool} {names : List (String × Means)} {ms : List Arg}

/-- A name stands for what it is of one parameter. -/
theorem Passed.name (P : Passed p c arm names ms) {x : String} {m : Means} (h : names.lookup x = some m) : ∃ (k : Nat) (a : Arg), ms[k]? = some a ∧ (x, m) ∈ a.means k := by
  have := lookup_mem h
  rw [P.names_eq] at this
  obtain ⟨⟨a, k⟩, ha, hm⟩ := List.mem_flatMap.mp this
  exact ⟨k, a, by simpa using (List.mem_zipIdx_iff_getElem?.mp ha), hm⟩

/-- A name that stands for an array is that of a parameter which is one. -/
theorem Passed.named (P : Passed p c arm names ms) {x : String} {e : Expr} {w : Nat} (h : names.lookup x = some (.array e w)) :
    ∃ (k : Nat) (a : Arg), ms[k]? = some a ∧ a.name = x ∧ e = .old k ∧ ∃ l, a.place.1 = .list l (.unsigned w) := by
  obtain ⟨k, a, ha, hm⟩ := P.name h
  refine ⟨k, a, ha, ?_⟩
  cases a <;> simp only [Arg.means, List.mem_cons, Prod.mk.injEq, Means.array.injEq, reduceCtorEq, and_false, List.not_mem_nil, or_false] at hm
  · obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, _, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, _, rfl⟩
  · split at hm <;> simp at hm

theorem Passed.kind (P : Passed p c arm names ms) {k : Nat} {m : Arg} (h : ms[k]? = some m) : p.takes[k]? = some m.place.1 := by rw [P.kinds]; simp [h]
theorem Passed.at_ (P : Passed p c arm names ms) {k : Nat} {d : Kind} (h : p.takes[k]? = some d) : ∃ m, ms[k]? = some m ∧ m.place.1 = d := by
  rw [P.kinds] at h; simpa using h

theorem Passed.zipped (P : Passed p c arm names ms) {k : Nat} {m : Arg} (h : ms[k]? = some m) {e : (String × Ode.Kind) × Nat} (he : e ∈ m.given) : e ∈ c.args.zip c.argRegs := by
  rw [P.given]; exact List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? h, he⟩

theorem Passed.of_zip (P : Passed p c arm names ms) {e : (String × Ode.Kind) × Nat} (he : e ∈ c.args.zip c.argRegs) : ∃ (k : Nat) (m : Arg), ms[k]? = some m ∧ e ∈ m.given := by
  rw [P.given] at he
  obtain ⟨m, hm, he⟩ := List.mem_flatMap.mp he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨k, m, hk, he⟩

theorem Passed.of_args (P : Passed p c arm names ms) {x : String × Ode.Kind} (h : x ∈ c.args) : ∃ r, (x, r) ∈ c.args.zip c.argRegs := by
  rw [← P.all] at h
  obtain ⟨⟨y, r⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨r, hm⟩

theorem Arg.name_given (m : Arg) : ∃ K r, ((m.name, K), r) ∈ m.given := by
  cases m <;> exact ⟨_, _, List.mem_cons_self⟩

/-- A name is that of one argument, and so it belongs to one parameter. -/
theorem one_of_names : ∀ {ms : List Arg} {k j : Nat} {m m' : Arg}, ((ms.flatMap Arg.given).map (·.1.1)).Nodup → ms[k]? = some m → ms[j]? = some m' →
    ∀ {x : String} {K K' : Ode.Kind} {r r' : Nat}, ((x, K), r) ∈ m.given → ((x, K'), r') ∈ m'.given → k = j
  | [], _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp at h
  | a :: ms, k, j, m, m', nd, hk, hj, x, K, K', r, r', h, h' => by
    simp only [List.flatMap_cons, List.map_append, List.nodup_append] at nd
    have rest {i : Nat} {n : Arg} {K : Ode.Kind} {r : Nat} (hi : ms[i]? = some n) (h : ((x, K), r) ∈ n.given) : x ∈ (ms.flatMap Arg.given).map (·.1.1) :=
      List.mem_map.mpr ⟨((x, K), r), List.mem_flatMap.mpr ⟨n, List.mem_of_getElem? hi, h⟩, rfl⟩
    cases k with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases hk
        exact absurd rfl (nd.2.2 x (List.mem_map.mpr ⟨_, h, rfl⟩) x (rest (by simpa using hj) h'))
    | succ k =>
      cases j with
      | zero =>
        cases hj
        exact absurd rfl (nd.2.2 x (List.mem_map.mpr ⟨_, h', rfl⟩) x (rest (by simpa using hk) h))
      | succ j =>
        have : k = j := one_of_names nd.2.1 (by simpa using hk) (by simpa using hj) h h'
        rw [this]

theorem Passed.one (P : Passed p c arm names ms) {k j : Nat} {m m' : Arg} (hk : ms[k]? = some m) (hj : ms[j]? = some m') {x : String} {K K' : Ode.Kind} {r r' : Nat}
    (h : ((x, K), r) ∈ m.given) (h' : ((x, K'), r') ∈ m'.given) : k = j := by
  refine one_of_names ?_ hk hj h h'
  rw [← P.given]
  have := P.once
  rw [← P.all, List.map_map] at this
  exact this

/-- Where a parameter that is an array is. -/
theorem Passed.array (P : Passed p c arm names ms) (s : State) {k : Nat} {m : Arg} (h : ms[k]? = some m) : p.array arm s k = span s m.place := by
  simp [Procedure.array, P.there, h]

end

/-! ## Values of what is passed -/

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM f = some vs → ∀ (k : Nat), vs[k]? = (l[k]?).bind f
  | [], vs, h, k => by
    have : vs = [] := by simpa using h.symm
    subst this; simp
  | x :: l, vs, h, k => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys, hys, e⟩ := h
    cases e
    cases k with
    | zero => simpa using hy.symm
    | succ k => simpa using mapM_get hys k

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome = true) → ∃ vs, l.mapM f = some vs
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := mapM_some (l := l) fun z hz => h z (by simp [hz])
    exact ⟨y :: ys, by simp [hy, hys]⟩

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM f = some vs → ∀ x ∈ l, (f x).isSome = true
  | [], _, _, x, hx => by simp at hx
  | y :: l, vs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, zs, hzs, _⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hz]
    · exact mapM_all hzs x hx

/-- The numbers of an array in memory. -/
def numbers (mem : Nat → Ode.Byte) (b n w : Nat) : List Nat := (List.range n).map fun i => Ode.load mem (b + i * w) w

theorem inMemory_numbers (mem : Nat → Ode.Byte) (b n w : Nat) : (Kind.unsigned w).inMemory mem b n = .list ((numbers mem b n w).map fun (n : Nat) => .int n) := by
  simp [Kind.inMemory, numbers, Kind.bytes, Function.comp_def]

/-- What an array is, and what a number or a flag is. -/
theorem valueAt_slice (s : State) (mem : Nat → Ode.Byte) (x l : String) (r rl : Nat) :
    valueAt s mem (Arg.slice x l r rl).place = some (.list ((numbers mem (s.reg r) (s.reg rl) 1).map fun (n : Nat) => .int n)) := by
  rw [← inMemory_numbers]; rfl
theorem valueAt_fixed (s : State) (mem : Nat → Ode.Byte) (x : String) (ch : Bool) (n w r : Nat) :
    valueAt s mem (Arg.fixed x ch n w r).place = some (.list ((numbers mem (s.reg r) n w).map fun (n : Nat) => .int n)) := by
  rw [← inMemory_numbers]; rfl
theorem valueAt_number (s : State) (mem : Nat → Ode.Byte) (x : String) (w r : Nat) : valueAt s mem (Arg.number x w r).place = some (.int (s.reg r % 256 ^ w : Nat)) := rfl
theorem valueAt_signed (s : State) (mem : Nat → Ode.Byte) (x : String) (w r : Nat) : valueAt s mem (Arg.signed x w r).place = some (.int (signedOf w (s.reg r % 256 ^ w))) := rfl
theorem valueAt_flag {s : State} {mem : Nat → Ode.Byte} {x : String} {r : Nat} {v : Val} (h : valueAt s mem (Arg.flag x r).place = some v) :
    v = .bool (decide (s.reg r % 256 = 1)) ∧ s.reg r % 256 ≤ 1 := by
  simp only [valueAt, Arg.place, Kind.ofRegister] at h
  split at h
  · rename_i e; cases h; simp [e]
  · split at h
    · rename_i e; cases h; simp [e]
    · cases h

/-- Whether a parameter has a value does not depend on memory. -/
theorem valueAt_isSome {s : State} {mem mem' : Nat → Ode.Byte} {m : Arg} (h : (valueAt s mem m.place).isSome = true) : (valueAt s mem' m.place).isSome = true := by
  cases m with
  | flag x r => exact h
  | _ => rfl

section
variable {p : Procedure} {c : Contract} {arm : Bool} {names : List (String × Means)} {ms : List Arg} {defs : List Definition}

/-- The run of bytes that an array is for the restated contract, and its numbers. -/
theorem run_digits (mem : Nat → Ode.Byte) (b n w : Nat) :
    (((List.range (n * w)).map fun k => Ode.Val.int ((mem (b + k)).val : Nat))).length = w * (numbers mem b n w).length ∧
    ∀ i (h : i < (numbers mem b n w).length), Ode.digits ((List.range (n * w)).map fun k => Ode.Val.int ((mem (b + k)).val : Nat)) w (w * i) = some ((numbers mem b n w)[i] : Int) := by
  refine ⟨by simp [numbers, Nat.mul_comm], fun i h => ?_⟩
  have h : i < n := by simpa [numbers] using h
  have le : w * i + w ≤ n * w := by rw [Nat.mul_comm n w, ← Nat.mul_succ]; exact Nat.mul_le_mul_left w h
  have := Ode.digits_run mem b (n * w) w (w * i) le
  simp only [numbers, List.getElem_map, List.getElem_range, Nat.mul_comm i w]
  exact this

/-- Numbers of so many bytes each are of that kind. -/
theorem hasAll_unsigned {w : Nat} : ∀ {vs : List Nat}, (∀ x ∈ vs, x < 256 ^ w) → (Kind.unsigned w).hasAll (vs.map fun (n : Nat) => .int n) = true
  | [], _ => by simp [Kind.hasAll]
  | v :: vs, h => by
    have small : (v : Int) < 256 ^ w := by
      have := Int.ofNat_lt.mpr (h v List.mem_cons_self)
      rw [Int.natCast_pow] at this; exact this
    simp only [List.map_cons, Kind.hasAll, unsigned_has (Int.natCast_nonneg v) small, Bool.true_and]
    exact hasAll_unsigned fun x hx => h x (by simp [hx])

/-- The number in so many bytes, with its sign, is of that kind. -/
theorem signed_has {w n : Nat} (pos : 0 < w) (lt : n < 256 ^ w) : (Kind.signed w).has (.int (signedOf w n)) = true := by
  obtain ⟨h, e, h0⟩ : ∃ h, 256 ^ w = 2 * h ∧ 0 < h := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact ⟨128 * 256 ^ v, by rw [Nat.pow_succ]; omega, Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩
  have e' : (256 : Int) ^ w = ((2 * h : Nat) : Int) := by rw [← e, Int.natCast_pow]; rfl
  have half : 256 ^ w / 2 = h := by omega
  have half' : (256 : Int) ^ w / 2 = h := by rw [e']; omega
  rw [e] at lt
  unfold Kind.has signedOf
  rw [half, half', e']
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega

/-- **What the names of the restated contract stand for, and those of Accord 1.** `mem'` is memory as it is, and `s` the state at the call. -/
theorem Passed.related (P : Passed p c arm names ms) {s : State} {mem' : Nat → Ode.Byte} {vs vs' : List Val} {r : Option Val} {env : List (String × Ode.Val)}
    (small : ∀ r, s.reg r < 2 ^ 64) (olds : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) (news : (ms.map Arg.place).mapM (valueAt s mem') = some vs')
    (look : ∀ {x v}, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v)
    {returned : Option Kind} (res : ∀ {κ}, returned = some κ → ∃ v, r = some v ∧ κ.has v = true) (wh : List Expr) :
    Related { takes := p.takes, returns := returned, names := names, here := wh } defs { params := vs', old := vs, result := r, names := wh } env := by
  have val {k : Nat} {m : Arg} (h : ms[k]? = some m) : vs[k]? = valueAt s s.mem m.place ∧ vs'[k]? = valueAt s mem' m.place := by
    rw [mapM_get olds, mapM_get news]; simp [h]
  have here {k : Nat} {m : Arg} (h : ms[k]? = some m) {x : String} {K : Ode.Kind} {reg : Nat} (he : ((x, K), reg) ∈ m.given) {v : Ode.Val} (hv : Ode.argValue c s reg K = some v) :
      env.lookup x = some v := by
    have z := P.zipped h he
    exact look (List.mem_map_of_mem (List.of_mem_zip z).1) (Ode.envIn_lookup P.once z hv)
  have small_ {mem : Nat → Ode.Byte} {b n w : Nat} : ∀ x ∈ numbers mem b n w, x < 256 ^ w := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact Ode.load_lt_pow256 _ _ _
  refine ⟨fun {x m} h => ?_, rfl, rfl, fun {k κ v} ht hv => ?_, fun {k κ} ht => ?_, res, fun h => by cases h⟩
  · obtain ⟨k, a, ha, hm⟩ := P.name h
    cases a with
    | slice x' l' r' rl =>
      have hl : c.regOf l' = some rl := Ode.regOfIn_of_mem P.once (P.zipped ha (e := ((l', .number), rl)) (by simp [Arg.given]))
      simp only [Arg.means, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := here ha (x := x) (K := .bytes l') (reg := r') (by simp [Arg.given]) (v := .bytes ((List.range (s.reg rl)).map fun k => (s.mem (s.reg r' + k)).val)) (by simp only [Ode.argValue, hl]; rfl)
        have d := run_digits s.mem (s.reg r') (s.reg rl) 1
        rw [Nat.mul_one] at d
        exact ⟨_, this, _, numbers s.mem (s.reg r') (s.reg rl) 1, by rw [Ode.Val.bytes, List.map_map]; rfl, by decide, Has.old ((val ha).1.trans (valueAt_slice ..)), d⟩
      · refine ⟨_, here ha (x := x) (K := .number) (reg := rl) (by simp [Arg.given]) rfl, s.reg rl, rfl, ?_⟩
        have := (Has.old (defs := defs) (E := { params := vs', old := vs, result := r, names := wh }) ((val ha).1.trans (valueAt_slice ..))).len
        rw [Int.sub_zero]
        simpa [numbers] using this
    | fixed x' ch n w' r' =>
      cases List.mem_singleton.mp hm
      have := here ha (x := x) (reg := r') (by simp [Arg.given]; rfl) (v := .bytes ((List.range (n * w')).map fun k => (s.mem (s.reg r' + k)).val)) (by cases ch <;> rfl)
      exact ⟨_, this, _, numbers s.mem (s.reg r') n w', by rw [Ode.Val.bytes, List.map_map]; rfl, (P.fits ha).1, Has.old ((val ha).1.trans (valueAt_fixed ..)), run_digits ..⟩
    | number x' w r' =>
      have there := here ha (x := x') (K := .number) (reg := r') (by simp [Arg.given]) rfl
      have has : Has defs { params := vs', old := vs, result := r, names := wh } (.old k) (.int (s.reg r' % 256 ^ w : Nat)) := Has.old (val ha).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      by_cases w8 : w = 8
      · subst w8
        rw [Nat.mod_eq_of_lt (small r')] at has
        exact ⟨_, there, s.reg r', rfl, by rw [Int.sub_zero]; exact has⟩
      · rw [ite_eq_right (by simpa using w8)]
        exact ⟨_, there, s.reg r', rfl, has⟩
    | signed x' w r' =>
      cases List.mem_singleton.mp hm
      exact ⟨_, here ha (x := x) (K := .number) (reg := r') (by simp [Arg.given]) rfl, s.reg r', rfl, Has.old ((val ha).1.trans (valueAt_signed ..))⟩
    | flag x' r' =>
      cases List.mem_singleton.mp hm
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mapM_all olds _ (List.mem_map_of_mem (List.mem_of_getElem? ha)))
      obtain ⟨rfl, le⟩ := valueAt_flag hv
      exact ⟨_, here ha (x := x) (K := .number) (reg := r') (by simp [Arg.given]) rfl, s.reg r', rfl, le, Has.old ((val ha).1.trans hv)⟩
  · obtain ⟨m, hm, rfl⟩ := P.at_ ht
    have hv : ∃ mem, valueAt s mem m.place = some v := by rcases hv with hv | hv; exact ⟨_, (val hm).2.symm.trans hv⟩; exact ⟨_, (val hm).1.symm.trans hv⟩
    obtain ⟨mem, hv⟩ := hv
    cases m with
    | slice x' l' r' rl => rw [valueAt_slice] at hv; cases hv; unfold Arg.place Kind.has; exact hasAll_unsigned small_
    | fixed x' ch n w' r' =>
      rw [valueAt_fixed] at hv; cases hv; unfold Arg.place Kind.has
      exact Bool.and_eq_true_iff.mpr ⟨by simp [numbers], hasAll_unsigned small_⟩
    | number x' w' r' =>
      rw [valueAt_number] at hv; cases hv
      have lt := Int.ofNat_lt.mpr (Nat.mod_lt (s.reg r') (Nat.pow_pos (n := w') (show 0 < 256 by decide)))
      rw [Int.natCast_pow] at lt
      exact unsigned_has (Int.natCast_nonneg _) lt
    | signed x' w' r' => rw [valueAt_signed] at hv; cases hv; exact signed_has (P.fits hm) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    | flag x' r' => cases (valueAt_flag hv).1; unfold Arg.place Kind.has; rfl
  · obtain ⟨m, hm, _⟩ := P.at_ ht
    have mem := List.mem_map_of_mem (f := Arg.place) (List.mem_of_getElem? hm)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mapM_all olds _ mem)
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (mapM_all news _ mem)
    exact ⟨⟨v', (val hm).2.trans hv'⟩, fun _ => ⟨v, (val hm).1.trans hv⟩⟩

/-! ## What does not change, written as what it was -/

/-- A setting, with the expressions of its `where` so written. -/
def Env.unchanged (ch : List Nat) (E : Env) : Env := { E with names := E.names.map (·.unchanged ch) }

/-- So written, an expression is what it is. -/
theorem unchanged_eval {ch : List Nat} : ∀ (n : Nat) (E : Env) (e : Expr), (∀ k, ch.contains k = false → E.params[k]? = E.old[k]?) → eval defs n (E.unchanged ch) (e.unchanged ch) = eval defs n E e
  | 0, _, _, _ => rfl
  | n + 1, E, e, h => by
    have ih (e : Expr) := unchanged_eval n E e h
    have setting : (E.unchanged ch).params = E.params ∧ (E.unchanged ch).old = E.old ∧ (E.unchanged ch).result = E.result ∧ (E.unchanged ch).vars = E.vars := ⟨rfl, rfl, rfl, rfl⟩
    cases e with
    | param k =>
      unfold Expr.unchanged
      split
      · rfl
      · rename_i c; simp only [eval]; exact (h k (by simpa using c)).symm
    | here k =>
      simp only [Expr.unchanged, eval]
      have : (E.unchanged ch).names[k]? = (E.names[k]?).map (·.unchanged ch) := by simp [Env.unchanged]
      rw [this]
      cases E.names[k]? with
      | none => rfl
      | some x => exact unchanged_eval n { E with vars := [] } x h
    | op o a b => cases o <;> simp only [Expr.unchanged, eval, ih]
    | through w l body =>
      simp only [Expr.unchanged, eval, ih]
      have inside (v : Val) : eval defs n { E.unchanged ch with vars := (E.unchanged ch).vars ++ [v] } (body.unchanged ch) = eval defs n { E with vars := E.vars ++ [v] } body := unchanged_eval n { E with vars := E.vars ++ [v] } body h
      simp only [inside]
    | num | truth | old | result | var | nil => rfl
    | _ => simp only [Expr.unchanged, eval, ih]

theorem unchanged_has {ch : List Nat} {E : Env} {e : Expr} {v : Val} (h : ∀ k, ch.contains k = false → E.params[k]? = E.old[k]?) : Has defs (E.unchanged ch) (e.unchanged ch) v ↔ Has defs E e v := by
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by rw [unchanged_eval n E e h] at *; exact hn⟩

/-- What was so at the call, and is written as what was, is so later. -/
theorem later_eval {vs vs' old : List Val} {r : Option Val} {N : List Expr} : ∀ (n : Nat) (V : List Val) (e : Expr),
    Le (eval defs n { params := vs, old := old, vars := V, names := N.map (·.unchanged []) } (e.unchanged [])) (eval defs n { params := vs', old := old, result := r, vars := V, names := N.map (·.unchanged []) } (e.unchanged []))
  | 0, _, _ => fun _ h => by simp [eval] at h
  | n + 1, V, e => by
    have ih (e : Expr) := later_eval (vs := vs) (vs' := vs') (old := old) (r := r) (N := N) n V e
    intro v h
    cases e <;> simp only [Expr.unchanged, List.contains_nil, Bool.false_eq_true, ite_false] at h ⊢
    all_goals
      unfold eval at h ⊢
      dsimp only at h ⊢
    case num | truth | param | old | var | nil => exact h
    case result => cases h
    case here k =>
      rw [List.getElem?_map] at h ⊢
      cases hk : N[k]? with
      | none => rw [hk] at h; cases h
      | some x => rw [hk] at h; exact later_eval n [] x v h
    case not a | neg a | len a | part a _ | list a | record _ a =>
      first
        | exact ih _ _ h
        | (split at h
           · rename_i hx; rw [ih _ _ hx]; exact h
           · cases h)
    case op o a b =>
      cases o <;> dsimp only at h ⊢
      case and => exact both_le (ih a) (ih b) v h
      case or => exact either_le (ih a) (ih b) v h
      all_goals
        split at h
        · rename_i hx hy; rw [ih _ _ hx, ih _ _ hy]; exact h
        · cases h
    case ite c a b =>
      split at h
      · rename_i hc; rw [ih _ _ hc]; exact ih _ _ h
      · rename_i hc; rw [ih _ _ hc]; exact ih _ _ h
      · cases h
    case through w l body =>
      split at h
      · rename_i hl; rw [ih _ _ hl]; exact through_le (fun x => later_eval n (V ++ [x]) body) w _ v h
      · cases h
    case index a i | cons a i =>
      split at h
      · rename_i hx hy; rw [ih _ _ hx, ih _ _ hy]; exact h
      · cases h
    case use k args =>
      split at h
      · rename_i d vs hd hv; rw [hd, ih _ _ hv]; exact h
      · cases h

/-- What is given, where it is true. -/
theorem Related.with_given {K : Known} {E : Env} {env : List (String × Ode.Val)} (R : Related K defs E env) {g : List Expr} (h : ∀ e ∈ g, e.fixed K.vars = true ∧ Has defs E e (.bool true)) :
    Related { K with given := g } defs E env := ⟨R.names, R.here, R.vars, R.kinds, R.there, R.result, fun {e} m => h e m⟩

/-- **What is known when it is called is so.** (`r`: a result, for what `may reveal` names.) -/
theorem Passed.atCall (P : Passed p c arm names ms) {s : State} {vs : List Val} {r : Option Val} {env : List (String × Ode.Val)} (small : ∀ r, s.reg r < 2 ^ 64)
    (olds : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) (look : ∀ {x v}, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v)
    (req : ∀ e ∈ p.requires, True' defs { params := vs, old := vs, names := p.names } e) :
    Related (atCall p names) defs (Env.unchanged [] { params := vs, old := vs, result := r, names := p.names }) env := by
  refine (P.related small olds olds look (returned := none) (fun h => by cases h) _).with_given fun e m => ?_
  obtain ⟨m, f⟩ := List.mem_filter.mp m
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
  obtain ⟨n, hn⟩ := (unchanged_has fun _ _ => rfl).mpr (req e he)
  exact ⟨f, n, later_eval n [] e _ hn⟩

/-- **And what is known when it has returned.** -/
theorem Passed.atReturn (P : Passed p c arm names ms) {s : State} {mem' : Nat → Ode.Byte} {vs vs' : List Val} {r : Option Val} {env : List (String × Ode.Val)} (small : ∀ r, s.reg r < 2 ^ 64)
    (olds : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) (news : (ms.map Arg.place).mapM (valueAt s mem') = some vs')
    (look : ∀ {x v}, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v) (res : ∀ {κ}, p.returns = some κ → ∃ v, r = some v ∧ κ.has v = true)
    (req : ∀ e ∈ p.requires, True' defs { params := vs, old := vs, names := p.names } e) :
    Related (atReturn p names) defs (Env.unchanged p.mayChange { params := vs', old := vs, result := r, names := p.names }) env := by
  refine (P.related small olds news look res _).with_given fun e m => ?_
  split at m
  · rename_i same
    have same : p.names.map (·.unchanged p.mayChange) = p.names.map (·.unchanged []) := eq_of_beq same
    obtain ⟨m, f⟩ := List.mem_filter.mp m
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
    obtain ⟨n, hn⟩ := (unchanged_has fun _ _ => rfl).mpr (req e he)
    refine ⟨f, n, ?_⟩
    rw [same]
    exact later_eval n [] e _ hn
  · cases m

/-- What is made of numbers that are passed has a value, whatever the definitions are, and it is not below 0. -/
theorem Passed.hasValue (P : Passed p c arm names ms) (s : State) : ∀ {e : SExpr}, hasValue c e = true → ∃ n : Int, 0 ≤ n ∧ ∀ olds : List Def, Ode.Value olds (c.env s) e (.int n)
  | .num n, h => have h : 0 ≤ n := by simpa [Same.hasValue] using h
    ⟨n, h, fun _ => Ode.Value.num h⟩
  | .name x, h => by
    replace h := List.any_eq_true.mp h
    obtain ⟨⟨y, K⟩, hm, h⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · obtain ⟨r, hr⟩ := P.of_args hm
      exact ⟨s.reg r, Int.natCast_nonneg _, fun _ => Ode.Value.name (Ode.envIn_lookup P.once hr rfl)⟩
    · cases h
  | .bin o a b, h => by
    simp only [Same.hasValue, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨ha, h⟩ := h
    obtain ⟨n, n0, hn⟩ := P.hasValue s ha
    rcases h with ⟨ho, hb⟩ | h
    · obtain ⟨m, m0, hm⟩ := P.hasValue s hb
      rcases ho with (rfl | rfl) | rfl
      · exact ⟨n + m, Int.add_nonneg n0 m0, fun olds => Ode.Value.bin (hn olds) (hm olds) (by simp [Ode.binop])⟩
      · exact ⟨n * m, Int.mul_nonneg n0 m0, fun olds => Ode.Value.bin (hn olds) (hm olds) (by simp [Ode.binop])⟩
      · exact ⟨((n.toNat + m.toNat) % Ode.M64 : Nat), Int.natCast_nonneg _, fun olds => Ode.Value.bin (hn olds) (hm olds) (by simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, n0, m0, and_self])⟩
    · split at h
      · rename_i m
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨rfl, pos⟩ := h
        exact ⟨n % m, Int.emod_nonneg _ (Int.ne_of_gt pos), fun olds => Ode.Value.bin (hn olds) (Ode.Value.num (Int.le_of_lt pos)) (by simp [Ode.binop, pos])⟩
      · cases h
  | .ifx .., h | .index .., h | .call .., h | .list _, h | .nil, h | .cons .., h | .letx .., h | .each .., h | .slice .., h | .withx .., h => by simp [Same.hasValue] at h
end

end Accord
