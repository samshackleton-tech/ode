import SoundAccord1Arrays
import SoundSpecW
/-!
# What is passed, here and there

`sameArgs` matches the parameters of a contract of Accord 1 with the arguments of the restated contract. This file says what
follows of a call: each name of the restated contract stands for what the parameter is (`Related`), and what the one contract
says of memory, the other does.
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
  | flag (x : String) (r : Nat)

def Arg.name : Arg → String
  | .slice x .. | .fixed x .. | .number x .. | .flag x .. => x

def Arg.lengths : Arg → List String
  | .slice _ l .. => [l]
  | _ => []

/-- As `places` has it. -/
def Arg.place : Arg → Kind × Nat × Option Nat
  | .slice _ _ r rl => (.list none (.unsigned 1), r, some rl)
  | .fixed _ _ n w r => (.list (some n) (.unsigned w), r, none)
  | .number _ w r => (.unsigned w, r, none)
  | .flag _ r => (.bool, r, none)

/-- The arguments of the restated contract, each with its register. -/
def Arg.given : Arg → List ((String × Ode.Kind) × Nat)
  | .slice x l r rl => [((x, .bytes l), r), ((l, .number), rl)]
  | .fixed x changed n w r => [((x, if changed then .inout (n * w) else .bytesConst (n * w)), r)]
  | .number x _ r | .flag x r => [((x, .number), r)]

/-- It may be changed there where it may be changed here. -/
def Arg.Fits (p : Procedure) (k : Nat) : Arg → Prop
  | .slice .. => p.mayChange.contains k = false
  | .fixed _ changed n w _ => 0 < w ∧ 0 < n ∧ p.mayChange.contains k = changed
  | _ => True

theorem sameArgs_args {p : Procedure} {k : Nat} {ks : List Kind} {as : List (String × Ode.Kind)} : ∀ {ns ls : List (String × Nat)} {rs : List Nat} {there : List (Kind × Nat × Option Nat)},
    sameArgs p k ks as = some (ns, ls) → places ks rs = some there →
    ∃ ms : List Arg, there = ms.map Arg.place ∧ ks = ms.map (fun m => m.place.1) ∧ as.zip rs = ms.flatMap Arg.given ∧ (as.zip rs).map Prod.fst = as ∧
      ns = (ms.zipIdx k).map (fun x => (x.1.name, x.2)) ∧ ls = (ms.zipIdx k).flatMap (fun x => x.1.lengths.map fun l => (l, x.2)) ∧ ∀ x ∈ ms.zipIdx k, x.1.Fits p x.2 := by
  fun_induction sameArgs p k ks as with
  | case1 k =>
    intro ns ls rs there h hp
    cases h; cases hp
    exact ⟨[], by simp⟩
  | case2 k ks x l l' as c ih =>
    intro ns ls rs there h hp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
    obtain ⟨rfl, c⟩ := c
    obtain ⟨⟨ns', ls'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | a :: n :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, rfl, fits⟩ := ih hs hq
      refine ⟨.slice x l a n :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.name, List.zipIdx_cons], by simp [Arg.lengths, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c
      · exact fits x hx
    | [_], hp => simp [places] at hp
    | [], hp => simp [places] at hp
  | case4 k n w ks x a as c ih =>
    intro ns ls rs there h hp
    obtain ⟨⟨ns', ls'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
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
      obtain ⟨ms, rfl, rfl, hz, all, rfl, rfl, fits⟩ := ih hs hq
      refine ⟨.fixed x ch n w r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.name, List.zipIdx_cons], by simp [Arg.lengths, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w0, n0, hch⟩
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case6 k w ks x as ih =>
    intro ns ls rs there h hp
    obtain ⟨⟨ns', ls'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, rfl, fits⟩ := ih hs hq
      refine ⟨.number x w r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.name, List.zipIdx_cons], by simp [Arg.lengths, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case7 k ks x as ih =>
    intro ns ls rs there h hp
    obtain ⟨⟨ns', ls'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, rfl, fits⟩ := ih hs hq
      refine ⟨.flag x r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.name, List.zipIdx_cons], by simp [Arg.lengths, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact fits x hx
    | [], hp => simp [places] at hp
  | case3 | case5 | case8 => intro _ _ _ _ h; cases h

/-! ## What is known of a call -/

/-- What `restates` has found of the arguments. -/
structure Passed (p : Procedure) (c : Contract) (arm : Bool) (names lens : List (String × Nat)) (ms : List Arg) : Prop where
  there : places p.takes (argRegs arm) = some (ms.map Arg.place)
  kinds : p.takes = ms.map fun m => m.place.1
  given : c.args.zip c.argRegs = ms.flatMap Arg.given
  all : (c.args.zip c.argRegs).map Prod.fst = c.args
  once : (c.args.map (·.1)).Nodup
  names_eq : names = (ms.zipIdx 0).map fun x => (x.1.name, x.2)
  lens_eq : lens = (ms.zipIdx 0).flatMap fun x => x.1.lengths.map fun l => (l, x.2)
  fits : ∀ {k : Nat} {m : Arg}, ms[k]? = some m → m.Fits p k

section
variable {p : Procedure} {c : Contract} {arm : Bool} {names lens : List (String × Nat)} {ms : List Arg}

theorem lookup_mem {α : Type} {x : String} {v : α} : ∀ {l : List (String × α)}, l.lookup x = some v → (x, v) ∈ l
  | [], h => by simp at h
  | (y, w) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem Passed.name (P : Passed p c arm names lens ms) {x : String} {k : Nat} (h : names.lookup x = some k) : ∃ m, ms[k]? = some m ∧ m.name = x := by
  have := lookup_mem h
  rw [P.names_eq] at this
  obtain ⟨⟨m, j⟩, hm, e⟩ := List.mem_map.mp this
  cases e
  exact ⟨m, by simpa using (List.mem_zipIdx_iff_getElem?.mp hm), rfl⟩

theorem Passed.length (P : Passed p c arm names lens ms) {l : String} {k : Nat} (h : lens.lookup l = some k) : ∃ x r rl, ms[k]? = some (.slice x l r rl) := by
  have := lookup_mem h
  rw [P.lens_eq] at this
  obtain ⟨⟨m, j⟩, hm, h⟩ := List.mem_flatMap.mp this
  obtain ⟨l', hl, e⟩ := List.mem_map.mp h
  cases e
  have hm : ms[j]? = some m := by simpa using (List.mem_zipIdx_iff_getElem?.mp hm)
  cases m with
  | slice x l' r rl => cases List.mem_singleton.mp hl; exact ⟨x, r, rl, hm⟩
  | _ => simp [Arg.lengths] at hl

theorem Passed.kind (P : Passed p c arm names lens ms) {k : Nat} {m : Arg} (h : ms[k]? = some m) : p.takes[k]? = some m.place.1 := by rw [P.kinds]; simp [h]
theorem Passed.at_ (P : Passed p c arm names lens ms) {k : Nat} {d : Kind} (h : p.takes[k]? = some d) : ∃ m, ms[k]? = some m ∧ m.place.1 = d := by
  rw [P.kinds] at h; simpa using h

theorem Passed.zipped (P : Passed p c arm names lens ms) {k : Nat} {m : Arg} (h : ms[k]? = some m) {e : (String × Ode.Kind) × Nat} (he : e ∈ m.given) : e ∈ c.args.zip c.argRegs := by
  rw [P.given]; exact List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? h, he⟩

theorem Passed.of_zip (P : Passed p c arm names lens ms) {e : (String × Ode.Kind) × Nat} (he : e ∈ c.args.zip c.argRegs) : ∃ (k : Nat) (m : Arg), ms[k]? = some m ∧ e ∈ m.given := by
  rw [P.given] at he
  obtain ⟨m, hm, he⟩ := List.mem_flatMap.mp he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨k, m, hk, he⟩

theorem Passed.of_args (P : Passed p c arm names lens ms) {x : String × Ode.Kind} (h : x ∈ c.args) : ∃ r, (x, r) ∈ c.args.zip c.argRegs := by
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

theorem Passed.one (P : Passed p c arm names lens ms) {k j : Nat} {m m' : Arg} (hk : ms[k]? = some m) (hj : ms[j]? = some m') {x : String} {K K' : Ode.Kind} {r r' : Nat}
    (h : ((x, K), r) ∈ m.given) (h' : ((x, K'), r') ∈ m'.given) : k = j := by
  refine one_of_names ?_ hk hj h h'
  rw [← P.given]
  have := P.once
  rw [← P.all, List.map_map] at this
  exact this

/-- Where a parameter that is an array is. -/
theorem Passed.array (P : Passed p c arm names lens ms) (s : State) {k : Nat} {m : Arg} (h : ms[k]? = some m) : p.array arm s k = span s m.place := by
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
variable {p : Procedure} {c : Contract} {arm : Bool} {names lens : List (String × Nat)} {ms : List Arg} {defs : List Definition}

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

/-- **What the names of the restated contract stand for, and those of Accord 1.** `mem'` is memory as it is, and `s` the state at the call. -/
theorem Passed.related (P : Passed p c arm names lens ms) {s : State} {mem' : Nat → Ode.Byte} {vs vs' : List Val} {r : Option Val} {res : Option String} {env : List (String × Ode.Val)}
    (small : ∀ r, s.reg r < 2 ^ 64) (olds : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) (news : (ms.map Arg.place).mapM (valueAt s mem') = some vs')
    (look : ∀ {x v}, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v)
    (result : ∀ {x}, res = some x → ∃ n : Int, env.lookup x = some (.int n) ∧ r = some (.int n)) :
    Related { takes := p.takes, names := names, lens := lens, old := true, result := res } defs { params := vs', old := vs, result := r } env := by
  have val {k : Nat} {m : Arg} (h : ms[k]? = some m) : vs[k]? = valueAt s s.mem m.place ∧ vs'[k]? = valueAt s mem' m.place := by
    rw [mapM_get olds, mapM_get news]; simp [h]
  have here {k : Nat} {m : Arg} (h : ms[k]? = some m) {x : String} {K : Ode.Kind} {reg : Nat} (he : ((x, K), reg) ∈ m.given) {v : Ode.Val} (hv : Ode.argValue c s reg K = some v) :
      env.lookup x = some v := by
    have z := P.zipped h he
    exact look (List.mem_map_of_mem (List.of_mem_zip z).1) (Ode.envIn_lookup P.once z hv)
  have small_ {mem : Nat → Ode.Byte} {b n w : Nat} : ∀ x ∈ numbers mem b n w, x < 256 ^ w := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact Ode.load_lt_pow256 _ _ _
  refine { array := ?_, var := ?_, lets := ?_, result := ?_, len := ?_, register := ?_, flag := ?_, last := ?_, here := rfl, small := ?_ }
  · intro e x w h
    obtain ⟨k, l, ce, hx, _, _, ht, _⟩ := Known.array_iff.mp h
    obtain ⟨m, hm, hn⟩ := P.name hx
    have kd := (P.kind hm).symm.trans ht
    rcases ce with ⟨_, c⟩ | ⟨rfl, _⟩
    · cases c
    · cases m with
      | slice x' l' r' rl =>
        cases kd
        have hn : x' = x := hn
        subst hn
        have hl : c.regOf l' = some rl := Ode.regOfIn_of_mem P.once (P.zipped hm (e := ((l', .number), rl)) (by simp [Arg.given]))
        have := here hm (x := x') (K := .bytes l') (reg := r') (by simp [Arg.given]) (v := .bytes ((List.range (s.reg rl)).map fun k => (s.mem (s.reg r' + k)).val)) (by simp only [Ode.argValue, hl]; rfl)
        have d := run_digits s.mem (s.reg r') (s.reg rl) 1
        rw [Nat.mul_one] at d
        exact ⟨_, numbers s.mem (s.reg r') (s.reg rl) 1, by rw [this, Ode.Val.bytes, List.map_map]; rfl, Has.old ((val hm).1.trans (valueAt_slice ..)), d⟩
      | fixed x' ch n w' r' =>
        cases kd
        have hn : x' = x := hn
        subst hn
        have := here hm (x := x') (reg := r') (by simp [Arg.given]; rfl) (v := .bytes ((List.range (n * w)).map fun k => (s.mem (s.reg r' + k)).val)) (by cases ch <;> rfl)
        exact ⟨_, numbers s.mem (s.reg r') n w, by rw [this, Ode.Val.bytes, List.map_map]; rfl, Has.old ((val hm).1.trans (valueAt_fixed ..)), run_digits ..⟩
      | _ => cases kd
  · intro _ _ h; simp at h
  · intro _ _ _ h; simp at h
  · intro x _ _ h; exact result h
  · intro x k _ _ _ h
    obtain ⟨x', r', rl, hm⟩ := P.length h
    have := here hm (x := x) (K := .number) (reg := rl) (by simp [Arg.given]) rfl
    refine ⟨s.reg rl, this, ?_, ?_⟩
    · have := (Has.param (defs := defs) (E := { params := vs', old := vs, result := r }) ((val hm).2.trans (valueAt_slice ..))).len
      simpa [numbers] using this
    · have := (Has.old (defs := defs) (E := { params := vs', old := vs, result := r }) ((val hm).1.trans (valueAt_slice ..))).len
      simpa [numbers] using this
  · intro x k w h ht
    simp only [Known.register, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨m, hm, hn⟩ := P.name h.1.1.1
    have kd := (P.kind hm).symm.trans ht
    cases m with
    | number x' w' r' =>
      cases kd; cases hn
      exact ⟨s.reg r', here hm (K := .number) (reg := r') (by simp [Arg.given, Arg.name]) rfl, small r', (val hm).2, (val hm).1⟩
    | _ => cases kd
  · intro x k h ht
    simp only [Known.register, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨m, hm, hn⟩ := P.name h.1.1.1
    have kd := (P.kind hm).symm.trans ht
    cases m with
    | flag x' r' =>
      cases hn
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mapM_all olds _ (List.mem_map_of_mem (List.mem_of_getElem? hm)))
      obtain ⟨rfl, _⟩ := valueAt_flag hv
      exact ⟨s.reg r', here hm (K := .number) (reg := r') (by simp [Arg.given, Arg.name]) rfl, (val hm).2.trans hv, (val hm).1.trans hv⟩
    | _ => cases kd
  · intro _ _ h; cases h
  · intro k l w ht v hv
    obtain ⟨m, hm, kd⟩ := P.at_ ht
    cases m with
    | slice x' l' r' rl =>
      cases kd
      rcases hv with hv | hv
      · rw [(val hm).2, valueAt_slice] at hv; cases hv; exact ⟨_, rfl, small_, fun _ h => by cases h⟩
      · rw [(val hm).1, valueAt_slice] at hv; cases hv; exact ⟨_, rfl, small_, fun _ h => by cases h⟩
    | fixed x' ch n w' r' =>
      cases kd
      rcases hv with hv | hv
      · rw [(val hm).2, valueAt_fixed] at hv; cases hv; exact ⟨_, rfl, small_, fun _ h => by cases h; simp [numbers]⟩
      · rw [(val hm).1, valueAt_fixed] at hv; cases hv; exact ⟨_, rfl, small_, fun _ h => by cases h; simp [numbers]⟩
    | _ => cases kd
end

end Accord
