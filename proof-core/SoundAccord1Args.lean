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

/-- Arrays that may be written have different names, so two of them are two arguments. -/
theorem outs_pairwise {R : String × Nat × RegionLen → String × Nat × RegionLen → Prop} (once : (c.args.map (·.1)).Nodup) (h : ∀ a ∈ c.outs, ∀ b ∈ c.outs, a.1 ≠ b.1 → R a b) :
    c.outs.Pairwise R :=
  (List.pairwise_map.mp ((outs_names c.args c.argRegs).nodup once)).imp_of_mem fun ha hb ne => h _ ha _ hb ne

/-- What an argument is in a state, as a value of the specification. -/
def argValue (c : Contract) (s : State) (r : Nat) : Kind → Option Val
  | .number => some (.int (s.reg r))
  | .array .out _ => none
  | .array _ e => (c.lenOf e).map fun l => .bytes ((List.range (l.val s)).map fun k => (s.mem (s.reg r + k)).val)

theorem envIn_lookup {x : String} {k : Kind} {r : Nat} {v : Val} : ∀ {args : List (String × Kind)} {regs : List Nat}, (args.map (·.1)).Nodup → ((x, k), r) ∈ args.zip regs →
    argValue c s r k = some v → (envIn c s args regs).lookup x = some v
  | [], _, _, m, _ => by simp at m
  | _ :: _, [], _, m, _ => by simp at m
  | (y, j) :: args, r' :: regs, nd, m, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at m
    rcases m with ⟨⟨rfl, rfl⟩, rfl⟩ | m
    · cases k with
      | number => cases h; simp [envIn]
      | array md e =>
        cases md with
        | out => cases h
        | _ => obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h; simp [envIn, hl]
    · have ne : (x == y) = false := by simpa using fun e : x = y => nd.1 (e ▸ List.mem_map_of_mem (List.of_mem_zip m).1)
      have ih := envIn_lookup nd.2 m h
      cases j with
      | number => simp only [envIn, List.lookup_cons, ne]; exact ih
      | array md e => cases md <;> simp only [envIn] <;> first
        | exact ih
        | split
          · simp only [List.lookup_cons, ne]; exact ih
          · exact ih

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
  | slice (x l : String) (m : Ode.Mode) (el : Kind) (r rl : Nat)
  | fixed (x : String) (m : Ode.Mode) (n : Nat) (el : Kind) (r : Nat)
  | number (x : String) (w r : Nat)
  | signed (x : String) (w r : Nat)
  | flag (x : String) (r : Nat)

def Arg.name : Arg → String
  | .slice x .. | .fixed x .. | .number x .. | .signed x .. | .flag x .. => x

/-- What its names stand for, where it is parameter `k`. -/
def Arg.means (k : Nat) : Arg → List (String × Means)
  | .slice x l _ el .. => [(x, .array (.old k) el.bytes), (l, .value (.len (.old k)) 0)]
  | .fixed x _ _ el _ => [(x, .array (.old k) el.bytes)]
  | .number x w _ => [(x, if w == 8 then .value (.old k) 0 else .low (.old k) w)]
  | .signed x w _ => [(x, .signed (.old k) w)]
  | .flag x _ => [(x, .flag (.old k))]

/-- As `places` has it. -/
def Arg.place : Arg → Kind × Nat × Option Nat
  | .slice _ _ _ el r rl => (.list none el, r, some rl)
  | .fixed _ _ n el r => (.list (some n) el, r, none)
  | .number _ w r => (.unsigned w, r, none)
  | .signed _ w r => (.signed w, r, none)
  | .flag _ r => (.bool, r, none)

/-- The arguments of the restated contract, each with its register. -/
def Arg.given : Arg → List ((String × Ode.Kind) × Nat)
  | .slice x l m el r rl => [((x, .array m (.given l el.bytes)), r), ((l, .number), rl)]
  | .fixed x m n el r => [((x, .array m (.const (n * el.bytes))), r)]
  | .number x _ r | .signed x _ r | .flag x r => [((x, .number), r)]

theorem use_read {p : Procedure} {k : Nat} (h : use p k = .read) : p.mayChange.contains k = false := by
  unfold use at h
  split at h
  · cases h
  · simp_all
theorem use_write {p : Procedure} {k : Nat} (h : use p k ≠ .read) : k ∈ p.mayChange := by
  unfold use at h
  split at h
  · simp_all
  · exact absurd rfl h
theorem use_value {p : Procedure} {k r : Nat} {c : Contract} {s : State} {e : Ode.Extent} {l : Ode.RegionLen} (h : c.lenOf e = some l) :
    Ode.argValue c s r (.array (use p k) e) = some (.bytes ((List.range (l.val s)).map fun i => (s.mem (s.reg r + i)).val)) := by
  unfold use; split <;> simp only [Ode.argValue, h, Option.map_some]

/-- An array has numbers of some bytes each. Where it may be changed, they have no sign. -/
theorem counted_bytes {p : Procedure} {k : Nat} {el : Kind} (h : counted p k el = true) : 0 < el.bytes := by
  cases el <;> simp_all [counted, Kind.bytes]
theorem counted_unsigned {p : Procedure} {k : Nat} {el : Kind} (h : counted p k el = true) (ne : use p k ≠ .read) : ∃ w, el = .unsigned w := by
  cases el <;> simp_all [counted]
theorem counted_cases {p : Procedure} {k : Nat} {el : Kind} (h : counted p k el = true) : ∃ w, 0 < w ∧ (el = .unsigned w ∨ el = .signed w) := by
  cases el <;> simp_all [counted]

/-- It may be changed there where it may be changed here. -/
def Arg.Fits (p : Procedure) (k : Nat) : Arg → Prop
  | .slice _ _ m el .. => counted p k el = true ∧ m = use p k
  | .fixed _ m n el _ => counted p k el = true ∧ 0 < n ∧ m = use p k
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
  | case2 k el ks x m l each l' as c ih =>
    intro ns rs there h hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
    obtain ⟨⟨⟨w0, rfl⟩, rfl⟩, c⟩ := c
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    match rs, hp with
    | a :: n :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.slice x l m el a n :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w0, c⟩
      · exact fits x hx
    | [_], hp => simp [places] at hp
    | [], hp => simp [places] at hp
  | case4 k n el ks x m size as c ih =>
    intro ns rs there h hp
    obtain ⟨ns', hs, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
    obtain ⟨⟨⟨w0, n0⟩, rfl⟩, c⟩ := c
    match rs, hp with
    | r :: rs, hp =>
      obtain ⟨there', hq, e⟩ := Option.map_eq_some_iff.mp hp
      subst e
      obtain ⟨ms, rfl, rfl, hz, all, rfl, fits⟩ := ih hs hq
      refine ⟨.fixed x m n el r :: ms, rfl, rfl, by simp [Arg.given, hz], by simp [all], by simp [Arg.means, List.zipIdx_cons], fun x hx => ?_⟩
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w0, n0, c⟩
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
    ∃ (k : Nat) (a : Arg), ms[k]? = some a ∧ a.name = x ∧ e = .old k ∧ ∃ l el, a.place.1 = .list l el ∧ el.bytes = w ∧ counted p k el = true := by
  obtain ⟨k, a, ha, hm⟩ := P.name h
  refine ⟨k, a, ha, ?_⟩
  cases a <;> simp only [Arg.means, List.mem_cons, Prod.mk.injEq, Means.array.injEq, reduceCtorEq, and_false, List.not_mem_nil, or_false] at hm
  · obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, _, _, rfl, rfl, (P.fits ha).1⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, _, _, rfl, rfl, (P.fits ha).1⟩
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

/-- The number that these bytes are to this kind. -/
def _root_.Accord.Kind.read : Kind → Nat → Int
  | .signed w, n => signedOf w n
  | _, n => n

theorem inMemory_numbers (el : Kind) (mem : Nat → Ode.Byte) (b n : Nat) : el.inMemory mem b n = .list (((numbers mem b n el.bytes).map el.read).map .int) := by
  cases el <;> simp [Kind.inMemory, numbers, Kind.bytes, Kind.read, Function.comp_def]

/-- What an array is, and what a number or a flag is. -/
theorem valueAt_slice (s : State) (mem : Nat → Ode.Byte) (x l : String) (m : Ode.Mode) (el : Kind) (r rl : Nat) :
    valueAt s mem (Arg.slice x l m el r rl).place = some (.list (((numbers mem (s.reg r) (s.reg rl) el.bytes).map el.read).map .int)) := by
  rw [← inMemory_numbers]; rfl
theorem valueAt_fixed (s : State) (mem : Nat → Ode.Byte) (x : String) (m : Ode.Mode) (n : Nat) (el : Kind) (r : Nat) :
    valueAt s mem (Arg.fixed x m n el r).place = some (.list (((numbers mem (s.reg r) n el.bytes).map el.read).map .int)) := by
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

/-- Of what is read, the bytes are what was there. -/
theorem read_bytes {el : Kind} {w n : Nat} (h : el = .unsigned w ∨ el = .signed w) (lt : n < 256 ^ w) : el.read n % ((256 ^ w : Nat) : Int) = n := by
  rcases h with rfl | rfl
  · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr lt)
  · show signedOf w n % _ = _
    unfold signedOf
    rw [show (256 : Int) ^ w = ((256 ^ w : Nat) : Int) by rw [Int.natCast_pow]; rfl]
    split
    · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr lt)
    · rw [Int.sub_emod_right]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr lt)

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

theorem load_small {mem : Nat → Ode.Byte} {b n w : Nat} : ∀ x ∈ numbers mem b n w, x < 256 ^ w := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact Ode.load_lt_pow256 _ _ _

/-- The run of bytes of an array that is a parameter, and its numbers. -/
theorem run_reads {p : Procedure} {k : Nat} {el : Kind} (h : counted p k el = true) (mem : Nat → Ode.Byte) (b n : Nat) :
    (((List.range (n * el.bytes)).map fun k => Ode.Val.int ((mem (b + k)).val : Nat))).length = el.bytes * ((numbers mem b n el.bytes).map el.read).length ∧
    ∀ i (h : i < ((numbers mem b n el.bytes).map el.read).length), Ode.digits ((List.range (n * el.bytes)).map fun k => Ode.Val.int ((mem (b + k)).val : Nat)) el.bytes (el.bytes * i) =
      some (((numbers mem b n el.bytes).map el.read)[i] % ((256 ^ el.bytes : Nat) : Int)) := by
  obtain ⟨len, get⟩ := run_digits mem b n el.bytes
  refine ⟨len.trans (by rw [List.length_map]), fun i hi => ?_⟩
  have hi : i < (numbers mem b n el.bytes).length := by simpa using hi
  have kind : el = .unsigned el.bytes ∨ el = .signed el.bytes := by obtain ⟨w, _, rfl | rfl⟩ := counted_cases h; exact .inl rfl; exact .inr rfl
  rw [List.getElem_map, read_bytes kind (load_small _ (List.getElem_mem hi))]
  exact get i hi

/-- Where the numbers are the same, so is what they were read from. -/
theorem read_same {p : Procedure} {k : Nat} {el : Kind} (h : counted p k el = true) {ns ms : List Nat} (hn : ∀ x ∈ ns, x < 256 ^ el.bytes) (hm : ∀ x ∈ ms, x < 256 ^ el.bytes)
    (e : (ns.map el.read).map Val.int = (ms.map el.read).map Val.int) : ns = ms := by
  have kind : el = .unsigned el.bytes ∨ el = .signed el.bytes := by obtain ⟨w, _, rfl | rfl⟩ := counted_cases h; exact .inl rfl; exact .inr rfl
  have back {l : List Nat} (hl : ∀ x ∈ l, x < 256 ^ el.bytes) : (l.map el.read).map (· % ((256 ^ el.bytes : Nat) : Int)) = l.map fun (n : Nat) => (n : Int) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => read_bytes kind (hl x hx)
  have e := congrArg (List.map (· % ((256 ^ el.bytes : Nat) : Int))) ((List.map_inj_right fun a b h => Val.int.inj h).mp e)
  rw [back hn, back hm] at e
  exact (List.map_inj_right fun a b h => Int.ofNat_inj.mp h).mp e

/-- Each of them is of its kind. -/
theorem hasAll_read {p : Procedure} {k : Nat} {el : Kind} (h : counted p k el = true) : ∀ {vs : List Nat}, (∀ x ∈ vs, x < 256 ^ el.bytes) → el.hasAll ((vs.map el.read).map .int) = true
  | [], _ => by simp [Kind.hasAll]
  | v :: vs, small => by
    have one : el.has (.int (el.read v)) = true := by
      have lt := small v List.mem_cons_self
      obtain ⟨w, w0, rfl | rfl⟩ := counted_cases h
      · have lt := Int.ofNat_lt.mpr lt
        rw [Int.natCast_pow] at lt
        exact unsigned_has (Int.natCast_nonneg v) lt
      · exact signed_has w0 lt
    simp only [List.map_cons, Kind.hasAll, one, Bool.true_and]
    exact hasAll_read h fun x hx => small x (by simp [hx])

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
  refine ⟨fun {x m} h => ?_, rfl, rfl, fun {k κ v} ht hv => ?_, fun {k κ} ht => ?_, res, (fun h => by cases h), (fun h => by cases h)⟩
  · obtain ⟨k, a, ha, hm⟩ := P.name h
    cases a with
    | slice x' l' md el r' rl =>
      cases (P.fits ha).2
      have hl : c.regOf l' = some rl := Ode.regOfIn_of_mem P.once (P.zipped ha (e := ((l', .number), rl)) (by simp [Arg.given]))
      simp only [Arg.means, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := here ha (x := x) (K := .array (use p k) (.given l' el.bytes)) (reg := r') (by simp [Arg.given]) (use_value (Ode.len_given hl))
        exact ⟨_, this, _, (numbers s.mem (s.reg r') (s.reg rl) el.bytes).map el.read, by rw [Ode.Val.bytes, List.map_map]; rfl, counted_bytes (P.fits ha).1, Has.old ((val ha).1.trans (valueAt_slice ..)), run_reads (P.fits ha).1 ..⟩
      · refine ⟨_, here ha (x := x) (K := .number) (reg := rl) (by simp [Arg.given]) rfl, s.reg rl, rfl, ?_⟩
        have := (Has.old (defs := defs) (E := { params := vs', old := vs, result := r, names := wh }) ((val ha).1.trans (valueAt_slice ..))).len
        rw [Int.sub_zero]
        simpa [numbers] using this
    | fixed x' md n el r' =>
      cases (P.fits ha).2.2
      cases List.mem_singleton.mp hm
      have := here ha (x := x) (K := .array (use p k) (.const (n * el.bytes))) (reg := r') (by simp [Arg.given]) (use_value Ode.len_const)
      exact ⟨_, this, _, (numbers s.mem (s.reg r') n el.bytes).map el.read, by rw [Ode.Val.bytes, List.map_map]; rfl, counted_bytes (P.fits ha).1, Has.old ((val ha).1.trans (valueAt_fixed ..)), run_reads (P.fits ha).1 ..⟩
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
    | slice x' l' md el r' rl => rw [valueAt_slice] at hv; cases hv; unfold Arg.place Kind.has; exact hasAll_read (P.fits hm).1 load_small
    | fixed x' md n el r' =>
      rw [valueAt_fixed] at hv; cases hv; unfold Arg.place Kind.has
      exact Bool.and_eq_true_iff.mpr ⟨by simp [numbers], hasAll_read (P.fits hm).1 load_small⟩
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

/-- How long a list is. -/
def size : Val → Option Nat
  | .list l => some l.length
  | _ => none

/-- What may not have changed is what it was, and each array is as long as it was. -/
def Env.Kept (ch : List Nat) (E : Env) : Prop := (∀ k, ch.contains k = false → E.params[k]? = E.old[k]?) ∧ ∀ k : Nat, (E.params[k]?).bind size = (E.old[k]?).bind size

theorem len_eval {n : Nat} {E : Env} {a : Expr} : eval defs (n + 1) E (.len a) = ((eval defs n E a).bind size).map fun (m : Nat) => .int m := by
  simp only [eval]
  cases eval defs n E a with
  | none => rfl
  | some v => cases v <;> rfl

theorem Env.Kept.len {ch : List Nat} {E : Env} (K : E.Kept ch) {n k : Nat} : eval defs n E (.len (.old k)) = eval defs n E (.len (.param k)) := by
  match n with
  | 0 | 1 => rfl
  | n + 2 => rw [len_eval, len_eval]; simp only [eval]; rw [K.2 k]

/-- So written, an expression is what it is. -/
theorem unchanged_eval {ch : List Nat} : ∀ (n : Nat) (E : Env) (e : Expr), E.Kept ch → eval defs n (E.unchanged ch) (e.unchanged ch) = eval defs n E e
  | 0, _, _, _ => rfl
  | n + 1, E, e, h => by
    have ih (e : Expr) := unchanged_eval n E e h
    have setting : (E.unchanged ch).params = E.params ∧ (E.unchanged ch).old = E.old ∧ (E.unchanged ch).result = E.result ∧ (E.unchanged ch).vars = E.vars := ⟨rfl, rfl, rfl, rfl⟩
    cases e with
    | param k =>
      unfold Expr.unchanged
      split
      · rfl
      · rename_i c; simp only [eval]; exact (h.1 k (by simpa using c)).symm
    | here k =>
      simp only [Expr.unchanged, eval]
      have : (E.unchanged ch).names[k]? = (E.names[k]?).map (·.unchanged ch) := by simp [Env.unchanged]
      rw [this]
      cases E.names[k]? with
      | none => rfl
      | some x => exact unchanged_eval n { E with vars := [] } x h
    | op o a b => cases o <;> simp only [Expr.unchanged, eval, ih]
    | len a =>
      have other (e : (Expr.len a).unchanged ch = .len (a.unchanged ch)) : eval defs (n + 1) (E.unchanged ch) ((Expr.len a).unchanged ch) = eval defs (n + 1) E (.len a) := by rw [e, len_eval, len_eval, ih]
      cases a with
      | param k => exact (Env.Kept.len (ch := ch) (E := E.unchanged ch) h).trans (by cases n <;> rfl)
      | _ => exact other rfl
    | through w l body =>
      simp only [Expr.unchanged, eval, ih]
      have inside (v : Val) : eval defs n { E.unchanged ch with vars := (E.unchanged ch).vars ++ [v] } (body.unchanged ch) = eval defs n { E with vars := E.vars ++ [v] } body := unchanged_eval n { E with vars := E.vars ++ [v] } body h
      simp only [inside]
    | num | truth | old | result | var | nil => rfl
    | _ => simp only [Expr.unchanged, eval, ih]

theorem unchanged_has {ch : List Nat} {E : Env} {e : Expr} {v : Val} (h : E.Kept ch) : Has defs (E.unchanged ch) (e.unchanged ch) v ↔ Has defs E e v := by
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by rw [unchanged_eval n E e h] at *; exact hn⟩

theorem same_kept {ch : List Nat} {vs : List Val} {r : Option Val} {V : List Val} {N : List Expr} : ({ params := vs, old := vs, result := r, vars := V, names := N } : Env).Kept ch := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem unchanged_len (a : Expr) : (Expr.len a).unchanged [] = .len (a.unchanged []) := by cases a <;> rfl

/-- What was so at the call, and is written as what was, is so later. -/
theorem later_eval {vs vs' old : List Val} {r : Option Val} {N : List Expr} : ∀ (n : Nat) (V : List Val) (e : Expr),
    Le (eval defs n { params := vs, old := old, vars := V, names := N.map (·.unchanged []) } (e.unchanged [])) (eval defs n { params := vs', old := old, result := r, vars := V, names := N.map (·.unchanged []) } (e.unchanged []))
  | 0, _, _ => fun _ h => by simp [eval] at h
  | n + 1, V, e => by
    have ih (e : Expr) := later_eval (vs := vs) (vs' := vs') (old := old) (r := r) (N := N) n V e
    intro v h
    cases e <;> simp only [unchanged_len, Expr.unchanged, List.contains_nil, Bool.false_eq_true, ite_false] at h ⊢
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
    Related { K with given := g } defs E env := ⟨R.names, R.here, R.vars, R.kinds, R.there, R.result, fun {e} m => h e m, R.hereArr⟩

/-- **What is known when it is called is so.** (`r`: a result, for what `may reveal` names.) -/
theorem Passed.atCall (P : Passed p c arm names ms) {s : State} {vs : List Val} {r : Option Val} {env : List (String × Ode.Val)} (small : ∀ r, s.reg r < 2 ^ 64)
    (olds : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) (look : ∀ {x v}, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v)
    (req : ∀ e ∈ p.requires, True' defs { params := vs, old := vs, names := p.names } e) :
    Related (atCall p names) defs (Env.unchanged [] { params := vs, old := vs, result := r, names := p.names }) env := by
  refine (P.related small olds olds look (returned := none) (fun h => by cases h) _).with_given fun e m => ?_
  obtain ⟨m, f⟩ := List.mem_filter.mp m
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
  obtain ⟨n, hn⟩ := (unchanged_has same_kept).mpr (req e he)
  exact ⟨f, n, later_eval n [] e _ hn⟩

/-- **And what is known when it has returned.** -/
theorem Passed.atReturn (P : Passed p c arm names ms) {s : State} {mem' : Nat → Ode.Byte} {vs vs' : List Val} {r : Option Val} {env : List (String × Ode.Val)} (small : ∀ r, s.reg r < 2 ^ 64)
    (olds : (ms.map Arg.place).mapM (valueAt s s.mem) = some vs) (news : (ms.map Arg.place).mapM (valueAt s mem') = some vs')
    (look : ∀ {x v}, x ∈ c.args.map (·.1) → (c.env s).lookup x = some v → env.lookup x = some v) (res : ∀ {κ}, p.returns = some κ → ∃ v, r = some v ∧ κ.has v = true)
    (req : ∀ e ∈ p.requires, True' defs { params := vs, old := vs, names := p.names } e) :
    Related (atReturn p names) defs (Env.unchanged (changed p) { params := vs', old := vs, result := r, names := p.names }) env := by
  refine (P.related small olds news look res _).with_given fun e m => ?_
  split at m
  · rename_i same
    have same : p.names.map (·.unchanged (changed p)) = p.names.map (·.unchanged []) := eq_of_beq same
    obtain ⟨m, f⟩ := List.mem_filter.mp m
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
    obtain ⟨n, hn⟩ := (unchanged_has same_kept).mpr (req e he)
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
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨rfl | rfl, pos⟩ := h
        · exact ⟨n % m, Int.emod_nonneg _ (Int.ne_of_gt pos), fun olds => Ode.Value.bin (hn olds) (Ode.Value.num (Int.le_of_lt pos)) (by simp [Ode.binop, pos])⟩
        · exact ⟨n / m, Int.ediv_nonneg n0 (Int.le_of_lt pos), fun olds => Ode.Value.bin (hn olds) (Ode.Value.num (Int.le_of_lt pos)) (by simp [Ode.binop, pos])⟩
      · cases h
  | .ifx .., h | .index .., h | .call .., h | .list _, h | .nil, h | .cons .., h | .letx .., h | .each .., h | .slice .., h | .withx .., h => by simp [Same.hasValue] at h
end

end Accord
