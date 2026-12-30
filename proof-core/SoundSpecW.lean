import SoundNote
import SoundCall
import SoundList
import SoundVec

/-!
# The specification on words: what `weval` gives is what the account's `evalSpec` gives

`weval` (Core.lean) works an expression of the specification out on the terms of the table. Here: the value
it gives stands for the value `evalSpec` gives with the same fuel, the names being the contract's at entry.
So an `ensures` of a whole run of words that the verifier has passed holds of the machine's state.
-/

namespace Ode

open Arithmetic

theorem WordSum.val_lt {g : Nat → Nat} {ρ : Nat → Int} (w : WordSum) : w.val g ρ < W32 := Nat.mod_lt _ (by decide)

/-- A row's word, by the word of a row that is so many times another and one more. -/
theorem word_linear (n : Nat) (x y : Int) :
    ((x + n * y) % W32i).toNat = ((x % W32i).toNat + n * (y % W32i).toNat) % W32 := by
  have hx := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : W32i ≠ 0))
  have hy := Int.toNat_of_nonneg (Int.emod_nonneg y (by decide : W32i ≠ 0))
  have hs := Int.toNat_of_nonneg (Int.emod_nonneg (x + n * y) (by decide : W32i ≠ 0))
  have hW : (W32 : Int) = W32i := by decide
  apply Int.ofNat.inj
  show ((((x + n * y) % W32i).toNat : Nat) : Int) = (((x % W32i).toNat + n * (y % W32i).toNat) % W32 : Nat)
  have l : (x + n * y) % W32i = (x % W32i + n % W32i * (y % W32i) % W32i) % W32i := by rw [Int.add_emod, Int.mul_emod]
  have r : (x % W32i + n * (y % W32i)) % W32i = (x % W32i + n % W32i * (y % W32i) % W32i) % W32i := by
    rw [Int.add_emod, Int.mul_emod (n : Int) (y % W32i), Int.emod_emod, Int.emod_emod]
  rw [hs, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, hx, hy, hW, l, r]

/-- What a value on words stands for, the unknowns being `ρ` and the table `T`: a value of the account. -/
inductive WDen (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : WVal → Val → Prop
  | int (n : Int) : WDen ctx s0 ρ T (.int n) (.int n)
  | bool (b : Bool) : WDen ctx s0 ρ T (.bool b) (.bool b)
  | num (r : Row) : WDen ctx s0 ρ T (.num r) (.int (ev ρ r))
  | word (w : WordSum) : WDen ctx s0 ρ T (.word w) (.int (w.val (den (inpOf ctx s0) ρ T) ρ : Nat))
  | counter (r : Row) (h : 0 ≤ ev ρ r) : WDen ctx s0 ρ T (.counter r) (.int ((ev ρ r).toNat % 2 ^ 64 : Nat))
  | nil : WDen ctx s0 ρ T (.list []) (.list [])
  | cons {v : WVal} {a : Val} {vs : List WVal} {as : List Val} :
      WDen ctx s0 ρ T v a → WDen ctx s0 ρ T (.list vs) (.list as) → WDen ctx s0 ρ T (.list (v :: vs)) (.list (a :: as))
  | run (r n : Nat) (hb : ∀ k, k < n → (s0.mem (s0.reg r + k)).val < 256) :
      WDen ctx s0 ρ T (.run r n) (.list ((List.range n).map fun k => Val.int (s0.mem (s0.reg r + k))))
  | part (r off n : Nat) (hb : ∀ k, k < n → (s0.mem (s0.reg r + off + k)).val < 256) :
      WDen ctx s0 ρ T (.part r off n) (.list ((List.range n).map fun k => Val.int (s0.mem (s0.reg r + off + k))))
  | pbyte (r off : Nat) (hb : (s0.mem (s0.reg r + off)).val < 256) :
      WDen ctx s0 ρ T (.pbyte r off) (.int (s0.mem (s0.reg r + off)))
  | region (r l : Nat) (hl : ρ l = s0.reg l) (hb : ∀ k, k < s0.reg l → (s0.mem (s0.reg r + k)).val < 256) :
      WDen ctx s0 ρ T (.region r l) (.list ((List.range (s0.reg l)).map fun k => Val.int (s0.mem (s0.reg r + k))))
  | span (r : Nat) (off len : Row) (ho : 0 ≤ ev ρ off) (hn : 0 ≤ ev ρ len) :
      WDen ctx s0 ρ T (.span r off len) (.list ((List.range (ev ρ len).toNat).map fun k => Val.int (s0.mem (s0.reg r + (ev ρ off).toNat + k))))
  | wbytes (ids : List Nat) : WDen ctx s0 ρ T (.wbytes ids) (.list (wordBytes (ids.map (den (inpOf ctx s0) ρ T))))
  | other (a : Val) : WDen ctx s0 ρ T .other a

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node}

theorem WDen.list_inv {l : List WVal} {a : Val} (h : WDen ctx s0 ρ T (.list l) a) : ∃ l', a = .list l' := by
  cases h with
  | nil => exact ⟨_, rfl⟩
  | cons _ _ => exact ⟨_, rfl⟩

theorem WDen.length : ∀ {l : List WVal} {l' : List Val}, WDen ctx s0 ρ T (.list l) (.list l') → l.length = l'.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    cases h with
    | cons h1 h2 => simp [WDen.length h2]

theorem WDen.getElem? : ∀ {l : List WVal} {l' : List Val} {k : Nat} {v : WVal}, WDen ctx s0 ρ T (.list l) (.list l') → l[k]? = some v →
    ∃ a, l'[k]? = some a ∧ WDen ctx s0 ρ T v a
  | [], _, _, _, _, hk => by simp at hk
  | x :: xs, _, k, v, h, hk => by
    cases h with
    | cons h1 h2 =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero] at hk
        injection hk with hk; subst hk
        exact ⟨_, by simp, h1⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨a, ha, hd⟩ := WDen.getElem? h2 hk
        exact ⟨a, by simpa using ha, hd⟩

theorem WDen.set : ∀ {l : List WVal} {l' : List Val} {k : Nat} {x : WVal} {a : Val}, WDen ctx s0 ρ T (.list l) (.list l') →
    WDen ctx s0 ρ T x a → WDen ctx s0 ρ T (.list (l.set k x)) (.list (l'.set k a))
  | [], _, _, _, _, h, _ => by cases h; exact WDen.nil
  | _ :: _, _, k, _, _, h, hx => by
    cases h with
    | cons h1 h2 =>
      cases k with
      | zero => exact WDen.cons hx h2
      | succ k => exact WDen.cons h1 (WDen.set h2 hx)

/-- The names on words stand for the names of the account, one for one. -/
def EnvDen (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : List (String × WVal) → List (String × Val) → Prop
  | [], [] => True
  | (x, v) :: e, (y, a) :: e' => x = y ∧ WDen ctx s0 ρ T v a ∧ EnvDen ctx s0 ρ T e e'
  | _, _ => False

theorem EnvDen.lookup {x : String} : ∀ {env : List (String × WVal)} {env' : List (String × Val)} {v : WVal},
    EnvDen ctx s0 ρ T env env' → env.lookup x = some v → ∃ a, env'.lookup x = some a ∧ WDen ctx s0 ρ T v a
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, hE, _ => by simp [EnvDen] at hE
  | _ :: _, [], _, hE, _ => by simp [EnvDen] at hE
  | (y, w) :: e, (y', a) :: e', v, hE, h => by
    obtain ⟨rfl, hw, hE'⟩ := hE
    simp only [List.lookup] at h ⊢
    cases hxy : x == y with
    | true =>
      simp only [hxy] at h ⊢
      injection h with h; subst h
      exact ⟨a, rfl, hw⟩
    | false =>
      simp only [hxy] at h ⊢
      exact EnvDen.lookup hE' h

theorem EnvDen.zip : ∀ {ps : List String} {vs : List WVal} {as : List Val}, WDen ctx s0 ρ T (.list vs) (.list as) →
    EnvDen ctx s0 ρ T (ps.zip vs) (ps.zip as)
  | [], _, _, _ => by simp [EnvDen]
  | _ :: _, [], _, h => by cases h; simp [EnvDen]
  | p :: ps, _ :: _, _, h => by
    cases h with
    | cons h1 h2 => exact ⟨rfl, h1, EnvDen.zip h2⟩

end

/-- The words (or bytes) found for a use of a definition are those the state holds of a use with keys that are the
same things. -/
theorem heldVal_mem {look : Tab} {s : Sym} {f : String} {keys : List Key} : ∀ {l : List Known} {b : Bool} {ids : List Nat},
    heldVal look s f keys l = some (b, ids) → ∃ keys', Known.held b f keys' ids ∈ l ∧ sameKeys look s keys' keys = true
  | [], _, _, h => by simp [heldVal] at h
  | k :: more, b, ids, h => by
    cases k with
    | held b' f' keys' ids' =>
      simp only [heldVal] at h
      split at h
      next e =>
        injection h with h
        injection h with hb hids
        obtain ⟨e1, e2⟩ := e
        subst hb hids e1
        exact ⟨keys', List.mem_cons_self .., e2⟩
      next =>
        obtain ⟨k', m, same⟩ := heldVal_mem h
        exact ⟨k', List.mem_cons_of_mem _ m, same⟩
    | load _ _ _ | bin _ _ _ _ | div _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ =>
      simp only [heldVal] at h
      obtain ⟨k', m, same⟩ := heldVal_mem h
      exact ⟨k', List.mem_cons_of_mem _ m, same⟩

/-- Of a use of a definition that the state holds the words of, or the bytes of: the definition gives that
within `B` steps. (Of what else is known, nothing is said.) -/
def Known.within (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (B : Nat) : Known → Prop
  | .held bytes f keys ids => ∃ d, findDef ctx.defs f = some d ∧ d.params.length = keys.length ∧
      evalSpec ctx.defs B (d.params.zip (keys.map (Key.val ctx s0 ρ T))) d.body =
        some (if bytes then .list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ T i))
              else .list (ids.map fun i => Val.int (den (inpOf ctx s0) ρ T i : Nat)))
  | _ => True

theorem Known.within_mono {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {B B' : Nat} (hb : B ≤ B') {k : Known}
    (h : k.within ctx s0 ρ T B) : k.within ctx s0 ρ T B' := by
  cases k with
  | held _ _ _ _ => obtain ⟨d, hd, hlen, hev⟩ := h; exact ⟨d, hd, hlen, evalSpec_mono _ B hev _ hb⟩
  | load _ _ _ | bin _ _ _ _ | div _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ => trivial

theorem Known.within_of_holds {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {k : Known} (h : k.holds ctx s0 ρ T) : ∃ B, k.within ctx s0 ρ T B := by
  cases k with
  | held _ _ _ _ => obtain ⟨d, hd, hlen, fuel, hev⟩ := h; exact ⟨fuel, d, hd, hlen, hev⟩
  | load _ _ _ | bin _ _ _ _ | div _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ => exact ⟨0, trivial⟩

/-- Every use of a definition that the state holds the words of, or the bytes of: the definition gives that
within `B` steps. -/
abbrev HeldWithin (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (known : List Known) (B : Nat) : Prop :=
  ∀ k ∈ known, k.within ctx s0 ρ T B

/-- There is such a number of steps: the largest any of them needs. -/
theorem held_bound_list (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : ∀ (l : List Known),
    (∀ k ∈ l, k.holds ctx s0 ρ T) → ∃ B, HeldWithin ctx s0 ρ T l B
  | [], _ => ⟨0, fun _ m => (nomatch m)⟩
  | k :: more, h => by
    obtain ⟨B, hB⟩ := held_bound_list ctx s0 ρ T more (fun k' m => h k' (List.mem_cons_of_mem _ m))
    obtain ⟨Bk, hk⟩ := Known.within_of_holds (h k (List.mem_cons_self ..))
    refine ⟨max B Bk, fun k' m => ?_⟩
    rcases List.mem_cons.mp m with e | m
    · subst e; exact Known.within_mono (Nat.le_max_right _ _) hk
    · exact Known.within_mono (Nat.le_max_left _ _) (hB k' m)

/-! ## What is looked up -/

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
variable {look : Tab} [Looks look s.terms]

/-- A row is the row with its number's remainder in that number's place, and a multiple of the divisor. -/
theorem ev_rest (ρ : Nat → Int) (x : Row) (m : Int) : ev ρ x = ev ρ (Lin.rest x m) + m * (x.constant / m) := by
  simp only [ev, Lin.rest]
  have := Int.emod_add_mul_ediv x.constant m
  omega

theorem within_sound {facts : List Row} {y : Row} {m : Int} (h : within facts y m = true) (ρ : Nat → Int)
    (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ y ∧ ev ρ y < m := by
  unfold within at h
  simp only [Bool.and_eq_true] at h
  have g1 := plain_sound h.1 ρ hf
  have g2 := plain_sound h.2 ρ hf
  simp only [ev_sub, ev_const] at g2
  exact ⟨g1, by omega⟩

/-- A multiple of the divisor and a number from 0 to below the divisor: that number is the remainder, and the
multiple's quotient is the quotient. -/
theorem rest_sound (H : Holds ctx s0 ρ s st) {x : Row} {m : Int} (pos : 0 < m) (h : within s.facts (Lin.rest x m) m = true) :
    ev ρ (Lin.rest x m) = ev ρ x % m ∧ x.constant / m = ev ρ x / m := by
  obtain ⟨g0, g1⟩ := within_sound h ρ H.facts
  rw [ev_rest ρ x m]
  constructor
  · rw [Int.add_mul_emod_self_left]; exact (Int.emod_eq_of_lt g0 g1).symm
  · rw [Int.add_mul_ediv_left _ _ (by omega : m ≠ 0), Int.ediv_eq_zero_of_lt g0 g1]; simp

theorem lowOf_sound (H : Holds ctx s0 ρ s st) {x r : Row} {m : Int} (pos : 0 < m) (h : lowOf s x m = some r) : ev ρ r = ev ρ x % m := by
  unfold lowOf at h
  split at h
  next hk =>
    injection h with h; subst h
    rw [ev_const, ev_low_exact hk]
  next =>
    split at h
    next hs =>
      injection h with h; subst h
      simp only [Bool.and_eq_true] at hs
      have g0 := knownNonneg_sound H hs.1
      have g1 := plain_sound hs.2 ρ H.facts
      simp only [ev_sub, ev_const] at g1
      exact (Int.emod_eq_of_lt g0 (by omega)).symm
    next =>
      split at h
      next hw32 =>
        injection h with h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hw32
        obtain ⟨rfl, hw⟩ := hw32
        have ⟨r0, ru⟩ := isWord32Row_sound H hw
        exact (Int.emod_eq_of_lt r0 ru).symm
      next =>
        cases hsp : symSplit s.facts s.known x m with
        | some qr =>
          simp only [hsp, Option.some.injEq] at h; subst h
          exact (symSplit_sound H.facts H.known (show bounded x.coeff.length x from Nat.le_refl _) pos hsp).2.1
        | none =>
          simp only [hsp] at h
          cases hd : divided s x m with
          | some q =>
            simp only [hd] at h
            injection h with h; subst h
            rw [ev_var]; exact (divided_sound H pos hd).2
          | none =>
            simp only [hd] at h
            split at h
            next hw =>
              injection h with h; subst h
              exact (rest_sound H pos hw).1
            next =>
              split at h
              next hkb =>
                injection h with h; subst h
                obtain ⟨g0, g1⟩ := knownBelow_sound H hkb
                exact (Int.emod_eq_of_lt g0 g1).symm
              next => cases h

/-- The quotient `quotOf` gives is the quotient. -/
theorem quotOf_sound (H : Holds ctx s0 ρ s st) {x r : Row} {m : Int} (pos : 0 < m) (h : quotOf s x m = some r) : ev ρ r = ev ρ x / m := by
  unfold quotOf at h
  cases hsp : symSplit s.facts s.known x m with
  | some qr =>
    simp only [hsp, Option.some.injEq] at h; subst h
    exact (symSplit_sound H.facts H.known (show bounded x.coeff.length x from Nat.le_refl _) pos hsp).1
  | none =>
    simp only [hsp] at h
    cases hd : divided s x m with
    | some q =>
      simp only [hd] at h
      injection h with h; subst h
      rw [ev_var]; exact (divided_sound H pos hd).1
    | none =>
      simp only [hd] at h
      split at h
      next hw =>
        injection h with h; subst h
        rw [ev_const]; exact (rest_sound H pos hw).2
      next => cases h

theorem highOf_sound (H : Holds ctx s0 ρ s st) {x q : Row} (h : highOf s x = some q) : ev ρ q = ev ρ x / W32i := by
  have hdivOr : ((divided s x W32i).map Lin.var <|> quotOf s x W32i) = some q → ev ρ q = ev ρ x / W32i := fun h0 => by
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h0
    split at h0
    · next v hv =>
      injection h0 with h0; subst h0
      obtain ⟨k, hd, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [ev_var]; exact (divided_sound H (by decide) hd).1
    · exact quotOf_sound H (by decide) h0
  unfold highOf at h
  split at h
  next => exact hdivOr h
  next =>
    split at h
    next hc =>
      injection h with h; subst h
      exact highRow_sound H hc
    next => exact hdivOr h

/-- Every term of the state's table is a word. -/
theorem Holds.den_lt (wf : WF ctx s) (i : Nat) : den (inpOf ctx s0) ρ s.terms i < W32 :=
  Ode.den_lt wf.words.table (inpOf_lt ctx s0) wf.words.rotrs i

/-- The term a word is, where it is one: the sum of the word's terms, wrapping. -/
theorem idOfTerms_den (wf : WF ctx s) {xs : List (Nat × Nat)} {a : Nat} (h : idOfTerms look xs = some a) :
    den (inpOf ctx s0) ρ s.terms a = sumTerms (den (inpOf ctx s0) ρ s.terms) xs % W32 := by
  have key : ∀ ys, look (.add ys) = some a →
      den (inpOf ctx s0) ρ s.terms a = sumTerms (den (inpOf ctx s0) ρ s.terms) ys % W32 := by
    intro ys hf
    rw [den_node wf.words.table (Looks.found hf)]
    rfl
  match xs, h with
  | [(b, 1)], h =>
    simp only [idOfTerms] at h
    injection h with h; subst h
    simp only [sumTerms, Nat.one_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (Holds.den_lt wf b)).symm
  | [], h =>
    simp only [idOfTerms] at h
    rw [den_node wf.words.table (Looks.found h)]
    simp [sumTerms, Node.value, ev_const]
  | [(b, 0)], h => simp only [idOfTerms] at h; exact key [(b, 0)] h
  | [(b, c + 2)], h => simp only [idOfTerms] at h; exact key [(b, c + 2)] h
  | b :: c :: more, h => simp only [idOfTerms] at h; exact key _ h

/-- Said in the one way, it is the same word. -/
theorem WordSum.val_flat (wf : WF ctx s) (w : WordSum) : (w.flat look).val (den (inpOf ctx s0) ρ s.terms) ρ = w.val (den (inpOf ctx s0) ρ s.terms) ρ := by
  have hs := splitAtoms_sound (inp := inpOf ctx s0) (ρ := ρ) (t := look) wf.words.table (fun h => Looks.node h) w.ts
  unfold WordSum.flat WordSum.val
  generalize splitAtoms look w.ts = p at hs ⊢
  obtain ⟨ts, r⟩ := p
  dsimp only at hs ⊢
  rw [ev_word] at hs ⊢
  have l := word_linear 1 (ev ρ r) (ev ρ w.row)
  simp only [Int.natCast_one, Int.one_mul, Nat.one_mul] at l
  rw [ev_add, l, Nat.add_mod (sumTerms (den (inpOf ctx s0) ρ s.terms) w.ts), hs]
  unfold W32
  omega

theorem wordId_den (wf : WF ctx s) {w : WordSum} {a : Nat} (h : wordId look w = some a) :
    den (inpOf ctx s0) ρ s.terms a = w.val (den (inpOf ctx s0) ρ s.terms) ρ := by
  have gone : (let ⟨ts, r⟩ := w.flat look
      if r == Lin.const 0 then idOfTerms look ts
      else (look (.atom r)).bind fun i => idOfTerms look (mergeAdd [(i, 1)] ts)) = some a →
      den (inpOf ctx s0) ρ s.terms a = w.val (den (inpOf ctx s0) ρ s.terms) ρ := by
    intro h
    rw [← WordSum.val_flat (look := look) wf w]
    generalize w.flat look = p at h
    obtain ⟨ts, r⟩ := p
    dsimp only at h
    unfold WordSum.val
    dsimp only
    split at h
    next h0 =>
      have hre : r = Lin.const 0 := by simpa using h0
      rw [idOfTerms_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf h, hre, ev_const]
      simp
    next =>
      cases hl : look (.atom r) with
      | none => simp [hl] at h
      | some j =>
        simp only [hl, Option.bind_some] at h
        have dj := den_node (inp := inpOf ctx s0) (ρ := ρ) wf.words.table (Looks.found hl)
        simp only [Node.value] at dj
        rw [idOfTerms_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf h, sumTerms_mergeAdd]
        simp only [sumTerms, Nat.one_mul, Nat.add_zero]
        rw [dj, Nat.add_comm]
  unfold wordId at h
  obtain ⟨xs, row⟩ := w
  dsimp only at h
  show _ = (sumTerms _ xs + _) % W32
  split at h
  next b =>
    split at h
    next h0 =>
      injection h with h; subst h
      have hre : row = Lin.const 0 := by simpa using h0
      subst hre
      simp only [sumTerms, Nat.one_mul, Nat.add_zero, ev_const, Int.zero_emod, Int.toNat_zero]
      exact (Nat.mod_eq_of_lt (Holds.den_lt wf _)).symm
    next => exact gone h
  next => exact gone h

theorem WordSum.val_one (wf : WF ctx s) (i : Nat) :
    (WordSum.one i).val (den (inpOf ctx s0) ρ s.terms) ρ = den (inpOf ctx s0) ρ s.terms i := by
  simp only [WordSum.val, WordSum.one, sumTerms, Nat.one_mul, Nat.add_zero, ev_const, Int.zero_emod, Int.toNat_zero]
  exact Nat.mod_eq_of_lt (Holds.den_lt wf i)

theorem WordSum.val_add (wf : WF ctx s) (x y : WordSum) :
    (WordSum.add s.tab x y).val (den (inpOf ctx s0) ρ s.terms) ρ =
      (x.val (den (inpOf ctx s0) ρ s.terms) ρ + y.val (den (inpOf ctx s0) ρ s.terms) ρ) % W32 := by
  have hx : sumTerms (den (inpOf ctx s0) ρ s.terms) (addends s.tab x.ts) % W32 = sumTerms (den (inpOf ctx s0) ρ s.terms) x.ts % W32 := sumTerms_addends wf.words.table x.ts
  have hy : sumTerms (den (inpOf ctx s0) ρ s.terms) (addends s.tab y.ts) % W32 = sumTerms (den (inpOf ctx s0) ρ s.terms) y.ts % W32 := sumTerms_addends wf.words.table y.ts
  have hm := sumTerms_mergeAdd (den (inpOf ctx s0) ρ s.terms) (addends s.tab x.ts) (addends s.tab y.ts)
  have l := word_linear 1 (ev ρ x.row) (ev ρ y.row)
  simp only [Int.natCast_one, Int.one_mul, Nat.one_mul] at l
  simp only [WordSum.val, WordSum.add, ev_add, l]
  unfold W32 at *
  omega

theorem WordSum.val_scale (wf : WF ctx s) (n : Nat) (x : WordSum) :
    (WordSum.scale s.tab n x).val (den (inpOf ctx s0) ρ s.terms) ρ = n * x.val (den (inpOf ctx s0) ρ s.terms) ρ % W32 := by
  have hx : sumTerms (den (inpOf ctx s0) ρ s.terms) (addends s.tab x.ts) % W32 = sumTerms (den (inpOf ctx s0) ρ s.terms) x.ts % W32 := sumTerms_addends wf.words.table x.ts
  have l := word_linear n 0 (ev ρ x.row)
  simp only [Int.zero_add, Int.zero_emod, Int.toNat_zero, Nat.zero_add] at l
  simp only [WordSum.val, WordSum.scale, ev_scale, l]
  have hr : (sumTerms (den (inpOf ctx s0) ρ s.terms) (addends s.tab x.ts) + (ev ρ x.row % W32i).toNat) % W32 =
      (sumTerms (den (inpOf ctx s0) ρ s.terms) x.ts + (ev ρ x.row % W32i).toNat) % W32 := by unfold W32 at *; omega
  rw [Nat.add_mod, sumTerms_scale, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod, hr, ← Nat.mul_mod, Nat.mul_mod_mod]

/-- The word of a row, as terms and a row. -/
theorem rowTerms_val (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (r : Row) :
    (rowTerms s.known s.tab r).val (den (inpOf ctx s0) ρ s.terms) ρ = (ev ρ r % W32i).toNat := (rowTerms_sound_of H wf).symm

/-- A term found in the table: it is what its node says. -/
theorem found_den (wf : WF ctx s) {n : Node} {i : Nat} (h : look n = some i) :
    den (inpOf ctx s0) ρ s.terms i = n.value (inpOf ctx s0) ρ (den (inpOf ctx s0) ρ s.terms) := by
  exact den_node wf.words.table (Looks.found h)

/-- One term as a word. -/
theorem WDen.one (wf : WF ctx s) (i : Nat) :
    WDen ctx s0 ρ s.terms (.word (.one i)) (.int (den (inpOf ctx s0) ρ s.terms i : Nat)) := by
  rw [← WordSum.val_one (s0 := s0) (ρ := ρ) wf i]; exact WDen.word _

theorem WDen.ofLookup (wf : WF ctx s) {o : Option Nat} {v : Nat}
    (h : ∀ i, o = some i → den (inpOf ctx s0) ρ s.terms i = v) :
    WDen ctx s0 ρ s.terms (wordValue o) (.int v) := by
  cases o with
  | none => exact WDen.other _
  | some i => rw [← h i rfl]; exact WDen.one wf i

/-- The terms of a list, each as a word. -/
theorem WDen.wordsOf (wf : WF ctx s) : ∀ (ids : List Nat),
    WDen ctx s0 ρ s.terms (.list (ids.map fun i => WVal.word (.one i))) (.list (ids.map fun i => Val.int (den (inpOf ctx s0) ρ s.terms i : Nat)))
  | [] => WDen.nil
  | i :: rest => WDen.cons (WDen.one wf i) (WDen.wordsOf wf rest)

/-! ## Rows and keys the verifier takes for one -/

theorem sameRow_sound {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) {a b : Row}
    (h : sameRow facts a b = true) : ev ρ a = ev ρ b := by
  simp only [sameRow, Bool.or_eq_true, Lin.same_iff, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [h]
  · have g1 := plainTimes_sound h1 ρ hf
    have g2 := plainTimes_sound h2 ρ hf
    rw [ev_sub] at g1 g2
    omega

/-- Two keys the verifier takes for one thing are one value. -/
theorem sameKey_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {a b : Key} (h : sameKey look s a b = true) : a.val ctx s0 ρ s.terms = b.val ctx s0 ρ s.terms := by
  have num_word : ∀ {r : Row} {w : WordSum},
      (isWord32Row s r &&
        ((rowTerms s.known s.tab r).flat look).ts == w.ts &&
        sameRow s.facts ((rowTerms s.known s.tab r).flat look).row w.row) = true →
      Val.int (ev ρ r) = Val.int (w.val (den (inpOf ctx s0) ρ s.terms) ρ : Nat) := fun {r w} hm => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨hw32, hts⟩, hrow⟩ := hm
    have ⟨r0, ru⟩ := isWord32Row_sound H hw32
    have hrt := rowTerms_val H wf r
    have hfl := WordSum.val_flat (s0 := s0) (ρ := ρ) (look := look) wf (rowTerms s.known s.tab r)
    have hval : ((rowTerms s.known s.tab r).flat look).val (den (inpOf ctx s0) ρ s.terms) ρ =
        w.val (den (inpOf ctx s0) ρ s.terms) ρ := by
      simp only [WordSum.val, hts, sameRow_sound H.facts hrow]
    rw [← hval, hfl, hrt]; unfold W32i at ru ⊢; congr 1; omega
  cases a <;> cases b
  all_goals first
    | (simp only [Key.val]; rw [sameRow_sound H.facts h])
    | exact congrArg (Key.val ctx s0 ρ s.terms) (eq_of_beq h)
    | (simp only [sameKey, Bool.and_eq_true, decide_eq_true_eq] at h
       obtain ⟨⟨rfl, h1⟩, h2⟩ := h
       simp only [Key.val]; rw [sameRow_sound H.facts h1, sameRow_sound H.facts h2])
    | (simp only [sameKey, Bool.and_eq_true, beq_iff_eq] at h
       simp only [Key.val, WordSum.val]; rw [h.1, sameRow_sound H.facts h.2])
    | exact num_word (by simpa only [sameKey, Bool.and_assoc] using h)
    | exact (num_word (by simpa only [sameKey, Bool.and_assoc] using h)).symm

theorem sameKeys_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∀ {as bs : List Key}, sameKeys look s as bs = true → as.map (Key.val ctx s0 ρ s.terms) = bs.map (Key.val ctx s0 ρ s.terms)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameKeys] at h
  | _ :: _, [], h => by simp [sameKeys] at h
  | a :: as, b :: bs, h => by
    simp only [sameKeys, Bool.and_eq_true] at h
    simp only [List.map_cons]
    rw [sameKey_sound H wf h.1, sameKeys_sound H wf h.2]

/-- Two numbers held as rows: what `wnum` gives of them is what the account's `binop` gives of the numbers. -/
theorem wnum_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    {op : String} {x y : Row} {v : WVal} (h : wnum s op x y = some v) :
    ∃ a, binop op (.int (ev ρ x)) (.int (ev ρ y)) = some a ∧ WDen ctx s0 ρ s.terms v a := by
  unfold wnum at h
  split at h
  next hop =>
    have oe : op = "+" := by simpa using hop
    subst oe
    injection h with h; subst h
    refine ⟨.int (ev ρ x + ev ρ y), by simp [binop], ?_⟩
    have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.add x y)
    rw [ev_add] at this; exact this
  next =>
    split at h
    next hop =>
      have oe : op = "-" := by simpa using hop
      subst oe
      split at h
      next hp =>
        injection h with h; subst h
        have g := plain_sound hp ρ H.facts
        rw [ev_sub] at g
        have g' : ev ρ y ≤ ev ρ x := by omega
        refine ⟨.int (ev ρ x - ev ρ y), by simp [binop, g'], ?_⟩
        have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.sub x y)
        rw [ev_sub] at this; exact this
      next => cases h
    next =>
      split at h
      next hop =>
        have oe : op = "==" := by simpa using hop
        subst oe
        split at h
        next hs =>
          injection h with h; subst h
          have e := sameRow_sound H.facts hs
          exact ⟨.bool true, by simp [binop, e], WDen.bool true⟩
        next =>
          split at h
          next hd =>
            injection h with h; subst h
            have ne : ev ρ x ≠ ev ρ y := by
              rcases Bool.or_eq_true_iff.mp hd with hd | hd
              · have g := plain_sound hd ρ H.facts
                simp only [ev_sub, ev_const] at g
                omega
              · have g := plain_sound hd ρ H.facts
                simp only [ev_sub, ev_const] at g
                omega
            exact ⟨.bool false, by simp [binop, ne], WDen.bool false⟩
          next => cases h
      next =>
        split at h
        next hop =>
          have oe : op = "<" := by simpa using hop
          subst oe
          split at h
          next hp =>
            injection h with h; subst h
            have g := plain_sound hp ρ H.facts
            simp only [ev_sub, ev_const] at g
            have lt : ev ρ x < ev ρ y := by omega
            exact ⟨.bool true, by simp [binop, lt], WDen.bool true⟩
          next =>
            split at h
            next hp =>
              injection h with h; subst h
              have g := plain_sound hp ρ H.facts
              simp only [ev_sub] at g
              have nlt : ¬ ev ρ x < ev ρ y := by omega
              exact ⟨.bool false, by simp [binop, nlt], WDen.bool false⟩
            next => cases h
        next =>
          split at h
          next hop =>
            have oe : op = ">=" := by simpa using hop
            subst oe
            split at h
            next hp =>
              injection h with h; subst h
              have g := plain_sound hp ρ H.facts
              simp only [ev_sub] at g
              have le : ev ρ y ≤ ev ρ x := by omega
              exact ⟨.bool true, by simp [binop, le], WDen.bool true⟩
            next =>
              split at h
              next hp =>
                injection h with h; subst h
                have g := plain_sound hp ρ H.facts
                simp only [ev_sub, ev_const] at g
                have nle : ¬ ev ρ y ≤ ev ρ x := by omega
                exact ⟨.bool false, by simp [binop, nle], WDen.bool false⟩
              next => cases h
          next =>
            split at h
            next hop =>
              have oe : op = "<=" := by simpa using hop
              subst oe
              split at h
              next hp =>
                injection h with h; subst h
                have g := plain_sound hp ρ H.facts
                simp only [ev_sub] at g
                have le : ev ρ x ≤ ev ρ y := by omega
                exact ⟨.bool true, by simp [binop, le], WDen.bool true⟩
              next =>
                split at h
                next hp =>
                  injection h with h; subst h
                  have g := plain_sound hp ρ H.facts
                  simp only [ev_sub, ev_const] at g
                  have nle : ¬ ev ρ x ≤ ev ρ y := by omega
                  exact ⟨.bool false, by simp [binop, nle], WDen.bool false⟩
                next => cases h
            next =>
              split at h
              next hop =>
                have oe : op = ">" := by simpa using hop
                subst oe
                split at h
                next hp =>
                  injection h with h; subst h
                  have g := plain_sound hp ρ H.facts
                  simp only [ev_sub, ev_const] at g
                  have gt : ev ρ y < ev ρ x := by omega
                  exact ⟨.bool true, by simp [binop, gt], WDen.bool true⟩
                next =>
                  split at h
                  next hp =>
                    injection h with h; subst h
                    have g := plain_sound hp ρ H.facts
                    simp only [ev_sub] at g
                    have ngt : ¬ ev ρ y < ev ρ x := by omega
                    exact ⟨.bool false, by simp [binop, ngt], WDen.bool false⟩
                  next => cases h
              next => cases h

theorem wNonneg_sound (H : Holds ctx s0 ρ s st) {r : Row} (h : wNonneg s r = true) : 0 ≤ ev ρ r := by
  simp only [wNonneg, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (hr | hk) | hk
  · exact plain_sound hr ρ H.facts
  · rw [ev_high ρ r]
    exact Int.add_nonneg (plain_sound hk.1 ρ H.facts) (Int.mul_nonneg (by decide) (plain_sound hk.2 ρ H.facts))
  · exact partsNonneg_sound H hk

theorem toWordMod_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {v : WVal} {a : Val} {w : WordSum}
    (hd : WDen ctx s0 ρ s.terms v a) (h : toWordMod s v = some w) :
    ∃ n : Int, a = .int n ∧ 0 ≤ n ∧ n.toNat % W32 = w.val (den (inpOf ctx s0) ρ s.terms) ρ := by
  cases v with
  | word xs =>
    cases hd; simp only [toWordMod, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, Int.natCast_nonneg _, by rw [Int.toNat_natCast, Nat.mod_eq_of_lt (WordSum.val_lt xs)]⟩
  | int n =>
    cases hd; simp only [toWordMod] at h; split at h
    · next n0 =>
      injection h with h; subst h
      refine ⟨n, rfl, n0, ?_⟩
      simp only [WordSum.val, sumTerms, ev_const, Nat.zero_add]; unfold W32 W32i; omega
    · cases h
  | num r =>
    cases hd; simp only [toWordMod] at h; split at h
    · next hn =>
      injection h with h; subst h
      have r0 := wNonneg_sound H hn
      refine ⟨ev ρ r, rfl, r0, ?_⟩
      rw [rowTerms_val H wf]; unfold W32 W32i; omega
    · cases h
  | counter r =>
    cases hd with
    | counter _ r0 =>
      simp only [toWordMod, Option.some.injEq] at h; subst h
      refine ⟨_, rfl, Int.natCast_nonneg _, ?_⟩
      rw [Int.toNat_natCast, rowTerms_val H wf]; unfold W32 W32i; omega
  | _ => simp [toWordMod] at h

theorem toWordExact_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {v : WVal} {a : Val} {w : WordSum}
    (hd : WDen ctx s0 ρ s.terms v a) (h : toWordExact s v = some w) :
    a = .int (w.val (den (inpOf ctx s0) ρ s.terms) ρ : Nat) := by
  cases v with
  | word xs =>
    cases hd; simp only [toWordExact, Option.some.injEq] at h; subst h; rfl
  | int n =>
    cases hd; simp only [toWordExact] at h; split at h
    · next hb =>
      injection h with h; subst h
      simp only [WordSum.val, sumTerms, ev_const, Nat.zero_add, Val.int.injEq]
      unfold W32i at hb ⊢; unfold W32; omega
    · cases h
  | num r =>
    cases hd; simp only [toWordExact] at h; split at h
    · next hb =>
      injection h with h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hb
      have r0 := wNonneg_sound H hb.1
      have rlt : ev ρ r < W32i := by
        rcases hb.2 with hw | hp
        · exact (isWord32Row_sound H hw).2
        · have g := plain_sound hp ρ H.facts; simp only [ev_sub, ev_const] at g; omega
      rw [rowTerms_val H wf]; simp only [Val.int.injEq]; unfold W32i at rlt ⊢; omega
    · cases h
  | _ => simp [toWordExact] at h

theorem wordAsNum_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {v v' : WVal} {a : Val}
    (hd : WDen ctx s0 ρ s.terms v a) (h : wordAsNum look s v = some v') :
    WDen ctx s0 ρ s.terms v' a := by
  cases v with
  | word xs =>
    cases hd; simp only [wordAsNum] at h
    cases hi : wordId look xs with
    | none => simp [hi] at h
    | some i =>
      cases hn : s.tab.arr[i]? with
      | none => simp [hi, hn] at h
      | some nd =>
        cases nd with
        | atom r =>
          simp only [hi, hn, Option.bind_some] at h
          split at h
          · next hw =>
            injection h with h; subst h
            have ⟨r0, ru⟩ := isWord32Row_sound H hw
            have hn' : s.terms[i]? = some (.atom r) := by simpa [Sym.terms, Tab.list] using hn
            have d : den (inpOf ctx s0) ρ s.terms i = (ev ρ r).toNat := by
              have := den_node (inp := inpOf ctx s0) (ρ := ρ) wf.words.table hn'
              simp only [Node.value] at this
              rw [this, Int.emod_eq_of_lt r0 (by unfold W32i at ru ⊢; omega)]
            have e : ((xs.val (den (inpOf ctx s0) ρ s.terms) ρ : Nat) : Int) = ev ρ r := by
              rw [← wordId_den wf hi, d]; omega
            exact e ▸ WDen.num r
          · cases h
        | _ => simp [hi, hn] at h
  | counter r =>
    cases hd with
    | counter _ r0 =>
      simp only [wordAsNum] at h
      split at h
      · next hp =>
        injection h with h; subst h
        have hu := plain_sound hp ρ H.facts
        simp only [ev_sub, ev_const, top] at hu
        have e : (((ev ρ r).toNat % 2 ^ 64 : Nat) : Int) = ev ρ r := by omega
        exact e.symm ▸ WDen.num r
      · cases h
  | int _ | bool _ | num _ | list _ | run _ _ | part _ _ _ | pbyte _ _ | region _ _ | span _ _ _ | wbytes _ | other =>
    simp only [wordAsNum, Option.some.injEq] at h; subst h; exact hd

/-- The terms of a list of words, where each is one: the words are those terms'. -/
theorem wordIds_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) : ∀ {l : List WVal} {l' : List Val} {ids : List Nat},
    WDen ctx s0 ρ s.terms (.list l) (.list l') → wordIds look s l = some ids →
    l' = ids.map fun i => Val.int (den (inpOf ctx s0) ρ s.terms i : Nat)
  | [], _, _, hd, h => by
    cases hd
    simp only [wordIds, Option.some.injEq] at h; subst h; rfl
  | v :: rest, _, ids, hd, h => by
    cases hd with
    | cons hv hrest =>
      simp only [wordIds] at h
      cases h1 : (toWordExact s v).bind (wordId look) <;> cases hr : wordIds look s rest <;>
        simp only [h1, hr, reduceCtorEq, Option.some.injEq] at h
      rename_i i is
      subst h
      obtain ⟨xs, hxs, hi⟩ := Option.bind_eq_some_iff.mp h1
      have ha := toWordExact_den H wf hv hxs
      rw [ha, wordIds_den H wf hrest hr, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hi]
      rfl

private theorem flatWordKey_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (w : WordSum) :
    Val.int (w.val (den (inpOf ctx s0) ρ s.terms) ρ : Nat) = (flatWordKey look s w).val ctx s0 ρ s.terms := by
  unfold flatWordKey
  have hv := (WordSum.val_flat (s0 := s0) (ρ := ρ) (look := look) wf w).symm
  generalize hw' : w.flat look = w' at hv ⊢
  dsimp only
  cases hts : w'.ts with
  | nil =>
    cases hc : Lin.isConst w'.row with
    | some c =>
      have hr : ev ρ w'.row = c := ev_isConst hc
      rw [hv]; simp only [WordSum.val, hts, sumTerms, Nat.zero_add, hr, Key.val, ev_const, Val.int.injEq]
      unfold W32i W32; omega
    | none =>
      dsimp only
      split
      · next hw32 =>
        have ⟨r0, ru⟩ := isWord32Row_sound H hw32
        rw [hv]; simp only [WordSum.val, hts, sumTerms, Nat.zero_add, Key.val, Val.int.injEq]
        unfold W32i at ru ⊢; unfold W32; omega
      · exact congrArg (fun n : Nat => Val.int n) hv
  | cons hd' tl' =>
    cases tl' with
    | nil =>
      rcases hd' with ⟨i, c⟩
      cases c with
      | zero => simp only [hts]; exact congrArg (fun n : Nat => Val.int n) hv
      | succ c' =>
        cases c' with
        | succ _ => simp only [hts]; exact congrArg (fun n : Nat => Val.int n) hv
        | zero =>
          simp only [hts]
          by_cases hr0 : Lin.same w'.row (Lin.const 0) = true
          · simp only [hr0, ↓reduceIte]
            cases hta : s.tab.arr[i]? with
            | some nd =>
              cases nd with
              | atom r =>
                dsimp only
                by_cases hw32 : isWord32Row s r = true
                · simp only [hw32, ↓reduceIte]
                  have ⟨r0, ru⟩ := isWord32Row_sound H hw32
                  have hsame : ev ρ w'.row = 0 := by rw [Lin.same_iff.mp hr0, ev_const]
                  have hget : s.terms[i]? = some (.atom r) := by simpa [Sym.terms, Tab.list] using hta
                  have hden : den (inpOf ctx s0) ρ s.terms i = (ev ρ r % W32i).toNat := by
                    have := den_node (inp := inpOf ctx s0) (ρ := ρ) wf.words.table hget
                    simpa [Node.value] using this
                  rw [hv]; simp only [WordSum.val, hts, sumTerms, Nat.zero_add, Nat.add_zero, Nat.one_mul, hsame, hden, Key.val, Val.int.injEq]
                  unfold W32i at ru ⊢; unfold W32; omega
                · simp only [hw32, Bool.false_eq_true, ↓reduceIte]
                  exact congrArg (fun n : Nat => Val.int n) hv
              | _ => exact congrArg (fun n : Nat => Val.int n) hv
            | none => exact congrArg (fun n : Nat => Val.int n) hv
          · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (fun n : Nat => Val.int n) hv
    | cons _ _ => simp only [hts]; exact congrArg (fun n : Nat => Val.int n) hv

/-- A thing a definition is used with, as a key: the key's value is the thing's. -/
theorem flatKey_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {v : WVal} {a : Val} {k : Key}
    (hd : WDen ctx s0 ρ s.terms v a) (h : flatKey look s v = some k) : a = k.val ctx s0 ρ s.terms := by
  cases v with
  | int n =>
    cases hd
    simp only [flatKey, Option.some.injEq] at h; subst h
    simp only [Key.val, ev_const]
  | num r =>
    cases hd
    simp only [flatKey, Option.some.injEq] at h; subst h; rfl
  | counter r =>
    cases hd with
    | counter _ r0 =>
      simp only [flatKey] at h
      cases hl : lowOf s r M64 with
      | none => simp only [hl, Option.some.injEq] at h; subst h; rfl
      | some r' =>
        simp only [hl, Option.some.injEq] at h; subst h
        have hmpos : (0 : Int) < M64 := by decide
        have hlo := lowOf_sound H hmpos hl
        simp only [Key.val, Val.int.injEq]
        rw [hlo]; unfold M64; omega
  | word w =>
    cases hd
    simp only [flatKey, Option.some.injEq] at h; subst h
    exact flatWordKey_den H wf w
  | list l =>
    obtain ⟨l', rfl⟩ := WDen.list_inv hd
    simp only [flatKey] at h
    cases hw : wordIds look s l with
    | none => simp [hw] at h
    | some ids =>
      simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
      rw [wordIds_den H wf hd hw]
      rfl
  | span r off len =>
    cases hd
    simp only [flatKey, Option.some.injEq] at h; subst h
    rfl
  | region r l =>
    cases hd with
    | region _ _ hl hb =>
      simp only [flatKey, Option.some.injEq] at h; subst h
      have e1 : (ρ l).toNat = s0.reg l := by rw [hl]; omega
      simp only [Key.val, ev_var, ev_const, e1, Int.toNat_zero, Nat.add_zero]
  | run r n =>
    cases hd with
    | run _ _ hb =>
      simp only [flatKey, Option.some.injEq] at h; subst h
      simp only [Key.val, ev_const, Int.toNat_zero, Nat.add_zero, Int.toNat_natCast]
  | part r off n =>
    cases hd with
    | part _ _ _ hb =>
      simp only [flatKey, Option.some.injEq] at h; subst h
      simp only [Key.val, ev_const, Int.toNat_natCast]
  | wbytes ids =>
    cases hd
    simp only [flatKey, Option.some.injEq] at h; subst h
    rfl
  | _ => simp [flatKey] at h

theorem flatKeys_den (H : Holds ctx s0 ρ s st) (wf : WF ctx s) : ∀ {vs : List WVal} {as : List Val} {keys : List Key},
    WDen ctx s0 ρ s.terms (.list vs) (.list as) → flatKeys look s vs = some keys →
    as = keys.map (Key.val ctx s0 ρ s.terms)
  | [], _, _, hd, h => by
    cases hd
    simp only [flatKeys, Option.some.injEq] at h; subst h; rfl
  | v :: rest, _, keys, hd, h => by
    cases hd with
    | cons hv hrest =>
      simp only [flatKeys] at h
      cases hk : flatKey look s v <;> cases hr : flatKeys look s rest <;>
        simp only [hk, hr, reduceCtorEq, Option.some.injEq] at h
      rename_i k ks
      subst h
      rw [flatKey_den H wf hv hk, flatKeys_den H wf hrest hr]
      rfl

theorem held_bound (H : Holds ctx s0 ρ s st) :
    ∃ B, HeldWithin ctx s0 ρ s.terms s.known B :=
  held_bound_list ctx s0 ρ s.terms s.known H.known

end

/-! ## Operators -/

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
variable {look : Tab} [Looks look s.terms]

local notation "𝔻" => den (inpOf ctx s0) ρ s.terms

private theorem wbinBitNumInt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {op : String} {r : Row} {m : Int} {res : WVal}
    (h : wbinBitNumInt s op r m = some res) :
    ∃ v, binop op (.int (ev ρ r)) (.int m) = some v ∧ WDen ctx s0 ρ s.terms res v := by
  unfold wbinBitNumInt at h
  by_cases ho1 : (op == "|") = true
  · have oe : op = "|" := by simpa using ho1
    subst oe; simp only [beq_self_eq_true, ite_true] at h
    split at h
    next hc =>
      obtain ⟨m0, hn⟩ := hc; subst m0; injection h with h; subst h
      have r0 := knownNonneg_sound H hn
      exact ⟨.int (ev ρ r), by simp [binop, r0, Int.max_eq_left r0], WDen.num r⟩
    next =>
      cases hk : knownBin .or r (Lin.const m) s.known with
      | none =>
        simp only [hk] at h
        split at h
        next hd =>
          obtain ⟨m0, hn, hdisj⟩ := hd
          injection h with h; subst h
          have r0 := knownNonneg_sound H hn
          have hxr : ((ev ρ r).toNat : Int) = ev ρ r := Int.toNat_of_nonneg r0
          have hxm : (m.toNat : Int) = ev ρ (Lin.const m) := by rw [ev_const]; exact Int.toNat_of_nonneg m0
          have hor : (ev ρ r).toNat ||| m.toNat = (ev ρ r).toNat + m.toNat := by
            rcases Bool.or_eq_true_iff.mp hdisj with h1 | h2
            · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h1
              exact disjointOr_sound hj H.facts H.known _ _ hxr hxm
            · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h2
              rw [Nat.or_comm, Nat.add_comm]
              exact disjointOr_sound hj H.facts H.known _ _ hxm hxr
          refine ⟨.int (((ev ρ r).toNat ||| m.toNat : Nat) : Int), by simp [binop, r0, m0], ?_⟩
          have hev : (((ev ρ r).toNat ||| m.toNat : Nat) : Int) = ev ρ (Lin.add r (Lin.const m)) := by
            rw [hor, ev_add, ev_const]; omega
          rw [hev]; exact WDen.num (Lin.add r (Lin.const m))
        next => cases h
      | some v =>
        simp only [hk, Option.some.injEq] at h; subst h
        have hv : 0 ≤ ev ρ r ∧ 0 ≤ ev ρ (Lin.const m) ∧ ρ v = (((ev ρ r).toNat ||| (ev ρ (Lin.const m)).toNat : Nat) : Int) := by
          rcases knownBin_mem hk with mm | mm
          · exact H.known _ mm
          · obtain ⟨g1, g2, g3⟩ := H.known _ mm
            exact ⟨g2, g1, by rw [g3, Nat.or_comm]⟩
        rw [ev_const] at hv
        refine ⟨.int (((ev ρ r).toNat ||| m.toNat : Nat) : Int), by simp [binop, hv.1, hv.2.1], ?_⟩
        have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var v)
        rw [ev_var, hv.2.2] at this; exact this
  · have hf1 : (op == "|") = false := Bool.eq_false_iff.mpr ho1
    simp only [hf1, Bool.false_eq_true, ite_false] at h
    by_cases ho2 : (op == "&") = true
    · have oe : op = "&" := by simpa using ho2
      subst oe; simp only [beq_self_eq_true, ite_true] at h
      split at h
      next hc =>
        obtain ⟨m0, hn⟩ := hc; subst m0; injection h with h; subst h
        have r0 := knownNonneg_sound H hn
        exact ⟨.int 0, by simp [binop, r0], by simpa [ev_const] using WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.const 0)⟩
      next =>
        cases hk : knownBin .and r (Lin.const m) s.known with
        | some v =>
          simp only [hk, Option.some.injEq] at h; subst h
          have hv : 0 ≤ ev ρ r ∧ 0 ≤ ev ρ (Lin.const m) ∧ ρ v = (((ev ρ r).toNat &&& (ev ρ (Lin.const m)).toNat : Nat) : Int) := by
            rcases knownBin_mem hk with mm | mm
            · exact H.known _ mm
            · obtain ⟨g1, g2, g3⟩ := H.known _ mm
              exact ⟨g2, g1, by rw [g3, Nat.and_comm]⟩
          rw [ev_const] at hv
          refine ⟨.int (((ev ρ r).toNat &&& m.toNat : Nat) : Int), by simp [binop, hv.1, hv.2.1], ?_⟩
          have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var v)
          rw [ev_var, hv.2.2] at this; exact this
        | none =>
          simp only [hk] at h
          cases hms : maskSpan m with
          | none => simp [hms] at h
          | some kw =>
            obtain ⟨k, w⟩ := kw
            cases k with
            | succ k' => simp [hms] at h
            | zero =>
              simp only [hms] at h
              by_cases hn : knownNonneg s r = true
              · simp only [hn, ite_true] at h
                cases hl : lowOf s r ((2 : Int) ^ w) with
                | none => simp [hl] at h
                | some r' =>
                  simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
                  have r0 := knownNonneg_sound H hn
                  obtain ⟨_, _, _, hmeq⟩ := maskSpan_spec hms
                  have hm_int : m = ((2 ^ w - 1 : Nat) : Int) := by
                    have h1 : (2 : Nat) ^ 0 = 1 := rfl
                    simpa [h1] using hmeq
                  have hm0 : 0 ≤ m := by rw [hm_int]; exact Int.natCast_nonneg _
                  have hm_nat : m.toNat = 2 ^ w - 1 := by omega
                  have hpow_eq : ((2 : Int) ^ w) = (((2 ^ w : Nat) : Int)) := by simp
                  have hpos : (0 : Int) < (2 : Int) ^ w := by
                    rw [hpow_eq]; exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
                  have hlo := lowOf_sound H hpos hl
                  have hand := and_maskSpan (ev ρ r).toNat 0 w
                  simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one] at hand
                  refine ⟨.int (((ev ρ r).toNat &&& m.toNat : Nat) : Int), by simp [binop, r0, hm0], ?_⟩
                  have heq : ev ρ r' = (((ev ρ r).toNat &&& m.toNat : Nat) : Int) := by
                    rw [hm_nat, hand, hlo, hpow_eq, Int.natCast_emod, Int.toNat_of_nonneg r0]
                  rw [← heq]; exact WDen.num r'
              · have hnf : knownNonneg s r = false := Bool.eq_false_iff.mpr hn
                simp [hnf] at h
    · have hf2 : (op == "&") = false := Bool.eq_false_iff.mpr ho2
      simp only [hf2, Bool.false_eq_true, ite_false] at h
      by_cases ho3 : (op == "^") = true
      · have oe : op = "^" := by simpa using ho3
        subst oe; simp only [beq_self_eq_true, ite_true] at h
        split at h
        next hc =>
          obtain ⟨m0, hn⟩ := hc; subst m0; injection h with h; subst h
          have r0 := knownNonneg_sound H hn
          exact ⟨.int (ev ρ r), by simp [binop, r0, Int.max_eq_left r0], WDen.num r⟩
        next =>
          cases hk : knownBinEq .xor s.facts r (Lin.const m) s.known with
          | none => simp [hk] at h
          | some v =>
            simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
            obtain ⟨xa, ya, mm, heq⟩ := knownBinEq_mem hk
            obtain ⟨g1, g2, g3⟩ := H.known _ mm
            have hv : 0 ≤ ev ρ r ∧ 0 ≤ ev ρ (Lin.const m) ∧ ρ v = (((ev ρ r).toNat ^^^ (ev ρ (Lin.const m)).toNat : Nat) : Int) := by
              rcases heq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
              · rw [plainEq_sound hx' ρ H.facts] at g1 g3
                rw [plainEq_sound hy' ρ H.facts] at g2 g3
                exact ⟨g1, g2, g3⟩
              · rw [plainEq_sound hx' ρ H.facts] at g1 g3
                rw [plainEq_sound hy' ρ H.facts] at g2 g3
                exact ⟨g2, g1, by rw [g3, Nat.xor_comm]⟩
            rw [ev_const] at hv
            refine ⟨.int (((ev ρ r).toNat ^^^ m.toNat : Nat) : Int), by simp [binop, hv.1, hv.2.1], ?_⟩
            have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var v)
            rw [ev_var, hv.2.2] at this; exact this
      · have hf3 : (op == "^") = false := Bool.eq_false_iff.mpr ho3
        simp [hf3] at h

private theorem binop_bit_comm {op : String} (hop : (op == "|" || op == "&" || op == "^") = true) (a b : Int) :
    binop op (.int a) (.int b) = binop op (.int b) (.int a) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hop
  rcases hop with (rfl | rfl) | rfl
  · simp only [binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    by_cases h1 : 0 ≤ a ∧ 0 ≤ b
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, Nat.or_comm]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1⟩)]
  · simp only [binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    by_cases h1 : 0 ≤ a ∧ 0 ≤ b
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, Nat.and_comm]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1⟩)]
  · simp only [binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    by_cases h1 : 0 ≤ a ∧ 0 ≤ b
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, Nat.xor_comm]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1⟩)]

theorem wbin_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {op : String} {x y v : WVal} {xa ya : Val}
    (h : wbin look s op x y = some v) (hx : WDen ctx s0 ρ s.terms x xa) (hy : WDen ctx s0 ρ s.terms y ya) :
    ∃ a, binop op xa ya = some a ∧ WDen ctx s0 ρ s.terms v a := by
  unfold wbin at h
  by_cases h1 : (op == "+32") = true
  · rw [if_pos h1] at h; have oe : op = "+32" := by simpa using h1
    subst oe
    cases hx' : toWordMod s x with
    | none => simp [hx'] at h
    | some xs =>
      cases hy' : toWordMod s y with
      | none => simp [hx', hy'] at h
      | some ys =>
        simp only [hx', hy', Option.some.injEq] at h; subst h
        obtain ⟨nx, rfl, nx0, enx⟩ := toWordMod_den H wf hx hx'
        obtain ⟨ny, rfl, ny0, eny⟩ := toWordMod_den H wf hy hy'
        refine ⟨.int ((nx.toNat + ny.toNat) % W32 : Nat), by simp [binop, nx0, ny0], ?_⟩
        have e : (nx.toNat + ny.toNat) % W32 = (WordSum.add s.tab xs ys).val 𝔻 ρ := by
          rw [WordSum.val_add wf, ← enx, ← eny, Nat.add_mod]
        rw [e]; exact WDen.word _
  rw [if_neg h1] at h
  by_cases h2 : (op == "-32") = true
  · rw [if_pos h2] at h; have oe : op = "-32" := by simpa using h2
    subst oe
    cases hx' : toWordMod s x with
    | none => simp [hx'] at h
    | some xs =>
      simp only [hx'] at h
      obtain ⟨nx, rfl, nx0, enx⟩ := toWordMod_den H wf hx hx'
      have hsub : ∀ {y0 : WVal}, WDen ctx s0 ρ s.terms y0 ya →
          ((toWordMod s y0).map fun y => WVal.word (.add s.tab xs (.scale s.tab (W32 - 1) y))) = some v →
          ∃ a, binop "-32" (.int nx) ya = some a ∧ WDen ctx s0 ρ s.terms v a := fun {y0} hy0 hm => by
        cases hy' : toWordMod s y0 with
        | none => simp [hy'] at hm
        | some ys =>
          simp only [hy', Option.map_some, Option.some.injEq] at hm; subst hm
          obtain ⟨ny, rfl, ny0, eny⟩ := toWordMod_den H wf hy0 hy'
          refine ⟨.int ((nx.toNat + (W32 - 1) * ny.toNat) % W32 : Nat), by simp [binop, nx0, ny0], ?_⟩
          have e : (nx.toNat + (W32 - 1) * ny.toNat) % W32 = (WordSum.add s.tab xs (.scale s.tab (W32 - 1) ys)).val 𝔻 ρ := by
            rw [WordSum.val_add wf, WordSum.val_scale wf, ← enx, ← eny]; unfold W32; omega
          rw [e]; exact WDen.word _
      cases y with
      | int k =>
        cases hy; dsimp only at h
        split at h
        · next k0 =>
          injection h with h; subst h
          refine ⟨.int ((nx.toNat + (W32 - 1) * k.toNat) % W32 : Nat), by simp [binop, nx0, k0], ?_⟩
          have e : (nx.toNat + (W32 - 1) * k.toNat) % W32 = (WordSum.add s.tab xs ⟨[], Lin.const ((-k) % W32i)⟩).val 𝔻 ρ := by
            rw [WordSum.val_add wf, ← enx]; simp only [WordSum.val, sumTerms, ev_const, Nat.zero_add]; unfold W32 W32i; omega
          rw [e]; exact WDen.word _
        · cases h
      | bool _ | num _ | word _ | counter _ | list _ | run _ _ | part _ _ _ | pbyte _ _ | region _ _ | span _ _ _ | wbytes _ | other =>
        exact hsub hy h
  rw [if_neg h2] at h
  by_cases h3 : (op == "*32") = true
  · rw [if_pos h3] at h; have oe : op = "*32" := by simpa using h3
    subst oe
    have mul_both : ∀ (x0 y0 : WVal), WDen ctx s0 ρ s.terms x0 xa → WDen ctx s0 ρ s.terms y0 ya →
        (match toWordMod s x0, toWordMod s y0 with
          | some x, some y => some (wordValue (do let a ← wordId look x; let b ← wordId look y; look (.bin .mul (min a b) (max a b))))
          | _, _ => none) = some v →
        ∃ a, binop "*32" xa ya = some a ∧ WDen ctx s0 ρ s.terms v a := fun x0 y0 hx0 hy0 hm => by
      cases hx' : toWordMod s x0 with
      | none => simp [hx'] at hm
      | some xs =>
        cases hy' : toWordMod s y0 with
        | none => simp [hx', hy'] at hm
        | some ys =>
          simp only [hx', hy', Option.some.injEq] at hm; subst hm
          obtain ⟨nx, rfl, nx0, enx⟩ := toWordMod_den H wf hx0 hx'
          obtain ⟨ny, rfl, ny0, eny⟩ := toWordMod_den H wf hy0 hy'
          refine ⟨.int (nx.toNat * ny.toNat % W32 : Nat), by simp [binop, nx0, ny0], WDen.ofLookup wf ?_⟩
          intro i hf
          cases ha : wordId look xs <;> cases hb : wordId look ys <;> simp [ha, hb] at hf
          rename_i a b
          rw [found_den wf hf]
          simp only [Node.value, WordBinOp.eval]
          have hmod : xs.val 𝔻 ρ * ys.val 𝔻 ρ % W32 = nx.toNat * ny.toNat % W32 := by
            rw [Nat.mul_mod nx.toNat ny.toNat W32, enx, eny]
          cases Nat.le_total a b with
          | inl le =>
            rw [Nat.min_eq_left le, Nat.max_eq_right le, wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha,
              wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hb, hmod]
          | inr le =>
            rw [Nat.min_eq_right le, Nat.max_eq_left le, wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha,
              wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hb, Nat.mul_comm, hmod]
    have mul_r : ∀ {x0 : WVal} {n : Int}, WDen ctx s0 ρ s.terms x0 xa → ya = .int n →
        (if 0 ≤ n then (toWordMod s x0).map fun x => WVal.word (.scale s.tab (n.toNat % W32) x) else none) = some v →
        ∃ a, binop "*32" xa ya = some a ∧ WDen ctx s0 ρ s.terms v a := fun {x0 n} hx0 hya hm => by
      subst hya
      split at hm
      · next n0 =>
        cases hx' : toWordMod s x0 with
        | none => simp [hx'] at hm
        | some xs =>
          simp only [hx', Option.map_some, Option.some.injEq] at hm; subst hm
          obtain ⟨nx, rfl, nx0, enx⟩ := toWordMod_den H wf hx0 hx'
          refine ⟨.int (nx.toNat * n.toNat % W32 : Nat), by simp [binop, nx0, n0], ?_⟩
          have e : nx.toNat * n.toNat % W32 = (WordSum.scale s.tab (n.toNat % W32) xs).val 𝔻 ρ := by
            rw [WordSum.val_scale wf, Nat.mul_comm, Nat.mul_mod n.toNat nx.toNat W32, enx]
          rw [e]; exact WDen.word _
      · cases hm
    cases x with
    | int n =>
      cases hx; dsimp only at h
      split at h
      · next n0 =>
        cases hy' : toWordMod s y with
        | none => simp [hy'] at h
        | some ys =>
          simp only [hy', Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨ny, rfl, ny0, eny⟩ := toWordMod_den H wf hy hy'
          refine ⟨.int (n.toNat * ny.toNat % W32 : Nat), by simp [binop, n0, ny0], ?_⟩
          have e : n.toNat * ny.toNat % W32 = (WordSum.scale s.tab (n.toNat % W32) ys).val 𝔻 ρ := by
            rw [WordSum.val_scale wf, Nat.mul_mod n.toNat ny.toNat W32, eny]
          rw [e]; exact WDen.word _
      · cases h
    | bool _ | num _ | word _ | counter _ | list _ | run _ _ | part _ _ _ | pbyte _ _ | region _ _ | span _ _ _ | wbytes _ | other =>
      cases y with
      | int n => cases hy; exact mul_r hx rfl h
      | bool _ | num _ | word _ | counter _ | list _ | run _ _ | part _ _ _ | pbyte _ _ | region _ _ | span _ _ _ | wbytes _ | other =>
        exact mul_both _ _ hx hy h
  rw [if_neg h3] at h
  by_cases h4 : (op == ">>>32") = true
  · rw [if_pos h4] at h; have oe : op = ">>>32" := by simpa using h4
    subst oe
    cases hx' : toWordExact s x with
    | none => simp [hx'] at h
    | some xs =>
      cases y with
      | int n =>
        cases hy; simp only [hx'] at h
        split at h
        · next hb =>
          injection h with h; subst h
          obtain rfl := toWordExact_den H wf hx hx'
          have lx : xs.val 𝔻 ρ < W32 := WordSum.val_lt xs
          have hlt2 : xs.val 𝔻 ρ < 2 ^ 32 := lx
          refine ⟨.int (rotr (xs.val 𝔻 ρ) n.toNat : Nat), by simp [binop, lx, hb.1, hb.2], ?_⟩
          split
          · next hz =>
            have heq : rotr (xs.val 𝔻 ρ) n.toNat = xs.val 𝔻 ρ := by
              rcases hz with rfl | rfl
              · simp only [Int.toNat_zero, rotr, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.add_zero]
              · have ht : (32 : Int).toNat = 32 := rfl
                rw [ht, rotr, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2, Nat.zero_add]
            rw [heq]; exact WDen.word xs
          · refine WDen.ofLookup wf ?_
            intro i hf
            cases ha : wordId look xs <;> simp [ha] at hf
            rw [found_den wf hf, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha]
            rfl
        · cases h
      | _ => simp [hx'] at h
  rw [if_neg h4] at h
  by_cases h5 : (op == ">>32") = true
  · rw [if_pos h5] at h; have oe : op = ">>32" := by simpa using h5
    subst oe
    cases hx' : toWordExact s x with
    | none => simp [hx'] at h
    | some xs =>
      cases y with
      | int n =>
        cases hy; simp only [hx'] at h
        split at h
        · next hb =>
          injection h with h; subst h
          obtain rfl := toWordExact_den H wf hx hx'
          refine ⟨.int (xs.val 𝔻 ρ >>> n.toNat : Nat), by simp [binop, hb.1, hb.2], WDen.ofLookup wf ?_⟩
          intro i hf
          cases ha : wordId look xs <;> simp [ha] at hf
          rw [found_den wf hf, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha]
          rfl
        · cases h
      | _ => simp [hx'] at h
  rw [if_neg h5] at h
  by_cases h6 : (op == "+64") = true
  · rw [if_pos h6] at h; have oe : op = "+64" := by simpa using h6
    subst oe
    cases x with
    | int a =>
      cases y with
      | int b =>
        cases hx; cases hy; dsimp only at h
        split at h
        · next hb =>
          injection h with h; subst h
          exact ⟨.int ((a.toNat + b.toNat) % M64 : Nat), by simp [binop, hb.1, hb.2], WDen.int _⟩
        · cases h
      | _ => simp at h
    | counter r =>
      cases y with
      | int n =>
        cases hy; cases hx with
        | counter _ r0 =>
          dsimp only at h
          split at h
          · next n0 =>
            injection h with h; subst h
            have hbi : binop "+64" (.int ((ev ρ r).toNat % 2 ^ 64 : Nat)) (.int n) = some (.int ((((ev ρ r).toNat % 2 ^ 64) + n.toNat) % M64 : Nat)) := by
              unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte, Int.natCast_nonneg, n0, and_self, Int.toNat_natCast]
            refine ⟨.int ((((ev ρ r).toNat % 2 ^ 64) + n.toNat) % M64 : Nat), hbi, ?_⟩
            by_cases nz : n = 0
            · subst nz
              have e : ((ev ρ r).toNat % 2 ^ 64 + (0 : Int).toNat) % M64 = (ev ρ r).toNat % 2 ^ 64 := by unfold M64; omega
              rw [if_pos rfl, e]; exact WDen.counter r r0
            · have r1 : 0 ≤ ev ρ (Lin.add r (Lin.const n)) := by rw [ev_add, ev_const]; omega
              have e : ((ev ρ r).toNat % 2 ^ 64 + n.toNat) % M64 = (ev ρ (Lin.add r (Lin.const n))).toNat % 2 ^ 64 := by
                rw [ev_add, ev_const]; unfold M64; omega
              rw [if_neg nz, e]; exact WDen.counter _ r1
          · cases h
      | _ => simp at h
    | num r =>
      cases y with
      | int n =>
        cases hx; cases hy; dsimp only at h
        split at h
        · next hb =>
          injection h with h; subst h
          have r0 := wNonneg_sound H hb.2
          refine ⟨.int (((ev ρ r).toNat + n.toNat) % M64 : Nat), by simp [binop, r0, hb.1], ?_⟩
          by_cases nz : n = 0
          · subst nz
            have e : ((ev ρ r).toNat + (0 : Int).toNat) % M64 = (ev ρ r).toNat % 2 ^ 64 := by unfold M64; omega
            rw [if_pos rfl, e]; exact WDen.counter r r0
          · have r1 : 0 ≤ ev ρ (Lin.add r (Lin.const n)) := by rw [ev_add, ev_const]; omega
            have e : ((ev ρ r).toNat + n.toNat) % M64 = (ev ρ (Lin.add r (Lin.const n))).toNat % 2 ^ 64 := by
              rw [ev_add, ev_const]; unfold M64; omega
            rw [if_neg nz, e]; exact WDen.counter _ r1
        · cases h
      | _ => simp at h
    | _ => simp at h
  rw [if_neg h6] at h
  have hgen : ∀ (bw : Bool),
      (if ((op == "^" || op == "&" || op == "|") && bw) = true then
        match toWordExact s x, toWordExact s y with
        | some x, some y =>
          if op == "^" then some (wordValue (do let a ← wordId look x; let b ← wordId look y; look (.bin .xor (min a b) (max a b))))
          else if op == "&" then some (wordValue (do let a ← wordId look x; let b ← wordId look y; look (.bin .band (min a b) (max a b))))
          else some (match (do let a ← wordId look x; let b ← wordId look y; look (.bin .band (min a b) (max a b))) with
            | some c => .word (.add s.tab (.add s.tab x y) (.scale s.tab (W32 - 1) (.one c)))
            | none => .other)
        | _, _ => none
      else
        match wordAsNum look s x, wordAsNum look s y with
        | some (.int a), some (.int b) =>
          match binop op (.int a) (.int b) with
          | some (.int n) => some (.int n)
          | some (.bool c) => some (.bool c)
          | _ => none
        | some (.num r), some (.int m) =>
          if op == "*" ∧ 0 ≤ m then some (.num (Lin.scale m r))
          else if op == "%" then (if 0 < m then (lowOf s r m).map .num else none)
          else if op == "/" then (if 0 < m then (quotOf s r m).map .num else none)
          else if op == "|" || op == "&" || op == "^" then wbinBitNumInt s op r m
          else wnum s op r (Lin.const m)
        | some (.int m), some (.num r) =>
          if op == "*" ∧ 0 ≤ m then some (.num (Lin.scale m r))
          else if op == "|" || op == "&" || op == "^" then wbinBitNumInt s op r m
          else wnum s op (Lin.const m) r
        | some (.num x), some (.num y) =>
          if op == "|" then
            if Lin.same x y && knownNonneg s x then some (.num x)
            else (knownBin .or x y s.known).map fun v => .num (Lin.var v)
          else if op == "&" then
            if Lin.same x y && knownNonneg s x then some (.num x)
            else (knownBin .and x y s.known).map fun v => .num (Lin.var v)
          else if op == "^" then
            if Lin.same x y && knownNonneg s x then some (.num (Lin.const 0))
            else (knownBinEq .xor s.facts x y s.known).map fun v => .num (Lin.var v)
          else wnum s op x y
        | _, _ => none) = some v →
      ∃ a, binop op xa ya = some a ∧ WDen ctx s0 ρ s.terms v a := by
    clear h
    intro bw h
    by_cases h7 : ((op == "^" || op == "&" || op == "|") && bw) = true
    · rw [if_pos h7] at h
      cases hx' : toWordExact s x with
      | none => simp [hx'] at h
      | some xs =>
        cases hy' : toWordExact s y with
        | none => simp [hx', hy'] at h
        | some ys =>
          simp only [hx', hy'] at h
          obtain rfl := toWordExact_den H wf hx hx'
          obtain rfl := toWordExact_den H wf hy hy'
          have lx := WordSum.val_lt (g := 𝔻) (ρ := ρ) xs
          have ly := WordSum.val_lt (g := 𝔻) (ρ := ρ) ys
          have both : ∀ {c : Nat}, (do
              let a ← wordId look xs
              let b ← wordId look ys
              look (.bin .band (min a b) (max a b))) = some c → 𝔻 c = xs.val 𝔻 ρ &&& ys.val 𝔻 ρ := by
            intro c hf
            cases ha : wordId look xs <;> cases hb : wordId look ys <;> simp [ha, hb] at hf
            rename_i a b
            rw [found_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hf]
            simp only [Node.value, WordBinOp.eval]
            cases Nat.le_total a b with
            | inl le =>
              rw [Nat.min_eq_left le, Nat.max_eq_right le, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha,
                ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hb]
            | inr le =>
              rw [Nat.min_eq_right le, Nat.max_eq_left le, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha,
                ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hb, Nat.and_comm]
          by_cases hxor : (op == "^") = true
          · rw [if_pos hxor] at h; have oe : op = "^" := by simpa using hxor
            subst oe; injection h with h; subst h
            refine ⟨.int (xs.val 𝔻 ρ ^^^ ys.val 𝔻 ρ : Nat), by simp [binop], WDen.ofLookup wf ?_⟩
            intro i hf
            cases ha : wordId look xs <;> cases hb : wordId look ys <;> simp [ha, hb] at hf
            rename_i a b
            rw [found_den wf hf]
            simp only [Node.value, WordBinOp.eval]
            cases Nat.le_total a b with
            | inl le =>
              rw [Nat.min_eq_left le, Nat.max_eq_right le, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha,
                ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hb]
            | inr le =>
              rw [Nat.min_eq_right le, Nat.max_eq_left le, ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf ha,
                ← wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hb, Nat.xor_comm]
          rw [if_neg hxor] at h
          by_cases hand : (op == "&") = true
          · rw [if_pos hand] at h; have oe : op = "&" := by simpa using hand
            subst oe; injection h with h; subst h
            exact ⟨.int (xs.val 𝔻 ρ &&& ys.val 𝔻 ρ : Nat), by simp [binop], WDen.ofLookup wf fun i hf => both hf⟩
          rw [if_neg hand] at h
          have horOp : op = "|" := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h7 hxor hand
            rcases h7.1 with (rfl | rfl) | rfl
            · exact absurd rfl hxor
            · exact absurd rfl hand
            · rfl
          subst horOp; injection h with h
          refine ⟨.int (xs.val 𝔻 ρ ||| ys.val 𝔻 ρ : Nat), by simp [binop], ?_⟩
          split at h
          · next c hf =>
            subst h
            have hsum := nat_or_add_and (xs.val 𝔻 ρ) (ys.val 𝔻 ρ)
            have hor : (xs.val 𝔻 ρ ||| ys.val 𝔻 ρ) < W32 := Nat.or_lt_two_pow (n := 32) lx ly
            have e : (WordSum.add s.tab (WordSum.add s.tab xs ys) (WordSum.scale s.tab (W32 - 1) (.one c))).val 𝔻 ρ =
                xs.val 𝔻 ρ ||| ys.val 𝔻 ρ := by
              rw [WordSum.val_add wf, WordSum.val_add wf, WordSum.val_scale wf, WordSum.val_one wf, both hf]
              unfold W32 at *
              omega
            rw [← e]; exact WDen.word _
          · subst h; exact WDen.other _
    · rw [if_neg h7] at h
      cases hax : wordAsNum look s x with
      | none => simp [hax] at h
      | some vx =>
        cases hby : wordAsNum look s y with
        | none => simp [hax, hby] at h
        | some vy =>
          simp only [hax, hby] at h
          have hvx := wordAsNum_den H wf hx hax
          have hvy := wordAsNum_den H wf hy hby
          cases vx with
          | int a =>
            cases vy with
            | int b =>
              cases hvx; cases hvy; dsimp only at h
              cases hb : binop op (.int a) (.int b) with
              | none => simp [hb] at h
              | some r =>
                cases r with
                | int n => simp only [hb, Option.some.injEq] at h; subst h; exact ⟨_, rfl, WDen.int n⟩
                | bool c => simp only [hb, Option.some.injEq] at h; subst h; exact ⟨_, rfl, WDen.bool c⟩
                | _ => simp [hb] at h
            | num r =>
              cases hvx; cases hvy; dsimp only at h
              split at h
              next hmul =>
                obtain ⟨hop, _⟩ := hmul
                have oe : op = "*" := by simpa using hop
                subst oe; injection h with h; subst h
                refine ⟨.int (a * ev ρ r), by simp [binop], ?_⟩
                have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.scale a r)
                rwa [ev_scale] at this
              next =>
                split at h
                next hop =>
                  obtain ⟨v', hbv, hwd⟩ := wbinBitNumInt_sound H h
                  rw [binop_bit_comm hop] at hbv
                  exact ⟨v', hbv, hwd⟩
                next =>
                  have := wnum_sound H h
                  rwa [ev_const] at this
            | _ => simp at h
          | num r =>
            cases vy with
            | int m =>
              cases hvx; cases hvy; dsimp only at h
              split at h
              next hmul =>
                obtain ⟨hop, _⟩ := hmul
                have oe : op = "*" := by simpa using hop
                subst oe; injection h with h; subst h
                refine ⟨.int (ev ρ r * m), by simp [binop], ?_⟩
                have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.scale m r)
                rw [ev_scale, Int.mul_comm] at this; exact this
              next =>
                split at h
                next hop =>
                  have oe : op = "%" := by simpa using hop
                  subst oe
                  split at h
                  next mpos =>
                    cases hl : lowOf s r m with
                    | none => simp [hl] at h
                    | some r' =>
                      simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
                      refine ⟨.int (ev ρ r % m), by simp [binop, mpos], ?_⟩
                      rw [← lowOf_sound H mpos hl]; exact WDen.num r'
                  next => cases h
                next =>
                  split at h
                  next hop =>
                    have oe : op = "/" := by simpa using hop
                    subst oe
                    split at h
                    next mpos =>
                      cases hq : quotOf s r m with
                      | none => simp [hq] at h
                      | some r' =>
                        simp only [hq, Option.map_some, Option.some.injEq] at h; subst h
                        refine ⟨.int (ev ρ r / m), by simp [binop, mpos], ?_⟩
                        rw [← quotOf_sound H mpos hq]; exact WDen.num r'
                    next => cases h
                  next =>
                    split at h
                    next hop => exact wbinBitNumInt_sound H h
                    next =>
                      have := wnum_sound H h
                      rwa [ev_const] at this
            | num y2 =>
              cases hvx; cases hvy; dsimp only at h
              split at h
              next hop =>
                have oe : op = "|" := by simpa using hop
                subst oe
                split at h
                next hsame =>
                  injection h with h; subst h
                  simp only [Bool.and_eq_true] at hsame
                  have heq : r = y2 := Lin.same_iff.mp hsame.1
                  have r0 := knownNonneg_sound H hsame.2
                  subst heq
                  exact ⟨.int (ev ρ r), by simp [binop, r0, Int.max_eq_left r0], WDen.num r⟩
                next =>
                  cases hk : knownBin .or r y2 s.known with
                  | none => simp [hk] at h
                  | some v' =>
                    simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
                    have hv : 0 ≤ ev ρ r ∧ 0 ≤ ev ρ y2 ∧ ρ v' = (((ev ρ r).toNat ||| (ev ρ y2).toNat : Nat) : Int) := by
                      rcases knownBin_mem hk with m | m
                      · exact H.known _ m
                      · obtain ⟨g1, g2, g3⟩ := H.known _ m
                        exact ⟨g2, g1, by rw [g3, Nat.or_comm]⟩
                    refine ⟨.int (((ev ρ r).toNat ||| (ev ρ y2).toNat : Nat) : Int), by simp [binop, hv.1, hv.2.1], ?_⟩
                    have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var v')
                    rw [ev_var, hv.2.2] at this; exact this
              next =>
                split at h
                next hop =>
                  have oe : op = "&" := by simpa using hop
                  subst oe
                  split at h
                  next hsame =>
                    injection h with h; subst h
                    simp only [Bool.and_eq_true] at hsame
                    have heq : r = y2 := Lin.same_iff.mp hsame.1
                    have r0 := knownNonneg_sound H hsame.2
                    subst heq
                    exact ⟨.int (ev ρ r), by simp [binop, r0, Int.max_eq_left r0], WDen.num r⟩
                  next =>
                    cases hk : knownBin .and r y2 s.known with
                    | none => simp [hk] at h
                    | some v' =>
                      simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
                      have hv : 0 ≤ ev ρ r ∧ 0 ≤ ev ρ y2 ∧ ρ v' = (((ev ρ r).toNat &&& (ev ρ y2).toNat : Nat) : Int) := by
                        rcases knownBin_mem hk with m | m
                        · exact H.known _ m
                        · obtain ⟨g1, g2, g3⟩ := H.known _ m
                          exact ⟨g2, g1, by rw [g3, Nat.and_comm]⟩
                      refine ⟨.int (((ev ρ r).toNat &&& (ev ρ y2).toNat : Nat) : Int), by simp [binop, hv.1, hv.2.1], ?_⟩
                      have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var v')
                      rw [ev_var, hv.2.2] at this; exact this
                next =>
                  split at h
                  next hop =>
                    have oe : op = "^" := by simpa using hop
                    subst oe
                    split at h
                    next hsame =>
                      injection h with h; subst h
                      simp only [Bool.and_eq_true] at hsame
                      have heq : r = y2 := Lin.same_iff.mp hsame.1
                      have r0 := knownNonneg_sound H hsame.2
                      subst heq
                      exact ⟨.int 0, by simp [binop, r0], by simpa [ev_const] using WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.const 0)⟩
                    next =>
                      cases hk : knownBinEq .xor s.facts r y2 s.known with
                      | none => simp [hk] at h
                      | some v' =>
                        simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
                        obtain ⟨xa', ya', mm, heq⟩ := knownBinEq_mem hk
                        obtain ⟨g1, g2, g3⟩ := H.known _ mm
                        have hv : 0 ≤ ev ρ r ∧ 0 ≤ ev ρ y2 ∧ ρ v' = (((ev ρ r).toNat ^^^ (ev ρ y2).toNat : Nat) : Int) := by
                          rcases heq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
                          · rw [plainEq_sound hx' ρ H.facts] at g1 g3
                            rw [plainEq_sound hy' ρ H.facts] at g2 g3
                            exact ⟨g1, g2, g3⟩
                          · rw [plainEq_sound hx' ρ H.facts] at g1 g3
                            rw [plainEq_sound hy' ρ H.facts] at g2 g3
                            exact ⟨g2, g1, by rw [g3, Nat.xor_comm]⟩
                        refine ⟨.int (((ev ρ r).toNat ^^^ (ev ρ y2).toNat : Nat) : Int), by simp [binop, hv.1, hv.2.1], ?_⟩
                        have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var v')
                        rw [ev_var, hv.2.2] at this; exact this
                  next => exact wnum_sound H h
            | _ => simp at h
          | _ => simp at h
  exact hgen _ h

/-- `atomId look s r = some i` denotes `(ev ρ r % W32i).toNat`. -/
theorem atomId_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Row} {i : Nat}
    (h : atomId look s r = some i) :
    den (inpOf ctx s0) ρ s.terms i = (ev ρ r % W32i).toNat :=
  (wordId_den wf h).trans (rowTerms_val H wf r)

/-- The high word of a counter that is a number and a number of the text more: what `hiPlus` finds is it. -/
theorem hiPlus_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Row} {i : Nat}
    (h : hiPlus look s r = some i) :
    den (inpOf ctx s0) ρ s.terms i = (ev ρ r).toNat % 2 ^ 64 / W32 := by
  unfold hiPlus at h
  split at h
  next hc =>
    obtain ⟨c0, c1, hn⟩ := hc
    split at h
    next a l hh one ha hl hhh hone =>
      cases hm : look (.bin .ult a l) with
      | none => simp [hm] at h
      | some m =>
        cases hs : wordId look (.add s.tab (.one hh) (.one one)) with
        | none => simp [hm, hs] at h
        | some h1 =>
          simp only [hm, hs, Option.bind_some] at h
          cases hq : highOf s ⟨r.coeff, 0⟩ with
          | none => simp [hq] at hhh
          | some q =>
            simp only [hq, Option.bind_some] at hhh
            have di := found_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf h
            have dm := found_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hm
            have d1 := wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hs
            have da := atomId_sound H wf ha
            have dl := atomId_sound H wf hl
            have dh := atomId_sound H wf hhh
            have d0 := found_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hone
            have eq := highOf_sound (ρ := ρ) H hq
            have b0 := knownNonneg_sound (ρ := ρ) H hn
            have er : ev ρ r = ev ρ ⟨r.coeff, 0⟩ + r.constant := by simp [ev]
            simp only [Node.value, WordBinOp.eval] at di dm d0
            rw [WordSum.val_add wf, WordSum.val_one wf, WordSum.val_one wf] at d1
            rw [ev_word, ev_const] at d0
            rw [di, dm, d1, da, dl, dh, d0, eq, er]
            generalize ev ρ ⟨r.coeff, 0⟩ = R at b0 ⊢
            generalize r.constant = c at c0 c1 ⊢
            unfold W32i at c1 ⊢
            unfold W32
            by_cases lt : ((R + c) % 4294967296).toNat < (R % 4294967296).toNat
            · rw [if_pos lt, if_neg (by decide)]; omega
            · rw [if_neg lt, if_pos rfl]; omega
    next => cases h
  next => cases h

end

/-! ## The words of a run of bytes -/

/-- A part of a run of bytes, cut out of the list of them. -/
theorem slice_run (mem : Nat → Byte) (base n a b : Nat) (h : a + b ≤ n) :
    (((List.range n).map fun k => Val.int (mem (base + k))).drop a).take b = (List.range b).map fun k => Val.int (mem (base + a + k)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp [Nat.add_assoc]

theorem wordBytes_length : ∀ (ws : List Nat), (wordBytes ws).length = 4 * ws.length
  | [] => rfl
  | _ :: rest => by simp [wordBytes, wordBytes_length rest]; omega

theorem wordBytes_drop : ∀ (ws : List Nat) (k : Nat), (wordBytes ws).drop (4 * k) = wordBytes (ws.drop k)
  | [], _ => by simp only [wordBytes, List.drop_nil]
  | _, 0 => by simp only [Nat.mul_zero, List.drop_zero]
  | w :: rest, k + 1 => by
    have e : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
    rw [e, wordBytes, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    exact wordBytes_drop rest k

theorem wordBytes_take : ∀ (ws : List Nat) (k : Nat), (wordBytes ws).take (4 * k) = wordBytes (ws.take k)
  | [], _ => by simp only [wordBytes, List.take_nil]
  | _, 0 => by simp only [Nat.mul_zero, List.take_zero, wordBytes]
  | w :: rest, k + 1 => by
    have e : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
    rw [e, wordBytes, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons]
    exact congrArg (fun t => _ :: _ :: _ :: _ :: t) (wordBytes_take rest k)

/-- Conversely, decoding a complete list of words loses none of the bytes. -/
theorem toWords_eq_some_inv : ∀ {vs : List Val} {ws : List Nat},
    toWords vs = some (ws.map fun w : Nat => Val.int w) → (∀ w ∈ ws, w < W32) → vs = wordBytes ws
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [toWords] at h
  | [_], _, h, _ => by simp [toWords] at h
  | [_, _], _, h, _ => by simp [toWords] at h
  | [_, _, _], _, h, _ => by simp [toWords] at h
  | a :: b :: c :: d :: rest, ws, h, hlt => by
    cases a <;> cases b <;> cases c <;> cases d <;> simp only [toWords] at h <;> try cases h
    rename_i i0 i1 i2 i3
    split at h
    next hb =>
      cases hr : toWords rest with
      | none => simp [hr] at h
      | some wrest =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        cases ws with
        | nil => simp at h
        | cons w wtail =>
          simp only [List.map_cons, List.cons.injEq, Val.int.injEq] at h
          obtain ⟨hw, htail⟩ := h
          have hw' : i0.toNat + 256 * i1.toNat + 65536 * i2.toNat + 16777216 * i3.toNat = w := Int.ofNat.inj hw
          have hrest := toWords_eq_some_inv (by rw [hr, htail]) (fun x m => hlt x (List.mem_cons_of_mem _ m))
          have hw0 : w < W32 := hlt w (List.mem_cons_self ..)
          unfold W32 at hw0
          obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩ := hb
          rw [hrest, wordBytes, ← hw']
          simp only [List.cons.injEq, Val.int.injEq, and_true]
          have e0 : (i0.toNat : Int) = i0 := Int.toNat_of_nonneg h0a
          have e1 : (i1.toNat : Int) = i1 := Int.toNat_of_nonneg h1a
          have e2 : (i2.toNat : Int) = i2 := Int.toNat_of_nonneg h2a
          have e3 : (i3.toNat : Int) = i3 := Int.toNat_of_nonneg h3a
          refine ⟨by omega, by omega, by omega, by omega⟩
    next => cases h

/-- The words of the bytes of words are those words. -/
theorem toWords_wordBytes : ∀ (ws : List Nat), (∀ w ∈ ws, w < W32) → toWords (wordBytes ws) = some (ws.map fun w : Nat => Val.int w)
  | [], _ => rfl
  | w :: rest, h => by
    have lt := h w (List.mem_cons_self ..)
    unfold W32 at lt
    simp only [wordBytes, toWords]
    rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      toWords_wordBytes rest (fun x m => h x (List.mem_cons_of_mem _ m))]
    simp only [Option.map_some, List.map_cons, Option.some.injEq, List.cons.injEq, Val.int.injEq, and_true, Int.toNat_natCast]
    omega


section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
variable {look : Tab} [Looks look s.terms]

theorem load8_split (mem : Nat → Byte) (a : Nat) :
    load mem a 8 = load mem a 4 + W32 * load mem (a + 4) 4 := by
  have e4 : a + 1 + 1 + 1 + 1 = a + 4 := by omega
  simp only [load, e4, W32]
  omega

theorem load4_lt (mem : Nat → Byte) (a : Nat) : load mem a 4 < W32 := by
  have h0 : (mem a).val < 256 := (mem a).isLt
  have h1 : (mem (a + 1)).val < 256 := (mem (a + 1)).isLt
  have h2 : (mem (a + 1 + 1)).val < 256 := (mem (a + 1 + 1)).isLt
  have h3 : (mem (a + 1 + 1 + 1)).val < 256 := (mem (a + 1 + 1 + 1)).isLt
  simp only [load, W32]; omega

private theorem spanVar_sound (H : Holds ctx s0 ρ s st) {r off w v : Nat}
    (h : spanVar ctx s r off w = some v) :
    ρ v = (load s0.mem (s0.reg r + off) w : Int) := by
  unfold spanVar at h
  obtain ⟨⟨v', src, o, w'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  cases src with
  | region j =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, hreg⟩ := hp
    obtain ⟨n, f, hs, _, _, _, hv⟩ := H.spans v' (.region j) (Lin.const off) w' hm
    obtain ⟨base, len, hr, rfl, rfl⟩ := hs
    rw [hr] at hreg
    have hb : base = r := by simpa using hreg
    rw [ev_const, Int.toNat_natCast, hb, loadN_shift] at hv
    exact hv
  | _ => simp at hp

private theorem byteVar_sound (H : Holds ctx s0 ρ s st) {r off v : Nat}
    (h : byteVar ctx s r off = some v) :
    ρ v = (s0.mem (s0.reg r + off)).val := by
  have := spanVar_sound H h
  simpa [load] using this

theorem inputWordId_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r k i : Nat}
    (h : inputWordId ctx look s r k = some i) :
    den (inpOf ctx s0) ρ s.terms i = inpOf ctx s0 r k := by
  unfold inputWordId at h
  cases h1 : look (.input r k) with
  | some i' =>
    simp only [h1, Option.some.injEq] at h; subst h
    exact found_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf h1
  | none =>
    simp only [h1] at h
    cases hlo : (knownLoad r (4 * k) s.known).bind (fun v => atomId look s (Lin.var v)) with
    | some i' =>
      simp only [hlo, Option.some.injEq] at h; subst h
      obtain ⟨v, hkl, hlo⟩ := Option.bind_eq_some_iff.mp hlo
      have hrv : ρ v = (load s0.mem (s0.reg r + 4 * k) 8 : Nat) := H.known _ (knownLoad_mem hkl)
      rw [atomId_sound H wf hlo, ev_var, hrv, load8_split]
      have hlt := load4_lt s0.mem (s0.reg r + 4 * k)
      simp only [inpOf]; unfold W32 at hlt; unfold W32 W32i; omega
    | none =>
      simp only [hlo] at h
      cases hhi : (if 0 < k then
          (knownLoad r (4 * (k - 1)) s.known).bind fun v =>
            (highOf s (Lin.var v)).bind (atomId look s)
        else none) with
      | some i' =>
        simp only [hhi, Option.some.injEq] at h; subst h
        split at hhi
        · next hk0 =>
          obtain ⟨v, hkl, hhi⟩ := Option.bind_eq_some_iff.mp hhi
          obtain ⟨q, hq, hhi⟩ := Option.bind_eq_some_iff.mp hhi
          have hrv : ρ v = (load s0.mem (s0.reg r + 4 * (k - 1)) 8 : Nat) := H.known _ (knownLoad_mem hkl)
          have eq := highOf_sound H hq
          rw [ev_var, hrv, load8_split] at eq
          have hlt0 := load4_lt s0.mem (s0.reg r + 4 * (k - 1))
          have hlt1 := load4_lt s0.mem (s0.reg r + 4 * (k - 1) + 4)
          have ea : s0.reg r + 4 * (k - 1) + 4 = s0.reg r + 4 * k := by omega
          rw [ea] at eq hlt1
          rw [atomId_sound H wf hhi, eq]; simp only [inpOf]
          unfold W32 at hlt0 hlt1 ⊢; unfold W32i
          rw [Int.natCast_add, Int.natCast_mul]; omega
        · cases hhi
      | none =>
        simp only [hhi] at h
        cases hsp : (spanVar ctx s r (4 * k) 4).bind (fun v => atomId look s (Lin.var v)) with
        | some i' =>
          simp only [hsp, Option.some.injEq] at h; subst h
          obtain ⟨v, hsv, hat⟩ := Option.bind_eq_some_iff.mp hsp
          have hrv := spanVar_sound H hsv
          have hlt := load4_lt s0.mem (s0.reg r + 4 * k)
          rw [atomId_sound H wf hat, ev_var, hrv]
          simp only [inpOf]; unfold W32 at hlt; unfold W32i; omega
        | none =>
        simp only [hsp] at h
        cases hb0 : byteVar ctx s r (4 * k) with
        | none => simp [hb0] at h
        | some b0 =>
          cases hb1 : byteVar ctx s r (4 * k + 1) with
          | none => simp [hb0, hb1] at h
          | some b1 =>
            cases hb2 : byteVar ctx s r (4 * k + 2) with
            | none => simp [hb0, hb1, hb2] at h
            | some b2 =>
              cases hb3 : byteVar ctx s r (4 * k + 3) with
              | none => simp [hb0, hb1, hb2, hb3] at h
              | some b3 =>
                simp only [hb0, hb1, hb2, hb3] at h
                have hv0 := byteVar_sound H hb0
                have hv1 := byteVar_sound H hb1
                have hv2 := byteVar_sound H hb2
                have hv3 := byteVar_sound H hb3
                have hlt := load4_lt s0.mem (s0.reg r + 4 * k)
                rw [atomId_sound H wf h]
                simp only [ev_add, ev_scale, ev_var, hv0, hv1, hv2, hv3, inpOf, load]
                have e1 : s0.reg r + (4 * k + 1) = s0.reg r + 4 * k + 1 := by omega
                have e2 : s0.reg r + (4 * k + 2) = s0.reg r + 4 * k + 1 + 1 := by omega
                have e3 : s0.reg r + (4 * k + 3) = s0.reg r + 4 * k + 1 + 1 + 1 := by omega
                rw [e1, e2, e3]
                simp only [load, W32] at hlt
                unfold W32i; omega

/-- Every position denotes its four bytes, including positions that the
    computation of the result does not inspect. -/
theorem toWords_fn (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Nat} : ∀ (count k : Nat) (g : Nat → Nat),
    (∀ i, i < 4 * count → g i < 256) →
    (∀ q a, a = 4 * q → q < count →
      inpOf ctx s0 r (k + q) = g a + 256 * g (a + 1) + 65536 * g (a + 2) + 16777216 * g (a + 3)) →
    ∃ ws, toWords ((List.range (4 * count)).map fun i => Val.int (g i)) = some ws ∧
      WDen ctx s0 ρ s.terms (.list (inputWords ctx look s r count k)) (.list ws)
  | 0, _, _, _, _ => by
    exact ⟨[], by simp [toWords], by simp [inputWords]; exact WDen.nil⟩
  | count + 1, k, g, hb, hwd => by
    obtain ⟨ws, hw, hd⟩ := toWords_fn H wf (r := r) count (k + 1) (fun i => g (i + 4)) (fun i hi => hb (i + 4) (by omega))
      (fun q a ha hq => by
        have := hwd (q + 1) (a + 4) (by omega) (by omega)
        have e : k + 1 + q = k + (q + 1) := by omega
        rw [e, this, Nat.add_right_comm a 1 4, Nat.add_right_comm a 2 4, Nat.add_right_comm a 3 4])
    have b0 := hb 0 (by omega)
    have b1 := hb 1 (by omega)
    have b2 := hb 2 (by omega)
    have b3 := hb 3 (by omega)
    have h0 := hwd 0 0 rfl (by omega)
    simp only [Nat.zero_add, Nat.add_zero] at h0
    rw [inputWords, List.range'_succ, List.map_cons]
    refine ⟨.int (inpOf ctx s0 r k : Nat) :: ws, ?_, WDen.cons ?head hd⟩
    case head => exact WDen.ofLookup wf (fun _ hf => inputWordId_sound H wf hf)
    rw [show 4 * (count + 1) = 4 * count + 4 from rfl, map_range_add4]
    simp only [toWords]
    rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, hw]
    simp only [Option.map_some, Option.some.injEq, List.cons.injEq, Val.int.injEq, and_true]
    omega

end

/-! ## The language's own names -/

theorem load4 (mem : Nat → Byte) (a : Nat) :
    load mem a 4 = mem a % 256 + 256 * (mem (a + 1) % 256 + 256 * (mem (a + 1 + 1) % 256 + 256 * (mem (a + 1 + 1 + 1) % 256 + 256 * 0))) := by
  simp only [load]; omega

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
variable {look : Tab} [Looks look s.terms]

local notation "𝔻" => den (inpOf ctx s0) ρ s.terms

theorem pbytesSpan_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} :
    ∀ (r off : Nat) (bs : List WVal) (as : List Val),
      WDen ctx s0 ρ T (.list bs) (.list as) → pbytesSpan r off bs = true →
      as = (List.range bs.length).map (fun k => Val.int (s0.mem (s0.reg r + off + k))) ∧
      ∀ k, k < bs.length → (s0.mem (s0.reg r + off + k)).val < 256
  | _, _, [], _, hd, _ => by cases hd; exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | r, off, b :: more, _, hd, hp => by
    cases hd with
    | cons h1 h2 =>
      cases b with
      | pbyte r' off' =>
        simp only [pbytesSpan, Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨hr, hoff⟩, hpm⟩ := hp
        subst hr; subst hoff
        cases h1 with
        | pbyte _ _ hb =>
          obtain ⟨has, hbm⟩ := pbytesSpan_sound r' (off' + 1) more _ h2 hpm
          refine ⟨?_, ?_⟩
          · rw [has, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.add_zero]
            congr 1
            apply List.map_congr_left
            intro k _
            have e : s0.reg r' + (off' + 1) + k = s0.reg r' + off' + (k + 1) := by omega
            simp [Function.comp, e]
          · intro k hk
            simp only [List.length_cons] at hk
            cases k with
            | zero => simp [hb]
            | succ k =>
              have := hbm k (by omega)
              have e : s0.reg r' + off' + (k + 1) = s0.reg r' + (off' + 1) + k := by omega
              rw [e]; exact this
      | _ => simp [pbytesSpan] at hp

private theorem ofIntsLE4_wordBytes : ∀ (ws : List Nat), (∀ w ∈ ws, w < W32) →
    ofIntsLE 4 (ws.map fun w : Nat => Val.int w) = some (wordBytes ws)
  | [], _ => rfl
  | w :: rest, hlt => by
    have hw : w < W32 := hlt w (List.mem_cons_self ..)
    have hrest := ofIntsLE4_wordBytes rest (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, ofIntsLE, Int.natCast_nonneg, Int.toNat_natCast, show 256 ^ 4 = W32 by decide, hw, and_self, ↓reduceIte, hrest, Option.map_some, bytesLE, wordBytes, List.cons_append, List.nil_append]
    simp only [Option.some.injEq, List.cons.injEq, Val.int.injEq, and_true, Nat.div_div_eq_div_mul]

private theorem bytesOfIds (wf : WF ctx s) (ids : List Nat) :
    ofIntsLE 4 (ids.map fun i => Val.int (𝔻 i : Nat)) = some (wordBytes (ids.map 𝔻)) := by
  have h := ofIntsLE4_wordBytes (ids.map 𝔻) (fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Holds.den_lt wf i)
  simpa only [List.map_map, Function.comp_def] using h

/-- The unknown is the byte. -/
theorem byteNum_sound (H : Holds ctx s0 ρ s st) {T : List Node} {w : WVal} {a : Val} (h : WDen ctx s0 ρ T w a) :
    WDen ctx s0 ρ T (byteNum ctx s w) a := by
  unfold byteNum
  split
  next r off =>
    split
    next v hf =>
      have hv := byteVar_sound H hf
      cases h
      have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := T) (Lin.var v)
      rw [ev_var, hv] at this
      simpa using this
    next => exact h
  next => exact h

theorem byteNumAt_sound (H : Holds ctx s0 ρ s st) {T : List Node} {r : Nat} {off : Row} {w : WVal}
    (ho : 0 ≤ ev ρ off) (h : byteNumAt ctx s r off = some w) :
    WDen ctx s0 ρ T w (.int (s0.mem (s0.reg r + (ev ρ off).toNat))) := by
  unfold byteNumAt at h
  split at h
  next v src o w' hf =>
    simp only [Option.some.injEq] at h; subst h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    cases src with
    | region j =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨rfl, hsr⟩, hreg⟩ := hp
      obtain ⟨n, f, hs, _, _, _, hv⟩ := H.spans v (.region j) o 1 hm
      obtain ⟨base, len, hr, rfl, rfl⟩ := hs
      rw [hr] at hreg
      have hb : base = r := by simpa using hreg
      have heo := sameRow_sound H.facts hsr
      rw [heo, hb] at hv
      have key := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := T) (Lin.var v)
      rw [ev_var, hv] at key
      simpa [loadN] using key
    | _ => simp at hp
  next => simp at h

theorem byteNums_sound (H : Holds ctx s0 ρ s st) {T : List Node} : ∀ {vs : List WVal} {as : List Val},
    WDen ctx s0 ρ T (.list vs) (.list as) → WDen ctx s0 ρ T (.list (vs.map (byteNum ctx s))) (.list as)
  | [], _, h => by cases h; exact WDen.nil
  | _ :: _, _, h => by
    cases h with
    | cons hx hr => exact WDen.cons (byteNum_sound H hx) (byteNums_sound H hr)

theorem wown_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {f : String} {vs : List WVal} {as : List Val} {v : WVal}
    (h : wown ctx look s f vs = some v) (hv : WDen ctx s0 ρ s.terms (.list vs) (.list as)) :
    ∃ a, builtin f as = some a ∧ WDen ctx s0 ρ s.terms v a := by
  rcases vs with _ | ⟨x, _ | ⟨y, more⟩⟩
  · simp [wown] at h
  · cases hv with
    | cons hx hnil =>
      cases hnil
      cases x with
      | int n =>
        cases hx
        simp only [wown] at h
        split at h
        · next n0 =>
          split at h
          · next hf =>
            injection h with h; subst h
            have hbi : builtin f [.int n] = some (.int (n.toNat % W32 : Nat)) := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hf
              rcases hf with rfl | rfl <;> simp [builtin, n0]
            refine ⟨.int (n.toNat % W32 : Nat), hbi, ?_⟩
            have w := WDen.word (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) ⟨[], Lin.const (n % W32i)⟩
            have e : (WordSum.mk [] (Lin.const (n % W32i))).val 𝔻 ρ = n.toNat % W32 := by
              simp only [WordSum.val, sumTerms, ev_const, Nat.zero_add]; unfold W32 W32i; omega
            rw [e] at w; exact w
          · split at h
            · next hf =>
              have fe : f = "counter" := by simpa using hf
              subst fe; injection h with h; subst h
              refine ⟨.int (n.toNat % M64 : Nat), by simp [builtin, n0], ?_⟩
              have := WDen.counter (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.const n) (by rw [ev_const]; exact n0)
              rw [ev_const] at this; exact this
            · split at h
              · next hf =>
                have fe : f = "hi" := by simpa using hf
                subst fe; injection h with h; subst h
                refine ⟨.int ((n.toNat / W32) % W32 : Nat), by simp [builtin, n0], ?_⟩
                have w := WDen.word (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) ⟨[], Lin.const ((n / W32i) % W32i)⟩
                have e : (WordSum.mk [] (Lin.const ((n / W32i) % W32i))).val 𝔻 ρ = (n.toNat / W32) % W32 := by
                  simp only [WordSum.val, sumTerms, ev_const, Nat.zero_add]; unfold W32 W32i; omega
                rw [e] at w; exact w
              · cases h
        · cases h
      | num r =>
        cases hx
        simp only [wown] at h
        split at h
        · cases h
        · next hk =>
          have r0 : 0 ≤ ev ρ r := wNonneg_sound H (by simpa using hk)
          split at h
          · next hf =>
            injection h with h; subst h
            have hbi : builtin f [.int (ev ρ r)] = some (.int ((ev ρ r).toNat % W32 : Nat)) := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hf
              rcases hf with rfl | rfl <;> simp [builtin, r0]
            refine ⟨.int ((ev ρ r).toNat % W32 : Nat), hbi, ?_⟩
            have e : (ev ρ r).toNat % W32 = (rowTerms s.known s.tab r).val 𝔻 ρ := by
              rw [rowTerms_val H wf]; unfold W32 W32i; omega
            rw [e]; exact WDen.word _
          · split at h
            · next hf =>
              have fe : f = "counter" := by simpa using hf
              subst fe; injection h with h; subst h
              exact ⟨.int ((ev ρ r).toNat % M64 : Nat), by simp [builtin, r0], WDen.counter r r0⟩
            · split at h
              · next hf =>
                have fe : f = "hi" := by simpa using hf
                subst fe
                split at h
                · next v hold =>
                  injection h with h; subst h
                  cases hq : highOf s r with
                  | none => simp [hq] at hold
                  | some q =>
                    simp only [hq, Option.bind_some] at hold
                    cases hfn : atomId look s q with
                    | none => simp [hfn] at hold
                    | some i =>
                      simp only [hfn, Option.map_some, Option.some.injEq] at hold; subst hold
                      have di : 𝔻 i = (ev ρ q % W32i).toNat := atomId_sound H wf hfn
                      have eq := highOf_sound H hq
                      refine ⟨.int ((ev ρ r).toNat / W32 % W32 : Nat), by simp [builtin, r0], ?_⟩
                      have e : (ev ρ r).toNat / W32 % W32 = 𝔻 i := by rw [di, eq]; unfold W32 W32i; omega
                      rw [e]; exact WDen.one wf i
                · cases hp : hiPlus look s r with
                  | none => simp [hp] at h
                  | some i =>
                    simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
                    refine ⟨.int ((ev ρ r).toNat / W32 % W32 : Nat), by simp [builtin, r0], ?_⟩
                    have e : (ev ρ r).toNat / W32 % W32 = 𝔻 i := by
                      rw [hiPlus_sound H wf hp]; unfold W32; omega
                    rw [e]; exact WDen.one wf i
              · cases h
      | word xs =>
        cases hx
        simp only [wown] at h
        have lx := WordSum.val_lt (g := 𝔻) (ρ := ρ) xs
        split at h
        · next hf =>
          injection h with h; subst h
          have hbi : builtin f [.int (xs.val 𝔻 ρ : Nat)] = some (.int (xs.val 𝔻 ρ : Nat)) := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hf
            rcases hf with rfl | rfl <;> simp [builtin, Nat.mod_eq_of_lt lx]
          exact ⟨_, hbi, WDen.word xs⟩
        · split at h
          · next hf =>
            have fe : f = "hi" := by simpa using hf
            subst fe; injection h with h; subst h
            have hz : (xs.val 𝔻 ρ / W32) % W32 = 0 := by rw [Nat.div_eq_of_lt lx]; rfl
            refine ⟨.int 0, by simp [builtin, hz], ?_⟩
            have w := WDen.word (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) ⟨[], Lin.const 0⟩
            have e : (WordSum.mk [] (Lin.const 0)).val 𝔻 ρ = 0 := by simp [WordSum.val, sumTerms, ev_const]
            rw [e] at w; exact w
          · split at h
            · next hf =>
              have fe : f = "counter" := by simpa using hf
              subst fe
              cases hi : wordId look xs with
              | none => simp [hi] at h
              | some i =>
                cases hn : s.tab.arr[i]? with
                | none => simp [hi, hn] at h
                | some nd =>
                  cases nd with
                  | atom r =>
                    simp only [hi, hn, Option.bind_some] at h
                    split at h
                    · next hw =>
                      injection h with h; subst h
                      have ⟨r0, ru⟩ := isWord32Row_sound H hw
                      have hn' : s.terms[i]? = some (.atom r) := by simpa [Sym.terms, Tab.list] using hn
                      have d : 𝔻 i = (ev ρ r).toNat := by
                        have := den_node (inp := inpOf ctx s0) (ρ := ρ) wf.words.table hn'
                        simp only [Node.value] at this
                        rw [this, Int.emod_eq_of_lt r0 (by unfold W32i at ru ⊢; omega)]
                      have exs : xs.val 𝔻 ρ = (ev ρ r).toNat := (wordId_den wf hi).symm.trans d
                      have hlt64 : xs.val 𝔻 ρ < M64 := Nat.lt_trans lx (by decide)
                      have ec : xs.val 𝔻 ρ = (ev ρ r).toNat % 2 ^ 64 := by rw [exs]; unfold W32i at ru; omega
                      refine ⟨.int (xs.val 𝔻 ρ : Nat), by simp [builtin, Nat.mod_eq_of_lt hlt64], ?_⟩
                      rw [ec]; exact WDen.counter r r0
                    · cases h
                  | _ => simp [hi, hn] at h
            · cases h
      | counter r =>
        cases hx with
        | counter _ r0 =>
          simp only [wown] at h
          split at h
          · next hf =>
            have fe : f = "counter" := by simpa using hf
            subst fe; injection h with h; subst h
            have hm : ((ev ρ r).toNat % 2 ^ 64) % M64 = (ev ρ r).toNat % 2 ^ 64 := by unfold M64; omega
            have hbi : builtin "counter" [.int ((ev ρ r).toNat % 2 ^ 64 : Nat)] = some (.int ((ev ρ r).toNat % 2 ^ 64 : Nat)) := by
              have hne : ("counter" == "word") = false := by decide
              simp only [builtin, Int.natCast_nonneg, ↓reduceIte, hne, Bool.false_eq_true, beq_self_eq_true, Int.toNat_natCast, hm]
            exact ⟨_, hbi, WDen.counter r r0⟩
          · split at h
            · next hf =>
              injection h with h; subst h
              have hbi : builtin f [.int ((ev ρ r).toNat % 2 ^ 64 : Nat)] = some (.int ((ev ρ r).toNat % 2 ^ 64 % W32 : Nat)) := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hf
                rcases hf with rfl | rfl
                · simp only [builtin, Int.natCast_nonneg, ↓reduceIte, beq_self_eq_true, Int.toNat_natCast]
                · have hne1 : ("lo" == "word") = false := by decide
                  have hne2 : ("lo" == "counter") = false := by decide
                  simp only [builtin, Int.natCast_nonneg, ↓reduceIte, hne1, hne2, Bool.false_eq_true, beq_self_eq_true, Int.toNat_natCast]
              refine ⟨.int ((ev ρ r).toNat % 2 ^ 64 % W32 : Nat), hbi, ?_⟩
              have e : (ev ρ r).toNat % 2 ^ 64 % W32 = (rowTerms s.known s.tab r).val 𝔻 ρ := by
                rw [rowTerms_val H wf]; unfold W32 W32i; omega
              rw [e]; exact WDen.word _
            · split at h
              · next hf =>
                have fe : f = "hi" := by simpa using hf
                subst fe
                have hhi : ((ev ρ r).toNat % 2 ^ 64 / W32) % W32 = (ev ρ r).toNat % 2 ^ 64 / W32 := by unfold W32; omega
                have hbi : builtin "hi" [.int ((ev ρ r).toNat % 2 ^ 64 : Nat)] = some (.int ((ev ρ r).toNat % 2 ^ 64 / W32 : Nat)) := by
                  have hne1 : ("hi" == "word") = false := by decide
                  have hne2 : ("hi" == "counter") = false := by decide
                  have hne3 : ("hi" == "lo") = false := by decide
                  simp only [builtin, Int.natCast_nonneg, ↓reduceIte, hne1, hne2, hne3, Bool.false_eq_true, beq_self_eq_true, Int.toNat_natCast, hhi]
                split at h
                · next v hold =>
                  injection h with h; subst h
                  cases hq : highOf s r with
                  | none => simp [hq] at hold
                  | some q =>
                    simp only [hq, Option.bind_some] at hold
                    cases hfn : atomId look s q with
                    | none => simp [hfn] at hold
                    | some i =>
                      simp only [hfn, Option.map_some, Option.some.injEq] at hold; subst hold
                      have di : 𝔻 i = (ev ρ q % W32i).toNat := atomId_sound H wf hfn
                      have eq := highOf_sound H hq
                      refine ⟨.int ((ev ρ r).toNat % 2 ^ 64 / W32 : Nat), hbi, ?_⟩
                      have e : (ev ρ r).toNat % 2 ^ 64 / W32 = 𝔻 i := by rw [di, eq]; unfold W32 W32i; omega
                      rw [e]; exact WDen.one wf i
                · cases hp : hiPlus look s r with
                  | none => simp [hp] at h
                  | some i =>
                    simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
                    refine ⟨.int ((ev ρ r).toNat % 2 ^ 64 / W32 : Nat), hbi, ?_⟩
                    rw [← hiPlus_sound H wf hp]; exact WDen.one wf i
              · cases h
      | run r n =>
        cases hx with
        | run _ _ hb =>
          simp only [wown] at h
          split at h
          next hc =>
            obtain ⟨hf, n4⟩ := hc
            have fe : f = "words" := by simpa using hf
            subst fe
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨ws, hw, hd⟩ := toWords_fn (look := look) (r := r) H wf (n / 4) 0 (fun i => (s0.mem (s0.reg r + i)).val)
              (fun i hi => hb i (by omega))
              (fun q a ha hq => by
                subst ha
                have b0 := hb (4 * q) (by omega)
                have b1 := hb (4 * q + 1) (by omega)
                have b2 := hb (4 * q + 2) (by omega)
                have b3 := hb (4 * q + 3) (by omega)
                have e0 : inpOf ctx s0 r (0 + q) = load s0.mem (s0.reg r + 4 * q) 4 := by simp only [inpOf, Nat.zero_add]
                have e1 : s0.reg r + 4 * q + 1 = s0.reg r + (4 * q + 1) := by omega
                have e2 : s0.reg r + 4 * q + 1 + 1 = s0.reg r + (4 * q + 2) := by omega
                have e3 : s0.reg r + 4 * q + 1 + 1 + 1 = s0.reg r + (4 * q + 3) := by omega
                rw [e0, load4, e3, e2, e1]
                omega)
            have en : 4 * (n / 4) = n := by omega
            rw [en] at hw
            exact ⟨.list ws, by simp [builtin, hw], hd⟩
          next => simp at h
      | part r off n =>
        cases hx with
        | part _ _ _ hb =>
          simp only [wown] at h
          split at h
          next hc =>
            obtain ⟨hf, o4, n4⟩ := hc
            have fe : f = "words" := by simpa using hf
            subst fe
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨ws, hw, hd⟩ := toWords_fn (look := look) (r := r) H wf (n / 4) (off / 4) (fun i => (s0.mem (s0.reg r + off + i)).val)
              (fun i hi => hb i (by omega))
              (fun q a ha hq => by
                subst ha
                have b0 := hb (4 * q) (by omega)
                have b1 := hb (4 * q + 1) (by omega)
                have b2 := hb (4 * q + 2) (by omega)
                have b3 := hb (4 * q + 3) (by omega)
                have ea : s0.reg r + 4 * (off / 4 + q) = s0.reg r + off + 4 * q := by omega
                have e0 : inpOf ctx s0 r (off / 4 + q) = load s0.mem (s0.reg r + off + 4 * q) 4 := by simp only [inpOf, ea]
                have e1 : s0.reg r + off + 4 * q + 1 = s0.reg r + off + (4 * q + 1) := by omega
                have e2 : s0.reg r + off + 4 * q + 1 + 1 = s0.reg r + off + (4 * q + 2) := by omega
                have e3 : s0.reg r + off + 4 * q + 1 + 1 + 1 = s0.reg r + off + (4 * q + 3) := by omega
                rw [e0, load4, e3, e2, e1]
                omega)
            have en : 4 * (n / 4) = n := by omega
            rw [en] at hw
            exact ⟨.list ws, by simp [builtin, hw], hd⟩
          next => simp at h
      | wbytes ids =>
        cases hx
        simp only [wown] at h
        split at h
        next hf =>
          have fe : f = "words" := by simpa using hf
          subst fe
          simp only [Option.some.injEq] at h; subst h
          refine ⟨.list (ids.map fun i => Val.int (𝔻 i : Nat)), ?_, WDen.wordsOf wf ids⟩
          have e := toWords_wordBytes (ids.map 𝔻) (fun w m => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
            exact Holds.den_lt wf i)
          simp [builtin, e]
        next => simp at h
      | list bs =>
        simp only [wown] at h
        split at h
        · rename_i hf
          have fe : f = "bytes_of" := by simpa using hf
          subst fe
          obtain ⟨as', rfl⟩ := WDen.list_inv hx
          cases hi : wordIds look s bs with
          | none => simp [hi] at h
          | some ids =>
            simp only [hi, Option.map_some, Option.some.injEq] at h; subst h
            rw [wordIds_den H wf hx hi]
            exact ⟨_, by simp [builtin, bytesOfIds (s0 := s0) (ρ := ρ) wf ids], WDen.wbytes ids⟩
        cases bs with
        | nil => cases h
        | cons b0 more =>
          cases b0 with
          | pbyte r off =>
            obtain ⟨as', rfl⟩ := WDen.list_inv hx
            simp only at h
            split at h
            next hc =>
              obtain ⟨hf, o4, n4, hps⟩ := hc
              have fe : f = "words" := by simpa using hf
              subst fe
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨has', hb⟩ := pbytesSpan_sound r off (.pbyte r off :: more) as' hx hps
              simp only [List.length_cons] at has' hb
              obtain ⟨ws, hw, hd⟩ := toWords_fn (look := look) (r := r) H wf ((more.length + 1) / 4) (off / 4)
                (fun i => (s0.mem (s0.reg r + off + i)).val)
                (fun i hi => hb i (by omega))
                (fun q a ha hq => by
                  subst ha
                  have b0 := hb (4 * q) (by omega)
                  have b1 := hb (4 * q + 1) (by omega)
                  have b2 := hb (4 * q + 2) (by omega)
                  have b3 := hb (4 * q + 3) (by omega)
                  have ea : s0.reg r + 4 * (off / 4 + q) = s0.reg r + off + 4 * q := by omega
                  have e0 : inpOf ctx s0 r (off / 4 + q) = load s0.mem (s0.reg r + off + 4 * q) 4 := by simp only [inpOf, ea]
                  have e1 : s0.reg r + off + 4 * q + 1 = s0.reg r + off + (4 * q + 1) := by omega
                  have e2 : s0.reg r + off + 4 * q + 1 + 1 = s0.reg r + off + (4 * q + 2) := by omega
                  have e3 : s0.reg r + off + 4 * q + 1 + 1 + 1 = s0.reg r + off + (4 * q + 3) := by omega
                  rw [e0, load4, e3, e2, e1]
                  omega)
              have en : 4 * ((more.length + 1) / 4) = more.length + 1 := by omega
              rw [en] at hw
              rw [has']
              exact ⟨.list ws, by simp [builtin, hw], hd⟩
            next => simp at h
          | _ => cases h
      | _ => simp [wown] at h
  · cases x <;> simp [wown] at h

/-! ## Lists of expressions -/

theorem wevalList_sound {ev : SExpr → Option WVal} {ev' : SExpr → Option Val}
    (hev : ∀ e v, ev e = some v → ∃ a, ev' e = some a ∧ WDen ctx s0 ρ s.terms v a) :
    ∀ (args : SExpr) (vs : List WVal), wevalList ev args = some vs →
      ∃ as, evalList ev' args = some as ∧ WDen ctx s0 ρ s.terms (.list vs) (.list as) := by
  intro args
  induction args with
  | nil => intro vs h; simp only [wevalList, Option.some.injEq] at h; subst h; exact ⟨[], rfl, WDen.nil⟩
  | cons a rest _ ih =>
    intro vs h
    simp only [wevalList] at h
    cases ha : ev a <;> cases hr : wevalList ev rest <;> simp only [ha, hr, reduceCtorEq, Option.some.injEq] at h
    rename_i v vs'
    subst h
    obtain ⟨a', ea, da⟩ := hev a v ha
    obtain ⟨as, eas, das⟩ := ih vs' hr
    exact ⟨a' :: as, by simp only [evalList, ea, eas], WDen.cons da das⟩
  | _ => intro vs h; simp [wevalList] at h

theorem wevalEach_sound {ev : Int → Option WVal} {ev' : Int → Option Val}
    (hev : ∀ i v, ev i = some v → ∃ a, ev' i = some a ∧ WDen ctx s0 ρ s.terms v a) :
    ∀ (count : Nat) (i : Int) (vs : List WVal), wevalEach ev count i = some vs →
      ∃ as, evalEach ev' count i = some as ∧ WDen ctx s0 ρ s.terms (.list vs) (.list as)
  | 0, i, vs, h => by simp only [wevalEach, Option.some.injEq] at h; subst h; exact ⟨[], rfl, WDen.nil⟩
  | count + 1, i, vs, h => by
    simp only [wevalEach] at h
    cases ha : ev i <;> cases hr : wevalEach ev count (i + 1) <;> simp only [ha, hr, reduceCtorEq, Option.some.injEq] at h
    rename_i v vs'
    subst h
    obtain ⟨a', ea, da⟩ := hev i v ha
    obtain ⟨as, eas, das⟩ := wevalEach_sound hev count (i + 1) vs' hr
    exact ⟨a' :: as, by simp only [evalEach, ea, eas], WDen.cons da das⟩

theorem wputAll_sound : ∀ (ps : List WVal) (ps' : List Val) (l : List WVal) (l' : List Val) (l2 : List WVal),
    WDen ctx s0 ρ s.terms (.list l) (.list l') → WDen ctx s0 ρ s.terms (.list ps) (.list ps') → wputAll l ps = some l2 →
    ∃ l2', putAll l' ps' = some l2' ∧ WDen ctx s0 ρ s.terms (.list l2) (.list l2')
  | [], ps', l, l', l2, hl, hp, h => by
    cases hp
    simp only [wputAll, Option.some.injEq] at h; subst h
    exact ⟨l', by simp [putAll], hl⟩
  | [p], ps', l, l', l2, hl, hp, h => by cases p <;> simp [wputAll] at h
  | p :: x :: rest, ps', l, l', l2, hl, hp, h => by
    cases hp with
    | cons hp1 hp2 =>
      cases hp2 with
      | cons hx hrest =>
        cases p with
        | int i =>
          cases hp1
          simp only [wputAll] at h
          split at h
          next hc =>
            obtain ⟨l2', e, d⟩ := wputAll_sound rest _ (l.set i.toNat x) _ l2 (WDen.set hl hx) hrest h
            refine ⟨l2', ?_, d⟩
            simp only [putAll]
            rw [if_pos ⟨hc.1, by rw [← WDen.length hl]; exact hc.2⟩]
            exact e
          next => simp at h
        | _ => simp [wputAll] at h

end

/-! ## An expression -/

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
variable {look : Tab} [Looks look s.terms]

/-- What `weval` gives of an expression stands for what `evalSpec` gives of it with the same fuel and `B`
more, the names on words standing for the names of the account: `B` being steps enough for every use of a
definition whose words the state holds (such a use costs `weval` nothing, and `evalSpec` works it out). -/
theorem weval_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {B : Nat} (hB : HeldWithin ctx s0 ρ s.terms s.known B) :
    ∀ (fuel : Nat) (env : List (String × WVal)) (env' : List (String × Val)) (e : SExpr) (v : WVal),
      weval ctx look s fuel env e = some v → EnvDen ctx s0 ρ s.terms env env' →
      ∃ a, evalSpec ctx.defs (fuel + B) env' e = some a ∧ WDen ctx s0 ρ s.terms v a
  | 0, _, _, _, _, h, _ => by simp [weval] at h
  | fuel + 1, env, env', e, v, h, hE => by
    have ih := weval_sound H wf hB fuel
    have e1 : fuel + 1 + B = (fuel + B) + 1 := by omega
    rw [e1]
    cases e with
    | num n =>
      simp only [weval] at h
      split at h
      next n0 =>
        simp only [Option.some.injEq] at h; subst h
        refine ⟨.int n, ?_, WDen.int n⟩
        simp only [evalSpec]; rw [if_pos n0]
      next => simp at h
    | name x =>
      simp only [weval] at h
      obtain ⟨a, ha, hd⟩ := EnvDen.lookup hE h
      refine ⟨a, ?_, hd⟩
      simp only [evalSpec]; exact ha
    | bin op a b =>
      simp only [weval] at h
      cases ha : weval ctx look s fuel env a <;> cases hb : weval ctx look s fuel env b <;>
        simp only [ha, hb, reduceCtorEq] at h
      rename_i x y
      obtain ⟨xa, ea, da⟩ := ih env env' a x ha hE
      obtain ⟨ya, eb, db⟩ := ih env env' b y hb hE
      obtain ⟨r, er, dr⟩ := wbin_sound H wf h (byteNum_sound H da) (byteNum_sound H db)
      refine ⟨r, ?_, dr⟩
      simp only [evalSpec, ea, eb]; exact er
    | ifx c a b =>
      simp only [weval] at h
      cases hc : weval ctx look s fuel env c with
      | none => simp [hc] at h
      | some cv =>
        obtain ⟨ca, ec, dc⟩ := ih env env' c cv hc hE
        cases cv with
        | bool t =>
          cases dc
          cases t with
          | true =>
            simp only [hc] at h
            obtain ⟨r, er, dr⟩ := ih env env' a v h hE
            refine ⟨r, ?_, dr⟩
            simp only [evalSpec, ec]; exact er
          | false =>
            simp only [hc] at h
            obtain ⟨r, er, dr⟩ := ih env env' b v h hE
            refine ⟨r, ?_, dr⟩
            simp only [evalSpec, ec]; exact er
        | _ => simp [hc] at h
    | index a i =>
      simp only [weval] at h
      cases ha : weval ctx look s fuel env a <;> cases hi : weval ctx look s fuel env i <;>
        simp only [ha, hi, reduceCtorEq] at h
      rename_i av iv
      obtain ⟨aa, ea, da⟩ := ih env env' a av ha hE
      obtain ⟨ia, ei, di⟩ := ih env env' i iv hi hE
      cases av with
      | list l =>
        cases iv with
        | int k =>
          cases di
          obtain ⟨l', rfl⟩ := WDen.list_inv da
          simp only at h
          split at h
          next k0 =>
            obtain ⟨r, er, dr⟩ := WDen.getElem? da h
            refine ⟨r, ?_, dr⟩
            simp only [evalSpec, ea, ei]; rw [if_pos k0]; exact er
          next => simp at h
        | _ => simp at h
      | run r n =>
        cases iv with
        | int k =>
          cases di
          cases da with
          | run _ _ hb =>
            simp only at h
            split at h
            next hk =>
              simp only [Option.some.injEq] at h; subst h
              refine ⟨Val.int (s0.mem (s0.reg r + k.toNat)), ?_, WDen.pbyte r k.toNat (hb k.toNat hk.2)⟩
              simp only [evalSpec, ea, ei]; rw [if_pos hk.1, List.getElem?_map, List.getElem?_range hk.2]; rfl
            next => simp at h
        | num k =>
          cases di
          cases da with
          | run _ _ hb =>
            simp only at h
            split at h
            next hk =>
              simp only [Bool.and_eq_true] at hk
              have hk0 := plain_sound hk.1 ρ H.facts
              have hkn := plain_sound hk.2 ρ H.facts
              simp only [Row.holds, ev_sub, ev_const] at hk0 hkn
              have hlt : (ev ρ k).toNat < n := by omega
              refine ⟨Val.int (s0.mem (s0.reg r + (ev ρ k).toNat)), ?_, byteNumAt_sound H hk0 h⟩
              simp only [evalSpec, ea, ei]; rw [if_pos hk0, List.getElem?_map, List.getElem?_range hlt]; rfl
            next => simp at h
        | _ => simp at h
      | part r off n =>
        cases iv with
        | int k =>
          cases di
          cases da with
          | part _ _ _ hb =>
            simp only at h
            split at h
            next hk =>
              simp only [Option.some.injEq] at h; subst h
              have e : s0.reg r + (off + k.toNat) = s0.reg r + off + k.toNat := by omega
              refine ⟨Val.int (s0.mem (s0.reg r + off + k.toNat)), ?_, ?_⟩
              · simp only [evalSpec, ea, ei]; rw [if_pos hk.1, List.getElem?_map, List.getElem?_range hk.2]; rfl
              · rw [← e]; exact WDen.pbyte r (off + k.toNat) (by rw [e]; exact hb k.toNat hk.2)
            next => simp at h
        | num k =>
          cases di
          cases da with
          | part _ _ _ hb =>
            simp only at h
            split at h
            next hk =>
              simp only [Bool.and_eq_true] at hk
              have hk0 := plain_sound hk.1 ρ H.facts
              have hkn := plain_sound hk.2 ρ H.facts
              simp only [Row.holds, ev_sub, ev_const] at hk0 hkn
              have hlt : (ev ρ k).toNat < n := by omega
              have hadd : 0 ≤ ev ρ (Lin.add (Lin.const off) k) := by rw [ev_add, ev_const]; omega
              have e : s0.reg r + (ev ρ (Lin.add (Lin.const off) k)).toNat = s0.reg r + off + (ev ρ k).toNat := by
                rw [ev_add, ev_const]; omega
              refine ⟨Val.int (s0.mem (s0.reg r + off + (ev ρ k).toNat)), ?_, ?_⟩
              · simp only [evalSpec, ea, ei]; rw [if_pos hk0, List.getElem?_map, List.getElem?_range hlt]; rfl
              · rw [← e]; exact byteNumAt_sound H hadd h
            next => simp at h
        | _ => simp at h
      | region r l =>
        cases iv with
        | int k =>
          cases di
          cases da with
          | region _ _ hl hb =>
            simp only at h
            split at h
            next hk =>
              simp only [Option.some.injEq] at h; subst h
              have hkl := plain_sound hk.2 ρ H.facts
              simp only [Row.holds, ev_sub, ev_var, ev_const, hl] at hkl
              have hlt : k.toNat < s0.reg l := by omega
              refine ⟨Val.int (s0.mem (s0.reg r + k.toNat)), ?_, WDen.pbyte r k.toNat (hb k.toNat hlt)⟩
              simp only [evalSpec, ea, ei]; rw [if_pos hk.1, List.getElem?_map, List.getElem?_range hlt]; rfl
            next => simp at h
        | num k =>
          cases di
          cases da with
          | region _ _ hl hb =>
            simp only at h
            split at h
            next hk =>
              simp only [Bool.and_eq_true] at hk
              have hk0 := plain_sound hk.1 ρ H.facts
              have hkl := plain_sound hk.2 ρ H.facts
              simp only [Row.holds, ev_sub, ev_add, ev_var, ev_const, hl] at hk0 hkl
              have hlt : (ev ρ k).toNat < s0.reg l := by omega
              refine ⟨Val.int (s0.mem (s0.reg r + (ev ρ k).toNat)), ?_, byteNumAt_sound H hk0 h⟩
              simp only [evalSpec, ea, ei]; rw [if_pos hk0, List.getElem?_map, List.getElem?_range hlt]; rfl
            next => simp at h
        | _ => simp at h
      | span r off slen =>
        cases iv with
        | int k =>
          cases di
          cases da with
          | span _ _ _ ho hn =>
            simp only at h
            cases hco : Lin.isConst off with
            | none => simp [hco] at h
            | some c =>
              simp only [hco] at h
              split at h
              next hk =>
                simp only [Option.some.injEq] at h; subst h
                have hce := ev_isConst (ρ := ρ) hco
                have hkl := plain_sound hk.2.2 ρ H.facts
                simp only [Row.holds, ev_sub, ev_const] at hkl
                have hlt : k.toNat < (ev ρ slen).toNat := by omega
                have hcn : (ev ρ off).toNat = c.toNat := by rw [hce]
                have e : s0.reg r + (c.toNat + k.toNat) = s0.reg r + (ev ρ off).toNat + k.toNat := by omega
                refine ⟨Val.int (s0.mem (s0.reg r + (ev ρ off).toNat + k.toNat)), ?_, ?_⟩
                · simp only [evalSpec, ea, ei]; rw [if_pos hk.2.1, List.getElem?_map, List.getElem?_range hlt]; rfl
                · rw [← e]; exact WDen.pbyte r (c.toNat + k.toNat) (s0.mem _).isLt
              next => simp at h
        | num k =>
          cases di
          cases da with
          | span _ _ _ ho hn =>
            simp only at h
            split at h
            next hk =>
              simp only [Bool.and_eq_true] at hk
              have hk0 := plain_sound hk.1 ρ H.facts
              have hkl := plain_sound hk.2 ρ H.facts
              simp only [Row.holds, ev_sub, ev_add, ev_const] at hk0 hkl
              have hlt : (ev ρ k).toNat < (ev ρ slen).toNat := by omega
              have hadd : 0 ≤ ev ρ (Lin.add off k) := by rw [ev_add]; omega
              have e : s0.reg r + (ev ρ (Lin.add off k)).toNat = s0.reg r + (ev ρ off).toNat + (ev ρ k).toNat := by
                rw [ev_add]; omega
              refine ⟨Val.int (s0.mem (s0.reg r + (ev ρ off).toNat + (ev ρ k).toNat)), ?_, ?_⟩
              · simp only [evalSpec, ea, ei]; rw [if_pos hk0, List.getElem?_map, List.getElem?_range hlt]; rfl
              · rw [← e]; exact byteNumAt_sound H hadd h
            next => simp at h
        | _ => simp at h
      | _ => cases iv <;> simp at h
    | call f args =>
      simp only [weval] at h
      cases hl : wevalList (weval ctx look s fuel env) args with
      | none => simp [hl] at h
      | some vs =>
        simp only [hl] at h
        obtain ⟨as, el, dl⟩ := wevalList_sound (ev' := evalSpec ctx.defs (fuel + B) env') (fun e v hv => ih env env' e v hv hE) args vs hl
        split at h
        next hlen =>
          -- how many bytes a run of bytes with a length is, or a part of one
          split at h
          next r l =>
            simp only [Option.some.injEq] at h; subst h
            cases dl with
            | cons hv hrest =>
              cases hrest
              cases hv with
              | region _ _ hl hb =>
                have key := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) (Lin.var l)
                rw [ev_var, hl] at key
                refine ⟨_, ?_, key⟩
                simp only [evalSpec, el]; rw [if_pos hlen]; simp
          next r off len =>
            simp only [Option.some.injEq] at h; subst h
            cases dl with
            | cons hv hrest =>
              cases hrest
              cases hv with
              | span _ _ _ ho hn =>
                have key := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := s.terms) len
                refine ⟨_, ?_, key⟩
                simp only [evalSpec, el]; rw [if_pos hlen]
                simp only [List.length_map, List.length_range, Option.some.injEq, Val.int.injEq]
                omega
          next r n =>
            simp only [Option.some.injEq] at h; subst h
            cases dl with
            | cons hv hrest =>
              cases hrest
              cases hv with
              | run _ _ _ =>
                refine ⟨_, ?_, WDen.int n⟩
                simp only [evalSpec, el]; rw [if_pos hlen]; simp
          next r off n =>
            simp only [Option.some.injEq] at h; subst h
            cases dl with
            | cons hv hrest =>
              cases hrest
              cases hv with
              | part _ _ _ _ =>
                refine ⟨_, ?_, WDen.int n⟩
                simp only [evalSpec, el]; rw [if_pos hlen]; simp
          next l =>
            simp only [Option.some.injEq] at h; subst h
            cases dl with
            | cons hv hrest =>
              cases hrest
              obtain ⟨as', rfl⟩ := WDen.list_inv hv
              refine ⟨_, ?_, WDen.int l.length⟩
              simp only [evalSpec, el]; rw [if_pos hlen, ← WDen.length hv]
          next ids =>
            simp only [Option.some.injEq] at h; subst h
            cases dl with
            | cons hv hrest =>
              cases hrest
              cases hv
              refine ⟨_, ?_, WDen.int (4 * ids.length)⟩
              simp only [evalSpec, el]; rw [if_pos hlen]
              simp [wordBytes_length]
          next => simp at h
        next hlen =>
          split at h
          next hown =>
            obtain ⟨r, er, dr⟩ := wown_sound H wf h (byteNums_sound H dl)
            refine ⟨r, ?_, dr⟩
            simp only [evalSpec, el]; rw [if_neg hlen, if_pos hown]; exact er
          next hown =>
            split at h
            next =>
              -- the state knows nothing of the definition: its text is followed
              cases hd : findDef ctx.defs f with
              | none => simp [hd] at h
              | some d =>
                simp only [hd] at h
                split at h
                next hp =>
                  obtain ⟨r, er, dr⟩ := ih (d.params.zip vs) (d.params.zip as) d.body v h (EnvDen.zip dl)
                  have hp' : (d.params.length == as.length) = true := by rw [← WDen.length dl]; exact hp
                  refine ⟨r, ?_, dr⟩
                  simp only [evalSpec, el]; rw [if_neg hlen, if_neg hown]; simp only [hd]; rw [if_pos hp']; exact er
                next => simp at h
            next =>
            cases hh : ((flatKeys look s (vs.map (byteNum ctx s))).bind fun keys => heldVal look s f keys s.known) with
            | some p =>
              obtain ⟨keys, hk, hi⟩ := Option.bind_eq_some_iff.mp hh
              obtain ⟨keys', hm, same⟩ := heldVal_mem hi
              obtain ⟨d, hd, hlen', hev⟩ := hB _ hm
              have eas : as = keys.map (Key.val ctx s0 ρ s.terms) := flatKeys_den H wf (byteNums_sound H dl) hk
              have ekeys : keys'.map (Key.val ctx s0 ρ s.terms) = keys.map (Key.val ctx s0 ρ s.terms) := sameKeys_sound H wf same
              have hp' : (d.params.length == as.length) = true := by rw [eas, ← ekeys, List.length_map]; simpa using hlen'
              rcases p with ⟨b, ids⟩
              cases b
              · simp only [hh, Option.some.injEq] at h; subst h
                refine ⟨.list (ids.map fun i => Val.int (den (inpOf ctx s0) ρ s.terms i : Nat)), ?_, WDen.wordsOf wf ids⟩
                simp only [evalSpec, el]; rw [if_neg hlen, if_neg hown]; simp only [hd]; rw [if_pos hp', eas, ← ekeys]
                simpa using evalSpec_mono ctx.defs B hev (fuel + B) (Nat.le_add_left _ _)
              · simp only [hh, Option.some.injEq] at h; subst h
                refine ⟨.list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ s.terms i)), ?_, WDen.wbytes ids⟩
                simp only [evalSpec, el]; rw [if_neg hlen, if_neg hown]; simp only [hd]; rw [if_pos hp', eas, ← ekeys]
                simpa using evalSpec_mono ctx.defs B hev (fuel + B) (Nat.le_add_left _ _)
            | none =>
              simp only [hh] at h
              cases hd : findDef ctx.defs f with
              | none => simp [hd] at h
              | some d =>
                simp only [hd] at h
                split at h
                next hp =>
                  obtain ⟨r, er, dr⟩ := ih (d.params.zip vs) (d.params.zip as) d.body v h (EnvDen.zip dl)
                  have hp' : (d.params.length == as.length) = true := by rw [← WDen.length dl]; exact hp
                  refine ⟨r, ?_, dr⟩
                  simp only [evalSpec, el]; rw [if_neg hlen, if_neg hown]; simp only [hd]; rw [if_pos hp']; exact er
                next => simp at h
    | list items =>
      simp only [weval] at h
      cases hl : wevalList (weval ctx look s fuel env) items with
      | none => simp [hl] at h
      | some vs =>
        simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨as, el, dl⟩ := wevalList_sound (ev' := evalSpec ctx.defs (fuel + B) env') (fun e v hv => ih env env' e v hv hE) items vs hl
        refine ⟨.list as, ?_, dl⟩
        simp only [evalSpec, el, Option.map_some]
    | letx x e rest =>
      simp only [weval] at h
      cases he : weval ctx look s fuel env e with
      | none => simp [he] at h
      | some xv =>
        simp only [he] at h
        obtain ⟨xa, ex, dx⟩ := ih env env' e xv he hE
        obtain ⟨r, er, dr⟩ := ih ((x, xv) :: env) ((x, xa) :: env') rest v h ⟨rfl, dx, hE⟩
        refine ⟨r, ?_, dr⟩
        simp only [evalSpec, ex]; exact er
    | each e x a b =>
      simp only [weval] at h
      cases ha : weval ctx look s fuel env a <;> cases hb : weval ctx look s fuel env b <;>
        simp only [ha, hb, reduceCtorEq] at h
      rename_i av bv
      obtain ⟨aa, ea, da⟩ := ih env env' a av ha hE
      obtain ⟨ba, eb, db⟩ := ih env env' b bv hb hE
      cases av with
      | int lo =>
        cases bv with
        | int hi =>
          cases da; cases db
          simp only at h
          cases hl : wevalEach (fun i => weval ctx look s fuel ((x, .int i) :: env) e) (hi - lo).toNat lo with
          | none => simp [hl] at h
          | some vs =>
            simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
            obtain ⟨as, el, dl⟩ := wevalEach_sound (ev' := fun i => evalSpec ctx.defs (fuel + B) ((x, .int i) :: env') e)
              (fun i v hv => ih ((x, .int i) :: env) ((x, .int i) :: env') e v hv ⟨rfl, WDen.int i, hE⟩) (hi - lo).toNat lo vs hl
            refine ⟨.list as, ?_, dl⟩
            simp only [evalSpec, ea, eb, el, Option.map_some]
        | _ => simp at h
      | _ => cases bv <;> simp at h
    | withx a puts =>
      simp only [weval] at h
      cases ha : weval ctx look s fuel env a <;> cases hp : wevalList (weval ctx look s fuel env) puts <;>
        simp only [ha, hp, reduceCtorEq] at h
      rename_i av ps
      obtain ⟨aa, ea, da⟩ := ih env env' a av ha hE
      obtain ⟨ps', ep, dp⟩ := wevalList_sound (ev' := evalSpec ctx.defs (fuel + B) env') (fun e v hv => ih env env' e v hv hE) puts ps hp
      cases av with
      | list l =>
        obtain ⟨l', rfl⟩ := WDen.list_inv da
        simp only at h
        cases hw : wputAll l ps with
        | none => simp [hw] at h
        | some l2 =>
          simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨l2', e2, d2⟩ := wputAll_sound ps ps' l l' l2 da dp hw
          refine ⟨.list l2', ?_, d2⟩
          simp only [evalSpec, ea, ep, e2, Option.map_some]
      | _ => simp at h
    | slice a lo hi =>
      simp only [weval] at h
      cases ha : weval ctx look s fuel env a <;> cases hlo : weval ctx look s fuel env lo <;>
        cases hhi : weval ctx look s fuel env hi <;> simp only [ha, hlo, hhi, reduceCtorEq] at h
      rename_i av lv hv
      obtain ⟨aa, ea, da⟩ := ih env env' a av ha hE
      obtain ⟨la, elo, dlo⟩ := ih env env' lo lv hlo hE
      obtain ⟨ha', ehi, dhi⟩ := ih env env' hi hv hhi hE
      cases av with
      | run r n =>
        cases lv with
        | int i =>
          cases hv with
          | int j =>
            cases dlo; cases dhi
            cases da with
            | run _ _ hb =>
              simp only at h
              split at h
              next hc =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨i0, ij, jn⟩ := hc
                have hb' : ∀ k, k < (j - i).toNat → (s0.mem (s0.reg r + i.toNat + k)).val < 256 := fun k hk => by
                  have := hb (i.toNat + k) (by omega)
                  rwa [← Nat.add_assoc] at this
                refine ⟨_, ?_, WDen.part r i.toNat (j - i).toNat hb'⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨i0, ij, by simpa using jn⟩, slice_run s0.mem (s0.reg r) n i.toNat (j - i).toNat (by omega)]
              next => simp at h
          | _ => simp at h
        | _ => cases hv <;> simp at h
      | part r off n =>
        cases lv with
        | int i =>
          cases hv with
          | int j =>
            cases dlo; cases dhi
            cases da with
            | part _ _ _ hb =>
              simp only at h
              split at h
              next hc =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨i0, ij, jn⟩ := hc
                have eo : ∀ k, s0.reg r + (off + i.toNat) + k = s0.reg r + off + i.toNat + k := fun k => by omega
                have hb' : ∀ k, k < (j - i).toNat → (s0.mem (s0.reg r + (off + i.toNat) + k)).val < 256 := fun k hk => by
                  have := hb (i.toNat + k) (by omega)
                  rw [eo]; rwa [← Nat.add_assoc] at this
                have key := WDen.part (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r (off + i.toNat) (j - i).toNat hb'
                simp only [eo] at key
                refine ⟨_, ?_, key⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨i0, ij, by simpa using jn⟩, slice_run s0.mem (s0.reg r + off) n i.toNat (j - i).toNat (by omega)]
              next => simp at h
          | _ => simp at h
        | _ => cases hv <;> simp at h
      | region r l =>
        cases lv with
        | int i =>
          cases hv with
          | int j =>
            cases dlo; cases dhi
            cases da with
            | region _ _ hl hb =>
              simp only at h
              split at h
              next hc =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨i0, ij, jn⟩ := hc
                have hj := plain_sound jn ρ H.facts
                rw [ev_sub, ev_var, ev_const, hl] at hj
                have hb' : ∀ k, k < (j - i).toNat → (s0.mem (s0.reg r + i.toNat + k)).val < 256 := fun k hk => by
                  have := hb (i.toNat + k) (by omega)
                  rwa [← Nat.add_assoc] at this
                refine ⟨_, ?_, WDen.part r i.toNat (j - i).toNat hb'⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨i0, ij, by simp only [List.length_map, List.length_range]; omega⟩,
                  slice_run s0.mem (s0.reg r) (s0.reg l) i.toNat (j - i).toNat (by omega)]
              next => simp at h
          | num jr =>
            cases dlo; cases dhi
            cases da with
            | region _ _ hl hb =>
              simp only at h
              split at h
              next hc =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨i0, ij, jn⟩ := hc
                have hij := plain_sound ij ρ H.facts
                rw [ev_sub, ev_const] at hij
                have hj := plain_sound jn ρ H.facts
                rw [ev_sub, ev_var, hl] at hj
                have key := WDen.span (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r (Lin.const i) (Lin.sub jr (Lin.const i))
                  (by rw [ev_const]; exact i0) (by rw [ev_sub, ev_const]; omega)
                rw [ev_sub, ev_const] at key
                refine ⟨_, ?_, key⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨i0, by omega, by simp only [List.length_map, List.length_range]; omega⟩,
                  slice_run s0.mem (s0.reg r) (s0.reg l) i.toNat (ev ρ jr - i).toNat (by omega)]
              next => simp at h
          | _ => simp at h
        | num ir =>
          cases hv with
          | num jr =>
            cases dlo; cases dhi
            cases da with
            | region _ _ hl hb =>
              simp only at h
              split at h
              next hc =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨i0, ij, jn⟩ := hc
                have hi0 := plain_sound i0 ρ H.facts
                have hij := plain_sound ij ρ H.facts; rw [ev_sub] at hij
                have hjn := plain_sound jn ρ H.facts; rw [ev_sub, ev_var, hl] at hjn
                have key := WDen.span (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r ir (Lin.sub jr ir)
                  hi0 (by rw [ev_sub]; omega)
                rw [ev_sub] at key
                refine ⟨_, ?_, key⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨hi0, by omega, by simp only [List.length_map, List.length_range]; omega⟩,
                  slice_run s0.mem (s0.reg r) (s0.reg l) (ev ρ ir).toNat (ev ρ jr - ev ρ ir).toNat (by omega)]
              next => simp at h
          | _ => simp at h
        | _ => cases hv <;> simp at h
      | span r off slen =>
        cases lv with
        | int i =>
          cases hv with
          | int j =>
            cases dlo; cases dhi
            cases da with
            | span _ _ _ hoff hslen =>
              simp only at h
              split at h
              next hc =>
                obtain ⟨i0, ij, jn⟩ := hc
                have hj := plain_sound jn ρ H.facts; rw [ev_sub, ev_const] at hj
                cases hco : Lin.isConst off with
                | some c =>
                  simp only [hco] at h
                  have ec := ev_isConst (ρ := ρ) hco
                  split at h
                  next hc0 =>
                    simp only [Option.some.injEq] at h; subst h
                    have eo : ∀ k, s0.reg r + (c.toNat + i.toNat) + k = s0.reg r + (ev ρ off).toNat + i.toNat + k := fun k => by omega
                    have key := WDen.part (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r (c.toNat + i.toNat) (j - i).toNat (fun k _ => (s0.mem _).isLt)
                    simp only [eo] at key
                    refine ⟨_, ?_, key⟩
                    simp only [evalSpec, ea, elo, ehi]
                    rw [if_pos ⟨i0, ij, by simp only [List.length_map, List.length_range]; omega⟩,
                      slice_run s0.mem (s0.reg r + (ev ρ off).toNat) (ev ρ slen).toNat i.toNat (j - i).toNat (by omega)]
                  next =>
                    simp only [Option.some.injEq] at h; subst h
                    have key := WDen.span (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r (Lin.add off (Lin.const i)) (Lin.const (j - i))
                      (by rw [ev_add, ev_const]; omega) (by rw [ev_const]; omega)
                    have eo : ∀ k, s0.reg r + (ev ρ (Lin.add off (Lin.const i))).toNat + k = s0.reg r + (ev ρ off).toNat + i.toNat + k := fun k => by rw [ev_add, ev_const]; omega
                    rw [ev_const] at key
                    simp only [eo] at key
                    refine ⟨_, ?_, key⟩
                    simp only [evalSpec, ea, elo, ehi]
                    rw [if_pos ⟨i0, ij, by simp only [List.length_map, List.length_range]; omega⟩,
                      slice_run s0.mem (s0.reg r + (ev ρ off).toNat) (ev ρ slen).toNat i.toNat (j - i).toNat (by omega)]
                | none =>
                  simp only [hco, Option.some.injEq] at h; subst h
                  have key := WDen.span (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r (Lin.add off (Lin.const i)) (Lin.const (j - i))
                    (by rw [ev_add, ev_const]; omega) (by rw [ev_const]; omega)
                  have eo : ∀ k, s0.reg r + (ev ρ (Lin.add off (Lin.const i))).toNat + k = s0.reg r + (ev ρ off).toNat + i.toNat + k := fun k => by rw [ev_add, ev_const]; omega
                  rw [ev_const] at key
                  simp only [eo] at key
                  refine ⟨_, ?_, key⟩
                  simp only [evalSpec, ea, elo, ehi]
                  rw [if_pos ⟨i0, ij, by simp only [List.length_map, List.length_range]; omega⟩,
                    slice_run s0.mem (s0.reg r + (ev ρ off).toNat) (ev ρ slen).toNat i.toNat (j - i).toNat (by omega)]
              next => simp at h
          | _ => simp at h
        | num ir =>
          cases hv with
          | num jr =>
            cases dlo; cases dhi
            cases da with
            | span _ _ _ hoff hslen =>
              simp only at h
              split at h
              next hc =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨i0, ij, jn⟩ := hc
                have hi0 := plain_sound i0 ρ H.facts
                have hij := plain_sound ij ρ H.facts; rw [ev_sub] at hij
                have hjn := plain_sound jn ρ H.facts; rw [ev_sub] at hjn
                have key := WDen.span (ctx := ctx) (ρ := ρ) (T := s.terms) (s0 := s0) r (Lin.add off ir) (Lin.sub jr ir)
                  (by rw [ev_add]; omega) (by rw [ev_sub]; omega)
                have eo : ∀ k, s0.reg r + (ev ρ (Lin.add off ir)).toNat + k = s0.reg r + (ev ρ off).toNat + (ev ρ ir).toNat + k := fun k => by rw [ev_add]; omega
                rw [ev_sub] at key
                simp only [eo] at key
                refine ⟨_, ?_, key⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨hi0, by omega, by simp only [List.length_map, List.length_range]; omega⟩,
                  slice_run s0.mem (s0.reg r + (ev ρ off).toNat) (ev ρ slen).toNat (ev ρ ir).toNat (ev ρ jr - ev ρ ir).toNat (by omega)]
              next => simp at h
          | _ => simp at h
        | _ => cases hv <;> simp at h
      | wbytes ids =>
        cases lv with
        | int i =>
          cases hv with
          | int j =>
            cases dlo; cases dhi
            cases da
            simp only at h
            split at h
            next hc =>
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨i0, ij, im4, jm4, jle⟩ := hc
              have ei : i.toNat = 4 * (i.toNat / 4) := by omega
              have ed : (j - i).toNat = 4 * ((j - i).toNat / 4) := by omega
              refine ⟨_, ?_, WDen.wbytes ((ids.drop (i.toNat / 4)).take ((j - i).toNat / 4))⟩
              simp only [evalSpec, ea, elo, ehi]
              rw [if_pos ⟨i0, ij, by rw [wordBytes_length, List.length_map]; omega⟩]
              simp only [Option.some.injEq, Val.list.injEq]
              rw [List.map_take, List.map_drop, ← wordBytes_take, ← wordBytes_drop, ← ei, ← ed]
            next => simp at h
          | _ => simp at h
        | _ => cases hv <;> simp at h
      | list l =>
        cases lv with
        | int i =>
          cases hv with
          | int j =>
            cases dlo; cases dhi
            simp only at h
            split at h
            next hc =>
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨i0, ij, jle⟩ := hc
              cases da with
              | nil =>
                have h0 : i.toNat = 0 ∧ (j - i).toNat = 0 := by simp at jle; omega
                refine ⟨.list [], ?_, by simpa using WDen.nil⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨i0, ij, by simp at jle; omega⟩]
                simp [h0.1, h0.2]
              | cons d1 drest =>
                rename_i w1 a1 wr ar
                have dlist : WDen ctx s0 ρ s.terms (.list (w1 :: wr)) (.list (a1 :: ar)) := WDen.cons d1 drest
                have hlen := WDen.length dlist
                have hdrop : ∀ (n : Nat) (ws : List WVal) (as : List Val),
                    WDen ctx s0 ρ s.terms (.list ws) (.list as) → WDen ctx s0 ρ s.terms (.list (ws.drop n)) (.list (as.drop n)) := by
                  intro n; induction n with
                  | zero => intro ws as d; simpa using d
                  | succ n ihn =>
                    intro ws as d
                    cases d with
                    | nil => exact WDen.nil
                    | cons _ dr => simpa using ihn _ _ dr
                have htake : ∀ (n : Nat) (ws : List WVal) (as : List Val),
                    WDen ctx s0 ρ s.terms (.list ws) (.list as) → WDen ctx s0 ρ s.terms (.list (ws.take n)) (.list (as.take n)) := by
                  intro n; induction n with
                  | zero => intro ws as _; exact WDen.nil
                  | succ n ihn =>
                    intro ws as d
                    cases d with
                    | nil => exact WDen.nil
                    | cons d1' dr => exact WDen.cons d1' (ihn _ _ dr)
                refine ⟨.list (((a1 :: ar).drop i.toNat).take (j - i).toNat), ?_, htake _ _ _ (hdrop _ _ _ dlist)⟩
                simp only [evalSpec, ea, elo, ehi]
                rw [if_pos ⟨i0, ij, by rw [← hlen]; omega⟩]
            next => simp at h
          | _ => simp at h
        | _ => cases hv <;> simp at h
      | _ => cases lv <;> cases hv <;> simp at h
    | _ => simp [weval] at h

end

/-! ## The names of the contract, and the `ensures` -/

theorem inoutsIn_tail {y : String × Nat × Nat} (a : String × Kind) (r : Nat) {args : List (String × Kind)} {regs : List Nat}
    (m : y ∈ inoutsIn args regs) : y ∈ inoutsIn (a :: args) (r :: regs) := by
  obtain ⟨n, k⟩ := a
  cases k <;> simp [inoutsIn, m]

theorem regionsIn_tail (c : Contract) {y : Nat × RegionLen} (a : String × Kind) (r : Nat) {args : List (String × Kind)} {regs : List Nat}
    (m : y ∈ regionsIn c args regs) : y ∈ regionsIn c (a :: args) (r :: regs) := by
  obtain ⟨n, k⟩ := a
  cases k with
  | bytes len =>
    simp only [regionsIn]
    cases c.regOf len with
    | none => exact m
    | some l => exact List.mem_cons_of_mem _ m
  | bytesConst _ | fixed _ => exact List.mem_cons_of_mem _ m
  | number | out _ | inout _ => simpa [regionsIn] using m

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
variable {look : Tab} [Looks look s.terms]

local notation "𝔻" => den (inpOf ctx s0) ρ s.terms

/-- What a name stands for is the same where words are spoken of. -/
theorem SVal.onWords_sound (H : Holds ctx s0 ρ s st) {T : List Node} (v : SVal) : WDen ctx s0 ρ T (v.onWords ctx.contract) (semv ctx s0 ρ v) := by
  cases v with
  | lin r => exact .num r
  | region k =>
    simp only [SVal.onWords, semv]
    cases h : ctx.contract.regions[k]? with
    | none => exact .other _
    | some bl =>
      obtain ⟨r, l⟩ := bl
      simp only [runBytes, Val.bytes, List.map_map]
      cases l with
      | const n => exact .run r n fun _ _ => (s0.mem _).isLt
      | reg l => exact .region r l (H.entry l ((regions_lt (List.mem_of_getElem? h)).2 l rfl)) fun _ _ => (s0.mem _).isLt
  | inRun w =>
    simp only [SVal.onWords, semv]
    cases h : ctx.contract.outs[w]? with
    | none => exact .other _
    | some o => simp only [Val.bytes, List.map_map]; exact .run _ _ fun _ _ => (s0.mem _).isLt
  | _ => exact .other _

/-- The names, where words are spoken of, stand for what they stand for. -/
theorem namesOnWords_sound (H : Holds ctx s0 ρ s st) {T : List Node} : ∀ env : List (String × SVal), EnvDen ctx s0 ρ T (namesOnWords ctx.contract env) (semEnv ctx s0 ρ env)
  | [] => trivial
  | (_, v) :: env => ⟨rfl, v.onWords_sound H, namesOnWords_sound H env⟩

/-- The contract's names on words stand for its names in the account. -/
theorem wenv_sound (H : Holds ctx s0 ρ s st) {T : List Node} : EnvDen ctx s0 ρ T (wenv ctx.contract) (ctx.contract.env s0) :=
  semEnv_symEnv ctx s0 ρ H.entry ▸ namesOnWords_sound H _

/-- The words the specification gives are the words known to stand from the place `o` on: the bytes there are those of the words, four a word, the lowest first. -/
theorem written_words {p : Program} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {a : Area} :
    ∀ (l : List WVal) (ws : List Val) (o : Int), wordsWritten s a o l = true →
      WDen ctx s0 ρ s.terms (.list l) (.list ws) →
      ∃ bs : List Nat, ofIntsLE 4 ws = some (bs.map fun (b : Nat) => Val.int b) ∧ bs.length = 4 * l.length ∧
        ∀ k, k < bs.length → bs[k]? = some (st.mem (a.addr ctx s0 (o + k))).val
  | [], ws, o, _, hd => by
    cases hd
    exact ⟨[], by simp [ofIntsLE], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | v :: rest, ws, o, hww, hd => by
    cases hd with
    | cons hv hrest =>
      simp only [wordsWritten, Bool.and_eq_true] at hww
      obtain ⟨h1, h2⟩ := hww
      cases h1' : (toWordExact s v).bind (wordId s.tab) with
      | none => simp [h1'] at h1
      | some i =>
        simp only [h1'] at h1
        obtain ⟨xs, hxs, hi⟩ := Option.bind_eq_some_iff.mp h1'
        have ha := toWordExact_den H wf hv hxs
        obtain ⟨_, ins, g⟩ := wordAt_sound E H wf (beq_iff_eq.mp h1)
        have i0 := ins 0 (by omega); rw [Int.ofNat_zero, Int.add_zero] at i0
        have g2 : ∀ b : Nat, b < 4 → (st.mem (a.addr ctx s0 (o + b))).val = 𝔻 i / 256 ^ b % 256 := fun b hb => by
          rw [← g, E.addr_add i0]; exact (load_byteAt_gen 4 _ b st.mem hb).symm
        obtain ⟨bs, eo, len, hm⟩ := written_words E H wf rest _ (o + 4) h2 hrest
        have dw := wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hi
        refine ⟨[𝔻 i % 256, 𝔻 i / 256 % 256, 𝔻 i / 65536 % 256, 𝔻 i / 16777216 % 256] ++ bs, ?_, ?_, ?_⟩
        · have lt := Holds.den_lt (ctx := ctx) (s0 := s0) (ρ := ρ) wf i
          rw [ha, ← dw]
          simp only [ofIntsLE, Int.natCast_nonneg, Int.toNat_natCast, show 256 ^ 4 = W32 by decide, lt, and_self, ↓reduceIte, eo, Option.map_some, bytesLE, List.cons_append, List.nil_append, List.map_append, List.map_cons, List.map_nil]
          simp only [Option.some.injEq, List.cons.injEq, Val.int.injEq, and_true, Nat.div_div_eq_div_mul]
        · simp only [List.length_append, List.length_cons, List.length_nil, len]; omega
        · intro k hk
          match k, hk with
          | 0, _ => rw [g2 0 (by omega)]; simp
          | 1, _ => rw [g2 1 (by omega)]; simp
          | 2, _ => rw [g2 2 (by omega)]; simp
          | 3, _ => rw [g2 3 (by omega)]; simp
          | k + 4, hk =>
            have := hm k (by simp at hk; omega)
            simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
            rw [this]; congr 4; omega

/-- What the verifier has shown so: the bytes there are those of the words that `x` gives, the names standing for what `env'` says. -/
theorem wordsShown_sound {p : Program} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {env : List (String × WVal)} {env' : List (String × Val)}
    (names : EnvDen ctx s0 ρ s.terms env env') {a : Area} {o : Int} {n : Nat} {x : SExpr} {items : Items} {r : Unit × Items} (h : wordsShown ctx env s a o n x items = .ok r) :
    ∃ bs : List Nat, Value ctx.defs env' (.call "bytes_of" (.cons x .nil)) (.bytes bs) ∧ bs.length = n ∧
      ∀ k, k < bs.length → bs[k]? = some (st.mem (a.addr ctx s0 (o + k))).val := by
  unfold wordsShown at h
  cases hwv : weval ctx s.tab s WFUEL env x with
  | none => simp only [hwv] at h; exact (refuse_ok h).elim
  | some v => cases v with
    | list l =>
      simp only [hwv] at h
      split at h
      next hc =>
        obtain ⟨B, hB⟩ := held_bound H
        obtain ⟨_, ea, da⟩ := weval_sound H wf hB WFUEL _ _ x _ hwv names
        obtain ⟨ws, rfl⟩ := WDen.list_inv da
        obtain ⟨bs, eo, blen, hm⟩ := written_words E H wf l ws o hc.2 da
        refine ⟨bs, ⟨WFUEL + B + 1, ?_⟩, by have := hc.1; omega, hm⟩
        simp only [evalSpec, evalList, ea]
        simp [own, builtin, eo, Val.bytes]
      next => exact (refuse_ok h).elim
    | _ => simp only [hwv] at h; exact (refuse_ok h).elim

theorem SExpr.bytesOf?_eq {e x : SExpr} (h : e.bytesOf? = some x) : e = .call "bytes_of" (.cons x .nil) := by
  unfold SExpr.bytesOf? at h
  split at h
  · split at h
    · next hf => cases h; rw [beq_iff_eq.mp hf]
    · cases h
  · cases h

/-- An `ensures` of a whole run of words that the verifier has passed holds: the run's bytes at the return
are the bytes of the words the specification gives of the names at entry. -/
theorem symEnsureW_sound {p : Program} (E : Setting ctx p s0)
    {e : EnsureW} {items : Items} {r : Unit × Items} {st' : State}
    (h : symEnsureW ctx s e items = .ok r) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hmem : st'.mem = st.mem) :
    e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureW at h
  cases hx : e.value.bytesOf? with
  | none => simp only [hx] at h; exact (refuse_ok h).elim
  | some x =>
    cases hfo : findOutNamed e.run ctx.contract.outs 0 with
    | none => simp only [hx, hfo] at h; exact (refuse_ok h).elim
    | some wn =>
      obtain ⟨w, n⟩ := wn
      simp only [hx, hfo] at h
      split at h
      next hin =>
        obtain ⟨rr, _, hw⟩ := findOutNamed_spec hfo
        have hw' : ctx.contract.outs[w]? = some (e.run, rr, n) := by simpa using hw
        obtain ⟨bs, val, blen, hm⟩ := wordsShown_sound E H wf (wenv_sound H) h
        refine ⟨rr, n, bs, List.mem_of_getElem? hw', by rw [SExpr.bytesOf?_eq hx]; exact val, blen, hin, fun k hk => ?_⟩
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp (hm k hk)
        rw [hmem, e, Area.addr, Area.base, hw']; congr 2; dsimp only; omega
      next => exact (refuse_ok h).elim

theorem WDen.word_inv {T : List Node} {w : WordSum} {a : Val} (h : WDen ctx s0 ρ T (.word w) a) :
    a = .int (w.val (den (inpOf ctx s0) ρ T) ρ : Nat) := by cases h; rfl

/-- The number a word is: the register holds it, and it is what the contract says is returned. -/
theorem returnsWord_sound {p : Program} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {e : SExpr}
    (h : returnsWord ctx s e = true) : Value ctx.defs (ctx.contract.env s0) e (.int (st.reg ctx.contract.retReg)) := by
  unfold returnsWord at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, h⟩ := h
  split at h
  next xs hwv =>
    split at h
    next id hid =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hlt, heq⟩ := h
      have hlt' : id < s.terms.length := by simpa [Sym.terms, Tab.list] using hlt
      obtain ⟨B, hB⟩ := held_bound H
      obtain ⟨a, ea, da⟩ := weval_sound H wf hB WFUEL _ _ e _ hwv (wenv_sound H)
      obtain rfl := WDen.word_inv da
      have dw := wordId_den (ctx := ctx) (s0 := s0) (ρ := ρ) wf hid
      have lt0 := (retReg_spec ctx.contract).1
      obtain ⟨r0, r1⟩ := isWord32Row_sound H hw
      have S := wAtomK_step_of (t := s.tab) H wf (Ext.refl _) wf.words.ok (wf.reg _ lt0)
      have hd := S.den
      rw [heq, den_ext wf.words.table S.ext hlt', word_toNat r0 r1] at hd
      have hreg := H.reg ctx.contract.retReg lt0
      have hv : st.reg ctx.contract.retReg = 𝔻 id := by rw [hd]; omega
      rw [← dw] at ea
      rw [hv]
      exact ⟨WFUEL + B, ea⟩
    next => cases h
  next => cases h

private theorem wden_word_list (wf : WF ctx s) (ids : List Nat) :
    WDen ctx s0 ρ s.terms (.list (ids.map fun i => WVal.word (.one i)))
      (.list (ids.map fun i => Val.int (den (inpOf ctx s0) ρ s.terms i : Nat))) := by
  induction ids with
  | nil => exact WDen.nil
  | cons i more ih =>
    simp only [List.map_cons]
    exact WDen.cons (WDen.one wf i) ih

/-- Turning a byte value into term IDs preserves the original bytes.
In particular, all the selected input words must have actual terms. -/
private theorem promisedWords_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {v : WVal} {val : Val} {ids : List Nat} (hv : WDen ctx s0 ρ s.terms v val)
    (h : promisedWords ctx s v = some ids) : val = .list (wordBytes (ids.map 𝔻)) := by
  unfold promisedWords at h
  split at h
  · injection h with h; subst h; cases hv; rfl
  · simp at h
    obtain ⟨_, h⟩ := h
    split at h
    next ws hw =>
      obtain ⟨out, read, hd⟩ := wown_sound H wf hw (WDen.cons hv WDen.nil)
      obtain ⟨words, rfl⟩ := hd.list_inv
      have eq := wordIds_den H wf hd h
      cases val <;> simp [builtin] at read
      rename_i bs
      have same : toWords bs = some ((ids.map 𝔻).map fun w : Nat => Val.int w) := by
        simpa [eq, List.map_map, Function.comp_def] using read
      exact congrArg Val.list (toWords_eq_some_inv same (fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact Holds.den_lt wf i))
    next => cases h

/-- An `ensures RUN[a .. b] = EXPR` that `symEnsureBytesW` passed holds of the return state `st'`. -/
theorem symEnsureBytesW_sound {p : Program} (E : Setting ctx p s0)
    {e : Ensure} {st' : State}
    (h : symEnsureBytesW ctx s e = true) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hmem : st'.mem = st.mem) :
    e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureBytesW at h
  split at h
  · contradiction
  · next hguard =>
    have hres : ctx.contract.result = none := by
      cases hr : ctx.contract.result with
      | none => rfl
      | some _ => simp [hr] at hguard
    have henv_eq : ctx.contract.envAfter s0 st' = ctx.contract.env s0 := by
      simp only [Contract.envAfter, hres]
    cases hfo : findOutNamed e.run ctx.contract.outs 0 with
    | none => simp only [hfo] at h; contradiction
    | some wn =>
      obtain ⟨w, n⟩ := wn
      cases hlo : e.lo with
      | num a =>
        cases hhi : e.hi with
        | num b =>
          simp only [hfo, hlo, hhi] at h
          split at h
          · next hrange =>
            obtain ⟨ha0, ha4, hab, hba4, hbn⟩ := hrange
            cases hwv : weval ctx s.tab s WFUEL (wenv ctx.contract) e.value with
            | none => simp only [hwv] at h; contradiction
            | some v =>
              cases hp : promisedWords ctx s v with
              | none => simp [hwv, hp] at h
              | some ids =>
                simp only [hwv, Option.bind_some, hp, Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨hlen, hww⟩ := h
                obtain ⟨rr, _, hw⟩ := findOutNamed_spec hfo
                have hw' : ctx.contract.outs[w]? = some (e.run, rr, n) := by simpa using hw
                obtain ⟨B, hB⟩ := held_bound H
                obtain ⟨val, eval_v, dval⟩ := weval_sound H wf hB WFUEL _ _ e.value _ hwv (wenv_sound H)
                have eq := promisedWords_sound H wf dval hp
                have hdw := wden_word_list (ctx := ctx) (s0 := s0) (ρ := ρ) (s := s) wf ids
                obtain ⟨bs, eo, blen, hm⟩ := written_words E H wf (ids.map fun i => WVal.word (.one i))
                  (ids.map fun i => Val.int (den (inpOf ctx s0) ρ s.terms i : Nat)) a hww hdw
                rw [bytesOfIds (ctx := ctx) (s0 := s0) (ρ := ρ) wf ids] at eo
                injection eo with hwb
                refine ⟨rr, n, a, b, bs, List.mem_of_getElem? hw', ⟨1, by simp [hlo, evalSpec]; omega⟩,
                  ⟨1, by simp [hhi, evalSpec]; omega⟩, ⟨WFUEL + B, ?_⟩, ha0, ?_, hbn, ?_⟩
                · rw [henv_eq, eval_v, eq, hwb]; rfl
                · simp only [List.length_map] at blen; omega
                · intro k hk
                  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp (hm k hk)
                  rw [hmem, e, Area.addr, Area.base, hw']; congr 2; dsimp only; omega
          · contradiction
        | _ => simp only [hfo, hlo, hhi] at h; contradiction
      | _ => simp only [hfo, hlo] at h; contradiction

/-! ## An `ensures` as a whole -/

/-- To put the words of a run into the table changes nothing of what is known. -/
theorem Sym.touchNamed_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (run : String) : ∃ ρ', Carried ctx s0 ρ s ρ' (s.touchNamed ctx run) st := by
  unfold Sym.touchNamed
  split
  · next w _ _ => obtain ⟨ρ', c, _⟩ := Sym.touch_sound H wf w; exact ⟨ρ', c⟩
  · exact ⟨ρ, Carried.here H wf⟩

/-- **An `ensures` that the verifier has passed** holds of the state at the return (`st'`, whose memory is that of the state `st` the verifier is at). -/
theorem symEnsure_sound {p : Program} (E : Setting ctx p s0) {env : List (String × SVal)} {s' : Sym} {e : Ensure} {items rest : Items} {st' : State}
    (h : symEnsure ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsure at h
  obtain ⟨⟨res, s1⟩, r1, h1, h⟩ := V.bind_ok h
  have start : ∃ ρ1, Carried ctx s0 ρ s ρ1 s1 st ∧ EnsureLeft ctx s0 ρ1 s1.nvars st st' e res := by
    unfold ensureOne at h1
    obtain ⟨ρt, ct⟩ : ∃ ρt, Carried ctx s0 ρ s ρt (if isByteEnsureValue ctx DEEP e.value then s else s.touchNamed ctx e.run) st := by
      split
      · exact ⟨ρ, Carried.here H wf⟩
      · exact Sym.touchNamed_sound H wf e.run
    generalize (if isByteEnsureValue ctx DEEP e.value then s else s.touchNamed ctx e.run) = t at h1 ct
    vsplit at h1
    · next hc =>
      have := V.pure_ok h1; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      exact ⟨ρt, ct, symEnsureBytesW_sound E (Bool.and_eq_true .. ▸ hc).2 ct.holds ct.wf hmem⟩
    · obtain ⟨ρ1, c1, left⟩ := ensureStart_sound E h1 ct.holds ct.wf (hb.mono ct.mono) (hv.agree hb ct.agree)
        (fun ρ' a => henv ρ' (Agree.trans ct.mono ct.agree a)) hmem
      exact ⟨ρ1, ct.then c1, left⟩
  obtain ⟨ρ1, c1, left⟩ := start
  cases res with
  | none =>
    dsimp only at h
    have := V.pure_ok h; injection this with h2 _; subst h2
    exact ⟨ρ1, c1, left⟩
  | some mo =>
    obtain ⟨m, owed⟩ := mo
    dsimp only at h
    obtain ⟨ok, hw, hl⟩ := left
    obtain ⟨ρ2, c2, g⟩ := showsIn_sound E _ h c1.holds c1.wf ok hw
    exact ⟨ρ2, c1.then c2, hl fun o mo => Owed.wf_back ok.bounded c2.agree (hw o mo) (g o mo)⟩

end

end Ode
