import SoundSpec
/-!
# Soundness of loads and stores

A piece says of single bytes what they are; a load gives one number for several. A store is `Holds.write`, once for each piece
written.
-/
namespace Ode
open Arithmetic

variable {ctx : Ctx} {s0 : State}

/-! ## A value that becomes held: held, or its definition opened, as the proof says -/

theorem heldNew_got {p : Program} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (wf : WF ctx s) {c : SCall} (hc : c.bounded s.nvars) (hv : c.valid ctx s0 ρ) {hi : Option Nat} {n : Nat}
    (val : CallValue ctx s0 ρ c (.int n)) (lt : ∀ b, hi = some b → n < b) {heldAs : Option Row}
    (hAs : ∀ r, heldAs = some r → bounded s.nvars r ∧ ev ρ r = n) {r : Row × Sym} {items rest : Items}
    (h : heldNew ctx hi heldAs s c items = .ok (r, rest)) : Got ctx s0 ρ s st n r := by
  obtain ⟨x, s'⟩ := r
  obtain ⟨ρ1, c1, cv, b⟩ := heldForWith_sound (opener_sound E DEEP) H wf hc hv ⟨fun _ => ⟨n, val⟩, fun b hb => ⟨n, lt b hb, val⟩⟩
    (fun r hr => ⟨(hAs r hr).1, by rw [(hAs r hr).2]; exact val⟩) (heldNew_ok h)
  exact ⟨ρ1, c1, b, by have := CallValue.unique cv ((CallValue_agree hc c1.agree _).mp val); injection this⟩

theorem holdBytes_shape {f : String} {args : List (Option SVal)} :
    ∀ (n : Nat) {idx : Row} {s s' : Sym} {r : Row} {items rest : Items},
      holdBytes ctx f args idx s n items = .ok ((r, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, h => by
    unfold holdBytes at h
    cases V.pure_ok h; rfl
  | n + 1, _, _, _, _, _, _, h => by
    unfold holdBytes at h
    obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h
    dsimp only at h
    obtain ⟨⟨_, s2⟩, _, h2, h⟩ := V.bind_ok h
    dsimp only at h
    cases V.pure_ok h
    exact (holdBytes_shape n h2).trans (heldNew_shape h1)

theorem readValue_shape {s s' : Sym} {v : SVal} {k r : Row} {size : Nat} {items rest : Items}
    (h : readValue ctx s v k size items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold readValue at h
  vsplit at h
  · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    dsimp only at h
    vsplit at h
    · have := holdBytes_shape _ h; exact this
    · vsplit at h
      · have := heldNew_shape h; exact this
      · exact (refuse_ok h).elim
  · split at h
    · exact readFour_shape h
    · exact readMutBytes_shape size h

theorem holdBytes_sound {p : Program} (E : Setting ctx p s0) {len : Nat} {f : String} {args : List (Option SVal)} {mem : Nat → Byte}
    {st : State} : ∀ (n : Nat) {s : Sym} {idx : Row} {ρ : Nat → Int} {q a : Nat} {r : Row × Sym} {items rest : Items},
    holdBytes ctx f args idx s n items = .ok (r, rest) →
    Holds ctx s0 ρ s st → WF ctx s → (SVal.seq len f args 1).valid ctx s0 ρ → SVal.boundedArgs s.nvars args → bounded s.nvars idx → ev ρ idx = q → q + n ≤ len →
    (∀ bs, semv ctx s0 ρ (.seq len f args 1) = .bytes bs → ∀ j, j < n → ∀ c, bs[q + j]? = some c → (mem (a + j)).val = c) →
    Got ctx s0 ρ s st (load mem a n) r
  | 0, s, idx, ρ, q, a, r, items, rest, h, H, wf, _, _, _, _, _, _ => by
    unfold holdBytes at h
    have := V.pure_ok h; injection this with h1 _; subst h1
    exact ⟨ρ, Carried.here H wf, bounded_const _ _, by simp [load]⟩
  | n + 1, s, idx, ρ, q, a, r, items, rest, h, H, wf, hv, ha, hi, eq, le, so => by
    obtain ⟨b, lt, val, bytes⟩ := SVal.elem hv eq (by omega)
    have va : SVal.validArgs ctx s0 ρ args := by simp only [SVal.valid] at hv; exact hv.2.1
    unfold holdBytes at h
    obtain ⟨⟨r0, s1⟩, _, h1, h⟩ := V.bind_ok h
    dsimp only at h
    obtain ⟨ρ1, c1, b1, e1⟩ := heldNew_got E H wf (elemCall_bounded ha hi) (elemCall_valid va) val (hi := some 256)
      (fun x hx => by injection hx with hx; subst hx; exact lt) (fun _ h => by cases h) h1
    dsimp only at c1 b1 e1
    have sb : (SVal.seq len f args 1).bounded s.nvars := ha
    obtain ⟨⟨r1, s2⟩, _, h2, h⟩ := V.bind_ok h
    dsimp only at h
    have := V.pure_ok h; injection this with h3 _; subst h3
    obtain ⟨ρ2, c2, b2, e2⟩ := holdBytes_sound E n (idx := Lin.add idx (Lin.const 1)) (q := q + 1) (a := a + 1) h2 c1.holds c1.wf
      ((SVal.valid_agree sb c1.agree).mp hv) (SVal.boundedArgs_mono c1.mono ha) (bounded_add (bounded_mono c1.mono hi) (bounded_const _ _))
      (by rw [ev_add, ev_const, ← ev_agree hi c1.agree, eq]; rfl) (by omega)
      fun bs hs j hj c hc => by
        rw [← semv_agree sb c1.agree] at hs
        have := so bs hs (j + 1) (by omega) c (by rw [show q + (j + 1) = q + 1 + j by omega]; exact hc)
        rwa [show a + (j + 1) = a + 1 + j by omega] at this
    dsimp only at c2 b2 e2
    refine ⟨ρ2, c1.then c2, bounded_add (bounded_mono c2.mono b1) (bounded_scale _ b2), ?_⟩
    obtain ⟨bs, hs⟩ : ∃ bs, semv ctx s0 ρ (.seq len f args 1) = .bytes bs := ⟨_, by simp only [semv]; rfl⟩
    have m0 := so bs hs 0 (Nat.succ_pos _) _ (by have := bytes bs hs 0 (by decide); rwa [Nat.one_mul] at this)
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using lt)] at m0
    rw [ev_add, ev_scale, ← ev_agree b1 c2.agree, e1, e2]
    simp only [load]
    rw [m0]; omega

theorem readValue_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {v : SVal} {st : State} {size : Nat} {s : Sym} {k : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int} {a : Nat}
    (h : readValue ctx s v k size items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : v.bounded s.nvars) (hk : bounded s.nvars k) (hv : v.valid ctx s0 ρ)
    (so : ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ k + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) :
    Got ctx s0 ρ s st (load mem a size) r := by
  unfold readValue at h
  vsplit at h
  · next len f args eb =>
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, _, e2, h⟩ := V.bind_ok h
    have p1 := entail_sound e1 ρ H.facts
    have p2 := entail_sound e2 ρ H.facts
    rw [ev_sub, ev_const] at p2
    have c0 : Carried ctx s0 ρ s ρ { s with facts := k :: Lin.sub (Lin.const ((len * eb : Nat) - (size : Int))) k :: s.facts } st :=
      carried_addFacts (Carried.here H wf) (rows := [_, _])
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact p1
                       · rw [List.mem_singleton.mp m, holds_iff, ev_sub, ev_const]; exact p2)
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact hk
                       · rw [List.mem_singleton.mp m]; exact bounded_sub (bounded_const _ _) hk)
    dsimp only at h
    vsplit at h
    · next h1 =>
      subst h1
      exact c0.got (holdBytes_sound E size (q := (ev ρ k).toNat) h c0.holds c0.wf hv hb hk (by omega) (by omega)
        fun bs hs j hj c hc => so bs hs j hj _ (by omega) c hc)
    · vsplit at h
      · next hc =>
        obtain ⟨rfl, hr⟩ := hc
        have va : SVal.validArgs ctx s0 ρ args := by simp only [SVal.valid] at hv; exact hv.2.1
        have pos : 0 < eb := by simp only [SVal.valid] at hv; omega
        have split := ev_splitMod ρ k (eb : Int)
        rw [ev_isConst hr, Int.add_zero] at split
        have q0 : 0 ≤ ev ρ (Lin.splitMod k (eb : Int)).1 := by
          rw [split] at p1; exact Int.nonneg_of_mul_nonneg_right p1 (by omega)
        obtain ⟨q, eq⟩ : ∃ q : Nat, ev ρ (Lin.splitMod k (eb : Int)).1 = q := ⟨_, (Int.toNat_of_nonneg q0).symm⟩
        rw [eq, ← Int.natCast_mul] at split
        have lt : q < len := by
          have : eb * q + eb ≤ len * eb := by omega
          rw [← Nat.mul_succ, Nat.mul_comm len eb] at this
          exact Nat.le_of_mul_le_mul_left this pos
        obtain ⟨b, small, val, bytes⟩ := SVal.elem hv eq lt
        obtain ⟨bs, hs⟩ : ∃ bs, semv ctx s0 ρ (.seq len f args eb) = .bytes bs := ⟨_, by simp only [semv]; rfl⟩
        have : load mem a eb = b := by
          rw [load_bytes mem eb a b fun j hj => so bs hs j hj _ (by rw [split]; omega) _ (bytes bs hs j hj), Nat.mod_eq_of_lt small]
        rw [this]
        have bq : bounded s.nvars (Lin.splitMod k (eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hk)
        exact c0.got (heldNew_got E c0.holds c0.wf (elemCall_bounded hb bq) (elemCall_valid va) val (hi := some (256 ^ eb))
          (fun x hx => by injection hx with hx; subst hx; exact small) (fun _ h => by cases h) h)
      · exact (refuse_ok h).elim
  · split at h
    · next e => subst e; exact readFour_sound E h H wf hb hk hv so
    · exact readMutBytes_sound E size h H wf hb hk hv so

/-! ## A thing of a list -/

theorem splitMod_const {x : Row} {m k : Int} (pos : 0 < m) (h : Lin.isConst (Lin.splitMod x m).2 = some k) : 0 ≤ k ∧ k < m := by
  have e : k = x.constant % m := by
    unfold Lin.isConst at h
    split at h
    · injection h with h; exact h.symm
    · cases h
  rw [e]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ pos⟩

theorem readThing_shape {ctx : Ctx} {s s' : Sym} {l : Each} {q r : Row} {i size : Nat} {items rest : Items}
    (h : readThing ctx s l q i size items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
    unfold readThing at h
    dsimp only at h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h
    obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨w, s2⟩, _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with hp _
    have e : s2.shape = s1.shape := by
      unfold sizedV at h2
      obtain ⟨⟨_, s3⟩, _, h3, h2⟩ := V.bind_ok h2
      have := V.pure_ok h2; injection this with hq _; rw [show s2 = _ from congrArg Prod.snd hq]
      show s3.shape = s1.shape
      cases v with
      | tail c _ => exact heldFor_shape (opener_shape DEEP) h3
      | val v =>
        cases v with
        | lin v => have := V.pure_ok h3; injection this with hq _; rw [show s3 = _ from congrArg Prod.snd hq]
        | _ => simp only [numberVWith] at h3; exact (refuse_ok h3).elim
      | list _ | bit _ => simp only [numberVWith] at h3; exact (refuse_ok h3).elim
    rw [show s' = _ from congrArg Prod.snd hp]
    have g := seval_shape h1
    exact (partOf_shape ..).trans (e.trans g)

theorem readMade_shape {ctx : Ctx} {l : Each} : ∀ (fuel : Nat) {s s' : Sym} {k r : Row} {size : Nat} {items rest : Items},
    readMade ctx l fuel s k size items = .ok ((r, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, _, h => (refuse_ok h).elim
  | fuel + 1, s, s', k, r, size, items, rest, h => by
    unfold readMade at h
    dsimp only at h
    vsplit at h
    · exact (refuse_ok h).elim
    vsplit at h
    · exact readThing_shape h
    · obtain ⟨⟨_, _⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, _⟩, _, h2, h⟩ := V.bind_ok h
      cases V.pure_ok h
      exact (readMade_shape fuel h2).trans (readThing_shape h1)

/-- Bytes of one thing of a list that is made thing by thing: a part of what the definition says of it. -/
theorem readThing_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {l : Each} {st : State} {i size : Nat} {s : Sym} {q : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int} {a : Nat}
    (h : readThing ctx s l q i size items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hsz : i + size ≤ l.eb) (heb : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8)
    (hb : EnvB s.nvars l.env) (hv : EnvV ctx s0 ρ l.env) (bq : bounded s.nvars q)
    (thing : ∀ j : Nat, j < l.n → ev ρ q = j → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ ∀ m : Nat, m < size → (mem (a + m)).val = v / 256 ^ (i + m) % 256) :
    (∃ j : Nat, ev ρ q = j ∧ j < l.n) ∧ Got ctx s0 ρ s st (load mem a size) r := by
    obtain ⟨names, x, b, n, eb⟩ := l
    unfold readThing at h
    dsimp only at h heb hb hv thing hsz ⊢
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨w, s2⟩, _, h2, h⟩ := V.bind_ok h
    have p1 := entail_sound e1 ρ H.facts
    have p2 := entail_sound e2 ρ H.facts
    rw [ev_sub, ev_const] at p2
    obtain ⟨j, ej⟩ : ∃ j : Nat, ev ρ q = j := ⟨_, (Int.toNat_of_nonneg p1).symm⟩
    refine ⟨⟨j, ej, by omega⟩, ?_⟩
    obtain ⟨N, small, elem, bytes⟩ := thing j (by omega) ej
    have c0 : Carried ctx s0 ρ s ρ { s with facts := q :: Lin.sub (Lin.const ((n : Int) - 1)) q :: s.facts } st :=
      carried_addFacts (Carried.here H wf) (rows := [_, _])
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact p1
                       · rw [List.mem_singleton.mp m, holds_iff, ev_sub, ev_const]; exact p2)
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact bq
                       · rw [List.mem_singleton.mp m]; exact bounded_sub (bounded_const _ _) bq)
    have envb : EnvB s.nvars ((x, .lin q) :: names) := fun kv hkv => by
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact bq
      · exact hb kv hkv
    have envv : EnvV ctx s0 ρ ((x, .lin q) :: names) := fun kv hkv => by
      rcases List.mem_cons.mp hkv with rfl | hkv
      · trivial
      · exact hv kv hkv
    obtain ⟨ρ1, c1, sem, bd, vd⟩ := seval_sound_v E _ b h1 c0.holds c0.wf envb envv
    have env : semEnv ctx s0 ρ1 ((x, .lin q) :: names) = (x, .int (j : Int)) :: semEnv ctx s0 ρ names := by
      rw [← semEnv_agree envb c1.agree]
      show (x, semv ctx s0 ρ (.lin q)) :: semEnv ctx s0 ρ names = _
      simp only [semv, ej]
    rw [env] at sem
    have big : N < 256 ^ 8 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    -- the number that the definition says
    have got : Got ctx s0 ρ1 s1 st N (w, s2) := by
      unfold sizedV at h2
      obtain ⟨⟨u, s3⟩, _, h3, h2⟩ := V.bind_ok h2
      have num : ∃ ρ2, Carried ctx s0 ρ1 s1 ρ2 s3 st ∧ bounded s3.nvars u ∧ ev ρ2 u = N := by
        cases v with
        | tail c _ =>
          have cv : CallValue ctx s0 ρ1 c (.int N) := (sem.1 _).mp elem
          obtain ⟨ρ2, c2, cv2, b2⟩ := heldFor_sound (opener_sound E DEEP) c1.holds c1.wf bd vd ⟨fun _ => ⟨N, cv⟩, fun x hx => ⟨N, by injection hx with hx; subst hx; exact small, cv⟩⟩ h3
          exact ⟨ρ2, c2, b2, by have := CallValue.unique cv2 ((CallValue_agree bd c2.agree _).mp cv); injection this⟩
        | val v =>
          cases v with
          | lin v =>
            have := V.pure_ok h3; injection this with h3 _; injection h3 with hu hs; subst hu hs
            exact ⟨ρ1, Carried.here c1.holds c1.wf, bd, by have := Value.unique sem elem; simp only [semv] at this; injection this⟩
          | _ => simp only [numberVWith] at h3; exact (refuse_ok h3).elim
        | list _ | bit _ => simp only [numberVWith] at h3; exact (refuse_ok h3).elim
      obtain ⟨ρ2, c2, b2, e2⟩ := num
      have := V.pure_ok h2; injection this with h2 _; rw [h2]
      exact ⟨ρ2, c2.then (carried_addFacts (Carried.here c2.holds c2.wf) (rows := [_, _])
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · rw [holds_iff, e2]; omega
                       · rw [List.mem_singleton.mp m, holds_iff, ev_sub, ev_const, e2]; omega)
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact b2
                       · rw [List.mem_singleton.mp m]; exact bounded_sub (bounded_const _ _) b2)), b2, e2⟩
    obtain ⟨ρ2, c2, b2, e2⟩ := got
    have := V.pure_ok h; injection this with h3 _; subst h3
    have : load mem a size = N / 256 ^ i % 256 ^ size := load_bytes _ _ _ _ fun m hm => by rw [bytes m hm, Nat.pow_add, Nat.div_div_eq_div_mul]
    rw [this]
    exact (c0.then (c1.then c2)).got (partOf_sound c2.holds c2.wf b2 e2 big (by omega))

/-- Bytes of such a list, of one thing or of several: each byte is that of the thing it belongs to. -/
theorem readMade_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {l : Each} {st : State} (heb : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) :
    ∀ (fuel : Nat) {size : Nat} {s : Sym} {k : Row} {r : Row × Sym} {items rest : Items} {ρ : Nat → Int} {a : Nat},
    readMade ctx l fuel s k size items = .ok (r, rest) → Holds ctx s0 ρ s st → WF ctx s → 0 < size → EnvB s.nvars l.env → EnvV ctx s0 ρ l.env → bounded s.nvars k →
    (∀ j i m : Nat, j < l.n → i < l.eb → m < size → ev ρ k + m = (l.eb * j + i : Nat) → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ (mem (a + m)).val = v / 256 ^ i % 256) →
    Got ctx s0 ρ s st (load mem a size) r
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => (refuse_ok h).elim
  | fuel + 1, size, s, k, r, items, rest, ρ, a, h, H, wf, pos, hb, hv, hk, thing => by
    unfold readMade at h
    dsimp only at h
    vsplit at h
    · exact (refuse_ok h).elim
    next c hr =>
    have epos : 0 < l.eb := by omega
    have hc := splitMod_const (by omega) hr
    have split := ev_splitMod ρ k (l.eb : Int)
    rw [ev_isConst hr] at split
    have bq : bounded s.nvars (Lin.splitMod k (l.eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hk)
    generalize (Lin.splitMod k (l.eb : Int)).1 = q at split bq h
    obtain ⟨i, rfl⟩ : ∃ i : Nat, c = i := ⟨_, (Int.toNat_of_nonneg hc.1).symm⟩
    rw [Int.toNat_natCast] at h
    -- so many bytes of the first of them
    have first : ∀ {size' : Nat}, size' ≤ size → 0 < size' → i + size' ≤ l.eb → ∀ j : Nat, j < l.n → ev ρ q = j →
        ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ ∀ m : Nat, m < size' → (mem (a + m)).val = v / 256 ^ (i + m) % 256 := fun {size'} le pos' hs j hj ej => by
      have place : ∀ m : Nat, ev ρ k + m = (l.eb * j + (i + m) : Nat) := fun m => by rw [split, ej]; push_cast; omega
      obtain ⟨v, small, elem, _⟩ := thing j (i + 0) 0 hj (by omega) (by omega) (place 0)
      refine ⟨v, small, elem, fun m hm => ?_⟩
      obtain ⟨v', _, elem', hb'⟩ := thing j (i + m) m hj (by omega) (by omega) (place m)
      have := Value.unique elem elem'; injection this with this; rw [Int.ofNat.inj this]; exact hb'
    vsplit at h
    · next le => exact (readThing_sound E h H wf (by omega) heb hb hv bq (first (Nat.le_refl _) pos (by omega))).2
    · next gt =>
      obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨y, s2⟩, _, h2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h3 _; subst h3
      obtain ⟨_, ρ1, c1, bx, ex⟩ := readThing_sound E h1 H wf (by omega) heb hb hv bq (first (by omega) (by omega) (by omega))
      obtain ⟨ρ2, c2, by_, ey⟩ := readMade_sound E heb fuel (a := a + (l.eb - i)) h2 c1.holds c1.wf (by omega) (hb.mono c1.mono) (hv.agree hb c1.agree)
        (bounded_add (bounded_mono c1.mono hk) (bounded_const _ _)) fun j i' m hj hi' hm e => by
          rw [ev_add, ev_const, ← ev_agree hk c1.agree] at e
          obtain ⟨v, small, elem, hb'⟩ := thing j i' (l.eb - i + m) hj hi' (by omega) (by rw [← e]; push_cast; omega)
          exact ⟨v, small, by unfold Each.elem at elem ⊢; rw [← semEnv_agree hb c1.agree]; exact elem, by rw [Nat.add_assoc]; exact hb'⟩
      refine ⟨ρ2, c1.then c2, bounded_add (bounded_mono c2.mono bx) (bounded_scale _ by_), ?_⟩
      dsimp only at ex ey ⊢
      have whole := load_add mem (l.eb - i) a (size - (l.eb - i))
      rw [show l.eb - i + (size - (l.eb - i)) = size by omega] at whole
      rw [ev_add, ev_scale, ← ev_agree bx c2.agree, ex, ey, whole, Int.natCast_add, Int.natCast_mul]

/-! ## What a piece gives -/

theorem Piece.number_shape {ctx : Ctx} {s s' : Sym} {p : Piece} {o r : Row} {size : Nat} {items rest : Items}
    (h : p.number ctx s o size items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold Piece.number at h
  dsimp only at h
  vsplit at h
  · have := V.pure_ok h; injection this with hp _; rw [show s' = _ from congrArg Prod.snd hp]; exact partOf_shape ..
  · vsplit at h
    · exact readValue_shape h
    · exact readMade_shape _ h
    · vsplit at h
      · exact readValue_shape h
      · next heq =>
        have := V.pure_ok h; injection this with hp _; subst hp
        revert heq
        split
        · intro heq
          obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some heq
          split at hy
          · exact partOfWords_shape hy
          · cases hy
        · intro heq; cases heq
      · exact readValue_shape h
      · exact (refuse_ok h).elim

theorem Piece.read_shape {ctx : Ctx} {s s' : Sym} {p : Piece} {o r : Row} {size : Nat} {items rest : Items}
    (h : p.read ctx s o size items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold Piece.read at h
  obtain ⟨⟨r1, s1⟩, _, h1, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
  show s1.shape = s.shape
  exact Piece.number_shape h1

theorem loadIn_shape {ctx : Ctx} {a : Area} : ∀ (fuel : Nat) {s s' : Sym} {o r : Row} {size : Nat} {items rest : Items},
    loadIn ctx a fuel s o size items = .ok ((r, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, _, h => (refuse_ok h).elim
  | fuel + 1, s, s', o, r, size, items, rest, h => by
    unfold loadIn at h
    dsimp only at h
    vsplit at h
    · vsplit at h
      · exact Piece.read_shape h
      · obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
        obtain ⟨⟨y, s2⟩, _, h2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        exact (loadIn_shape fuel h2).trans (Piece.read_shape h1)
    · vsplit at h
      · exact (refuse_ok h).elim
      · vsplit at h
        · obtain ⟨_, _, _, h⟩ := V.bind_ok h
          exact (loadIn_shape fuel h).trans rfl
        · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          exact (loadIn_shape fuel h).trans rfl

theorem symLoad_shape {ctx : Ctx} {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items}
    (h : symLoad ctx s addr size items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold symLoad at h
  cases hl : locate ctx addr with
  | some loc =>
    rw [hl] at h; dsimp only at h
    cases loc with
    | frame c =>
      dsimp only at h
      vsplit at h
      · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact loadIn_shape _ e1
      · exact symLoadFixed_shape h
    | region r o =>
      dsimp only at h
      vsplit at h
      · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        show s1.shape = s.shape; exact readByte_shape e1
      · vsplit at h
        · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
          have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
          show s1.shape = s.shape; exact readBytes_shape size e1
        · exact (refuse_ok h).elim
    | out w o =>
      dsimp only at h
      vsplit at h
      · exact (refuse_ok h).elim
      obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
      exact (loadIn_shape _ e2).trans ((Sym.touch_shape ..).trans (inArea_shape e1))
  | none =>
    rw [hl] at h; dsimp only at h
    vsplit at h
    · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact loadIn_shape _ e1
    · exact symLoadFixed_shape h

theorem symValue_shape {ctx : Ctx} {bind : Bind} :
    ∀ (e : Expr) {s s' : Sym} {ev : EV} {items rest : Items},
    symValue ctx bind s e items = .ok ((ev, s'), rest) → s'.shape = s.shape
  | .number _, _, _, _, _, _, h => by
    simp only [symValue] at h
    split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · exact (refuse_ok h).elim
  | .lane _ _, _, _, _, _, _, h => by simp only [symValue] at h; exact (refuse_ok h).elim
  | .name n, _, _, _, _, _, h => by
    simp only [symValue] at h
    split at h
    · cases hb : (bind.lookup n).bind readInt <;> simp only [hb] at h
      · exact (refuse_ok h).elim
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · cases hr : ctx.regOf bind n <;> simp only [hr] at h
      · exact (refuse_ok h).elim
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | .call f [a, b], _, _, _, _, _, h => by
    simp only [symValue] at h
    obtain ⟨⟨e1, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨e2, s2⟩, _, h2, h⟩ := V.bind_ok h
    have hm12 := (symValue_shape b h2).trans (symValue_shape a h1)
    cases e1 <;> cases e2 <;> try exact (refuse_ok h).elim
    simp only at h
    cases hm : memSize f with
    | some sz => simp only [hm] at h; exact (symLoad_shape h).trans hm12
    | none =>
      simp only [hm] at h
      split at h
      · exact (symOr_shape h).trans hm12
      · split at h
        · exact (symAnd_shape h).trans hm12
        · split at h
          · exact (symXor_shape h).trans hm12
          · split at h
            · exact (symMul64_shape h).trans hm12
            · exact (symPrim2_shape h).trans hm12
  | .call f [], _, _, _, _, _, h => by simp only [symValue] at h; exact (refuse_ok h).elim
  | .call f [a], _, _, _, _, _, h => by
    simp only [symValue] at h
    obtain ⟨⟨e1, s1⟩, _, h1, h⟩ := V.bind_ok h
    have hm1 := symValue_shape a h1
    cases e1 <;> try exact (refuse_ok h).elim
    simp only at h
    split at h
    · exact (symOn16_shape h).trans hm1
    · exact (symPrim1_shape h).trans hm1
  | .call f [a, b, c], _, _, _, _, _, h => by
    simp only [symValue] at h
    obtain ⟨⟨e1, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨e2, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨⟨e3, s3⟩, _, h3, h⟩ := V.bind_ok h
    have hm123 := ((symValue_shape c h3).trans (symValue_shape b h2)).trans (symValue_shape a h1)
    cases e1 with
    | equal _ _ | below _ _ => exact (refuse_ok h).elim
    | lin rx =>
      cases e2 with
      | equal _ _ | below _ _ => exact (refuse_ok h).elim
      | lin ry =>
        cases e3 with
        | equal _ _ | below _ _ => exact (refuse_ok h).elim
        | lin rz =>
          simp only at h
          split at h
          · cases h1' : Lin.isConst rx <;> cases h2' : Lin.isConst ry <;> cases h3' : Lin.isConst rz <;> simp only [h1', h2', h3'] at h
            all_goals try exact (refuse_ok h).elim
            split at h
            · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact hm123
            · exact (refuse_ok h).elim
          · exact (refuse_ok h).elim
  | .call f (_ :: _ :: _ :: _ :: _), _, _, _, _, _, h => by simp only [symValue] at h; exact (refuse_ok h).elim

theorem symStmt_scalar {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (hlw : LoadOk E) (h4 : StoreOk E)
    (bind : Bind) {s s' : Sym} {stmt : Stmt} {storeClean : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symStmtC ctx bind s stmt storeClean items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (base u : Nat)
    (hv : ∀ place v, stmt ≠ .vset place v) (hw : ∀ place v, stmt ≠ .vset512 place v) :
    ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧ execStmt (ctx.contract.perm s0) bind base u st stmt = some st' ∧ st'.rip = st.rip ∧
      MemMarkEffect ctx s0 (ctx.contract.perm s0) bind stmt storeClean ρ s st ρ' s' := by
  have noMem : ∀ {stmt : Stmt} {ρ' : Nat → Int} {s' : Sym},
      Agree s.nvars ρ ρ' → s'.shape.1 = s.shape.1 → (∀ f args v, stmtParts stmt ≠ some (.call f args, v)) →
      MemMarkEffect ctx s0 (ctx.contract.perm s0) bind stmt storeClean ρ s st ρ' s' :=
    fun ag hm hp => Or.inl ⟨hp, fun _ Mm => Mm.carryMem hm wf ag⟩
  cases stmt with
  | nothing =>
    simp only [symStmtC] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, st, Carried.here H wf, rfl, rfl, noMem (Agree.refl _ _) rfl (fun _ _ _ h => by cases h)⟩
  | touch _ =>
    simp only [symStmtC] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, st, Carried.here H wf, rfl, rfl, noMem (Agree.refl _ _) rfl (fun _ _ _ h => by cases h)⟩
  | ret => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | call t => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | retLink r => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | callLink t r => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | syscall => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | jump t c => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | vset place v => exact (hv place v rfl).elim
  | vset512 place v => exact (hw place v rfl).elim
  | set place v =>
    simp only [symStmtC] at h
    split at h
    next hu =>
      cases place with
      | number _ => exact (refuse_ok h).elim
      | lane _ _ => exact (refuse_ok h).elim
      | call _ _ => exact (refuse_ok h).elim
      | name n =>
        simp only at h
        split at h
        next hz =>
          have := V.pure_ok h
          injection this with h1 _
          subst h1
          exact ⟨ρ, { st with zf := u != 0 }, ⟨Agree.refl _ _, Nat.le_refl _, H.setZf .unknown _ trivial, wf.setZf .unknown trivial⟩,
            by simp [execStmt, hu, hz], rfl, noMem (Agree.refl _ _) rfl (fun _ _ _ h => by cases h)⟩
        next hz =>
          split at h
          next hc =>
            have := V.pure_ok h
            injection this with h1 _
            subst h1
            exact ⟨ρ, { st with cf := u != 0 }, ⟨Agree.refl _ _, Nat.le_refl _, H.setCf .unknown _ trivial, wf.setCf .unknown trivial⟩,
              by simp [execStmt, hu, hz, hc], rfl, noMem (Agree.refl _ _) rfl (fun _ _ _ h => by cases h)⟩
          next => exact (refuse_ok h).elim
    next hu =>
      obtain ⟨⟨ev, s1⟩, r1, e1, h⟩ := V.bind_ok h
      have hmut1 : s1.shape = s.shape := symValue_shape v e1
      obtain ⟨ρ1, x, c1, vx, sx⟩ := symValue_sound E hlw bind v e1 H wf
      cases place with
      | number _ => exact (refuse_ok h).elim
      | lane _ _ => exact (refuse_ok h).elim
      | name n =>
        simp only at h
        split at h
        next hz =>
          cases ev with
          | lin _ => exact (refuse_ok h).elim
          | equal a b =>
            have := V.pure_ok h
            injection this with h1 _
            subst h1
            exact ⟨ρ1, { st with zf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setZf _ _ (Flag.equal_holds sx.1), c1.wf.setZf _ sx.2⟩,
              by simp [execStmt, hu, hz, vx], rfl, noMem c1.agree (show s1.shape.1 = s.shape.1 from congrArg Prod.fst hmut1) (fun _ _ _ h => by cases h)⟩
          | below a b =>
            have := V.pure_ok h
            injection this with h1 _
            subst h1
            exact ⟨ρ1, { st with zf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setZf _ _ (Flag.below_holds sx.1), c1.wf.setZf _ sx.2⟩,
              by simp [execStmt, hu, hz, vx], rfl, noMem c1.agree (show s1.shape.1 = s.shape.1 from congrArg Prod.fst hmut1) (fun _ _ _ h => by cases h)⟩
        next hz =>
          split at h
          next hc =>
            cases ev with
            | lin _ => exact (refuse_ok h).elim
            | equal a b =>
              have := V.pure_ok h
              injection this with h1 _
              subst h1
              exact ⟨ρ1, { st with cf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setCf _ _ (Flag.equal_holds sx.1), c1.wf.setCf _ sx.2⟩,
                by simp [execStmt, hu, hz, hc, vx], rfl, noMem c1.agree (show s1.shape.1 = s.shape.1 from congrArg Prod.fst hmut1) (fun _ _ _ h => by cases h)⟩
            | below a b =>
              have := V.pure_ok h
              injection this with h1 _
              subst h1
              exact ⟨ρ1, { st with cf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setCf _ _ (Flag.below_holds sx.1), c1.wf.setCf _ sx.2⟩,
                by simp [execStmt, hu, hz, hc, vx], rfl, noMem c1.agree (show s1.shape.1 = s.shape.1 from congrArg Prod.fst hmut1) (fun _ _ _ h => by cases h)⟩
          next hc =>
            cases hr : regOf bind n with
            | none => simp only [hr] at h; exact (refuse_ok h).elim
            | some r =>
              cases ev with
              | equal _ _ => simp only [hr] at h; exact (refuse_ok h).elim
              | below _ _ => simp only [hr] at h; exact (refuse_ok h).elim
              | lin xr =>
                simp only [hr] at h
                have := V.pure_ok h
                injection this with h1 _
                subst h1
                exact ⟨ρ1, setReg st r x, ⟨c1.agree, c1.mono, c1.holds.put r x xr sx.1 sx.2.1, c1.wf.put r xr sx.2.2⟩,
                  by simp [execStmt, hu, hz, hc, vx, hr], rfl, noMem c1.agree (show s1.shape.1 = s.shape.1 from congrArg Prod.fst hmut1) (fun _ _ _ h => by cases h)⟩
      | call f args =>
        have hmem_store : ∀ {args : List Expr} {s3 : Sym} {ρ3 : Nat → Int} {addr xr : Row} {a_nat : Nat} {vs : List Nat} {items3 : Items},
            Carried ctx s0 ρ s ρ3 s3 st →
            s3.shape = s.shape →
            values (ctx.contract.perm s0) bind st args = some vs →
            sumList vs % M64 = a_nat →
            (a_nat : Int) % (2 ^ 64 : Int) = Ode.ev ρ3 addr % (2 ^ 64 : Int) →
            bounded s3.nvars addr →
            EV.sem ρ3 s3.nvars x (.lin xr) →
            symMemStore ctx s3 f addr xr storeClean items3 = .ok (s', rest) →
            ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧
              execStmt (ctx.contract.perm s0) bind base u st (.set (.call f args) v) = some st' ∧ st'.rip = st.rip ∧
              MemMarkEffect ctx s0 (ctx.contract.perm s0) bind (.set (.call f args) v) storeClean ρ s st ρ' s' := by
          intro args s3 ρ3 addr xr a_nat vs items3 c13 hmut3 hvs hsum hmod hba sx3 hmst
          have ha_lt : a_nat < M64 := hsum ▸ Nat.mod_lt _ (by decide)
          cases hsz : memSize f with
          | none => unfold symMemStore at hmst; simp only [hsz] at hmst; vsplit at hmst; · next no => cases no
                    all_goals exact (refuse_ok hmst).elim
          | some n =>
            obtain ⟨perm, ρ4, c4, hmk⟩ := h4 hmst hsz c13.holds c13.wf hba a_nat x ha_lt hmod sx3
            refine ⟨ρ4, _, c13.then c4, by simp [execStmt, hu, vx, hsz, hvs, hsum, perm], rfl, Or.inr ⟨f, args, v, vs, n, rfl, hsz, hvs, fun m b hb Mm => ?_⟩⟩
            rw [hsum]; exact hmk m b hb (Mm.carry hmut3 wf c13.agree)
        cases args with
        | nil => exact (refuse_ok h).elim
        | cons a more =>
          cases more with
          | nil => exact (refuse_ok h).elim
          | cons b more2 =>
            cases more2 with
            | nil =>
              simp only at h
              obtain ⟨⟨ea, s2⟩, r2, e2, h⟩ := V.bind_ok h
              obtain ⟨⟨eb, s3⟩, r3, e3, h⟩ := V.bind_ok h
              have hmut3 : s3.shape = s.shape := ((symValue_shape b e3).trans (symValue_shape a e2)).trans hmut1
              obtain ⟨ρ2, xa, c2, va, sa⟩ := symValue_sound E hlw bind a e2 c1.holds c1.wf
              obtain ⟨ρ3, xb, c3, vb, sb⟩ := symValue_sound E hlw bind b e3 c2.holds c2.wf
              have sx3 := EV.sem_agree (EV.sem_agree sx c2.agree c2.mono) c3.agree c3.mono
              have sa3 := EV.sem_agree sa c3.agree c3.mono
              cases ev with
              | equal _ _ | below _ _ => exact (refuse_ok h).elim
              | lin xr =>
                cases ea with
                | equal _ _ | below _ _ => exact (refuse_ok h).elim
                | lin ar =>
                  cases eb with
                  | equal _ _ | below _ _ => exact (refuse_ok h).elim
                  | lin br =>
                    simp only at h
                    have sgx := signed_ev ρ3 ar; have sgy := signed_ev ρ3 br
                    have hx1 := sa3.1; have hy1 := sb.1; have hx2 := sa3.2.1; have hy2 := sb.2.1
                    unfold M64 at hx1 hy1
                    exact hmem_store (c1.then (c2.then c3)) hmut3 (values_two va vb) rfl
                      (by rw [ev_add]; simp only [sumList, Nat.add_zero]; unfold M64; omega)
                      (bounded_add (bounded_signed sa3.2.2) (bounded_signed sb.2.2)) sx3 h
            | cons c_e more3 =>
              cases more3 with
              | cons _ _ => simp only at h; exact (refuse_ok h).elim
              | nil =>
                cases c_e with
                | name _ | lane _ _ | call _ _ => simp only at h; exact (refuse_ok h).elim
                | number d =>
                  simp only at h
                  obtain ⟨⟨ea, s2⟩, r2, e2, h⟩ := V.bind_ok h
                  obtain ⟨⟨eb, s3⟩, r3, e3, h⟩ := V.bind_ok h
                  have hmut3 : s3.shape = s.shape := ((symValue_shape b e3).trans (symValue_shape a e2)).trans hmut1
                  obtain ⟨ρ2, xa, c2, va, sa⟩ := symValue_sound E hlw bind a e2 c1.holds c1.wf
                  obtain ⟨ρ3, xb, c3, vb, sb⟩ := symValue_sound E hlw bind b e3 c2.holds c2.wf
                  have sx3 := EV.sem_agree (EV.sem_agree sx c2.agree c2.mono) c3.agree c3.mono
                  have sa3 := EV.sem_agree sa c3.agree c3.mono
                  cases ev with
                  | equal _ _ | below _ _ => exact (refuse_ok h).elim
                  | lin xr =>
                    cases ea with
                    | equal _ _ | below _ _ => exact (refuse_ok h).elim
                    | lin ar =>
                      cases eb with
                      | equal _ _ | below _ _ => exact (refuse_ok h).elim
                      | lin br =>
                        simp only at h
                        have sgx := signed_ev ρ3 ar; have sgy := signed_ev ρ3 br
                        have hx1 := sa3.1; have hy1 := sb.1; have hx2 := sa3.2.1; have hy2 := sb.2.1
                        unfold M64 at hx1 hy1
                        have hvs3 : values (ctx.contract.perm s0) bind st [a, b, .number d] = some [xa, xb, d] := by
                          simp [values, va, vb, value]
                        exact hmem_store (c1.then (c2.then c3)) hmut3 hvs3 rfl
                          (by rw [ev_add, ev_add, ev_const]; simp only [sumList, Nat.add_zero]; unfold M64; omega)
                          (bounded_add (bounded_add (bounded_signed sa3.2.2) (bounded_signed sb.2.2)) (bounded_const _ _)) sx3 h

theorem of_ite_none {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α} (h : (if c then none else x) = some y) : x = some y := by
  split at h
  · cases h
  · exact h

/-- The number of `size` bytes that a piece has: right, where what the piece says is so of each of them. -/
theorem Piece.number_sound {p : Program} (E : Setting ctx p s0) {q : Piece} {mem : Nat → Byte} {st : State} {size : Nat} {s : Sym} {o : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int} {a : Nat}
    (h : q.number ctx s o size items = .ok (r, rest)) (pos : 0 < size) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (wq : q.wf s.nvars s.terms.length) (good : q.good ctx s0 ρ)
    (ho : bounded s.nvars o) (h1 : ev ρ q.lo ≤ ev ρ o) (h2 : ev ρ o + size ≤ ev ρ q.hi)
    (so : ∀ j : Nat, j < size → ∀ y ∈ q.says, y.so ctx s0 ρ s.terms (ev ρ q.lo) (ev ρ o + j) (mem (a + j))) :
    q.says ≠ [] ∧ Got ctx s0 ρ s st (load mem a size) r := by
  have value : ∀ {v : SVal} {start : Row}, (v, start) ∈ q.values s.facts → readValue ctx s v (Lin.sub o start) size items = .ok (r, rest) →
      q.says ≠ [] ∧ Got ctx s0 ρ s st (load mem a size) r := fun {v start} m h => by
    obtain ⟨ne, valid, w, says⟩ := Piece.values_sound m H.facts good
    exact ⟨ne, readValue_sound E h H wf (w wq).1 (bounded_sub ho (w wq).2) valid fun bs hs j hj i hi c hc =>
      says (so j hj) bs hs i (by rw [ev_sub] at hi; omega) c hc⟩
  unfold Piece.number at h
  dsimp only at h
  vsplit at h
  · next x k n hx hk hn =>
    obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hx
    cases y with
    | words _ | value _ _ | made _ _ _ => cases hy
    | num x' =>
    injection hy with hy; subst hy
    have := V.pure_ok h; injection this with h3 _; subst h3
    have ek := constOf_sound hk ρ H.facts; rw [ev_sub] at ek
    have en := ev_isConst (ρ := ρ) hn
    rw [Piece.ev_hi] at h2
    obtain ⟨g0, g1⟩ := good _ my
    obtain ⟨X, eX⟩ : ∃ X : Nat, ev ρ x' = X := ⟨_, (Int.toNat_of_nonneg g0).symm⟩
    have : load mem a size = X / 256 ^ k.toNat % 256 ^ size := load_bytes _ _ _ _ fun j hj => by
      have := so j hj _ my
      simp only [Says.so] at this
      rw [this, eX, show (ev ρ o + (j : Int) - ev ρ q.lo).toNat = k.toNat + j by omega, Int.toNat_natCast, Nat.pow_add, Nat.div_div_eq_div_mul]
    rw [this]
    rw [eX] at g1
    exact ⟨List.ne_nil_of_mem my, partOf_sound H wf (wq.says _ my) eX (by rw [pow8]; omega) (by omega)⟩
  · vsplit at h
    · next hv => exact value (List.mem_of_find?_eq_some hv) h
    · next l start _ hm =>
      obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hm
      cases y with
      | num _ | words _ | value _ _ => cases hy
      | made l' by_ start' =>
        obtain ⟨heb, va, w, known⟩ := Says.list?_sound (l := l) (st := start) my hy good
        obtain ⟨ba, bs⟩ := w wq
        refine ⟨List.ne_nil_of_mem my, readMade_sound E heb size h H wf pos ba va (bounded_sub ho bs) fun j i m hj hi hm ek => ?_⟩
        rw [ev_sub] at ek
        obtain ⟨v, small, elem, bytes⟩ := known j hj ⟨i, hi, by omega, by omega⟩
        exact ⟨v, small, elem, bytes hi (by omega) (so m hm)⟩
    · vsplit at h
      · next hv => exact value (List.mem_of_find?_eq_some (of_ite_none hv)) h
      · next hw =>
        have := V.pure_ok h; injection this with h3 _; subst h3
        revert hw
        split
        · next k hk =>
          intro hw
          obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hw
          cases y with
          | num _ | value _ _ | made _ _ _ => cases hy
          | words ids =>
          have ek := constOf_sound hk ρ H.facts; rw [ev_sub] at ek
          refine ⟨List.ne_nil_of_mem my, partOfWords_sound H wf (wq.says _ my) hy fun j hj i hi => ?_⟩
          have := so j hj _ my i (by rw [show ((ev ρ o + (j : Int) - ev ρ q.lo) / 4).toNat = (k.toNat + j) / 4 by omega]; exact hi)
          rw [show ((ev ρ o + (j : Int) - ev ρ q.lo) % 4).toNat = (k.toNat + j) % 4 by omega] at this; exact this
        · intro hw; cases hw
      · next hv => exact value (List.mem_of_find?_eq_some hv) h
      · exact (refuse_ok h).elim

/-- The number of `size` bytes of which this piece is the newest: they lie in its area, and it is what memory holds there. -/
theorem Piece.read_sound {p : Program} (E : Setting ctx p s0) {q : Piece} {a : Area} {st : State} {size : Nat} {s : Sym} {o : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int}
    (h : q.read ctx s o size items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ho : bounded s.nvars o) (pos : 0 < size)
    (new : ∀ j : Nat, j < size → newest ρ a (ev ρ o + j) s.mem = some q) :
    (∀ j : Nat, j < size → a.inside ctx s0 (ev ρ o + j)) ∧ Got ctx s0 ρ s st (load st.mem (a.addr ctx s0 (ev ρ o)) size) r := by
  have n0 := new 0 pos
  rw [Int.ofNat_zero, Int.add_zero] at n0
  have mq := (newest_mem n0).1
  have ha : q.area = a := (newest_mem n0).2.1
  have h2 := (newest_mem (new (size - 1) (by omega))).2.2.2
  have ins : q.says ≠ [] → ∀ j : Nat, j < size → a.inside ctx s0 (ev ρ o + j) := fun t j hj => ha ▸ (H.pieces.so a _ q (new j hj)).inside (Or.inl t)
  unfold Piece.read at h
  obtain ⟨⟨r1, s1⟩, _, e1, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with h3 _; subst h3
  obtain ⟨ne, ρ1, c1, b1, v1⟩ := Piece.number_sound E (mem := st.mem) (a := a.addr ctx s0 (ev ρ o)) e1 pos H wf (wf.pieces q mq) (H.pieces.good q mq) ho (newest_mem n0).2.2.1 (by omega)
    fun j hj y my => by
      have i0 := ins (List.ne_nil_of_mem my) 0 pos
      rw [Int.ofNat_zero, Int.add_zero] at i0
      have := (H.pieces.so a _ q (new j hj)).says y my
      rwa [ha, E.addr_add i0] at this
  dsimp only at c1 b1 v1
  refine ⟨ins ne, ρ1, carried_addFacts c1 (fun f hf => ?_) (fun f hf => ?_), b1, v1⟩ <;> split at hf
  · next c hc =>
    obtain ⟨⟨c', n, bd⟩, hb, hf⟩ := List.mem_filterMap.mp hf
    dsimp only at hf
    split at hf
    · next hcc =>
      injection hf with hf; subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hcc
      obtain ⟨rfl, rfl⟩ := hcc
      have ec := ev_isConst (ρ := ρ) hc
      have := H.pieces.below a q mq c' n bd hb fun k hk => by rw [← ec]; exact new k hk
      rw [← ec] at this
      rw [holds_iff, ev_sub, ev_const, v1]; omega
    · cases hf
  · cases hf
  · obtain ⟨⟨c', n, bd⟩, hb, hf⟩ := List.mem_filterMap.mp hf
    dsimp only at hf
    split at hf
    · injection hf with hf; subst hf; exact bounded_sub (bounded_const _ _) b1
    · cases hf
  · cases hf

/-! ## A load -/

/-- What a load gives is what memory holds there, and all of it lies in the area. -/
theorem loadIn_sound {p : Program} (E : Setting ctx p s0) {a : Area} {st : State} : ∀ (fuel : Nat) {size : Nat} {s : Sym} {o : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int},
    loadIn ctx a fuel s o size items = .ok (r, rest) → Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars o → 0 < size →
    (∀ j : Nat, j < size → a.inside ctx s0 (ev ρ o + j)) ∧ Got ctx s0 ρ s st (load st.mem (a.addr ctx s0 (ev ρ o)) size) r
  | 0, _, _, _, _, _, _, _, h, _, _, _, _ => (refuse_ok h).elim
  | fuel + 1, size, s, o, r, items, rest, ρ, h, H, wf, ho, pos => by
    -- the same load with more facts
    have more : ∀ {rows : List Row} {items : Items}, (∀ f ∈ rows, f.holds ρ) → (∀ f ∈ rows, bounded s.nvars f) →
        loadIn ctx a fuel { s with facts := rows ++ s.facts } o size items = .ok (r, rest) →
        (∀ j : Nat, j < size → a.inside ctx s0 (ev ρ o + j)) ∧ Got ctx s0 ρ s st (load st.mem (a.addr ctx s0 (ev ρ o)) size) r := fun hr hb h => by
      have c := carried_addFacts (Carried.here H wf) hr hb
      obtain ⟨g1, g2⟩ := loadIn_sound E fuel h c.holds c.wf ho pos
      exact ⟨g1, c.got g2⟩
    unfold loadIn at h
    dsimp only at h
    vsplit at h
    · next q n hf =>
      -- the first `n` bytes are of one piece
      have first : 0 < n ∧ ∀ j : Nat, j < n → newest ρ a (ev ρ o + j) s.mem = some q := by
        split at hf
        · next lo hi q' more hs =>
          split at hf
          · next m h1 h2 =>
            split at hf
            · next hm =>
              injection hf with hf; injection hf with e1 e2; subst e1 e2
              have e1 := constOf_sound h1 ρ H.facts; have e2 := constOf_sound h2 ρ H.facts
              rw [ev_sub] at e1 e2
              have g := (stretches_sound (a := a) H.facts s.mem o (Lin.add o (Lin.const (size : Int)))).1 ⟨lo, hi, some q'⟩ (by rw [hs]; exact List.mem_cons_self ..)
              exact ⟨by omega, fun j hj => g.2.2 q' rfl _ (by dsimp only; omega) (by dsimp only; omega)⟩
            · cases hf
          · cases hf
        · cases hf
      obtain ⟨n0, new⟩ := first
      vsplit at h
      · next le => exact Piece.read_sound E h H wf ho pos fun j hj => new j (by omega)
      · next le =>
        obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
        obtain ⟨⟨y, s2⟩, _, h2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h3 _; subst h3
        obtain ⟨i1, ρ1, c1, b1, v1⟩ := Piece.read_sound E h1 H wf ho n0 new
        obtain ⟨i2, ρ2, c2, b2, v2⟩ := loadIn_sound E fuel h2 c1.holds c1.wf (bounded_add (bounded_mono c1.mono ho) (bounded_const _ _)) (by omega)
        have i0 := i1 0 n0
        rw [Int.ofNat_zero, Int.add_zero] at i0
        rw [show ev ρ1 (Lin.add o (Lin.const (n : Int))) = ev ρ o + n by rw [ev_add, ev_const, ← ev_agree ho c1.agree]] at i2 v2
        rw [E.addr_add i0] at v2
        dsimp only at c1 b1 v1 c2 b2 v2 ⊢
        refine ⟨fun j hj => ?_, ρ2, c1.then c2, bounded_add (bounded_mono c2.mono b1) (bounded_scale _ b2), ?_⟩
        · by_cases g : j < n
          · exact i1 j g
          · have := i2 (j - n) (by omega)
            rwa [show ev ρ o + (n : Int) + ((j - n : Nat) : Int) = ev ρ o + j by omega] at this
        · have := load_add st.mem n (a.addr ctx s0 (ev ρ o)) (size - n)
          rw [show n + (size - n) = size by omega] at this
          rw [this, ev_add, ev_scale, ← ev_agree b1 c2.agree, v1, v2, Int.natCast_add, Int.natCast_mul]
    · vsplit at h
      · exact (refuse_ok h).elim
      · next q hq =>
        have wq := wf.pieces q (List.mem_of_find?_eq_some hq)
        have bt : bounded s.nvars (Lin.add o (Lin.const (size : Int))) := bounded_add ho (bounded_const _ _)
        have bh : bounded s.nvars q.hi := bounded_add wq.lo wq.len
        vsplit at h
        · next hc =>
          obtain ⟨rfl, h1⟩ := hc
          have e1 := ev_isConst (ρ := ρ) h1
          obtain ⟨c, _, hcmp, h⟩ := V.bind_ok h
          have g := compare_sound hcmp ρ H.facts
          refine more (fun f hf => ?_) (fun f hf => ?_) h <;> cases c <;> dsimp only at hf
          · rw [List.mem_singleton.mp hf, holds_iff, ev_sub, ev_add, ev_const]; have := g.1 rfl; omega
          · have := g.2.1 rfl
            rcases List.mem_cons.mp hf with rfl | hf
            · rw [holds_iff, ev_sub]; omega
            · rw [List.mem_singleton.mp hf, holds_iff, ev_sub]; omega
          · rw [List.mem_singleton.mp hf, holds_iff, ev_sub, Piece.ev_hi]; have := g.2.2 rfl; omega
          · rw [List.mem_singleton.mp hf]; exact bounded_sub wq.lo bt
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact bounded_sub wq.lo ho
            · rw [List.mem_singleton.mp hf]; exact bounded_sub ho wq.lo
          · rw [List.mem_singleton.mp hf]; exact bounded_sub ho bh
        · obtain ⟨_, _, e1, h⟩ := V.bind_ok h
          obtain ⟨_, _, e2, h⟩ := V.bind_ok h
          refine more (rows := [_, _]) (fun f hf => ?_) (fun f hf => ?_) h
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact entail_sound e1 ρ H.facts
            · rw [List.mem_singleton.mp hf]; exact entail_sound e2 ρ H.facts
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact bounded_sub ho wq.lo
            · rw [List.mem_singleton.mp hf]; exact bounded_sub bh bt

theorem belowAt_sound {p : Program} (E : Setting ctx p s0) {a : Area} {st : State} {s : Sym} {o : Int} {size bd : Nat} {items rest : Items} {ρ : Nat → Int}
    (h : belowAt ctx s a o size bd items = .ok ((), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (pos : 0 < size) :
    load st.mem (a.addr ctx s0 o) size < bd := by
  unfold belowAt at h
  split at h
  · next hany =>
    cases hw : wholeAt s.facts a (Lin.const o) (Lin.const (o + size)) s.mem with
    | none => rw [hw] at hany; cases hany
    | some q =>
      rw [hw] at hany
      obtain ⟨⟨o', n, b⟩, hb, hc⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, le⟩ := hc
      have all : ∀ k : Nat, k < n → newest ρ a (o' + k) s.mem = some q := fun k hk => wholeAt_sound hw H.facts _ (by rw [ev_const]; omega) (by rw [ev_const]; omega)
      have := H.pieces.below a q (newest_mem (all 0 pos)).1 _ _ _ hb all
      omega
  · obtain ⟨⟨r, s1⟩, _, hl, h⟩ := V.bind_ok h
    obtain ⟨_, ρ1, c1, _, er⟩ := loadIn_sound E _ hl H wf (bounded_const _ _) pos
    have := entail_sound h ρ1 c1.holds.facts
    rw [ev_sub, ev_const, er, ev_const] at this
    omega

theorem symLoadWord_sound {p : Program} (E : Setting ctx p s0) {s s' : Sym} {addr : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symLoadWord ctx s addr items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (a : Nat) (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm s0).read a 4 = true ∧ EV.sem ρ' s'.nvars (load st.mem a 4) v := by
  unfold symLoadWord at h
  obtain ⟨⟨ids, s1⟩, _, e1, h⟩ := V.bind_ok h
  obtain ⟨ρ1, al, c1, hlen, hidlt, hld⟩ := symLoadWords_sound E e1 H wf (by decide) a fun A eA ltA => by unfold M64 at hlt ltA; omega
  dsimp only at h
  vsplit at h
  · next id =>
    have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
    obtain ⟨ρ2, c2, b, e, _, _⟩ := valOfTerm_sound (r := (valOfTerm s1 id).1) (s' := (valOfTerm s1 id).2) c1.holds c1.wf (hidlt id (List.mem_singleton.mpr rfl)) rfl
    have := hld 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at this
    exact ⟨ρ2, c1.then c2, al, Nat.lt_trans (load_lt st.mem a 4) (by decide), by rw [e, ← this], b⟩
  · exact (refuse_ok h).elim

theorem symLoadFixed_sound {p : Program} (E : Setting ctx p s0)
    {s s' : Sym} {addr : Row} {size : Nat} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symLoadFixed ctx s addr size items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (a : Nat) (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm s0).read a size = true ∧ EV.sem ρ' s'.nvars (load st.mem a size) v := by
  unfold symLoadFixed at h
  cases hf : findOut addr ctx.contract.fixeds 0 with
  | none => simp only [hf] at h; exact (refuse_ok h).elim
  | some w =>
    obtain ⟨j, off, name, base, count, hw, _, hj, ho⟩ := findOut_spec hf
    subst hw
    simp only [hf] at h
    split at h
    next h4 =>
      subst h4
      exact symLoadWord_sound E h H wf a hlt ha
    next =>
    have hj' : ctx.contract.fixeds[j]? = some (name, base, count) := by simpa using hj
    cases hc : Lin.isConst off with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some c =>
      simp only [hc, hj'] at h
      split at h
      next hcond =>
        obtain ⟨hsize, c0, cle⟩ := hcond
        subst hsize
        have hm := List.mem_of_getElem? hj'
        have b16 := fixeds_lt hm
        obtain ⟨fit, apart, _, outs⟩ := E.fixedAt hm
        have e := ev_isConst (ρ := ρ) hc
        rw [ho, ev_sub, ev_var, H.entry base b16] at e
        unfold M64 at hlt fit
        have hadr : a = s0.reg base + c.toNat := by omega
        -- the run is as it was at entry
        have same : ∀ x, s0.reg base ≤ x → x < s0.reg base + count → st.mem x = s0.mem x := by
          intro x h1 h2
          apply H.mem
          · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          · unfold Contract.inOut
            rw [List.any_eq_false]
            intro ⟨x', r', n'⟩ hm'
            have := outs x' r' n' hm'
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
        have hload : load st.mem a 8 = load s0.mem (s0.reg base + c.toNat) 8 := by
          rw [hadr]
          exact load_congr _ _ _ _ fun x h1 h2 => same x (by omega) (by omega)
        have hread : allowed (ctx.contract.perm s0).read a 8 = true := by
          apply allowed_of
          intro x h1 h2
          simp only [Contract.perm, Bool.or_eq_true]
          left; right
          exact List.any_eq_true.mpr ⟨(base, .const count), Contract.fixeds_regions hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [RegionLen.val]; omega⟩
        have lt := load_lt s0.mem (s0.reg base + c.toNat) 8
        have lt2 : load s0.mem (s0.reg base + c.toNat) 8 < 2 ^ 64 := by have := lt; rw [pow8] at this; unfold M64 at this; exact this
        rw [pow8] at lt
        cases hk : knownLoad base c.toNat s.known with
        | some v0 =>
          simp only [hk] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have m := knownLoad_mem hk
          have g3 : ρ v0 = (load s0.mem (s0.reg base + c.toNat) 8 : Nat) := H.known _ m
          exact ⟨ρ, Carried.here H wf, hread, by rw [hload]; exact lt, by rw [ev_var, g3, hload], bounded_var (wf.known _ m)⟩
        | none =>
          simp only [hk] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have new := extend_new ρ s.nvars (load s0.mem (s0.reg base + c.toNat) 8 : Nat)
          have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
          refine ⟨_, Carried.fresh H wf (load s0.mem (s0.reg base + c.toNat) 8 : Nat) _ (.load s.nvars base c.toNat) ?_ (Nat.lt_succ_self _) ?_
            new, hread, by rw [hload]; exact lt, by rw [ev_var, new, hload], bv⟩
          · intro f m
            simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
            rcases m with rfl | rfl
            · exact bv
            · exact bounded_sub (bounded_const _ _) bv
          · intro f m
            simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
            rcases m with rfl | rfl
            · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
            · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
      next => exact (refuse_ok h).elim

/-- A load is taken right. -/
theorem symLoad_sound {p : Program} (E : Setting ctx p s0) : LoadOk E := by
  intro s s' addr size v items rest ρ st h pos le8 H wf hb a hlt ha
  have hstack := E.stack
  have habove := E.above
  have hrsp : ρ RSP = s0.reg RSP := H.entry RSP ctx.rsp_lt
  have small : load st.mem a size < M64 := Nat.lt_of_lt_of_le (load_lt st.mem a size) (by rw [← pow8]; exact Nat.pow_le_pow_right (by decide) le8)
  unfold M64 at hlt habove
  have other : (match frameOff addr with
      | some o => do let (v, s) ← loadAt ctx .frame s o size; pure (EV.lin v, s)
      | none => symLoadFixed ctx s addr size) items = .ok ((v, s'), rest) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm s0).read a size = true ∧ EV.sem ρ' s'.nvars (load st.mem a size) v := fun h => by
    vsplit at h
    · next o ho =>
      obtain ⟨⟨x, s1⟩, _, e1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
      unfold frameOff at ho
      split at ho
      · injection ho with ho; subst ho
        obtain ⟨ins, ρ1, c1, b1, v1⟩ := loadIn_sound E _ e1 H wf (bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le ctx.rsp_lt wf.regs))) pos
        have i0 := ins 0 pos
        rw [Int.ofNat_zero, Int.add_zero] at i0
        have ea := E.addr i0
        have hA : a = Area.frame.addr ctx s0 (ev ρ (Lin.sub addr (Lin.var RSP))) := by
          have e := ea.1; have l := ea.2
          simp only [Area.base] at e; rw [ev_sub, ev_var, hrsp] at e l; unfold M64 at l; rw [ev_sub, ev_var, hrsp]; omega
        rw [← hA] at v1
        exact ⟨ρ1, c1, hA ▸ E.read_ok rfl ins, small, v1.symm, b1⟩
      · cases ho
    · exact symLoadFixed_sound E h H wf a (by unfold M64; exact hlt) ha
  cases hl : locate ctx addr with
  | none => simp only [symLoad, hl] at h; exact other h
  | some w =>
    cases w with
    | frame c => simp only [symLoad, hl] at h; exact other h
    | out w o =>
      simp only [symLoad, hl] at h
      vsplit at h
      · exact (refuse_ok h).elim
      next hr =>
      obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨x, s2⟩, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
      obtain ⟨nm, base, n, hw, ho⟩ := locate_out hl
      have hm := outs_lt (List.mem_of_getElem? hw)
      have bo : bounded s.nvars o := by rw [ho]; exact bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le hm wf.regs))
      obtain ⟨c1, ins, _⟩ := inArea_sound H wf bo e1
      obtain ⟨ρ2, c2, _⟩ := Sym.touch_sound c1.holds c1.wf w
      obtain ⟨_, ρ3, c3, b3, v3⟩ := loadIn_sound E _ e2 c2.holds c2.wf (bounded_mono (c1.then c2).mono bo) pos
      rw [← ev_agree bo (c1.then c2).agree] at v3
      have i0 := ins 0 pos
      rw [Int.ofNat_zero, Int.add_zero] at i0
      have hA : a = (Area.out w).addr ctx s0 (ev ρ o) := by
        have ⟨e, l⟩ := E.addr i0
        have eo : ev ρ o = ev ρ addr - s0.reg base := by rw [ho, ev_sub, ev_var, H.entry base hm]
        simp only [Area.base, hw] at e; unfold M64 at l; omega
      rw [← hA] at v3
      exact ⟨ρ3, (c1.then c2).then c3, hA ▸ E.read_ok (by simpa using hr) ins, small, v3.symm, b3⟩
    | region r o =>
      simp only [symLoad, hl] at h
      obtain ⟨base, len, hreg, ho⟩ := locate_region hl
      have hmem := List.mem_of_getElem? hreg
      have hbl := regions_lt hmem
      split at h
      next hsize =>
        subst hsize
        obtain ⟨⟨v0, s1⟩, r1, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have hbo : bounded s.nvars o := by
          rw [ho]; exact bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le hbl.1 wf.regs))
        obtain ⟨ρ', c1, bv, base', len', hreg', g1, g2, g3⟩ := readByte_sound E e1 H wf hbo
        rw [hreg] at hreg'
        injection hreg' with hreg'
        injection hreg' with hb1 hb2
        subst hb1 hb2
        have eo : ev ρ' o = ev ρ addr - s0.reg base := by
          rw [← ev_agree hbo c1.agree, ho, ev_sub, ev_var, H.entry base hbl.1]
        obtain ⟨hfit, hapart⟩ := E.regionAt hmem
        unfold M64 at hfit
        have hadr : a = s0.reg base + (ev ρ' o).toNat := by omega
        have hmem0 : st.mem a = s0.mem a := by
          apply c1.holds.mem
          · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          · exact E.region_notOut hmem (by omega) (by omega)
        have hbyte := E.byte hmem (ev ρ' o).toNat (by omega)
        rw [← hadr] at hbyte
        have hbf := regBoundFacts_sound E hreg (o := o) (v := v0) (size := 1) bv (by rw [g3]; simp [load])
        have c1' := carried_addFacts c1 hbf.1 hbf.2
        refine ⟨ρ', c1', ?_, ?_, ?_, bv⟩
        · simp only [allowed, Bool.and_true, Contract.perm, Bool.or_eq_true]
          left; right
          exact List.any_eq_true.mpr ⟨(base, len), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · simp only [load]; unfold M64; omega
        · rw [g3, ← hadr]; simp only [load, hmem0]; omega
      next hne1 =>
        split at h
        next hsz =>
          obtain ⟨⟨v0, s1⟩, r1, e1, h⟩ := V.bind_ok h
          have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
          have hbo : bounded s.nvars o := by
            rw [ho]; exact bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le hbl.1 wf.regs))
          obtain ⟨ρ', c1, bv, hbounds, hloadn, _⟩ := readBytes_sound E hreg size e1 H wf hbo
          have hpos : 0 < size := by rcases hsz with rfl | rfl | rfl <;> decide
          have hle8 : size ≤ 8 := by rcases hsz with rfl | rfl | rfl <;> decide
          have hb0 := hbounds 0 hpos
          have eo : ev ρ' o = ev ρ addr - s0.reg base := by
            rw [← ev_agree hbo c1.agree, ho, ev_sub, ev_var, H.entry base hbl.1]
          obtain ⟨hfit, hapart⟩ := E.regionAt hmem
          unfold M64 at hfit
          have hadr : a = s0.reg base + (ev ρ' o).toNat := by omega
          have hmem_eq : load st.mem a size = load s0.mem a size := by
            have hstep : ∀ (n : Nat) (k : Nat), (∀ j, j < n → a + k + j < s0.reg base + len.val s0 ∧ s0.reg base ≤ a + k + j) →
                load st.mem (a + k) n = load s0.mem (a + k) n := by
              intro n
              induction n with
              | zero => intro _ _; rfl
              | succ m ih =>
                intro k hkj
                simp only [load]
                have h0 := hkj 0 (by omega)
                have hm0 : st.mem (a + k) = s0.mem (a + k) := by
                  apply c1.holds.mem
                  · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  · exact E.region_notOut hmem (by omega) (by omega)
                rw [hm0]
                have hnext := ih (k + 1) (fun j hj => by
                  have := hkj (j + 1) (by omega)
                  have heq : a + (k + 1) + j = a + k + (j + 1) := by omega
                  rw [heq]; exact this)
                have ha1 : a + k + 1 = a + (k + 1) := by omega
                rw [ha1, hnext]
            have := hstep size 0 (fun j hj => by
              have hbj := hbounds j hj
              omega)
            simpa using this
          have hbf := regBoundFacts_sound E hreg (o := o) (v := v0) (size := size) bv (hloadn hpos)
          have c1' := carried_addFacts c1 hbf.1 hbf.2
          refine ⟨ρ', c1', allowed_of _ _ _ (fun x x1 x2 => ?_), ?_, ?_, bv⟩
          · have hbj := hbounds (x - a) (by omega)
            simp only [Contract.perm, Bool.or_eq_true]
            left; right
            exact List.any_eq_true.mpr ⟨(base, len), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          · have lt := load_lt st.mem a size
            have le : 256 ^ size ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hle8
            have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
            unfold M64; omega
          · rw [hmem_eq, hadr, hloadn hpos]
        next => exact (refuse_ok h).elim

/-! ## A store -/

/-- The lowest `n` bytes of a number, written as one piece. -/
theorem Holds.store {p : Program} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {a : Area} {o x : Row} {n X : Nat}
    {quiet : Bool} (ho : bounded s.nvars o) (hx : bounded s.nvars x) (ex : ev ρ x = X) (lt : X < M64) (hin : ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ o + k)) :
    Carried ctx s0 ρ s ρ (s.write ⟨a, o, Lin.const (n : Int), [.num x], [], quiet⟩) { st with mem := store st.mem (a.addr ctx s0 (ev ρ o)) X n } ∧
      ∀ (m : Nat → Bool) (b : Bool), (quiet = true → b = false) → MemMarksOk ctx s0 ρ s.mem m →
        MemMarksOk ctx s0 ρ (s.write ⟨a, o, Lin.const (n : Int), [.num x], [], quiet⟩).mem (markBytes m (a.addr ctx s0 (ev ρ o)) n b) := by
  have at' : ∀ k : Nat, k < n → a.addr ctx s0 (ev ρ o + k) = a.addr ctx s0 (ev ρ o) + k := fun k hk => by
    have := hin 0 (by omega); rw [Int.ofNat_zero, Int.add_zero] at this; exact E.addr_add this
  refine ⟨⟨Agree.refl _ _, Nat.le_refl _, ?_, wf.write ⟨ho, bounded_const _ _, fun y hy => by rw [List.mem_singleton.mp hy]; exact hx⟩⟩, fun m b hq Mm => ?_⟩
  · refine H.write E (ev_const ..) hin (fun y hy => store_other _ _ _ _ _ ?_) (fun y hy => ?_) (fun k hk y hy => ?_) (fun _ _ _ hb => by cases hb)
    · rcases Nat.lt_or_ge y (a.addr ctx s0 (ev ρ o)) with g | g
      · exact Or.inl g
      · exact Or.inr (Nat.le_of_not_lt fun g2 => hy (y - a.addr ctx s0 (ev ρ o)) (by omega) (by dsimp only; rw [at' _ (by omega)]; omega))
    · rw [List.mem_singleton.mp hy]; exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ex]; omega⟩
    · rw [List.mem_singleton.mp hy]
      dsimp only
      rw [at' k hk]
      show _ = _ / _ % _
      rw [store_at n _ _ _ _ hk, ex, Int.toNat_natCast, show (ev ρ o + (k : Int) - ev ρ o).toNat = k by omega]
  · refine MemMarksOk.write E H (ev_const ..) hin (fun y hy => ?_) (fun q k hk => ?_) Mm
    · unfold markBytes
      rw [ite_eq_right fun g => hy (y - a.addr ctx s0 (ev ρ o)) (by omega) (by dsimp only; rw [at' _ (by omega)]; omega)]
    · dsimp only
      rw [at' k hk]; unfold markBytes; rw [ite_eq_left ⟨by omega, by omega⟩]; exact hq q

theorem writeBytes_sound {p : Program} (E : Setting ctx p s0) {a : Area} {quiet : Bool} : ∀ (n : Nat) {ρ : Nat → Int} {s : Sym} {st : State} {o x : Row} {X : Nat},
    Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars o → bounded s.nvars x → ev ρ x = X → X < M64 → (∀ k : Nat, k < n → a.inside ctx s0 (ev ρ o + k)) →
    ∃ ρ', Carried ctx s0 ρ s ρ' (writeBytes s a o x quiet n) { st with mem := store st.mem (a.addr ctx s0 (ev ρ o)) X n } ∧
      ∀ (m : Nat → Bool) (b : Bool), (quiet = true → b = false) → MemMarksOk ctx s0 ρ s.mem m →
        MemMarksOk ctx s0 ρ' (writeBytes s a o x quiet n).mem (markBytes m (a.addr ctx s0 (ev ρ o)) n b)
  | 0, ρ, s, st, o, x, X, H, wf, _, _, _, _, _ => ⟨ρ, Carried.here H wf, fun m b _ Mm => by
      have : markBytes m (a.addr ctx s0 (ev ρ o)) 0 b = m := by funext y; unfold markBytes; rw [ite_eq_right (by omega)]
      rw [this]; exact Mm⟩
  | n + 1, ρ, s, st, o, x, X, H, wf, ho, hx, ex, lt, hin => by
    obtain ⟨ρ1, c1, eq, er, bq, br⟩ := symDivByte_sound H wf hx (by rw [ex]; exact Int.natCast_nonneg _)
    have shape := symDivByte_shape s x
    unfold writeBytes
    generalize symDivByte s x = d at c1 eq er bq br shape ⊢
    obtain ⟨q, r, s1⟩ := d
    dsimp only at c1 eq er bq br shape ⊢
    have bo := bounded_mono c1.mono ho
    have eo : ev ρ1 o = ev ρ o := (ev_agree ho c1.agree).symm
    obtain ⟨c2, m2⟩ := Holds.store E c1.holds c1.wf (a := a) (n := 1) (X := X % 256) (quiet := quiet) bo br (by rw [er, ex]; rfl) (by unfold M64; omega)
      (fun k hk => by rw [eo]; exact hin k (by omega))
    rw [eo] at c2 m2
    have i0 := hin 0 (Nat.succ_pos _)
    rw [Int.ofNat_zero, Int.add_zero] at i0
    have marks : ∀ (m : Nat → Bool), MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ1 s1.mem m := fun m Mm => MemMarksOk.carry (s := s) shape wf c1.agree Mm
    split
    · next h0 =>
      subst h0
      exact ⟨ρ1, by rw [store_succ_byte]; exact c1.then c2, fun m b hq Mm => m2 m b hq (marks m Mm)⟩
    · obtain ⟨ρ3, c3, m3⟩ := writeBytes_sound E n (a := a) (quiet := quiet) (o := Lin.add o (Lin.const 1)) (x := q) (X := X / 256) c2.holds c2.wf (bounded_add bo (bounded_const _ _)) bq
        (by rw [eq, ex]; rfl) (by omega) fun k hk => by
          have := hin (k + 1) (by omega)
          rwa [ev_add, ev_const, eo, show ev ρ o + 1 + (k : Int) = ev ρ o + ((k + 1 : Nat) : Int) by omega]
      have ad : a.addr ctx s0 (ev ρ1 (Lin.add o (Lin.const 1))) = a.addr ctx s0 (ev ρ o) + 1 := by rw [ev_add, ev_const, eo]; exact E.addr_add (k := 1) i0
      rw [ad] at c3 m3
      exact ⟨ρ3, by rw [store_succ_byte]; exact (c1.then c2).then c3, fun m b hq Mm => by rw [markBytes_succ]; exact m3 _ b hq (m2 m b hq (marks m Mm))⟩

/-- A store is taken right. -/
theorem symMemStore_sound {p : Program} (E : Setting ctx p s0) : StoreOk E := by
  intro s s' f n addr xr clean items rest ρ st h hf H wf hb a x hlt ha hx
  obtain ⟨xlt, xe, xb⟩ := hx
  have pos := (memSize_le hf).1
  unfold symMemStore at h
  rw [hf] at h
  vsplit at h
  · next ar o size hao hsz =>
    injection hsz with hsz; subst hsz
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h1 _; subst h1
    obtain ⟨hbase, hbo⟩ := areaOf_sound H wf hao
    have bo := hbo hb
    obtain ⟨c, hin, fs, rfl⟩ := inArea_sound H wf bo e1
    have h0 := hin 0 pos
    rw [Int.ofNat_zero, Int.add_zero] at h0
    have hA : a = ar.addr ctx s0 (ev ρ o) := by have ⟨e, l⟩ := E.addr h0; unfold M64 at hlt l; omega
    refine ⟨allowed_of _ _ _ fun y h1 h2 => ?_, ?_⟩
    · have := E.write_ok (hin (y - a) (by omega))
      rw [E.addr_add h0, ← hA, show a + (y - a) = y by omega] at this
      simp only [Contract.perm, Bool.or_eq_true]; exact this
    · rw [hA]
      have both : ∀ single : Bool, ∃ ρ', Carried ctx s0 ρ s ρ' (if single = true then writeBytes { s with facts := fs } ar o xr clean n
            else Sym.write { s with facts := fs } ⟨ar, o, Lin.const (n : Int), [.num xr], [], clean⟩) { st with mem := store st.mem (ar.addr ctx s0 (ev ρ o)) x n } ∧
          ∀ (m : Nat → Bool) (b : Bool), (clean = true → b = false) → MemMarksOk ctx s0 ρ s.mem m →
            MemMarksOk ctx s0 ρ' (if single = true then writeBytes { s with facts := fs } ar o xr clean n
              else Sym.write { s with facts := fs } ⟨ar, o, Lin.const (n : Int), [.num xr], [], clean⟩).mem (markBytes m (ar.addr ctx s0 (ev ρ o)) n b)
        | true => by
          obtain ⟨ρ2, c2, m2⟩ := writeBytes_sound E _ (quiet := clean) c.holds c.wf bo xb xe.symm xlt hin
          exact ⟨ρ2, c.then c2, m2⟩
        | false => by
          obtain ⟨c2, m2⟩ := Holds.store E c.holds c.wf (quiet := clean) bo xb xe.symm xlt hin
          exact ⟨ρ, c.then c2, m2⟩
      exact both _
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

/-! ## What stands below the stack pointer is forgotten -/

theorem Sym.forgetBelow_eq (s : Sym) (sp : Int) : s.forgetBelow sp = { s with mem := (s.forgetBelow sp).mem } := by
  unfold Sym.forgetBelow; split <;> rfl

theorem Sym.mem_forgetBelow {s : Sym} {sp : Int} {q : Piece} (h : q ∈ (s.forgetBelow sp).mem) : q ∈ s.mem ∨ (q.says = [] ∧ q.bounds = []) := by
  unfold Sym.forgetBelow at h
  split at h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl (List.mem_filter.mp h).1

/-- A piece that still tells something of a byte did so before, and the byte does not stand below the stack pointer. -/
theorem newest_forgetBelow {ρ : Nat → Int} {s : Sym} {sp : Int} {a : Area} {x : Int} {q : Piece}
    (h : newest ρ a x (s.forgetBelow sp).mem = some q) (t : q.tells) : newest ρ a x s.mem = some q ∧ (a = .frame → x < sp → x < LOWEST) := by
  unfold Sym.forgetBelow at h
  split at h
  · next all =>
    refine ⟨h, fun ha hx => ?_⟩
    obtain ⟨hm, h1, h2, _⟩ := newest_mem h
    have g := List.all_eq_true.mp all q hm
    rcases Bool.or_eq_true .. ▸ g with g | g
    · exact absurd (h1.trans ha) (by simpa using g)
    · cases ho : Lin.isConst q.lo with
      | none => rw [ho] at g; cases g
      | some o =>
        rw [ho] at g
        have := of_decide_eq_true g
        rw [ev_isConst ho] at h2; omega
  · by_cases hq : Piece.has ρ ⟨.frame, Lin.const LOWEST, Lin.const (sp - LOWEST), [], [], false⟩ a x
    · unfold Sym.write at h
      rw [newest_cons_has hq] at h; injection h with h; subst h
      rcases t with t | t | t
      · exact absurd rfl t
      · exact absurd rfl t
      · cases t
    · rw [newest_write hq] at h
      refine ⟨h, fun ha hx => ?_⟩
      rcases Int.lt_or_le x LOWEST with g | g
      · exact g
      · exact absurd ⟨ha.symm, by rw [ev_const]; exact g, by rw [Piece.ev_hi, ev_const, ev_const]; omega⟩ hq

/-- No place of the frame lies so low. -/
theorem Setting.lowest {p : Program} (E : Setting ctx p s0) {a : Area} {x : Int} (h : a.inside ctx s0 x) (ha : a = .frame) : LOWEST ≤ x := by
  subst ha
  have := h.1; have := E.stackAt; have := E.small RSP
  unfold LOWEST; unfold M64 at *; omega

theorem WF.forgetBelow {s : Sym} (wf : WF ctx s) (sp : Int) : WF ctx (s.forgetBelow sp) := by
  unfold Sym.forgetBelow
  split
  · exact wf
  · exact wf.write ⟨bounded_const .., bounded_const .., nofun⟩

/-- What is said of a memory is, but for the frame below the stack pointer, so of one that differs from it only there. -/
theorem MemOk.forgetBelow {p : Program} (E : Setting ctx p s0) {ρ : Nat → Int} {T : List Node} {s : Sym} {mem mem' : Nat → Byte} {sp : Int}
    (h : MemOk ctx s0 ρ T s.mem mem) (same : ∀ (a : Area) (x : Int), a.inside ctx s0 x → (a = .frame → sp ≤ x) → mem' (a.addr ctx s0 x) = mem (a.addr ctx s0 x)) :
    MemOk ctx s0 ρ T (s.forgetBelow sp).mem mem' := by
  have same : ∀ {a : Area} {x : Int}, a.inside ctx s0 x → (a = .frame → x < sp → x < LOWEST) → mem' (a.addr ctx s0 x) = mem (a.addr ctx s0 x) := fun {a x} hi g =>
    same a x hi fun ha => by have := E.lowest hi ha; have := g ha; omega
  refine ⟨fun a x q hq => ⟨fun t => (h.so a x q (newest_forgetBelow hq t).1).inside t, fun y hy => ?_⟩, fun q hq => ?_, fun a q hq o n b hb all => ?_⟩
  · have t : q.tells := Or.inl (List.ne_nil_of_mem hy)
    obtain ⟨g1, g2⟩ := newest_forgetBelow hq t
    have g := h.so a x q g1
    have ha := (newest_mem g1).2.1
    subst ha
    rw [same (g.inside t) g2]; exact g.says y hy
  · rcases Sym.mem_forgetBelow hq with m | ⟨m, _⟩
    · exact h.good q m
    · intro y hy; rw [m] at hy; cases hy
  · have m : q ∈ s.mem := (Sym.mem_forgetBelow hq).resolve_right fun g => by rw [g.2] at hb; cases hb
    have t : q.tells := Or.inr (Or.inl (List.ne_nil_of_mem hb))
    have now := fun k hk => newest_forgetBelow (all k hk) t
    by_cases n0 : n = 0
    · subst n0
      exact h.below a q m o 0 b hb fun k hk => absurd hk (Nat.not_lt_zero _)
    · have ins : ∀ k : Nat, k < n → a.inside ctx s0 (o + k) := fun k hk => by
        have g := (h.so a _ q (now k hk).1).inside t
        rwa [(newest_mem (now k hk).1).2.1] at g
      have i0 : a.inside ctx s0 o := by have := ins 0 (by omega); rwa [Int.ofNat_zero, Int.add_zero] at this
      rw [load_congr mem' mem _ _ fun y h1 h2 => by
        have := same (ins (y - a.addr ctx s0 o) (by omega)) (now _ (by omega)).2
        rw [E.addr_add i0, show a.addr ctx s0 o + (y - a.addr ctx s0 o) = y by omega] at this; exact this]
      exact h.below a q m o n b hb fun k hk => (now k hk).1

theorem MemMarksOk.forgetBelow {p : Program} (E : Setting ctx p s0) {ρ : Nat → Int} {T : List Node} {s : Sym} {mem : Nat → Byte} {sp : Int} {m m' : Nat → Bool}
    (h : MemOk ctx s0 ρ T s.mem mem) (same : ∀ (a : Area) (x : Int), a.inside ctx s0 x → (a = .frame → sp ≤ x) → m (a.addr ctx s0 x) = false → m' (a.addr ctx s0 x) = false)
    (Mm : MemMarksOk ctx s0 ρ s.mem m) : MemMarksOk ctx s0 ρ (s.forgetBelow sp).mem m' := fun a x q hq hc => by
  have t : q.tells := Or.inr (Or.inr hc)
  obtain ⟨g1, g2⟩ := newest_forgetBelow hq t
  have hi := (h.so a x q g1).inside t
  have ha := (newest_mem g1).2.1
  subst ha
  exact same _ x hi (fun ha => by have := E.lowest hi ha; have := g2 ha; omega) (Mm _ x q g1 hc)

/-! ## A value is written -/

/-- A value is written as one piece, unless it is one with a byte put into it. -/
theorem Sym.lay_cases (s : Sym) (a : Area) (lo : Row) (n : Nat) (quiet : Bool) (v : SVal) :
    (∃ base o w, v = .put base o w) ∨ s.lay a lo n quiet v = s.write ⟨a, lo, Lin.const (n : Int), [.value v lo], [], quiet⟩ := by
  cases v with
  | put base o w => exact Or.inl ⟨base, o, w, rfl⟩
  | _ => exact Or.inr (by simp only [Sym.lay])

/-- A value of the contract is written, `n` bytes from `lo` on: what the state says then is so of every memory that has these bytes there and is as before elsewhere. -/
theorem Holds.lay {p : Program} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {a : Area} {lo : Row} {n : Nat} {quiet : Bool}
    (hin : ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ lo + k)) (v : SVal) {bs : List Nat} {mem : Nat → Byte} (hv : v.valid ctx s0 ρ) (hl : mutValLen ctx v = some n)
    (hs : semv ctx s0 ρ v = .bytes bs) (now : ∀ k : Nat, k < n → bs[k]? = some (mem (a.addr ctx s0 (ev ρ lo + k))).val)
    (other : ∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (ev ρ lo + k)) → mem y = st.mem y) : Holds ctx s0 ρ (s.lay a lo n quiet v) { st with mem := mem } := by
  rcases Sym.lay_cases s a lo n quiet v with ⟨base, o, w, rfl⟩ | e
  case inr =>
    rw [e]
    refine H.write E (ev_const ..) hin other (fun y hy => ?_) (fun k hk y hy => ?_) nofun
    · rw [List.mem_singleton.mp hy]; exact hv
    · rw [List.mem_singleton.mp hy]
      intro bs' hbs' j hj c hc
      have e : bs' = bs := Val.bytes_inj (hbs'.symm.trans hs)
      have ej : j = k := by dsimp only at hj; omega
      subst e ej
      have := now j hk; rw [hc] at this; injection this with this; exact this.symm
  case inl =>
    simp only [mutValLen] at hl
    simp only [SVal.valid, hl] at hv
    obtain ⟨hvb, o0, ol, w0, w1⟩ := hv
    obtain ⟨bs0, len0, lt0, hs0⟩ := SVal.mut_bytes hl hvb
    obtain ⟨j, ej⟩ := Int.eq_ofNat_of_zero_le o0
    obtain ⟨x, ex⟩ := Int.eq_ofNat_of_zero_le w0
    have e : bs = bs0.set j x := Val.bytes_inj (hs.symm.trans (by simp only [semv, hs0, Val.bytes, ej, ex, Int.toNat_natCast]; congr 1; rw [List.map_set]))
    have hj : j < n := by omega
    have at' : ev ρ (Lin.add lo o) = ev ρ lo + j := by rw [ev_add, ej]
    -- the memory in which the byte is still as it was in the value
    have H0 := Holds.lay E H hin (quiet := quiet) base (bs := bs0) (mem := fun y => if y = a.addr ctx s0 (ev ρ lo + j) then ⟨bs0.getD j 0, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact lt0 _ (List.getElem_mem _)⟩ else mem y) hvb hl hs0
      (fun k hk => by
        by_cases hkj : k = j
        · subst hkj; rw [ite_eq_left rfl]; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        · rw [ite_eq_right fun h => hkj (by have := (E.addr_inj (hin k hk) (hin j hj) h).2; omega), ← now k hk, e, List.getElem?_set_ne (fun h => hkj h.symm)])
      (fun y hy => by rw [ite_eq_right (hy j hj)]; exact other y hy)
    refine Holds.write E (n := 1) H0 (ev_const ..) (fun k hk => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun k hk y hy => ?_) nofun
    · dsimp only; rw [at', show ev ρ lo + (j : Int) + (k : Int) = ev ρ lo + j by omega]; exact hin j hj
    · have := hy 0 (by omega); dsimp only at this ⊢
      rw [at', Int.ofNat_zero, Int.add_zero] at this
      rw [ite_eq_right this]
    · rw [List.mem_singleton.mp hy]; exact ⟨w0, by unfold M64; omega⟩
    · rw [List.mem_singleton.mp hy]
      have := now j hj
      rw [e, List.getElem?_set_self (by omega)] at this; injection this with this
      dsimp only
      rw [at', show ev ρ lo + (j : Int) + (k : Int) = ev ρ lo + j by omega]
      simp only [Says.so]
      rw [← this, ex, Int.sub_self, Int.toNat_natCast]
      show x = x / 256 ^ 0 % 256
      omega
termination_by sizeOf v
decreasing_by subst_vars; simp only [SVal.put.sizeOf_spec]; omega

theorem WF.lay {s : Sym} (wf : WF ctx s) {a : Area} {lo : Row} {n : Nat} {quiet : Bool} (blo : bounded s.nvars lo) (v : SVal) (hb : v.bounded s.nvars) :
    WF ctx (s.lay a lo n quiet v) ∧ (s.lay a lo n quiet v).nvars = s.nvars := by
  rcases Sym.lay_cases s a lo n quiet v with ⟨base, o, w, rfl⟩ | e
  · obtain ⟨h1, h2⟩ := WF.lay wf (a := a) (n := n) (quiet := quiet) blo base hb.1
    exact ⟨h1.write ⟨h2 ▸ bounded_add blo hb.2.1, bounded_const .., fun y hy => by rw [List.mem_singleton.mp hy]; exact h2 ▸ hb.2.2⟩, h2⟩
  · rw [e]; exact ⟨wf.write ⟨blo, bounded_const .., fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨hb, blo⟩⟩, rfl⟩
termination_by sizeOf v
decreasing_by subst_vars; simp only [SVal.put.sizeOf_spec]; omega

/-- After a value is written the newest piece that has a byte is one of the new ones, or the byte is not one of those written. -/
theorem newest_lay {ρ : Nat → Int} {s : Sym} {a b : Area} {lo : Row} {n : Nat} {quiet : Bool} {x : Int} {q : Piece} (v : SVal) (hv : v.valid ctx s0 ρ)
    (hl : mutValLen ctx v = some n) (h : newest ρ b x (s.lay a lo n quiet v).mem = some q) :
    (q.quiet = quiet ∧ b = a ∧ ∃ k : Nat, k < n ∧ x = ev ρ lo + k) ∨ (newest ρ b x s.mem = some q ∧ ∀ k : Nat, k < n → ¬ (b = a ∧ x = ev ρ lo + k)) := by
  rcases Sym.lay_cases s a lo n quiet v with ⟨base, o, w, rfl⟩ | e
  · simp only [mutValLen] at hl
    simp only [SVal.valid, hl] at hv
    obtain ⟨hvb, o0, ol, _⟩ := hv
    unfold Sym.lay at h
    by_cases hq : Piece.has ρ ⟨a, Lin.add lo o, Lin.const 1, [.num w], [], quiet⟩ b x
    · unfold Sym.write at h; rw [newest_cons_has hq] at h; injection h with h; subst h
      obtain ⟨h1, h2, h3⟩ := hq
      rw [Piece.ev_hi, ev_const] at h3; dsimp only at h1 h2 h3; rw [ev_add] at h2 h3
      exact Or.inl ⟨rfl, h1.symm, (x - ev ρ lo).toNat, by omega, by omega⟩
    · rw [newest_write hq] at h
      exact newest_lay base hvb hl h
  · rw [e] at h
    by_cases hq : Piece.has ρ ⟨a, lo, Lin.const (n : Int), [.value v lo], [], quiet⟩ b x
    · unfold Sym.write at h; rw [newest_cons_has hq] at h; injection h with h; subst h
      obtain ⟨h1, h2, h3⟩ := hq
      rw [Piece.ev_hi, ev_const] at h3; dsimp only at h1 h2 h3
      exact Or.inl ⟨rfl, h1.symm, (x - ev ρ lo).toNat, by omega, by omega⟩
    · rw [newest_write hq] at h
      exact Or.inr ⟨h, fun k hk g => hq ⟨g.1.symm, by dsimp only; omega, by rw [Piece.ev_hi, ev_const]; dsimp only; omega⟩⟩
termination_by sizeOf v
decreasing_by subst_vars; simp only [SVal.put.sizeOf_spec]; omega

theorem MemMarksOk.lay {p : Program} (E : Setting ctx p s0) {ρ : Nat → Int} {T : List Node} {s : Sym} {mem : Nat → Byte} (H : MemOk ctx s0 ρ T s.mem mem) {a : Area} {lo : Row} {n : Nat} {quiet : Bool}
    (hin : ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ lo + k)) {m m' : Nat → Bool} (other : ∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (ev ρ lo + k)) → m' y = m y)
    (hq : quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (ev ρ lo + k)) = false) (Mm : MemMarksOk ctx s0 ρ s.mem m)
    {v : SVal} (hv : v.valid ctx s0 ρ) (hl : mutValLen ctx v = some n) : MemMarksOk ctx s0 ρ (s.lay a lo n quiet v).mem m' := fun b x q h hc => by
  rcases newest_lay v hv hl h with ⟨h1, rfl, k, hk, rfl⟩ | ⟨h1, h2⟩
  · exact hq (h1 ▸ hc) k hk
  · have hi := (H.so b x q h1).inside (Or.inr (Or.inr hc))
    have ha := (newest_mem h1).2.1
    subst ha
    exact (other _ fun k hk e => h2 k hk (E.addr_inj hi (hin k hk) e)).trans (Mm _ x q h1 hc)

end Ode
