import FuturePieces

/-! A successful pair of replays can be combined. We compare results
only on success. In particular we need not compare two errors about
missing names. -/
namespace Joint
open Ode FuturePieces

variable {α β : Type} {xs ys zs : Imports}

/-- When both environments supply a name, they must give the same
answer and the third environment must supply that answer too. -/
def Shared (xs ys zs : Imports) :=
  ∀ n a b, xs.lookup n = some a → ys.lookup n = some b → a = b ∧ zs.lookup n = some a

private def Both (a b c : V α) :=
  ∀ tape x y, a tape = .ok x → b tape = .ok y → x = y ∧ c tape = .ok x

private theorem same (a : V α) : Both a a a :=
  fun _ _ _ x y => ⟨Except.ok.inj (x.symm.trans y), x⟩

private theorem chain {a b c : V α} {f g h : α → V β}
    (left : Both a b c) (right : ∀ v, Both (f v) (g v) (h v)) :
    Both (a >>= f) (b >>= g) (c >>= h) := by
  intro tape x y p q
  obtain ⟨u,l,pu,px⟩ := V.bind_ok p
  obtain ⟨v,r,qv,qy⟩ := V.bind_ok q
  obtain ⟨eq,ok⟩ := left _ _ _ pu qv
  cases eq
  obtain ⟨eq',end3⟩ := right _ _ _ _ px qy
  refine ⟨eq',?_⟩
  change V.bind c h tape = _
  rw [V.bind, ok]
  exact end3

private abbrev Go := Bool → Sym → List Seen → List Nat → List JoinEntry → Sym → Nat → V (List JoinEntry)

private def Walk (a b c : Go) :=
  ∀ t base seen stack done s pc, Both (a t base seen stack done s pc)
    (b t base seen stack done s pc) (c t base seen stack done s pc)

variable {a b c : Go}

private theorem onwardAll (joint : Walk a b c) (ctx : Ctx) (t : Bool) (base : Sym)
    (seen : List Seen) (stack : List Nat) (done : List JoinEntry) (nx : Sym × Next) :
    Both (onward ctx t base seen stack a done nx) (onward ctx t base seen stack b done nx)
      (onward ctx t base seen stack c done nx) := by
  unfold onward
  repeat' first | apply same | apply joint | split | refine chain ?_ (fun _ => ?_)

private theorem successors (joint : Walk a b c) (ctx : Ctx) (t : Bool) (base : Sym)
    (seen : List Seen) (stack : List Nat) (done : List JoinEntry) (ns : List (Sym × Next)) :
    Both (exploreNexts ctx a t base seen stack done ns) (exploreNexts ctx b t base seen stack done ns)
      (exploreNexts ctx c t base seen stack done ns) := by
  induction ns generalizing done with
  | nil => simp only [exploreNexts]; apply same
  | cons nx more ih =>
    cases more with
    | nil => simp only [exploreNexts]; split <;> apply onwardAll joint
    | cons y ys => simp only [exploreNexts]; exact chain (onwardAll joint _ _ _ _ _ _ _) ih

private theorem present {ctx : Ctx} {s : Sym} {i : Instr} {t r} {name : String}
    (target : targetOf i = some name) (ok : symNext ctx s i t = .ok r) :
    ∃ d, ctx.callees.lookup name = some d := by
  have body : symNextBody ctx s i t = .ok r := by
    cases need : i.need with
    | none => simpa only [symNext,need] using ok
    | some what =>
      cases allowed : needCovered ctx s what with
      | true => simpa only [symNext, need, allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using ok
      | false =>
        simp only [symNext, need, allowed, Bool.not_false, ↓reduceIte] at ok
        exact (refuse_ok ok).elim
  unfold targetOf at target
  unfold symNextBody at body
  cases hit : ctx.callees.lookup name with
  | some d => exact ⟨d,rfl⟩
  | none =>
    cases call : callTarget i with
    | some n =>
      simp [call] at target
      subst n
      simp only [call, hit] at body
      exact (refuse_ok body).elim
    | none =>
      simp [call] at target
      simp only [call, target, hit] at body
      exact (refuse_ok body).elim

private def useOf (ctx : Ctx) (ds : Imports) := {ctx with callees := ds}

private theorem instruction (common : Shared xs ys zs) (ctx : Ctx) (s : Sym) (i : Instr) :
    Both (symNext (useOf ctx xs) s i) (symNext (useOf ctx ys) s i) (symNext (useOf ctx zs) s i) := by
  intro t a b one two
  have agree (n : String) (hit : targetOf i = some n) :
      ys.lookup n = xs.lookup n ∧ zs.lookup n = xs.lookup n := by
    obtain ⟨d,dx⟩ := present hit one
    obtain ⟨e,ey⟩ := present hit two
    obtain ⟨eq,ez⟩ := common n d e dx ey
    exact ⟨ey.trans ((congrArg some eq.symm).trans dx.symm),ez.trans dx.symm⟩
  have matchY : symNext (useOf ctx ys) s i = symNext (useOf ctx xs) s i :=
    nextAt (useOf ctx xs) ys i s (fun n h => (agree n h).1)
  have matchZ : symNext (useOf ctx zs) s i = symNext (useOf ctx xs) s i :=
    nextAt (useOf ctx xs) zs i s (fun n h => (agree n h).2)
  rw [matchY] at two
  rw [matchZ]
  exact same _ _ _ _ one two

private theorem exploreAll (common : Shared xs ys zs) (ctx : Ctx) (fuel : Nat) :
    Walk (explore (useOf ctx xs) fuel) (explore (useOf ctx ys) fuel) (explore (useOf ctx zs) fuel) := by
  have aux (ds : Imports) := fixed ctx ds
  induction fuel with
  | zero => intro t base seen stack done s pc; simp only [explore]; apply same
  | succ n ih =>
    intro t base seen stack done s pc
    simp only [explore, useOf, (aux xs).2.1, (aux ys).2.1, (aux zs).2.1,
      (aux xs).2.2.1, (aux ys).2.2.1, (aux zs).2.2.1,
      (aux xs).2.2.2, (aux ys).2.2.2, (aux zs).2.2.2]
    cases ctx.code.lookup pc with
    | none => apply same
    | some i =>
      refine chain (same _) fun s' => ?_
      refine chain (same _) fun _ => ?_
      refine chain (instruction common ctx s' i) fun nexts => ?_
      apply successors ih

private theorem verified (common : Shared xs ys zs) (ctx : Ctx) :
    Both (verify (useOf ctx xs)) (verify (useOf ctx ys)) (verify (useOf ctx zs)) := by
  simp only [verify, useOf, (fixed ctx xs).1, (fixed ctx ys).1, (fixed ctx zs).1]
  -- Relate the three searches at the same depth before specializing to PATH.
  have searches (k : Nat) : Walk (explore (useOf ctx xs) k) (explore (useOf ctx ys) k)
      (explore (useOf ctx zs) k) := exploreAll common ctx k
  refine chain (searches PATH _ _ _ _ _ _ _) fun _ => same _

private theorem pass (common : Shared xs ys zs) (ctx : Ctx) (tape : List Item)
    (left : verdictOne (useOf ctx xs) tape = none) (right : verdictOne (useOf ctx ys) tape = none) :
    verdictOne (useOf ctx zs) tape = none := by
  obtain ⟨_,_,_,a,fa⟩ := verdictOne_ok left
  obtain ⟨_,_,_,b,fb⟩ := verdictOne_ok right
  have ok := (verified common ctx _ _ _ fa fb).2
  simp only [verdictOne, fa, ok] at left ⊢
  exact left

/-- Success in two environments implies success in any environment
that retains their common answers, provided those answers agree. -/
theorem function (common : Shared xs ys zs) (ctx : Ctx) (tape : List Item)
    (left : verdict {ctx with callees := xs} tape = none)
    (right : verdict {ctx with callees := ys} tape = none) :
    verdict {ctx with callees := zs} tape = none := by
  cases l : verdictOne (useOf ctx xs) tape with
  | some why => simp [verdict, useOf] at l left; rw [l] at left; cases left
  | none =>
    cases r : verdictOne (useOf ctx ys) tape with
    | some why => simp [verdict, useOf] at r right; rw [r] at right; cases right
    | none =>
      have e := pass common ctx tape l r
      simp only [useOf] at l r e
      simp only [verdict, l, r, e] at left right ⊢
      cases rh : ctx.contract.resultHidden with
      | none => rfl
      | some names =>
        simp only [rh] at left right
        simp only
        split at left
        · cases left
        next a =>
          split at left
          · cases left
          next b =>
            rw [ite_eq_right a, ite_eq_right b] at right ⊢
            let d := { ctx with contract := ctx.contract.forResult names, resultPass := true }
            have h1 : verdictOne (useOf d xs) tape = none := by
              split at left <;> first | assumption | contradiction
            have h2 : verdictOne (useOf d ys) tape = none := by
              split at right <;> first | assumption | contradiction
            have h3 := pass common d tape h1 h2
            simp only [useOf, d] at h3
            rw [h3]

variable {ps : List Piece} {ds : List Def} {fs : List Fn}

private theorem Shared.add (h : Shared xs ys zs) (key : String) (d : Contract) :
    Shared ((key,d) :: xs) ((key,d) :: ys) ((key,d) :: zs) := by
  intro n u v
  simp only [List.lookup_cons]
  cases n == key with
  | true => intro x y; cases Option.some.inj x; cases Option.some.inj y; exact ⟨rfl,rfl⟩
  | false => exact h n u v

/-- Success requires every definition in the list to be fresh with
respect to the initial imports. -/
theorem fresh (ok : verdictFrom ps ds xs fs = none) : ∀ f ∈ fs, duplicate f xs = false := by
  induction fs generalizing xs with
  | nil => simp
  | cons f fs ih =>
    simp only [verdictFrom, ← duplicate.eq_def] at ok
    split at ok
    · contradiction
    next absent =>
      split at ok
      · contradiction
      intro g hg
      rcases List.mem_cons.mp hg with rfl | later
      · exact Bool.eq_false_iff.mpr absent
      · have h := ih ok g later
        simp only [duplicate, List.any_cons, Bool.or_eq_false_iff] at h
        exact h.2

/-- For a list we must also exclude collisions with the new imports. -/
theorem list (common : Shared xs ys zs) (free : ∀ f ∈ fs, duplicate f zs = false)
    (left : verdictFrom ps ds xs fs = none) (right : verdictFrom ps ds ys fs = none) :
    verdictFrom ps ds zs fs = none := by
  induction fs generalizing xs ys zs with
  | nil => rfl
  | cons f fs ih =>
    have x := fresh left f (List.mem_cons_self ..)
    have y := fresh right f (List.mem_cons_self ..)
    have z := free f (List.mem_cons_self ..)
    simp only [verdictFrom, ← duplicate.eq_def, x, y, z, Bool.false_eq_true, ↓reduceIte] at left right ⊢
    split at left
    · contradiction
    next first =>
      split at right
      · contradiction
      next second =>
        let ctx : Ctx := {
          code := f.code, contract := f.contract, defs := ds, places := f.places, checks := f.checks,
          selfName := if f.contract.decreases.isSome then some f.name else none,
          pieces := ps, piece := f.piece, features := f.features }
        let expose := fun as_ : Imports =>
          if f.contract.decreases.isSome then (f.name, f.contract) :: as_ else as_
        have entered : Shared (expose xs) (expose ys) (expose zs) := by
          unfold expose
          split
          · exact common.add _ _
          · exact common
        have h := function entered ctx f.proof first second
        dsimp only [expose,ctx] at h
        rw [h]
        refine ih (common.add _ _) ?_ left right
        intro g later
        have notBefore := fresh left g later
        simp only [duplicate, List.any_cons, Bool.or_eq_false_iff] at notBefore ⊢
        exact ⟨notBefore.1, free g (List.mem_cons_of_mem _ later)⟩

end Joint

#print axioms Joint.function
#print axioms Joint.fresh
#print axioms Joint.list
