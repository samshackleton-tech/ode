import StateChain

/-! When the Lean verifier evaluates a chain, its proof cursor ends
where evaluating the argument as a number left it. Forming a symbolic
value and proving an assertion about that value are different tasks. -/
namespace StateEval
open Ode Arithmetic

variable {ctx : Ctx} {env : List (String × SVal)} {s u : Sym} {x : Row}
variable {items rest : Items} {e z : SExpr} {n m : Nat}

def scalar (ctx : Ctx) (env : List (String × SVal)) (s : Sym) (z : SExpr) : V (Row × Sym) := do
  let (a,t) ← seval ctx env s z
  numberV ctx (opener ctx DEEP) t a

private theorem remainder (s : Sym) (x : Row) {k : Nat} (pos : 0 < k) (items : Items) :
    ∃ y u, smod s x (Lin.const k) items = .ok ((.val (.lin y),u),items) := by
  have c : Lin.isConst (Lin.const k) = some (k : Int) := rfl
  have hi : 0 < (k : Int) := by omega
  simp only [smod,sdivMod,c,hi,ite_true,Bool.false_eq_true,ite_false]
  cases hx : Lin.isConst x with
  | some k => dsimp; split <;> exact ⟨_,_,rfl⟩
  | none => cases symSplit s.facts s.known x k <;> exact ⟨_,_,rfl⟩

private theorem link (known : scalar ctx env s z items = .ok ((x,u),rest)) {op : String} {k : Nat}
    (which : op = "+" ∨ (op = "%" ∧ 0 < k)) :
    ∃ y t, seval ctx env s (.bin op z (.num k)) items = .ok ((.val (.lin y),t),rest) := by
  unfold scalar at known
  obtain ⟨⟨a,step⟩,mid,first,second⟩ := V.bind_ok known
  unfold seval at first ⊢
  unfold numberV at second
  have hi : ¬ (k : Int) < 0 := by omega
  simp only [sevalWith,bind,V.bind,first,hi,ite_false,pure,V.pure,second]
  rcases which with rfl | ⟨rfl,pos⟩
  · exact ⟨Lin.add x (Lin.const k),u,rfl⟩
  · exact remainder u x pos rest

private theorem readRow (given : seval ctx env s e items = .ok ((.val (.lin x),u),rest)) :
    scalar ctx env s e items = .ok ((x,u),rest) := by
  simp only [scalar,bind,V.bind,given]; rfl

/-- Once the argument gives a number, a whole chain around it
leaves exactly the same suffix of the proof. The symbolic state
may still grow. -/
theorem preserve (h : StateChain.Chain n m e)
    (leaf : scalar ctx env s z items = .ok ((x,u),rest)) :
    ∃ y v, scalar ctx env s (StateTerm.fill e z) items = .ok ((y,v),rest) := by
  induction h with
  | input => exact ⟨x,u,leaf⟩
  | @add m k t _ _ ih =>
    obtain ⟨_,_,held⟩ := ih
    obtain ⟨y,v,ok⟩ := link (k := k) held (.inl (rfl : "+" = "+"))
    exact ⟨y,v,readRow ok⟩
  | rem _ hi _ ih =>
    obtain ⟨_,_,held⟩ := ih
    obtain ⟨y,v,ok⟩ := link held (.inr ⟨rfl,hi⟩)
    exact ⟨y,v,readRow ok⟩

/-- With a numeric binding for s, evaluation itself consumes no
records, regardless of the values of the other bindings. -/
theorem atName (h : StateChain.Chain n m e) (bound : env.lookup "s" = some (.lin x))
    (ctx : Ctx) (s : Sym) (items : Items) :
    ∃ y v, seval ctx env s e items = .ok ((.val (.lin y),v),items) := by
  induction h with
  | input =>
    refine ⟨x,s,?_⟩
    simp only [seval,sevalWith,bound]; rfl
  | @add _ k _ _ _ ih =>
    obtain ⟨_,_,given⟩ := ih
    exact link (k := k) (readRow given) (.inl rfl)
  | rem _ hi _ ih =>
    obtain ⟨_,_,given⟩ := ih
    exact link (readRow given) (.inr ⟨rfl,hi⟩)

/-- Every lawful reading admits a chain the verifier can evaluate
on a numeric binding without taking a proof step. The assertions
are true; no claim here that the verifier can establish them. -/
theorem witness {d : SessionOrder.Bodies} {R : Fin n → OneAnswer.B → Prop}
    (law : OneAnswer.Law (LawReading.ops d n) R) :
    ∃ t, StateChain.Chain (4*n) (4*n+1) t ∧ StateFacts.TrueAt d n t ∧ StateFacts.Reading d t = R ∧
      ∀ (ctx : Ctx) (env : List (String × SVal)) x s items, env.lookup "s" = some (.lin x) →
        ∃ y v, seval ctx env s t items = .ok ((.val (.lin y),v),items) := by
  obtain ⟨t,chain,truth,same,_⟩ := StateChain.sufficient law
  exact ⟨t,chain,truth,same,fun c _ _ a cursor bound => atName chain bound c a cursor⟩

/-- The verifier still does work. With one variable and no known
bounds, this remainder adds variables for the quotient and residue. -/
theorem grows (items : Items) :
    let start := { (default : Sym) with nvars := 1 }
    ∃ r t, smod start (Lin.var 0) (Lin.const 2) items = .ok ((.val (.lin r),t),items) ∧
      t.nvars = 3 := by
  exact ⟨_,_,rfl,rfl⟩

end StateEval

#print axioms StateEval.preserve
#print axioms StateEval.atName
#print axioms StateEval.witness
#print axioms StateEval.grows
