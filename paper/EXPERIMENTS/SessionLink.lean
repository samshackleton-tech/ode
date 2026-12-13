import SessionOffer
import FuturePieces

/-! Close the actual verification order by two cuts. The entry's proof
mentions only the client. Use it in the longer list, then ask separately
which code choices meet the external contract and which match the
selected library. -/
namespace SessionLink
open Ode SessionOrder SessionMeaning SessionOffer
open Substitution (cut exportsOf)

def group (arm i j k : Bool) (f : Features) :=
  ops arm i j k f ++ [client arm f, gate arm f]

private theorem single (arm : Bool) (f : Features) (ds : List Def) :
    verdictFrom [] ds (("client", localGoal arm) :: promises arm) [gate arm f] =
      verdictFrom [] ds [("client", localGoal arm)] [gate arm f] := by
  apply FuturePieces.decision
  apply FuturePieces.sufficient _ (fun _ _ => rfl)
  intro g m
  cases List.mem_singleton.mp m
  refine ⟨rfl, ?_⟩
  intro pc row name hit dest
  have loc := lookup_mem hit
  change (pc, row) ∈ [(0,hop arm)] at loc
  cases List.mem_singleton.mp loc
  have target : FuturePieces.targetOf (hop arm) = some "client" := rfl
  rw [target] at dest
  cases dest; rfl

/-- Which assemblies accept these exact records and definitions? -/
theorem acceptance (arm i j k a b c : Bool) (f : Features) :
    verdictAll [] (defs a b c) (group arm i j k f) = none ↔ i = a ∧ k = c ∧ a = c := by
  unfold group verdictAll
  rw [cut, interfaces]
  change (_ ∧ verdictFrom [] (defs a b c) (promises arm) ([client arm f] ++ [gate arm f]) = none) ↔ _
  rw [cut, parametric (terms a b c) arm f]
  change (_ ∧ _ ∧ verdictFrom [] (defs a b c) (("client",localGoal arm) :: promises arm)
    [gate arm f] = none) ↔ _
  rw [single, jump]
  have good := operations arm i j k a b c f
  unfold verdictAll at good
  rw [good]
  simp [and_assoc]

variable {w : List Program} {arm i j k : Bool} {f : Features} {p q : Program} {s t : State}

theorem components (link : Linked w (group arm i j k f)) :
    Linked w (ops arm i j k f) ∧ Linked w [client arm f] ∧ Linked w [gate arm f] := by
  refine ⟨fun g m => link g (List.mem_append_left _ m), ?_, ?_⟩
  · intro g m; cases List.mem_singleton.mp m
    exact link _ (List.mem_append_right _ (List.mem_cons_self ..))
  · intro g m; cases List.mem_singleton.mp m
    exact link _ (List.mem_append_right _ (by simp))

private theorem endpoints (arm a b : Bool) (eq : endCode arm a = endCode arm b) : a = b := by
  cases arm <;> cases a <;> cases b <;> first | rfl | exact absurd eq (by decide +kernel)

private theorem feeds (arm a b : Bool) (eq : feedCode arm a = feedCode arm b) : a = b := by
  cases arm <;> cases a <;> cases b <;> first | rfl | exact absurd eq (by decide +kernel)

/-- Choosing a particular offer fixes all three code lists. The entry
jump has the same code for both choices. -/
theorem chosen (link : Linked w (group arm i j k f)) (pick : Bool) :
    Linked w (group arm pick pick pick f) ↔ i = pick ∧ j = pick ∧ k = pick := by
  constructor
  · intro other
    have agree (g h : Fn) (a : g ∈ ops arm i j k f) (b : h ∈ ops arm pick pick pick f)
        (name : g.name = h.name) : g.code = h.code := by
      obtain ⟨_,l,lg,_⟩ := (components link).1 g a
      obtain ⟨_,r,rh,_⟩ := (components other).1 h b
      rw [name,r] at l; cases l; exact lg.symm.trans rh
    exact ⟨endpoints arm i pick (agree (start arm i f) (start arm pick f)
      (by simp [ops]) (by simp [ops]) rfl),
      feeds arm j pick (agree (feed arm j f) (feed arm pick f)
        (by simp [ops]) (by simp [ops]) rfl),
      endpoints arm k pick (agree (readout arm k f) (readout arm pick f)
        (by simp [ops]) (by simp [ops]) rfl)⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact link

private theorem fetch (body : p.code = [(0,hop arm)]) (pc : s.rip = p.base) :
    p.fetch s.rip = some (hop arm) := by simp [Program.fetch, pc, body]

private theorem target (arm : Bool) : tailTarget (hop arm) = some "client" := rfl

theorem enters (body : p.code = [(0,hop arm)]) (go : findProgram w "client" = some q)
    (pc : s.rip = p.base) : EndsP w p s.plain t ↔ EndsP w q (afterTail q s).plain t := by
  have atI := fetch body pc
  have same {j} (atPC : p.fetch s.plain.rip = some j) := Option.some.inj (atPC.symm.trans atI)
  constructor
  · intro run
    cases run with
    | ret _ _ _ _ _ a b => rw [same a, exec_plain, exec_tail (target arm)] at b; cases b
    | step _ _ _ _ _ _ a b => rw [same a, exec_plain, exec_tail (target arm)] at b; cases b
    | call _ _ _ _ _ _ _ a b =>
      rw [same a,tailTarget_not_call (target arm)] at b
      cases b
    | tail _ _ _ _ _ _ a b c d =>
      rw [same a,target] at b
      cases b
      rw [go] at c; cases c; exact d
  · exact fun run => .tail p s.plain (hop arm) "client" q t atI (target arm) go run

private theorem next (fit : q.fits) (h : (order arm).pre p s) :
    (order arm).pre q (afterTail q s) := by
  obtain ⟨_,reg,sp,top,_,more⟩ := (ready true arm p s).mp h
  exact (ready true arm q _).mpr ⟨rfl, reg, sp, top, fit, more⟩

private theorem transfer (body : p.code = [(0,hop arm)]) (go : findProgram w "client" = some q)
    (fit : q.fits) (service : Meets w [] (order arm) [goal] q) : Meets w [] (order arm) [goal] p := by
  intro x loaded clear legal
  let perm := (order arm).perm [] x
  apply RunsPlain.tail _ _ _ _ (hop arm) "client" q perm (fetch body legal.1) (target arm) go
    (fun _ h => h) (fun _ h => h)
  have run := service (afterTail q x) loaded clear (next fit legal)
  have permEq : (order arm).perm [] (afterTail q x) = perm := by cases arm <;> rfl
  rw [permEq] at run
  refine runsPlain_mono (fun t post => ?_) run
  obtain ⟨pc,sp,keeps,mem,num,small,_,vec,below,_⟩ := post
  refine ⟨pc,sp,keeps,mem,?_,small,?_,vec,below,?_⟩
  · cases arm <;> exact num
  · simp [order,scalar]
  · simp [order,scalar]

private theorem observe (body : p.code = [(0,hop arm)]) (go : findProgram w "client" = some q)
    (fit : q.fits) (quiet : TraceOk w [] (order arm) [goal] q) :
    TraceOk w [] (order arm) [goal] p := by
  intro x y lx cx px ly cy py h u v one two
  apply quiet (afterTail q x) (afterTail q y) lx cx (next fit px) ly cy (next fit py) _ _ _
    ((enters body go px.1).mp one) ((enters body go py.1).mp two)
  obtain ⟨rip,data,log,sp,back⟩ := (view true arm [goal] x y).mp h
  exact (view true arm [goal] (afterTail q x) (afterTail q y)).mpr
    ⟨rfl,data,by simp [afterTail,rip,log],sp,back⟩

private theorem gateLocated (link : Linked w (group arm i j k f)) :
    ∃ p, findProgram w symbol = some p ∧ p.code = [(0,hop arm)] ∧ p.fits :=
  (components link).2.2 _ (List.mem_singleton_self _)

theorem delivered (link : Linked w (group arm i j i f)) :
    Selected.Entry w [] [goal] symbol (order arm) := by
  obtain ⟨leaves, caller, _⟩ := components link
  obtain ⟨p,find,body,fit⟩ := gateLocated link
  obtain ⟨q,go,inside,_,meet,trace,_⟩ := commission ⟨_,shared i j⟩ (supplied leaves) caller
  exact ⟨p,find,fit,rfl,transfer body go inside meet,observe body go inside trace,
    fun _ h => by cases h⟩

open HelperDelivery (High)

/-- The three operations each meet their own local contract even when
the endpoints disagree. Start from an actual entry and follow the jump. -/
theorem zeroRun (high : High w) (link : Linked w (group arm i j k f))
    (selected : findProgram w symbol = some p) :
    ∃ t, Run w arm p 0 0 0 t ∧ t.reg 0 = (if i = k then 0 else 255) := by
  obtain ⟨_,find,body,fit⟩ := gateLocated link
  rw [selected] at find; cases find
  obtain ⟨ops,caller,_⟩ := components link
  obtain ⟨q,go,inside,_,service,_⟩ := conditional (supplied ops) caller
  let s := entry arm p 0 0 0
  obtain ⟨l,c,h⟩ := legal high fit arm 0 0 0
  have pre : (localGoal arm).pre q (afterTail q s) :=
    (ready false arm q _).mpr ((ready true arm q _).mp (next inside h))
  have clear : (localGoal arm).clear w [] (afterTail q s) := by cases arm <;> exact c
  obtain ⟨u,post,done⟩ := Reduction.returns (service (afterTail q s) l clear pre)
  have value := post.2.2.2.2.1 composed rfl
  have env : (localGoal arm).env (afterTail q s) = SessionOffer.blank := by cases arm <;> rfl
  rw [env] at value
  have eq := Val.int.inj (value.unique (zeros i j k))
  refine ⟨u.plain, (enters (s := s) body go rfl).mpr done, ?_⟩
  change u.reg 0 = _
  change (u.reg 0 : Int) = _ at eq
  apply Int.ofNat_inj.mp
  rw [eq]
  split <;> rfl

/-- Ask about the instructions, not the dictionary in the object. This
can hold even if the actual certificate fails verification. -/
theorem behavior (high : High w) (link : Linked w (group arm i j k f))
    (selected : findProgram w symbol = some p) : Meets w [] (order arm) [goal] p ↔ i = k := by
  constructor
  · intro good
    by_cases h : i = k
    · exact h
    obtain ⟨_,find,_,fit⟩ := gateLocated link
    rw [selected] at find; cases find
    obtain ⟨t,run,wrong⟩ := zeroRun high link selected
    obtain ⟨loaded,clear,pre⟩ := legal high fit arm 0 0 0
    obtain ⟨u,ok,rfl⟩ := runsPlain_endsP (good _ loaded clear pre) run
    have got := returned ok (registers arm p 0 0 0).1
    change u.reg 0 = _ at wrong
    rw [ite_eq_right h, got] at wrong
    contradiction
  · rintro rfl
    obtain ⟨q,hit,_,_,good,_⟩ := delivered link
    rw [selected] at hit; cases hit; exact good

open CallDiary (Turn Records Served)
open SessionProtocol (argRegs schedule)

/-- A logical record of an execution of the exported routine. Ignore
only the entry jump; count all direct calls of the actual client. -/
def Visits (w : List Program) (arm i j : Bool) (f : Features) (p : Program) :=
  ∃ q, findProgram w "client" = some q ∧ q.code = code arm ∧
    ∀ s, (order arm).clear w [] s → (order arm).pre p s →
    ∀ a b c, Inputs arm s a b c → ∀ t, EndsP w p s.plain t →
      let states := Records w q (argRegs arm) (afterTail q s).plain t
      (∃ log, states log) ∧ ∀ log, states log →
        (∀ v ∈ log, Served w (ctx (terms i j i) arm f) (argRegs arm) v) ∧
        ∃ x y z : B, Stores i x a ∧ Stores i y (a ^^^ b) ∧ Stores i z (a ^^^ b ^^^ c) ∧
          log = schedule a.toNat b.toNat c.toNat x.toNat y.toNat z.toNat (t.reg 0) ∧
          t.reg 0 = (a ^^^ b ^^^ c).toNat

theorem visits (link : Linked w (group arm i j i f)) (selected : findProgram w symbol = some p) :
    Visits w arm i j f p := by
  obtain ⟨leaves,caller,_⟩ := components link
  obtain ⟨_,find,body,_⟩ := gateLocated link
  rw [selected] at find; cases find
  obtain ⟨q,go,same,fit⟩ := caller _ (List.mem_singleton_self _)
  refine ⟨q,go,same,?_⟩
  intro s clear pre a b c input t run
  have entered := (enters body go pre.1).mp run
  refine ⟨CallDiary.complete.mp entered, ?_⟩
  intro log observed
  exact SessionProtocol.protocol (s := afterTail q s) (shared i j) (supplied leaves)
    same clear (next fit pre) input observed f

/-- For the matching endpoints this includes a run for every triple,
not just a condition on completed runs. -/
def Delivers (w : List Program) (arm i j : Bool) (f : Features) (p : Program) :=
  Meets w [] (order arm) [goal] p ∧ TraceOk w [] (order arm) [goal] p ∧
  Visits w arm i j f p ∧
  ∃ log, ∀ a b c, (∃ t, Run w arm p a b c t) ∧ ∀ t, Run w arm p a b c t →
    t.trace = log ∧ t.reg 0 = (a ^^^ b ^^^ c).toNat ∧ t.rip = 3072 ∧ t.reg RSP = 2048

theorem release (high : High w) (link : Linked w (group arm i j i f))
    (selected : findProgram w symbol = some p) : Delivers w arm i j f p := by
  obtain ⟨q,found,fit,_,meet,quiet,_⟩ := delivered link
  rw [selected] at found; cases found
  exact ⟨meet,quiet,visits link selected,allInputs high fit meet quiet⟩

end SessionLink

#print axioms SessionLink.acceptance
#print axioms SessionLink.components
#print axioms SessionLink.chosen
#print axioms SessionLink.enters
#print axioms SessionLink.delivered
#print axioms SessionLink.zeroRun
#print axioms SessionLink.behavior
#print axioms SessionLink.visits
#print axioms SessionLink.release
