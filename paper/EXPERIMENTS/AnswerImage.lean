import AnswerVisits
import SessionImage

/-! The contracts fix what the three operations mean together only
indirectly: by what this particular caller must return. Recover the
premise about all triples from the complete ordinary verdict. -/
namespace AnswerImage
open Ode SessionOrder SessionMeaning SessionProtocol AnswerVisits
open SessionOffer (symbol hop)
open SessionImage (physical)
open Reduction (Slot placedOK placed_link imageAt)

/-- The entire application, with one choice of the programs for all
visits and all inputs. The entry owes Carol just her own formula. -/
structure Service (w : List Program) (d : Bodies) (arm : Bool) : Prop where
  high : HelperDelivery.High w
  operations : Supplied w d arm
  caller : ∃ q, findProgram w "client" = some q ∧ q.code = code arm ∧ q.fits
  outside : ∃ p, findProgram w symbol = some p ∧ p.code = [(0,hop arm)] ∧ p.fits ∧
    Meets w [] (order arm) [goal] p ∧ TraceOk w [] (order arm) [goal] p

variable {w : List Program} {d : Bodies} {arm : Bool} {p : Program} {s t : State}

/-- Erase the three inner definitions from the external guarantee.
Both dictionaries give the same value for the expression in the order. -/
private theorem outside (legal : (order arm).pre p s)
    (ok : (order arm).post (dictionary d) s t) : (order arm).post [goal] s t := by
  obtain ⟨a,b,c,xs⟩ := bytes legal
  obtain ⟨pc,sp,regs,mem,reply,small,_,vec,bound,_⟩ := ok
  refine ⟨pc,sp,regs,mem,?_,small,?_,vec,bound,?_⟩
  · intro e eq
    rw [(reply e eq).unique (formula rfl xs eq)]
    exact formula rfl xs eq
  · simp [order,scalar]
  · simp [order,scalar]

private theorem erase (found : findProgram w symbol = some p)
    (ok : Selected.Entry w [] (dictionary d) symbol (order arm)) :
    p.fits ∧ Meets w [] (order arm) [goal] p ∧
      TraceOk w [] (order arm) [goal] p := by
  obtain ⟨r,find,fit,_,meets,quiet,_⟩ := ok
  rw [found] at find; cases find
  refine ⟨fit,?_,?_⟩
  · intro s load clear legal
    exact runsPlain_mono (fun _ => outside legal) (meets s load clear legal)
  · intro a b la ca pa lb cb pb same
    exact quiet a b la ca pa lb cb pb ((view true arm (dictionary d) a b).mpr
      ((view true arm [goal] a b).mp same))

private theorem exports (ops : List Fn) (done : List (String × Contract)) :
    Substitution.exportsOf ops done = (ops.map fun fn => (fn.name,fn.contract)).reverse ++ done := by
  induction ops generalizing done with
  | nil => rfl
  | cons op ops ih =>
    change Substitution.exportsOf ops ((op.name,op.contract) :: done) = _
    rw [ih]; simp

/-- Only names and contracts are prescribed for the operations. In
particular, their instruction lists and proof records are parameters. -/
theorem certified {job : Job} {ops : List Fn} {door : Fn} {slots : List Slot} {f : Features}
    (empty : job.pieces = []) (terms : job.defs = dictionary d)
    (orderOf : job.fns = ops ++ [client arm f,door])
    (imports : Substitution.exportsOf ops [] = promises arm)
    (name : door.name = symbol) (want : door.contract = order arm)
    (jump : door.code = [(0,hop arm)]) (placed : placedOK (physical job) slots = true)
    (passed : verdictAll job.pieces job.defs job.fns = none) :
    let world := imageAt (physical job) slots
    Linked world job.fns ∧ Service world d arm := by
  let world := imageAt (physical job) slots
  have linked : Linked world job.fns := by
    intro fn member
    apply placed_link placed fn
    rw [← List.take_append_drop 4 job.fns] at member
    exact List.mem_append.mpr (List.mem_append.mp member).symm
  rw [empty,terms] at passed
  have serves (fn : Fn) (atFn : fn ∈ job.fns) := Selected.provide (done := [])
    (fun n c h => by simp [List.lookup] at h) linked passed atFn (Selected.same _ _)
  have atCaller : client arm f ∈ job.fns := by rw [orderOf]; simp
  have atDoor : door ∈ job.fns := by rw [orderOf]; simp
  refine ⟨linked,HelperDelivery.above _ _,?_,linked _ atCaller,?_⟩
  · intro n k lookup
    rw [← imports,exports,List.append_nil] at lookup
    obtain ⟨fn,mem,eq⟩ := List.mem_map.mp (List.mem_reverse.mp (lookup_mem lookup))
    cases eq
    exact serves fn (by rw [orderOf]; exact List.mem_append_left _ mem)
  · obtain ⟨p,find,body,_⟩ := linked door atDoor
    have ok := serves door atDoor
    rw [name,want] at ok
    rw [name] at find
    exact ⟨p,find,body.trans jump,erase find ok⟩

/-- Get a real run for each input, recover its argument record, and
use exactly those intermediate storage values. Neither a joint law nor
any other message length occurs in the premises. -/
theorem Service.triples (h : Service w d arm) (f : Features) : OneAnswer.Triples (steps d) := by
  obtain ⟨p,_,jump,fit,meets,quiet⟩ := h.outside
  obtain ⟨q,clientAt,body,fits⟩ := h.caller
  obtain ⟨_,works⟩ := allInputs h.high fit meets quiet
  intro a b c
  obtain ⟨_,clear,pre⟩ := legal h.high fit arm a b c
  obtain ⟨⟨t,run⟩,result⟩ := works a b c
  have expected := (result t run).2.1
  let s := entry arm p a b c
  have atClient : (order arm).pre q (afterTail q s) := by
    obtain ⟨_,regs,sp,limit,_,rest⟩ := (ready true arm p s).mp pre
    exact (ready true arm q _).mpr ⟨rfl,regs,sp,limit,fits,rest⟩
  have entered := (SessionLink.enters (s := s) jump clientAt rfl).mp run
  obtain ⟨log,record⟩ := (CallDiary.complete (args := argRegs arm)).mp entered
  obtain ⟨i,j,k,_,first,left,right,last⟩ := recover (s := afterTail q s) h.operations body
    clear atClient (registers arm p a b c).1 record expected f
  exact ⟨i,j,first,left,k,right,last⟩

/-- A criterion for this library, without naming its encoding. It does
not answer which library the caller selected. -/
theorem Service.criterion (h : Service w d arm) (f : Features) :
    Qualifies d ↔ OneAnswer.Probe (steps d) 0 := by
  rw [← OneAnswer.qualify (determined d) (h.triples f)]
  exact exists_congr fun R => (law d R).symm

end AnswerImage

#print axioms AnswerImage.certified
#print axioms AnswerImage.Service.triples
#print axioms AnswerImage.Service.criterion
