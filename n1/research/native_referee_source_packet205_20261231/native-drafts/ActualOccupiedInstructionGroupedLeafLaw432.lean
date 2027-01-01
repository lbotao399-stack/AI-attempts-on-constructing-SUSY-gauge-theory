import ActualOccupiedInstructionComponentSeparation432
import Mathlib.Data.Complex.BigOperators

/-! Original actual cyclic instruction law: group complete retained
RUNS by physical graph components. Different runs may belong to the
same component; arbitrary joint test within each component allowed.
The leaf law is product across genuine deleted gaps only. Site color
law remains correlated inside runs. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairColorWord851
open scoped BigOperators

def actualInstructionLeafIndex : {q:ℕ}→GapTree q→Type
  | _,.leaf _=>Unit
  | _,.join _ _ a b=>actualInstructionLeafIndex a⊕actualInstructionLeafIndex b

instance {q:ℕ}(t:GapTree q):Fintype (actualInstructionLeafIndex t):=by
  induction t with
  | leaf=>unfold actualInstructionLeafIndex;infer_instance
  | join m n a b ha hb=>unfold actualInstructionLeafIndex;infer_instance
instance {q:ℕ}(t:GapTree q):DecidableEq (actualInstructionLeafIndex t):=Classical.decEq _

def actualInstructionLeafLength : {q:ℕ}→(t:GapTree q)→actualInstructionLeafIndex t→ℕ
  | _,.leaf n,_=>n
  | _,.join _ _ a b,.inl i=>actualInstructionLeafLength a i
  | _,.join _ _ a b,.inr i=>actualInstructionLeafLength b i

/-- Flatten only genuinely separated retained RUNS, not their
individual correlated color sites. -/
def actualInstructionLeafEquiv : {q:ℕ}→(t:GapTree q)→
    LeafWords t≃(∀i:actualInstructionLeafIndex t,Words (actualInstructionLeafLength t i))
  | _,.leaf n=>
    {toFun:=fun w _=>w
     invFun:=fun x=>x ()
     left_inv:=fun _=>rfl
     right_inv:=fun x=>by funext i;cases i;rfl}
  | _,.join _ _ a b=>
    {toFun:=fun w i=>match i with
      | .inl j=>actualInstructionLeafEquiv a w.1 j
      | .inr j=>actualInstructionLeafEquiv b w.2 j
     invFun:=fun x=>((actualInstructionLeafEquiv a).symm (fun i=>x (.inl i)),
       (actualInstructionLeafEquiv b).symm (fun i=>x (.inr i)))
     left_inv:=fun w=>by
       apply Prod.ext
       · exact (actualInstructionLeafEquiv a).symm_apply_apply w.1
       · exact (actualInstructionLeafEquiv b).symm_apply_apply w.2
     right_inv:=fun x=>by
       funext i
       cases i with
       | inl j=>exact congrFun ((actualInstructionLeafEquiv a).apply_symm_apply (fun i=>x (.inl i))) j
       | inr j=>exact congrFun ((actualInstructionLeafEquiv b).apply_symm_apply (fun i=>x (.inr i))) j}

theorem actualInstructionLeafLawProduct {q:ℕ}(t:GapTree q)(w:LeafWords t):
    leafLaw t w=
      ∏i:actualInstructionLeafIndex t,openLaw (actualInstructionLeafLength t i)
        (actualInstructionLeafEquiv t w i):=by
  classical
  induction t with
  | leaf n=>simp [actualInstructionLeafIndex,actualInstructionLeafLength,actualInstructionLeafEquiv,leafLaw]
  | join m n a b ha hb=>
    change leafLaw a w.1*leafLaw b w.2=_
    rw [ha,hb]
    rw [Fintype.prod_sum_type]
    rfl

section Grouped
variable {q:ℕ}(t:GapTree q)
variable {C:Type*}[Fintype C][DecidableEq C]
variable (p:actualInstructionLeafIndex t→C)

abbrev RunFiber (c:C):={i:actualInstructionLeafIndex t // p i=c}
abbrev RunWord (c:C):=∀i:RunFiber t p c,Words (actualInstructionLeafLength t i.1)

def actualInstructionGroupedLaw (c:C)(x:RunWord t p c):ℂ:=
  ∏i:RunFiber t p c,(openLaw (actualInstructionLeafLength t i.1) (x i):ℂ)

/-- Actual entire cyclic word law, arbitrary test on all its retained
run leaves grouped by component. One group may include arbitrarily
interleaved runs; theorem is still true because strict deletion
produces joint leaf law, not just pairwise correlations. -/
theorem actualInstructionCyclicGroupedTest (hq:0<q)(f:∀c:C,RunWord t p c→ℂ):
    (∑w:Words(q+1),(cycLaw (q+1) w:ℂ)*
      ∏c:C,f c (fun i=>actualInstructionLeafEquiv t (leafRead t (Fin.tail w)) i.1))=
      ∏c:C,∑x:RunWord t p c,actualInstructionGroupedLaw t p c x*f c x:=by
  classical
  rw [actualComplexCyclicLeafTest hq t]
  let e:=actualInstructionLeafEquiv t
  have he:
      (∑u:LeafWords t,(leafLaw t u:ℂ)*∏c:C,f c (fun i=>e u i.1))=
      ∑x:(∀i:actualInstructionLeafIndex t,Words (actualInstructionLeafLength t i)),
        (∏i:actualInstructionLeafIndex t,(openLaw (actualInstructionLeafLength t i) (x i):ℂ))*
          ∏c:C,f c (fun i=>x i.1):=by
    apply Fintype.sum_equiv e
    intro u
    rw [actualInstructionLeafLawProduct t u]
    push_cast
    rfl
  rw [he]
  let E:=Equiv.sigmaFiberEquiv p
  let X:=fun i:actualInstructionLeafIndex t=>Words (actualInstructionLeafLength t i)
  let split:(∀c:C,RunWord t p c)≃(∀i:actualInstructionLeafIndex t,X i):=
    (Equiv.piCurry (fun _ i=>X i.1)).symm.trans (Equiv.piCongrLeft X E)
  have hs:
      (∑x:(∀i:actualInstructionLeafIndex t,X i),
        (∏i:actualInstructionLeafIndex t,(openLaw (actualInstructionLeafLength t i) (x i):ℂ))*
        ∏c:C,f c (fun i=>x i.1))=
      ∑x:(∀c:C,RunWord t p c),∏c:C,actualInstructionGroupedLaw t p c (x c)*f c (x c):=by
    symm
    apply Fintype.sum_equiv split
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold actualInstructionGroupedLaw
      rw [←Fintype.prod_sigma]
      simpa [split,E,Equiv.piCongrLeft_apply_apply] using
        (E.prod_comp (fun i=>(openLaw (actualInstructionLeafLength t i) ((split x) i):ℂ)))
    · rfl
  rw [hs,←Fintype.prod_sum]

end Grouped
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualInstructionCyclicGroupedTest
