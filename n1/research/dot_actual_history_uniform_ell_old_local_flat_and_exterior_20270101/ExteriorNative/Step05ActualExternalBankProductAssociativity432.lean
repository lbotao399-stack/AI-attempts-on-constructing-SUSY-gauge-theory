import Step05ActualEvenExternalBankProductClosure432
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact associativity of original external bank product via one
ordered disjoint triple of marker labels and actual sign cocycle. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)

def actualExternalLeftFour432 (odd:E→Bool)(F G H:Finset E→Ext)
    (S A K I J:Finset E):Ext:=
  if (Disjoint A K ∧ A∪K=S) ∧ (Disjoint I J ∧ I∪J=A) then
    actualExternalProductSign odd A K •
      ((actualExternalProductSign odd I J • (F I*G J))*H K)
  else 0

theorem actualExternalLeftExpand432 (odd:E→Bool)(F G H:Finset E→Ext)(S:Finset E):
    actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd F G) H S=
      ∑A:Finset E,∑K:Finset E,∑I:Finset E,∑J:Finset E,
        actualExternalLeftFour432 odd F G H S A K I J:=by
  classical
  unfold actualEvaluatedExternalProduct
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro K _
  by_cases h:Disjoint A K∧A∪K=S
  · rw [if_pos h]
    simp_rw [Finset.sum_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro J _
    by_cases h':Disjoint I J∧I∪J=A <;>
      simp [actualExternalLeftFour432,h,h']
  · simp [actualExternalLeftFour432,h]

theorem actualExternalLeftTriple432 (odd:E→Bool)(F G H:Finset E→Ext)(S:Finset E):
    actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd F G) H S=
      ∑I:Finset E,∑J:Finset E,∑K:Finset E,
        actualExternalLeftFour432 odd F G H S (I∪J) K I J:=by
  classical
  rw [actualExternalLeftExpand432]
  calc
    _=∑K:Finset E,∑A:Finset E,∑I:Finset E,∑J:Finset E,
      actualExternalLeftFour432 odd F G H S A K I J:=Finset.sum_comm
    _=∑K:Finset E,∑I:Finset E,∑J:Finset E,∑A:Finset E,
      actualExternalLeftFour432 odd F G H S A K I J:=by
        apply Finset.sum_congr rfl
        intro K _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.sum_comm]
    _=∑I:Finset E,∑J:Finset E,∑K:Finset E,∑A:Finset E,
      actualExternalLeftFour432 odd F G H S A K I J:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro K _
      apply Finset.sum_eq_single (I∪J)
      · intro A _ h
        simp [actualExternalLeftFour432,Ne.symm h]
      · simp

def actualExternalRightFour432 (odd:E→Bool)(F G H:Finset E→Ext)
    (S I A J K:Finset E):Ext:=
  if (Disjoint I A ∧ I∪A=S) ∧ (Disjoint J K ∧ J∪K=A) then
    actualExternalProductSign odd I A •
      (F I*(actualExternalProductSign odd J K • (G J*H K)))
  else 0

theorem actualExternalRightExpand432 (odd:E→Bool)(F G H:Finset E→Ext)(S:Finset E):
    actualEvaluatedExternalProduct odd F (actualEvaluatedExternalProduct odd G H) S=
      ∑I:Finset E,∑A:Finset E,∑J:Finset E,∑K:Finset E,
        actualExternalRightFour432 odd F G H S I A J K:=by
  classical
  unfold actualEvaluatedExternalProduct
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro A _
  by_cases h:Disjoint I A∧I∪A=S
  · rw [if_pos h]
    simp_rw [Finset.mul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro J _
    apply Finset.sum_congr rfl
    intro K _
    by_cases h':Disjoint J K∧J∪K=A <;>
      simp [actualExternalRightFour432,h,h']
  · simp [actualExternalRightFour432,h]

theorem actualExternalRightTriple432 (odd:E→Bool)(F G H:Finset E→Ext)(S:Finset E):
    actualEvaluatedExternalProduct odd F (actualEvaluatedExternalProduct odd G H) S=
      ∑I:Finset E,∑J:Finset E,∑K:Finset E,
        actualExternalRightFour432 odd F G H S I (J∪K) J K:=by
  classical
  rw [actualExternalRightExpand432]
  calc
    _=∑I:Finset E,∑J:Finset E,∑K:Finset E,∑A:Finset E,
      actualExternalRightFour432 odd F G H S I A J K:=by
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro J _
        rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro K _
      apply Finset.sum_eq_single (J∪K)
      · intro A _ h
        simp [actualExternalRightFour432,Ne.symm h]
      · simp

theorem actualEvaluatedExternalProductAssoc432 (odd:E→Bool)(F G H:Finset E→Ext)(S:Finset E):
    actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd F G) H S=
      actualEvaluatedExternalProduct odd F (actualEvaluatedExternalProduct odd G H) S:=by
  classical
  rw [actualExternalLeftTriple432,actualExternalRightTriple432]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro K _
  have hiff:((Disjoint (I∪J) K∧(I∪J)∪K=S)∧(Disjoint I J∧I∪J=I∪J))↔
      ((Disjoint I (J∪K)∧I∪(J∪K)=S)∧(Disjoint J K∧J∪K=J∪K)):=by
    simp [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.union_assoc,
      and_assoc,and_left_comm,and_comm]
  unfold actualExternalLeftFour432 actualExternalRightFour432
  by_cases h: (Disjoint (I∪J) K∧(I∪J)∪K=S)∧(Disjoint I J∧I∪J=I∪J)
  · rw [if_pos h,if_pos (hiff.mp h)]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_assoc]
    have hcross:=actualExternalCrossCount_assoc432 odd I J K h.2.1
      (Finset.disjoint_union_left.mp h.1.1).2
    unfold actualExternalProductSign
    rw [←pow_add,←pow_add,add_comm (actualExternalCrossCount odd (I∪J) K),
      add_comm (actualExternalCrossCount odd I (J∪K)) ,hcross]
  · rw [if_neg h,if_neg (fun hh=>h (hiff.mpr hh))]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEvaluatedExternalProductAssoc432

