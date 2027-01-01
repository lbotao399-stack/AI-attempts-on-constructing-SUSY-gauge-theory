import ActualOldExternalEvenBankCommutativity432

/-! Actual marked external subset product: exact associativity
via its one true disjoint intermediate union, and total-even
closure via actual physical exterior word degree. Source-only. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)
local notation "Bank"=>Finset E→Ext

theorem actualOldExteriorParityMul432(p q:ℕ)(F G:Ext)
    (hF:actualOldExteriorParity432 p F)(hG:actualOldExteriorParity432 q G):
    actualOldExteriorParity432 (p+q) (F*G):=by
  intro C hC
  by_contra hpar
  apply hC
  rw [actualExteriorProductCoefficient]
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro B _
  by_cases ha:actualOutputCoefficient A F=0
  · simp [ha]
  by_cases hb:actualOutputCoefficient B G=0
  · simp [hb]
  have hzero:actualOutputCoefficient C
      ((actualOutputBasis (O:=O)) A*actualOutputBasis B)=0:=by
    by_contra hn
    apply hpar
    rw [actualOldCanonicalBasisProductDegree432 A B C hn,Nat.add_mod,
      hF A ha,hG B hb,←Nat.add_mod]
  simp [hzero]

theorem actualOldOddMarkCountUnion432(odd:E→Bool)(I J:Finset E)(h:Disjoint I J):
    actualOldOddMarkCount432 odd (I∪J)=actualOldOddMarkCount432 odd I+
      actualOldOddMarkCount432 odd J:=by
  unfold actualOldOddMarkCount432
  exact Finset.sum_union h

theorem actualOldEvenTotalBankProduct432(odd:E→Bool)(F G:Bank)
    (hF:actualOldEvenTotalBank432 odd F)(hG:actualOldEvenTotalBank432 odd G):
    actualOldEvenTotalBank432 odd (actualEvaluatedExternalProduct odd F G):=by
  intro S C hn
  by_contra hpar
  apply hn
  unfold actualEvaluatedExternalProduct
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro I _
  apply Finset.sum_eq_zero
  intro J _
  by_cases h:Disjoint I J∧I∪J=S
  · rw [if_pos h,map_smul,smul_eq_mul]
    have hzero:actualOutputCoefficient C (F I*G J)=0:=by
      by_contra hne
      apply hpar
      rw [←h.2,actualOldOddMarkCountUnion432 odd I J h.1]
      exact actualOldExteriorParityMul432 _ _ _ _ (hF I) (hG J) C hne
    simp [hzero]
  · simp [h]

def actualOldExternalTripleValid432(I J K S:Finset E):Prop:=
  Disjoint I J∧Disjoint I K∧Disjoint J K∧I∪J∪K=S

def actualOldExternalTripleProduct432(odd:E→Bool)(F G H:Bank)(S:Finset E):Ext:=
  ∑I:Finset E,∑J:Finset E,∑K:Finset E,
    if actualOldExternalTripleValid432 I J K S then
      (actualExternalProductSign odd I J*actualExternalProductSign odd (I∪J) K)•
        ((F I*G J)*H K) else 0

theorem actualOldExternalLeftExpand432(odd:E→Bool)(F G H:Bank)(S:Finset E):
    actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd F G) H S=
      actualOldExternalTripleProduct432 odd F G H S:=by
  classical
  unfold actualEvaluatedExternalProduct actualOldExternalTripleProduct432
  have hlocal(U K:Finset E):
      (if Disjoint U K∧U∪K=S then actualExternalProductSign odd U K•
        ((∑I:Finset E,∑J:Finset E,
          if Disjoint I J∧I∪J=U then actualExternalProductSign odd I J•(F I*G J) else 0)*H K) else 0)=
      ∑I:Finset E,∑J:Finset E,
        if (Disjoint U K∧U∪K=S)∧(Disjoint I J∧I∪J=U) then
          (actualExternalProductSign odd I J*actualExternalProductSign odd U K)•
            ((F I*G J)*H K) else 0:=by
    by_cases h:Disjoint U K∧U∪K=S
    · simp only [h,if_true,true_and,Finset.sum_mul,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      split <;> simp [smul_mul_assoc,smul_smul,mul_comm]
    · simp [h]
  simp_rw [hlocal]
  -- Explicit finite interchange, retaining each physical I,J,K and U.
  let F4:=fun (U K I J:Finset E)=>
    if (Disjoint U K∧U∪K=S)∧(Disjoint I J∧I∪J=U) then
      (actualExternalProductSign odd I J*actualExternalProductSign odd U K)•
        ((F I*G J)*H K) else 0
  have hperm:(∑U:Finset E,∑K:Finset E,∑I:Finset E,∑J:Finset E,F4 U K I J)=
      ∑I:Finset E,∑J:Finset E,∑K:Finset E,∑U:Finset E,F4 U K I J:=by
    calc
      _=∑U:Finset E,∑I:Finset E,∑K:Finset E,∑J:Finset E,F4 U K I J:=by
        apply Finset.sum_congr rfl;intro U _;exact Finset.sum_comm
      _=∑I:Finset E,∑U:Finset E,∑K:Finset E,∑J:Finset E,F4 U K I J:=Finset.sum_comm
      _=∑I:Finset E,∑U:Finset E,∑J:Finset E,∑K:Finset E,F4 U K I J:=by
        apply Finset.sum_congr rfl;intro I _
        apply Finset.sum_congr rfl;intro U _;exact Finset.sum_comm
      _=∑I:Finset E,∑J:Finset E,∑U:Finset E,∑K:Finset E,F4 U K I J:=by
        apply Finset.sum_congr rfl;intro I _;exact Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl;intro I _
        apply Finset.sum_congr rfl;intro J _;exact Finset.sum_comm
  change (∑U:Finset E,∑K:Finset E,∑I:Finset E,∑J:Finset E,F4 U K I J)=_
  rw [hperm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro K _
  unfold F4
  rw [Finset.sum_eq_single (I∪J)]
  · simp [actualOldExternalTripleValid432,Finset.disjoint_union_left,and_assoc,and_left_comm]
  · intro U _ hn
    simp [hn,Ne.symm hn]
  · simp

theorem actualOldExternalRightExpand432(odd:E→Bool)(F G H:Bank)(S:Finset E):
    actualEvaluatedExternalProduct odd F (actualEvaluatedExternalProduct odd G H) S=
      actualOldExternalTripleProduct432 odd F G H S:=by
  classical
  unfold actualEvaluatedExternalProduct actualOldExternalTripleProduct432
  have hlocal(I U:Finset E):
      (if Disjoint I U∧I∪U=S then actualExternalProductSign odd I U•
        (F I*(∑J:Finset E,∑K:Finset E,
          if Disjoint J K∧J∪K=U then actualExternalProductSign odd J K•(G J*H K) else 0)) else 0)=
      ∑J:Finset E,∑K:Finset E,
        if (Disjoint I U∧I∪U=S)∧(Disjoint J K∧J∪K=U) then
          (actualExternalProductSign odd J K*actualExternalProductSign odd I U)•
            ((F I*G J)*H K) else 0:=by
    by_cases h:Disjoint I U∧I∪U=S
    · simp only [h,if_true,true_and,Finset.mul_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro K _
      split <;> simp [mul_smul_comm,smul_smul,mul_comm,mul_assoc]
    · simp [h]
  simp_rw [hlocal]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  rw [Finset.sum_eq_single (J∪K)]
  · by_cases h:actualOldExternalTripleValid432 I J K S
    · obtain ⟨hij,hik,hjk,hS⟩:=h
      have hi:Disjoint I (J∪K):=Finset.disjoint_union_right.mpr ⟨hij,hik⟩
      simp [hi,hjk,←Finset.union_assoc,hS,h,
        ←actualOldExternalSignCocycle432 odd I J K hij hjk]
    · simp [actualOldExternalTripleValid432,Finset.disjoint_union_right,
        ←Finset.union_assoc,and_assoc,and_left_comm] at h
      simp [h,actualOldExternalTripleValid432,Finset.disjoint_union_right,
        ←Finset.union_assoc,and_assoc,and_left_comm]
  · intro U _ hn
    simp [hn,Ne.symm hn]
  · simp

theorem actualOldExternalBankAssoc432(odd:E→Bool)(F G H:Bank):
    actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd F G) H=
      actualEvaluatedExternalProduct odd F (actualEvaluatedExternalProduct odd G H):=by
  funext S
  rw [actualOldExternalLeftExpand432,actualOldExternalRightExpand432]

end
end Step17Source.Occupied.HardTwo
