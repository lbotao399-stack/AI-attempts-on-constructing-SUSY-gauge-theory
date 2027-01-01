import ActualOldInheritedChosenBasisEnvelope432
import ActualFirstOldComponentRadius432

/-! Exact absolute PHYSICAL exterior radius ρ, not the
relative slot contraction r_L. Numbered prior positive
basis prices retain their actual ρ^degree weights before
the current assigned sum. The original h-radius is a valid
larger choice. No ρ≤1 premise. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {Out:Type}[LinearOrder Out][Fintype Out]

theorem actualOldPhysicalRadius_basis432 (ρ:ℝ)(A:Finset Out):
    actualInputExteriorRadius ρ (actualOutputBasis (O:=Out) A)=ρ^A.card:=by
  classical
  unfold actualInputExteriorRadius actualOutputCoefficient
  simp [Basis.repr_self,Finset.sum_ite_eq']

/-- Canonical exterior collision and degree additivity pay
the actual weighted output mass; no extra number of bases. -/
theorem actualOldPositiveExteriorBasisProduct_weightedMass432
    (ρ:ℝ)(hρ:0≤ρ)(F G:Finset Out→ℝ)(hF:∀A,0≤F A)(hG:∀C,0≤G C):
    (∑B:Finset Out,ρ^B.card*actualOldPositiveExteriorBasisProduct432 F G B)≤
      (∑A:Finset Out,ρ^A.card*F A)*(∑C:Finset Out,ρ^C.card*G C):=by
  classical
  unfold actualOldPositiveExteriorBasisProduct432
  calc
    _=∑A:Finset Out,∑C:Finset Out,F A*G C*
      actualInputExteriorRadius ρ (actualOutputBasis A*actualOutputBasis C):=by
      simp_rw [actualInputExteriorRadius,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro B _
      ring
    _≤∑A:Finset Out,∑C:Finset Out,F A*G C*(ρ^A.card*ρ^C.card):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro C _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hF A) (hG C))
      simpa only [actualOldPhysicalRadius_basis432] using
        actualInputExteriorRadius_mul_le432 ρ hρ (actualOutputBasis A) (actualOutputBasis C)
    _=_:=by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro C _
      ring

end
end Step17Source.Occupied.Marked
