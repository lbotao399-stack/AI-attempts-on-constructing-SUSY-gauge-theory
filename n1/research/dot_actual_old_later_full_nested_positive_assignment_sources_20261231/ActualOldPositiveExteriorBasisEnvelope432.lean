import ActualOldChronologicalInheritedPositivePartitionMass432
import ActualExteriorL1Submultiplicative432

/-! Common positive basis envelope for actual earlier old
physical exterior fields. This is stronger than a bound of
each chart's L1: every actual canonical basis coefficient
has its own positive source price BEFORE taking any chart
supremum or summing output bases. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {Out:Type}[LinearOrder Out][Fintype Out]
local notation "Ext" => ExteriorAlgebra ℂ (Out→₀ℂ)

def actualOldPositiveExteriorBasisProduct432
    (F G:Finset Out→ℝ)(B:Finset Out):ℝ:=
  ∑A:Finset Out,∑C:Finset Out,
    F A*G C*‖actualOutputCoefficient B (actualOutputBasis A*actualOutputBasis C)‖

theorem actualOldPositiveExteriorBasisProduct_nonneg432
    (F G:Finset Out→ℝ)(hF:∀A,0≤F A)(hG:∀C,0≤G C)(B:Finset Out):
    0≤actualOldPositiveExteriorBasisProduct432 F G B:=by
  unfold actualOldPositiveExteriorBasisProduct432
  exact Finset.sum_nonneg fun A _=>Finset.sum_nonneg fun C _=>
    mul_nonneg (mul_nonneg (hF A) (hG C)) (norm_nonneg _)

theorem actualOldPositiveExteriorBasisProduct_bound432
    (f g:Ext)(F G:Finset Out→ℝ)
    (hF:∀A,‖actualOutputCoefficient A f‖≤F A)
    (hG:∀C,‖actualOutputCoefficient C g‖≤G C)(B:Finset Out):
    ‖actualOutputCoefficient B (f*g)‖≤actualOldPositiveExteriorBasisProduct432 F G B:=by
  classical
  rw [actualExteriorProductCoefficient]
  unfold actualOldPositiveExteriorBasisProduct432
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro A _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro C _
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hF A) (hG C) (norm_nonneg _) ((norm_nonneg _).trans (hF A)))
    (norm_nonneg _)

/-- The actual canonical physical basis multiplication has
all-target mass≤1, including collisions. Thus this positive
basis envelope has no output dimension/target count. -/
theorem actualOldPositiveExteriorBasisProduct_mass432
    (F G:Finset Out→ℝ)(hF:∀A,0≤F A)(hG:∀C,0≤G C):
    (∑B:Finset Out,actualOldPositiveExteriorBasisProduct432 F G B)≤
      (∑A:Finset Out,F A)*(∑C:Finset Out,G C):=by
  classical
  unfold actualOldPositiveExteriorBasisProduct432
  calc
    _=∑A:Finset Out,∑C:Finset Out,F A*G C*
      actualExteriorL1 (actualOutputBasis A*actualOutputBasis C):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
      simp [actualExteriorL1,Finset.mul_sum]
    _≤∑A:Finset Out,∑C:Finset Out,F A*G C:=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro C _
      exact (mul_le_mul_of_nonneg_left (actualBasisAllTargetsProduct A C)
        (mul_nonneg (hF A) (hG C))).trans_eq (mul_one _)
    _=_:=by rw [Finset.sum_mul];simp_rw [Finset.mul_sum]

end
end Step17Source.Occupied.Marked
