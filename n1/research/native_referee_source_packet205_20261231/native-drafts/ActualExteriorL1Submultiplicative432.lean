import ActualFullSelectedVectorGuardedMagnitudeIntegrated432
import OriginalActualWickAllOutputBound851
import Mathlib.Data.Finset.Sort

/-! Original actual weighted exterior coefficient ℓ1 algebra norm.
Use the genuine actual signed output basis and canonical collision
read; a basis product has total coordinate mass ≤1, no target-count
factor. Arbitrary products/log/corrections use this same coefficient
norm (h-scaling already in generated coefficients). Source-only. -/
noncomputable section
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualWickGeneratedBase851
open scoped BigOperators
variable {O:Type*}[LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)

def actualExteriorL1 (F:Ext):ℝ:=∑out:Finset O,‖actualOutputCoefficient out F‖

theorem actualExteriorL1_nonneg (F:Ext):0≤actualExteriorL1 F:=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)

theorem actualBasisAllTargetsProduct (A B:Finset O):
    actualExteriorL1 ((actualOutputBasis (O:=O)) A*(actualOutputBasis (O:=O)) B)≤1:=by
  classical
  have hA:actualOutputBasis (O:=O) A=openProduct (signedBasis O) A.sort:=by
    simpa using actualSortedOpenBasis A.sort (Finset.sortedLT_sort A)
  have hB:actualOutputBasis (O:=O) B=openProduct (signedBasis O) B.sort:=by
    simpa using actualSortedOpenBasis B.sort (Finset.sortedLT_sort B)
  rw [hA,hB]
  have hword:openProduct (signedBasis O) A.sort*openProduct (signedBasis O) B.sort=
      openProduct (signedBasis O) (A.sort++B.sort):=by
    simp only [actualOpenProductList,List.map_append,List.prod_append]
  rw [hword]
  exact actualCanonicalAllTargets (A.sort++B.sort)

theorem actualBasisExpansion (F:Ext):
    (∑A:Finset O,actualOutputCoefficient A F • actualOutputBasis A)=F:=by
  classical
  exact (actualOutputBasis (O:=O)).sum_repr F

theorem actualExteriorProductCoefficient (F G:Ext)(out:Finset O):
    actualOutputCoefficient out (F*G)=
      ∑A:Finset O,∑B:Finset O,(actualOutputCoefficient A F*actualOutputCoefficient B G)*
        actualOutputCoefficient out (actualOutputBasis A*actualOutputBasis B):=by
  classical
  have he:F*G=∑A:Finset O,∑B:Finset O,
      (actualOutputCoefficient A F*actualOutputCoefficient B G) •
        (actualOutputBasis A*actualOutputBasis B):=by
    conv_lhs=>rw [←actualBasisExpansion F,←actualBasisExpansion G]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,smul_mul_smul_comm]
  rw [he]
  simp [map_sum,map_smul,smul_eq_mul]

/-- No target or volume cardinality loss in multiplying actual
generated exterior coefficient arrays. -/
theorem actualExteriorL1_mul_le (F G:Ext):
    actualExteriorL1 (F*G)≤actualExteriorL1 F*actualExteriorL1 G:=by
  classical
  unfold actualExteriorL1
  calc
    _≤∑out:Finset O,∑A:Finset O,∑B:Finset O,
      (‖actualOutputCoefficient A F‖*‖actualOutputCoefficient B G‖)*
        ‖actualOutputCoefficient out (actualOutputBasis A*actualOutputBasis B)‖:=by
      apply Finset.sum_le_sum
      intro out _
      rw [actualExteriorProductCoefficient]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro A _
      simpa only [norm_mul] using
        (norm_sum_le (Finset.univ:Finset (Finset O))
          (fun B=> (actualOutputCoefficient A F*actualOutputCoefficient B G)*
            actualOutputCoefficient out (actualOutputBasis A*actualOutputBasis B)))
    _=∑A:Finset O,∑B:Finset O,
      (‖actualOutputCoefficient A F‖*‖actualOutputCoefficient B G‖)*
        actualExteriorL1 (actualOutputBasis A*actualOutputBasis B):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
      simp only [actualExteriorL1,Finset.mul_sum]
    _≤∑A:Finset O,∑B:Finset O,
      ‖actualOutputCoefficient A F‖*‖actualOutputCoefficient B G‖:=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      exact (mul_le_mul_of_nonneg_left (actualBasisAllTargetsProduct A B) (by positivity)).trans_eq (mul_one _)
    _=_:=by rw [Finset.sum_mul];simp_rw [Finset.mul_sum]

end XuGap.ActualExteriorCoefficientRead851
#print axioms XuGap.ActualExteriorCoefficientRead851.actualBasisAllTargetsProduct
#print axioms XuGap.ActualExteriorCoefficientRead851.actualExteriorL1_mul_le
