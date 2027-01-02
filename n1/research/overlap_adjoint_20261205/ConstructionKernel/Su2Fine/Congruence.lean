import Su2Fine.Poincare
import Su2Iteration.Bilinear

/-! Rectangular pullback of the quadratic action. Its order of multiplication is the one fixed by the original plus-sign Majorana convention. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem rectangular_pair (M N : Matrix (Slot n) (Slot l) ℂ) :
    quadratic (Mᵀ * N) = ∑ i, gen (M i) * gen (N i) := by
  have h (i : Slot l) : (Mᵀ * N) i = (Mᵀ i) ᵥ* N := rfl
  rw [quadratic]
  simp only [h,← gen_rows,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : M j = ∑ i, M j i • ((Pi.single i 1 : Test (Slot l))) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = gen (∑ i, M j i • (Pi.single i 1 : Test (Slot l))) * gen (N j) := by
      simp only [gen,map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
    _ = _ := by rw [← he]

theorem pull_quadratic (M : Matrix (Slot n) (Slot l) ℂ) (A : Op n) :
    ExteriorAlgebra.map M.vecMulLinear (quadratic A) = quadratic (Mᵀ * A * M) := by
  rw [Matrix.mul_assoc,rectangular_pair,quadratic,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,gen,gen,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,
    Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,Matrix.single_vecMul,one_smul]
  rfl

theorem minus_pull (M : Matrix (Slot n) (Slot l) ℂ) (A : Op n) :
    ExteriorAlgebra.map (-M.vecMulLinear) (quadratic A) = quadratic (Mᵀ * A * M) := by
  have he : -M.vecMulLinear = (-M).vecMulLinear := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.neg_apply,Matrix.vecMulLinear_apply,Matrix.vecMul_neg]
  rw [he,pull_quadratic,Matrix.transpose_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

end XuGap.Su2Construction.Fine
end
