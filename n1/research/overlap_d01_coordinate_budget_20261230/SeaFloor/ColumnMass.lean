import SeaFrames.Result

/-! The full squared Euclidean mass counts every spin, colour and site, with no rank factor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ}

def square (A : Op n) : ℝ := ∑ j, ∑ i, ‖A i j‖ ^ 2

theorem square_nonneg (A : Op n) : 0 ≤ square A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem square_star (A : Op n) : square (star A) = square A := by
  simp only [square,Matrix.star_apply,norm_star]
  exact Finset.sum_comm

theorem square_col (A : Op n) :
    square A = ∑ j, ‖col (fun i => A i j)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

theorem left_square (A B : Op n) :
    square (A * B) ≤ ‖A‖ ^ 2 * square B := by
  rw [square_col,square_col,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (col (fun i => B i j))) _

theorem right_square (A B : Op n) :
    square (A * B) ≤ ‖B‖ ^ 2 * square A := by
  rw [← square_star (A * B),star_mul]
  simpa only [norm_star,square_star] using left_square (star B) (star A)

#print axioms XuGap.SeaFloor.square
#print axioms XuGap.SeaFloor.square_nonneg
#print axioms XuGap.SeaFloor.square_star
#print axioms XuGap.SeaFloor.square_col
#print axioms XuGap.SeaFloor.left_square
#print axioms XuGap.SeaFloor.right_square

end XuGap.SeaFloor
