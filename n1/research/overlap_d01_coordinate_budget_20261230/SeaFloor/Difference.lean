import SeaFloor.ColumnMass

/-! Hilbert–Schmidt estimates for a difference and a commutator against a bounded matrix. -/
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

theorem square_sub (A B : Op n) :
    square (A - B) ≤ 2 * (square A + square B) := by
  simp only [square,Matrix.sub_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A i j) (B i j)) 2).trans
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem square_comm (A H : Op n) :
    square (A * H - H * A) ≤ 4 * ‖H‖ ^ 2 * square A := by
  apply (square_sub _ _).trans
  linarith only [right_square A H,left_square H A]

theorem square_smul (z : ℂ) (A : Op n) : square (z • A) = ‖z‖^2 * square A := by
  simp only [square,Matrix.smul_apply,norm_smul,mul_pow,Finset.mul_sum]

theorem square_unitary (V A : Op n) (h : star V * V = 1) :
    square (V * A) = square A := by
  rw [square_col,square_col]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun t : ℝ => t^2) (unit_length V h (col (fun i => A i j)))

#print axioms XuGap.SeaFloor.square_sub
#print axioms XuGap.SeaFloor.square_comm
#print axioms XuGap.SeaFloor.square_smul
#print axioms XuGap.SeaFloor.square_unitary

end XuGap.SeaFloor
