import SelectedSector.FiniteCalibration

/-! Transport backwards by the actual two by two current matrix L^4 M. Keep the full Frobenius square. At the limit L^7 times the square is two, leaving room for four. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def rowSize (x : Fin 2 → ℂ) := ‖x 0‖^2 + ‖x 1‖^2

def matrixSize (A : Matrix (Fin 2) (Fin 2) ℂ) := rowSize (A 0) + rowSize (A 1)

theorem row_action (x y : Fin 2 → ℂ) :
    ‖x 0*y 0+x 1*y 1‖^2 ≤ rowSize x * rowSize y := by
  have h := norm_add_le (x 0*y 0) (x 1*y 1)
  rw [norm_mul,norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  unfold rowSize
  linarith only [sq_nonneg (‖x 0‖*‖y 1‖-‖x 1‖*‖y 0‖)]

theorem rowSize_nonneg (x : Fin 2 → ℂ) : 0 ≤ rowSize x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem transfer_action (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ)
    (L : ℝ) : rowSize ((L^4:ℝ) • A.mulVec x) ≤ L^8*matrixSize A*rowSize x := by
  have h : rowSize (A.mulVec x) ≤ matrixSize A*rowSize x := by
    rw [matrixSize,add_mul]
    simpa only [rowSize,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      add_le_add (row_action (A 0) x) (row_action (A 1) x)
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  simp only [rowSize,Pi.smul_apply,norm_smul,Real.norm_eq_abs,sq_abs,mul_pow]
  ring

#print axioms XuGap.SelectedSector.rowSize
#print axioms XuGap.SelectedSector.matrixSize
#print axioms XuGap.SelectedSector.row_action
#print axioms XuGap.SelectedSector.rowSize_nonneg
#print axioms XuGap.SelectedSector.transfer_action
end XuGap.SelectedSector
