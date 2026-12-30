import TwistedVacuum.Cell

/-! The adjoint seam is diagonal in the repository's actual color basis. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm


def colorSign (a : Fin 4) (c : Fin 3) : ℝ :=
  if a.val < 2 ∧ a.val ≠ c.val then -1 else 1

def thermalSign (a : Fin 4) (exitSide : Bool) (c : Fin 3) : ℝ :=
  if exitSide then -colorSign a c else 1

theorem thermal_unit (a : Fin 4) (k : Bool) (c : Fin 3) :
    thermalSign a k c * thermalSign a k c = 1 := by
  unfold thermalSign colorSign
  split_ifs <;> norm_num

theorem color_zero (i j : Fin 3) :
    adMatrix (Magnetic.omega 0) i j = if i = j then (colorSign 0 i : ℂ) else 0 := by
  change ((-(1/2:ℝ) * traceReal (colorBasis i * colorBasis 0 * colorBasis j *
    star (colorBasis 0)) : ℝ) : ℂ) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [colorSign,traceReal,colorBasis,Matrix.mul_apply,Matrix.trace,
      Matrix.star_apply,Matrix.vecMul,dotProduct,Matrix.star_eq_conjTranspose,Fin.sum_univ_two]

theorem color_one (i j : Fin 3) :
    adMatrix (Magnetic.omega 1) i j = if i = j then (colorSign 1 i : ℂ) else 0 := by
  change ((-(1/2:ℝ) * traceReal (colorBasis i * colorBasis 1 * colorBasis j *
    star (colorBasis 1)) : ℝ) : ℂ) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [colorSign,traceReal,colorBasis,Matrix.mul_apply,Matrix.trace,
      Matrix.star_apply,Matrix.vecMul,dotProduct,Matrix.star_eq_conjTranspose,Fin.sum_univ_two]

theorem color_diag (a : Fin 4) (i j : Fin 3) :
    adMatrix (Magnetic.omega a) i j = if i = j then (colorSign a i : ℂ) else 0 := by
  have p : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  have e₂ : Magnetic.omega 2 = 1 := rfl
  have e₃ : Magnetic.omega 3 = 1 := rfl
  rcases p with rfl|rfl|rfl|rfl
  · exact color_zero i j
  · exact color_one i j
  · norm_num [e₂,adjoint_one,Matrix.one_apply,colorSign,Fin.reduceFinMk,Fin.val_natCast]
  · have b : ¬ (3 : Fin 4).val < 2 := by decide
    simp [e₃,adjoint_one,Matrix.one_apply,colorSign,b]

#print axioms TwistedVacuum.colorSign
#print axioms TwistedVacuum.thermalSign
#print axioms TwistedVacuum.thermal_unit
#print axioms TwistedVacuum.color_zero
#print axioms TwistedVacuum.color_one
#print axioms TwistedVacuum.color_diag

end TwistedVacuum
end
