import LatticeDag.PeriodicAlgebra
import XuGap.ActualU2FlatKinetic

/-! The two adjoint seams at the original flat field. The diagonal calculations follow Periodic.omega_comm. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

/-- Each colour has a seam which acts by minus one on it. -/
def axis (a : Fin 3) : Fin 4 := if a = 0 then 1 else 0

theorem negative_seam (a b : Fin 3) :
    adMatrix (Magnetic.omega (axis a)) a b = -(1 : Mat3) a b := by
  have d0 : adMatrix Magnetic.omega0 = Matrix.diagonal ![1, -1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 0 * colorBasis j * star (colorBasis 0)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have d1 : adMatrix Magnetic.omega1 = Matrix.diagonal ![-1, 1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 1 * colorBasis j * star (colorBasis 1)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  fin_cases a
  · change adMatrix Magnetic.omega1 0 b = _
    rw [d1]
    fin_cases b <;> simp [Matrix.one_apply]
  · change adMatrix Magnetic.omega0 1 b = _
    rw [d0]
    fin_cases b <;> simp [Matrix.one_apply]
  · change adMatrix Magnetic.omega0 2 b = _
    rw [d0]
    fin_cases b <;> simp [Matrix.one_apply]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem step_row (a b : Fin 3) (x : Site n) :
    adMatrix (step x (axis a)) a b = spinSeam x (axis a) * (1 : Mat3) a b := by
  unfold step spinSeam
  split
  · rw [negative_seam, neg_one_mul]
  · rw [adjoint_one, one_mul]

theorem flat_row (a : Fin 3) (x : Site n) (s : Fin 4) (j : Slot n) :
    Magnetic.shift (identityConfig n) (axis a) (x, s, a) j =
      if j = (advance x (axis a), s, a) then spinSeam x (axis a) else 0 := by
  obtain ⟨y,t,b⟩ := j
  unfold Magnetic.shift
  simp only [seamLink_eq, identityConfig, one_mul]
  change (if y = advance x (axis a) ∧ s = t then adMatrix (step x (axis a)) a b else 0) = _
  rw [step_row, Matrix.one_apply]
  simp [Prod.mk.injEq, eq_comm, and_assoc, ite_and]

end MagneticVacuum

#print axioms MagneticVacuum.negative_seam
#print axioms MagneticVacuum.step_row
#print axioms MagneticVacuum.flat_row
