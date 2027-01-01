import LatticeDag.PeriodicAlgebra
import XuGap.ActualU2FlatKinetic

/-! Flat magnetic transport commutes in the adjoint, including the doubly crossed corner. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open XuGap.ActualU1WilsonGapAlgebraU01

def flat (n : ℕ) [NeZero n] := frame (identityConfig n)

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem step_commute (x : Site n) (μ ν : Fin 4) :
    Commute (adMatrix (step x μ)) (adMatrix (step x ν)) := by
  unfold step
  split <;> split
  · exact omega_comm μ ν
  · rw [adjoint_one]
    exact Commute.one_right _
  · rw [adjoint_one]
    exact Commute.one_left _
  · rw [adjoint_one]

theorem flat_commute (μ ν : Fin 4) : Commute ((flat n).T μ) ((flat n).T ν) := by
  by_cases h : μ = ν
  · rw [h]
  change Commute (Magnetic.shift (identityConfig n) μ) (Magnetic.shift (identityConfig n) ν)
  unfold Commute SemiconjBy
  rw [LatticeDag.Periodic.shift_block, LatticeDag.Periodic.shift_block, blockShift_mul,
    blockShift_mul, advancePerm_comm μ ν]
  apply congrArg (blockShift _)
  funext x
  change fiber (identityConfig n) μ x * fiber (identityConfig n) ν (advance x μ) =
    fiber (identityConfig n) ν x * fiber (identityConfig n) μ (advance x ν)
  simp only [fiber, seamLink_eq, identityConfig, one_mul, step_other x h, step_other x (Ne.symm h),
    fiberColor_mul, (step_commute x μ ν).eq]

end MagneticVacuum

#print axioms MagneticVacuum.step_commute
#print axioms MagneticVacuum.flat_commute
