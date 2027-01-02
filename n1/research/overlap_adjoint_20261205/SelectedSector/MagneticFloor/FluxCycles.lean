import SelectedSector.FluxColors
import SelectedSector.FluxSteps

/-! The two period shifts have disjoint fixed spaces. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

theorem flux_cycles (hn : 1 < n) :
    (1 + Magnetic.shift (identityConfig n) 0 ^ n) *
    (1 + Magnetic.shift (identityConfig n) 1 ^ n) = 0 := by
  rw [flux_holonomy hn,flux_holonomy hn,flux_base,flux_base,blockShift_mul]
  ext i j
  simp [blockShift,flux_fiber_product]

theorem flux_commute (μ ν : Fin 4) :
    Commute (Magnetic.shift (identityConfig n) μ) (Magnetic.shift (identityConfig n) ν) := by
  by_cases h : μ = ν
  · subst ν
    exact Commute.refl _
  unfold Commute SemiconjBy
  rw [LatticeDag.Periodic.shift_block,LatticeDag.Periodic.shift_block,blockShift_mul,blockShift_mul,advancePerm_comm μ ν]
  apply congrArg (blockShift _)
  funext x
  change fiber (identityConfig n) μ x * fiber (identityConfig n) ν (advance x μ) =
    fiber (identityConfig n) ν x * fiber (identityConfig n) μ (advance x ν)
  simp only [fiber,seamLink_eq,identityConfig,one_mul,step_other x h,step_other x (Ne.symm h),
    fiberColor_mul]
  unfold step
  split <;> split <;> simp only [adjoint_one,one_mul,mul_one,omega_comm μ ν]

#print axioms XuGap.SelectedSector.flux_cycles
#print axioms XuGap.SelectedSector.flux_commute
end XuGap.SelectedSector
