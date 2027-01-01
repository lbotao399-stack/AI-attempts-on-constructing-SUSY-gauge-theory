import ExactContacts.LinkLift
import LatticeDag.PeriodicAlgebra

/-!
# The real transport preserves both original choices of seam
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}

open LatticeGap
variable [NeZero n] (V : Config n) (μ : Fin 4)

theorem ordinary_factor (a : ∀ l, 0 < scale (U l) t) :
    shift (transport V t U) μ = rotate false U μ t * shift V μ := by
  rw [shift_block,shift_block,rotate,assemble_apply,fibres,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.refl_apply]
  apply congrArg (blockShift (advancePerm μ))
  funext x
  simp only [entry,Bool.false_eq_true,if_false,colour_real (a _),shiftFiber,
    transport,adjoint_mul,mul_smul_comm,fiberColor_mul]

omit [NeZero n] in
theorem seam_transport (x : Site n) (t : ℝ) (U : Config n) :
    Magnetic.seamLink (transport V t U) x μ =
      move (U (x,μ)) t * Magnetic.seamLink V x μ := by
  simp only [Magnetic.seamLink,transport]
  split <;> simp [mul_assoc]

theorem magnetic_factor (a : ∀ l, 0 < scale (U l) t) :
    Magnetic.shift (transport V t U) μ = rotate false U μ t * Magnetic.shift V μ := by
  rw [LatticeDag.Periodic.shift_block,LatticeDag.Periodic.shift_block,rotate,
    assemble_apply,fibres,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.refl_apply]
  apply congrArg (blockShift (advancePerm μ))
  funext x
  simp only [entry,Bool.false_eq_true,if_false,colour_real (a _),LatticeDag.Periodic.fiber,
    seam_transport,adjoint_mul,fiberColor_mul]

end ExactContacts.Radial
