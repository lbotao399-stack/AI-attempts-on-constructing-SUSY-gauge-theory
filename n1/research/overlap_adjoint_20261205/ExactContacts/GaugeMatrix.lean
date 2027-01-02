import ExactContacts.GaugeAction

/-!
# Sitewise adjoint action on the spin and colour matrix
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable (g : Site n → SU2) (A : Config n)

def gaugeMatrix (g : Site n → SU2) : Op n :=
  blockShift (Equiv.refl (Site n)) (fun x => fiberColor (adMatrix (g x)))

omit [NeZero n] in
theorem gauge_left : star (gaugeMatrix g) * gaugeMatrix g = 1 :=
  blockShift_unitaryL _ _ fun _ => by
    rw [fiberColor_star,fiberColor_mul,adjoint_unitaryL,fiberColor_one]

omit [NeZero n] in
theorem gauge_right : gaugeMatrix g * star (gaugeMatrix g) = 1 :=
  blockShift_unitaryR _ _ fun _ => by
    rw [fiberColor_star,fiberColor_mul,adjoint_unitaryR,fiberColor_one]

omit [NeZero n] in
theorem gauge_inverse : gaugeMatrix g⁻¹ = star (gaugeMatrix g) := by
  simp only [gaugeMatrix,blockShift_star,Equiv.refl_symm,Equiv.refl_apply,Pi.inv_apply,
    adjoint_inverse,fiberColor_star]

omit [NeZero n] in
theorem gauge_spin (S : SpinM) :
    liftSpin S * gaugeMatrix g = gaugeMatrix g * liftSpin S := by
  rw [liftSpin_block,gaugeMatrix,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_apply,fiber_spin_color_commute]

theorem gauge_shift (μ : Fin 4) :
    Magnetic.shift (gaugeMove g A) μ =
      gaugeMatrix g * Magnetic.shift A μ * star (gaugeMatrix g) := by
  rw [LatticeDag.Periodic.shift_block,LatticeDag.Periodic.shift_block,← gauge_inverse,
    gaugeMatrix,gaugeMatrix,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply,LatticeDag.Periodic.fiber,
    seam_move,adjoint_mul,fiberColor_mul,Pi.inv_apply]
  refine congrArg (blockShift (advancePerm μ)) (funext fun x => ?_)
  rw [LatticeDag.Periodic.fiber,seam_move,adjoint_mul,adjoint_mul]
  rfl

end ExactContacts.Marked
