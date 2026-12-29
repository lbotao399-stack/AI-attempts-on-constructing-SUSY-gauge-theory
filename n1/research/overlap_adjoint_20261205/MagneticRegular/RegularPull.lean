import RegularTwist

/-!
# Pulling arbitrary compact tests through the actual transitions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat diagonalRotation)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)
open XuGap.NativeMagneticSmoothPerturb947 (perturbPhi_contDiff_nat)
open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)
open XuGap.NativePTransitions947 (U Omega Omega_cocycle theta diagonalU_zero centralMinus centralMinus_sq)
open XuGap.NativePSU2947 (Omega_SU)
open XuGap.ActualFiniteSU2OverlapU01 (fundamental)
variable {k l : Shift}

def colorPull (k : Shift) (f : Vec → Fiber) (x : Vec) :=
  fiberAct (twistRead k x)⁻¹ (f (shiftVec k x))

theorem pull_value (k : Shift) (f : Vec → Fiber) (x : Vec) :
    fiberAct (twistRead k x) (colorPull k f x) = f (shiftVec k x) :=
  fiber_cancel _ _

theorem color_pull_zero (f : Vec → Fiber) : colorPull 0 f = f := by
  funext x
  rw [colorPull,twist_zero,inv_one,fiber_one,translate_zero]

theorem color_pull_add (k l : Shift) (f : Vec → Fiber) :
    colorPull l (colorPull k f) = colorPull (k+l) f := by
  funext x
  apply fiber_injective (twistRead (k+l) x)
  rw [←twist_product,pull_value,pull_value,translate_add,pull_value]

theorem pull_reverse (k : Shift) (f : Vec → Fiber) (x : Vec) :
    colorPull k f x =
      fiberAct (twistRead (-k) (shiftVec k x)) (f (shiftVec k x)) := by
  have h := twist_product (-k) k x (colorPull k f x)
  rw [pull_value,neg_add_cancel,twist_zero,fiber_one] at h
  exact h.symm

theorem regular_twist (k : Shift) (a : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => fiberAct (twistRead k x) (f x)) := by
  have t : ContDiff ℝ ∞ (fun x => theta (winding k) (reflected x)) := by
    unfold theta
    exact contDiff_const.mul ((contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp
      regular_reflection)).add (contDiff_const.mul ((contDiff_apply ℝ ℝ 3).comp
        regular_reflection)))
  simp_rw [←physical_rotation]
  exact regular_rotate (regular_diagonal.comp t) a

theorem regular_translate (k : Shift) : ContDiff ℝ ∞ (shiftVec k) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).add contDiff_const

theorem regular_pull (k : Shift) (a : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (colorPull k f) := by
  rw [show colorPull k f = _ from funext (pull_reverse k f)]
  exact (regular_twist (-k) a).comp (regular_translate k)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pull_value
#print axioms XuGap.MagneticGrid.color_pull_zero
#print axioms XuGap.MagneticGrid.color_pull_add
#print axioms XuGap.MagneticGrid.pull_reverse
#print axioms XuGap.MagneticGrid.regular_twist
#print axioms XuGap.MagneticGrid.regular_translate
#print axioms XuGap.MagneticGrid.regular_pull
