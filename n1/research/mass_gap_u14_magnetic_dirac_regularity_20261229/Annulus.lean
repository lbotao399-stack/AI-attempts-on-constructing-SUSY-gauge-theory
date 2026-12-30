import Regularity.Continuation
import Regularity.WindowSlope

/-!
# Exact radial commutator for the two cutoffs
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


def maskFn (a : Vec) (z : ℝ) (x : Vec) := window z (radSq a x)

theorem mask_smooth (a : Vec) (z : ℝ) : ContDiff ℝ ∞ (maskFn a z) :=
  (window_smooth z).comp (radial_smooth a)

theorem mask_gradient (a x : Vec) (z : ℝ) (i : Fin 4) :
    fderiv ℝ (maskFn a z) x (e i) =
      (2 * deriv (window z) (radSq a x)) * coordFn a i x := by
  refine (radial_comp i (((window_smooth z).differentiable (by simp))
    (radSq a x)).hasDerivAt).trans ?_
  ring

def cut (a : Vec) (z : ℝ) := timesOp _ (mask_smooth a z)

theorem cut_eval (a : Vec) (z : ℝ) (v : Trial) (x : Vec) :
    (cut a z v).val x = maskFn a z x • v.val x := rfl

theorem cut_flat (a : Vec) (z : ℝ) (v : Trial) (x : Vec) :
    atPoint x (flatOp (cut a z v)) =
      maskFn a z x • atPoint x (flatOp v) +
      (2*deriv (window z) (radSq a x)) • atPoint x (radialOp a v) := by
  simp only [cut,flatOp,radialOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,
    spin_op_eval,weighted_grad,x_eval,mask_gradient,map_add,spin_smul,
    smul_sum,sum_add_distrib,smul_smul]

theorem cut_image (a : Vec) (z : ℝ) (v : Trial) (x : Vec) :
    (imageD a (cut a z v)).val x = maskFn a z x • (imageD a v).val x +
      costSlope z (radSq a x) • v.val x := by
  change atPoint x (radialOp a (flatOp (cut a z v))) =
    _ • atPoint x (radialOp a (flatOp v)) + _ • atPoint x v
  rw [radial_eval,cut_flat,radial_eval,radial_eval,map_add,map_smul,map_smul,
    radial_twice,smul_smul,costSlope]
  rw [show 2 * deriv (window z) (radSq a x) * radSq a x =
    2 * radSq a x * deriv (window z) (radSq a x) by ring]

#print axioms XuGap.MagneticGrid.Regularity.maskFn
#print axioms XuGap.MagneticGrid.Regularity.mask_smooth
#print axioms XuGap.MagneticGrid.Regularity.mask_gradient
#print axioms XuGap.MagneticGrid.Regularity.cut
#print axioms XuGap.MagneticGrid.Regularity.cut_eval
#print axioms XuGap.MagneticGrid.Regularity.cut_flat
#print axioms XuGap.MagneticGrid.Regularity.cut_image

end XuGap.MagneticGrid.Regularity
