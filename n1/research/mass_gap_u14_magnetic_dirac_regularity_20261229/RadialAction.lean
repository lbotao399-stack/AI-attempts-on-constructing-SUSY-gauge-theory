import Regularity.SpinRadius
import Regularity.RadialWeight

/-!
# Pointwise Euclidean and radial actions on test spinors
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


def flatD (v : Vec → Fiber) (x : Vec) := ∑ i, G i (fderiv ℝ v x (e i))

def radial (a x : Vec) : Fiber →L[ℝ] Fiber :=
  ∑ i, coordFn a i x • gammaReal i

theorem flat_eval (u : Trial) (x : Vec) : atPoint x (flatOp u) = flatD u.val x := by
  simp only [flatOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,spin_op_eval,grad_eval,flatD]

theorem spin_smul (i : Fin 4) (t : ℝ) (v : Fiber) : G i (t • v) = t • G i v :=
  (gammaReal i).map_smul t v

theorem radial_eval (a : Vec) (u : Trial) (x : Vec) :
    atPoint x (radialOp a u) = radial a x (atPoint x u) := by
  simp only [radialOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,spin_op_eval,x_eval,spin_smul,
    radial,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rfl

theorem radial_twice (a : Vec) (u : Trial) (x : Vec) :
    radial a x (radial a x (atPoint x u)) = radSq a x • atPoint x u := by
  rw [←radial_eval,←radial_eval,←Module.End.mul_apply,radial_square]
  simp only [LinearMap.sum_apply,map_sum,Module.End.mul_apply,x_eval,smul_smul,radSq,sq,sum_smul]

theorem flat_weight (a : Vec) {c : ℝ} (hc : 0 < c) (d t : ℝ) (v : Trial) (x : Vec) :
    atPoint x (flatOp (timesOp _ (weight_smooth a hc d t) v)) =
      weight a c d t x • atPoint x (flatOp v) +
      (weight a c d t x * radialSlope a c t x) • atPoint x (radialOp a v) := by
  simp only [flatOp,radialOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,
    spin_op_eval,weighted_grad,x_eval,weight_grad a hc,map_add,spin_smul,
    smul_sum,sum_add_distrib,smul_smul]

theorem weighted_action (a : Vec) {c : ℝ} (hc : 0 < c) (d t : ℝ) (v : Trial) :
    let w := timesOp _ (weight_smooth a hc d t) v
    radialOp a (flatOp w) - timesOp _ (beta_smooth a hc t) w =
      timesOp _ (weight_smooth a hc d t) (radialOp a (flatOp v)) := by
  apply trial_ext
  intro x
  rw [map_sub,times_eval,times_eval,times_eval,radial_eval,flat_weight a hc,radial_eval,radial_eval,
    map_add,map_smul,map_smul,radial_twice,smul_smul,smul_smul]
  rw [beta,mul_comm (_*_) (weight _ _ _ _ _),←mul_assoc,add_sub_cancel_right]

#print axioms XuGap.MagneticGrid.Regularity.flatD
#print axioms XuGap.MagneticGrid.Regularity.radial
#print axioms XuGap.MagneticGrid.Regularity.flat_eval
#print axioms XuGap.MagneticGrid.Regularity.spin_smul
#print axioms XuGap.MagneticGrid.Regularity.radial_eval
#print axioms XuGap.MagneticGrid.Regularity.radial_twice
#print axioms XuGap.MagneticGrid.Regularity.flat_weight
#print axioms XuGap.MagneticGrid.Regularity.weighted_action

end XuGap.MagneticGrid.Regularity
