import Regularity.TrialClifford
import Regularity.RadialWeight

/-!
# The Euler derivative of the logarithmic correction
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


theorem weighted_euler {f : Vec → ℝ} (p : ContDiff ℝ ∞ f) (a : Vec) (w : Trial) (x : Vec) :
    atPoint x (eulerOp a (timesOp f p w)) =
      f x • atPoint x (eulerOp a w) +
      (∑ i, coordFn a i x * fderiv ℝ f x (e i)) • atPoint x w := by
  simp only [eulerOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,x_eval,
    weighted_grad,smul_add,smul_sum,sum_smul,smul_smul,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

theorem beta_euler (a : Vec) {c : ℝ} (hc : 0 < c) (t : ℝ) (x : Vec) :
    ∑ i, coordFn a i x * fderiv ℝ (beta a c t) x (e i) = t * gainFn a c x := by
  simp only [beta_grad a hc,gainFn,radSq,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem shift_beta (a : Vec) {c : ℝ} (hc : 0 < c) (t : ℝ) (w : Trial) :
    shiftEuler a (timesOp _ (beta_smooth a hc t) w) =
    timesOp _ (beta_smooth a hc t) (shiftEuler a w) +
      t • timesOp _ (gain_smooth a hc) w := by
  apply trial_ext
  intro x
  simp only [shiftEuler,LinearMap.add_apply,Module.End.one_apply,map_add,map_smul,times_eval,
    weighted_euler,beta_euler a hc,smul_add,smul_smul]
  abel

#print axioms XuGap.MagneticGrid.Regularity.weighted_euler
#print axioms XuGap.MagneticGrid.Regularity.beta_euler
#print axioms XuGap.MagneticGrid.Regularity.shift_beta

end XuGap.MagneticGrid.Regularity
