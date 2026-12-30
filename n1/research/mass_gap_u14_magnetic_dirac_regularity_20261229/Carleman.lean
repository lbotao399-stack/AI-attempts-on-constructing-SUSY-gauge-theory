import Regularity.RadialAction
import Regularity.PolarAdjoint
import Regularity.BetaEuler

/-!
# A radial Carleman inequality on the four-dimensional Euclidean covering space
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


theorem twice_form (u v : Trial) : 2 * form u v ≤ form (u+v) (u+v) := by
  simp only [map_add,LinearMap.add_apply]
  rw [form_symm v u]
  linarith only [form_pos u,form_pos v]

theorem corrected_cross (a : Vec) {c : ℝ} (hc : 0 < c) (t : ℝ) (w : Trial) :
    2 * form (shiftEuler a w) (angular a w - timesOp _ (beta_smooth a hc t) w) =
      t * form w (timesOp _ (gain_smooth a hc) w) := by
  have h := shift_skew a w (timesOp _ (beta_smooth a hc t) w)
  rw [shift_beta a hc,map_add,map_smul,smul_eq_mul,
    ←times_symmetric (beta_smooth a hc t) w (shiftEuler a w),form_symm (timesOp _ (beta_smooth a hc t) w)] at h
  rw [map_sub,no_cross_term]
  linarith only [h]

theorem carleman_form (a : Vec) {c : ℝ} (hc : 0 < c) (d t : ℝ) (v : Trial) :
    let w := timesOp _ (weight_smooth a hc d t) v
    let y := timesOp _ (weight_smooth a hc d t) (radialOp a (flatOp v))
    t * form w (timesOp _ (gain_smooth a hc) w) ≤ form y y := by
  intro w y
  have r : shiftEuler a w + (angular a w - timesOp _ (beta_smooth a hc t) w) = y := by
    rw [angular,LinearMap.sub_apply,Module.End.mul_apply,←add_sub_assoc,←add_sub_assoc,add_sub_cancel_left]
    exact weighted_action a hc d t v
  rw [←corrected_cross a hc,←r]
  exact twice_form _ _

theorem weight_integral {f : Vec → ℝ} (p : ContDiff ℝ ∞ f) (w : Trial) :
    form w (timesOp f p w) = ∫ x, f x * ‖w.val x‖^2 := by
  rw [form_eq]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪w.val x,f x • w.val x⟫_ℝ = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem carleman (a : Vec) {c : ℝ} (hc : 0 < c) (d t : ℝ) (v : Trial) :
    t * (∫ x, gainFn a c x * ‖weight a c d t x • v.val x‖^2) ≤
      ∫ x, ‖weight a c d t x • radial a x (flatD v.val x)‖^2 := by
  have h := carleman_form a hc d t v
  dsimp only at h
  rw [weight_integral,form_self] at h
  refine h.trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  change ‖atPoint x (timesOp _ (weight_smooth a hc d t) (radialOp a (flatOp v)))‖^2 = _
  rw [times_eval,radial_eval,flat_eval]

#print axioms XuGap.MagneticGrid.Regularity.twice_form
#print axioms XuGap.MagneticGrid.Regularity.corrected_cross
#print axioms XuGap.MagneticGrid.Regularity.carleman_form
#print axioms XuGap.MagneticGrid.Regularity.weight_integral
#print axioms XuGap.MagneticGrid.Regularity.carleman

end XuGap.MagneticGrid.Regularity
