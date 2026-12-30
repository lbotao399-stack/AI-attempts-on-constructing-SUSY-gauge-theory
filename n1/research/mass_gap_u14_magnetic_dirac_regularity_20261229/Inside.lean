import Regularity.RadialRegion

/-!
# Interior mass and a finite choice of Carleman parameter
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


def massIn (a : Vec) (R : ℝ) (v : Trial) := ∫ x in region a R, ‖v.val x‖^2

theorem massIn_pos {a y : Vec} {R : ℝ} (hy : y ∈ region a R) {v : Trial} (m : v.val y ≠ 0) :
    0 < massIn a R v := by
  apply lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _)
  intro e
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖v.val x‖)
    ((integrable_self v).restrict (s:=region a R))).mp e.symm
  have t := Measure.eqOn_open_of_ae_eq h (region_open a R)
    (v.smooth.continuous.norm.pow 2).continuousOn continuous_const.continuousOn
  exact m (norm_eq_zero.mp (sq_eq_zero_iff.mp (t hy)))

theorem massIn_le (a : Vec) (R : ℝ) (v : Trial) {c t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) :
    let w := timesOp _ (weight_smooth a hc ((R^2+c)⁻¹) t) v
    massIn a R v ≤ form w w := by
  intro w
  rw [form_self]
  refine le_trans (setIntegral_mono_on ((integrable_self v).integrableOn)
    (integrable_self w).integrableOn (region_open a R).measurableSet ?_)
    (setIntegral_le_integral (integrable_self w) (Eventually.of_forall fun x => sq_nonneg _))
  intro x hx
  change ‖v.val x‖^2 ≤ ‖weight a c ((R^2+c)⁻¹) t x • v.val x‖^2
  rw [norm_smul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) ((weight_in hc ht hx).trans (le_abs_self _))) _

theorem large_parameter {m δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (C B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < t*δ-C ∧ B < (t*δ-C)*m := by
  obtain ⟨t,h⟩ := exists_gt (max 0 ((max 0 (B/m)+C)/δ))
  have b := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt h)
  have g := lt_sub_iff_add_lt.mpr b
  exact ⟨t,(le_max_left _ _).trans h.le,(le_max_left _ _).trans_lt g,
    (div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt g)⟩

#print axioms XuGap.MagneticGrid.Regularity.massIn
#print axioms XuGap.MagneticGrid.Regularity.massIn_pos
#print axioms XuGap.MagneticGrid.Regularity.massIn_le
#print axioms XuGap.MagneticGrid.Regularity.large_parameter

end XuGap.MagneticGrid.Regularity
