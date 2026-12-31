import SlopeSelection.Residual

/-! Separate a Blaschke logarithmic derivative into a bare pole and
a bounded term. Keep multiplicity, even for repeated zeros. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def regular (a z : ℂ) := conj a / (1 - conj a * z)

variable {a z : ℂ}

theorem den (ha : ‖a‖ ≤ 2/3) (hz : ‖z‖ ≤ 1/3) : 1 - conj a * z ≠ 0 :=
  den_ne (by linarith) (by linarith)

theorem regular_bound (ha : ‖a‖ ≤ 2/3) (hz : ‖z‖ ≤ 1/3) :
    ‖regular a z‖ ≤ 2 := by
  have lo := norm_sub_norm_le (1 : ℂ) (conj a * z)
  rw [norm_one, norm_mul, Complex.norm_conj] at lo
  rw [regular, norm_div, Complex.norm_conj, div_le_iff₀ (norm_pos_iff.mpr (den ha hz))]
  linarith [mul_le_mul ha hz (norm_nonneg _) (by norm_num)]

theorem factor_cost (ha : ‖a‖ ≤ 2/3) (hz : ‖z‖ ≤ 1/3) (ne : z ≠ a) :
    -Real.log ‖factor a z‖ ≤ 2 + 2 * ‖z-a‖ ^ (-3/4 : ℝ) := by
  have lo := norm_sub_le (1 : ℂ) (conj a * z)
  rw [norm_one, norm_mul, Complex.norm_conj] at lo
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hd := norm_pos_iff.mpr (den ha hz)
  rw [factor, norm_div, Real.log_div hp.ne' hd.ne', neg_sub, sub_eq_add_neg,
    ← Real.log_inv, show (-3/4 : ℝ) = -(3/4) by ring, Real.rpow_neg hp.le,
    ← Real.inv_rpow hp.le]
  linarith [Real.log_le_rpow_div (inv_nonneg.mpr hp.le) (by norm_num : (0 : ℝ) < 3/4),
    Real.rpow_nonneg (inv_nonneg.mpr hp.le) (3/4), Real.log_le_sub_one_of_pos hd,
    mul_le_mul ha hz (norm_nonneg _) (by norm_num)]

theorem factor_log (ha : ‖a‖ ≤ 2/3) (hz : ‖z‖ ≤ 1/3) (ne : z ≠ a) :
    logDeriv (factor a) z = (z-a)⁻¹ + regular a z := by
  have t := (hasDerivAt_id' z).sub_const a
  have d := ((hasDerivAt_id' z).const_mul (conj a)).const_sub 1
  unfold factor regular
  rw [logDeriv_div (f := fun x => x-a) (g := fun x => 1-conj a*x) z
    (sub_ne_zero.mpr ne) (den ha hz) t.differentiableAt d.differentiableAt,
    logDeriv_apply, logDeriv_apply, t.deriv, d.deriv]
  simp [neg_div]

theorem factor_diff (ha : ‖a‖ ≤ 2/3) (hz : ‖z‖ ≤ 1/3) :
    DifferentiableAt ℂ (factor a) z :=
  (differentiableAt_id.sub_const a).div ((differentiableAt_const _).sub
    ((differentiableAt_const _).mul differentiableAt_id)) (den ha hz)

theorem split_log {f g : ℂ → ℂ} {q : ℕ} {A : Fin q → ℂ}
    (e : ∀ z ∈ ball (0 : ℂ) 1, f z = (∏ i, factor (A i) z) * g z)
    (ha : ∀ i, ‖A i‖ ≤ 2/3) (hz : ‖z‖ ≤ 1/3) (df : DifferentiableAt ℂ g z)
    (nz : f z ≠ 0) :
    logDeriv f z = (∑ i, (z-A i)⁻¹) + ((∑ i, regular (A i) z) + logDeriv g z) := by
  have hb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hh : f =ᶠ[𝓝 z] (fun w => (∏ i, factor (A i) w) * g w) :=
    by filter_upwards [isOpen_ball.mem_nhds hb] with w hw using e w hw
  rw [e z hb, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at nz
  have h (i : Fin q) : z ≠ A i := fun he =>
    nz.1 i (Finset.mem_univ _) (by simp [factor, he])
  have k (i : Fin q) (_ : i ∈ Finset.univ) := factor_diff (ha i) hz
  rw [logDeriv_apply, hh.deriv_eq, hh.eq_of_nhds, ← logDeriv_apply,
    logDeriv_mul z (Finset.prod_ne_zero_iff.mpr nz.1) nz.2
      (DifferentiableAt.finset_prod k) df,
    logDeriv_prod Finset.univ (fun i => factor (A i)) z nz.1 k]
  simp only [fun i => factor_log (ha i) hz (h i), Finset.sum_add_distrib, add_assoc]

end SlopeSelection

#print axioms SlopeSelection.den
#print axioms SlopeSelection.regular_bound
#print axioms SlopeSelection.factor_cost
#print axioms SlopeSelection.factor_log
#print axioms SlopeSelection.factor_diff
#print axioms SlopeSelection.split_log
