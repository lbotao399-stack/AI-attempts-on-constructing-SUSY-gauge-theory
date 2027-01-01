import SlopeSelection.Blaschke
import SlopeSelection.Rectangle

/-! On the closed upper rectangle reflect each upper zero down.
Only the real part of the logarithmic derivative is prescribed on the base. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def lower (a : ℂ) := if a.im ≤ 0 then a else conj a
def polar (a z : ℂ) := (z - lower a)⁻¹
def weight (a : ℂ) (x : ℝ) := ‖(x : ℂ) - a‖ ^ (-3/4 : ℝ)

variable {a z : ℂ} {x y l r h : ℝ}

theorem lower_im (a : ℂ) : (lower a).im ≤ 0 := by
  unfold lower
  split <;> simp_all
  linarith

theorem lower_base (a : ℂ) (x : ℝ) : ‖(x : ℂ) - lower a‖ = ‖(x : ℂ) - a‖ := by
  unfold lower
  split
  · rfl
  · rw [← Complex.norm_conj ((x : ℂ) - a), map_sub, Complex.conj_ofReal]

theorem polar_re (a : ℂ) (x : ℝ) : (polar a x).re = (((x : ℂ) - a)⁻¹).re := by
  unfold polar lower
  split
  · rfl
  · conv => rhs; rw [← Complex.conj_re (((x : ℂ) - a)⁻¹), Complex.conj_inv,
      map_sub, Complex.conj_ofReal]

theorem polar_im (a : ℂ) (hz : 0 ≤ z.im) : (polar a z).im ≤ 0 := by
  rw [polar, Complex.inv_im, Complex.sub_im]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [lower_im a]) (Complex.normSq_nonneg _)

theorem lower_vert (a : ℂ) (x y : ℝ) :
    y ≤ ‖(x : ℂ) + (y : ℂ)*I - lower a‖ := by
  refine le_trans ?_ (Complex.im_le_norm _)
  simp
  exact lower_im a

theorem lower_ne (ha : ∀ t ∈ Icc l r, (t : ℂ) ≠ a) (hz : z ∈ SlopeSelection.panel l r h) :
    z - lower a ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have he : z.im = 0 := le_antisymm (e ▸ lower_im a) hz.2.1
  have f : (z.re : ℂ) = z := Complex.ext rfl (by simp [he])
  have hh := lower_base a z.re
  rw [f, e, sub_self, norm_zero] at hh
  exact ha z.re hz.1 (f.trans (e.trans (sub_eq_zero.mp (norm_eq_zero.mp hh.symm))))

theorem lower_dist (a : ℂ) (x : ℝ) (hy : 0 ≤ y) :
    ‖(x : ℂ) - a‖ ≤ ‖(x : ℂ) + (y : ℂ)*I - lower a‖ := by
  rw [← lower_base a x]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [lower_im a]

theorem polar_bound (a : ℂ) (x : ℝ) (hy : 0 < y) :
    ‖polar a (x + (y : ℂ)*I)‖ ≤ 1 / y := by
  rw [polar, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le hy (lower_vert a x y)

theorem polar_weight (hx : (x : ℂ) ≠ a) (hy : 0 < y) :
    ‖polar a (x + (y : ℂ)*I)‖ ≤ weight a x * y ^ (-1/4 : ℝ) := by
  have h := hy.trans_le (lower_vert a x y)
  have v := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  unfold weight polar
  conv_lhs => rw [norm_inv, ← Real.rpow_neg_one, show (-1 : ℝ) = -3/4 + -1/4 by norm_num, Real.rpow_add h]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_nonpos v (lower_dist a x hy.le) (by norm_num : (-3/4:ℝ) ≤ 0)
  · exact Real.rpow_le_rpow_of_nonpos hy (lower_vert a x y) (by norm_num : (-1/4:ℝ) ≤ 0)

end SlopeSelection

#print axioms SlopeSelection.lower_im
#print axioms SlopeSelection.lower_base
#print axioms SlopeSelection.polar_re
#print axioms SlopeSelection.polar_im
#print axioms SlopeSelection.lower_vert
#print axioms SlopeSelection.lower_ne
#print axioms SlopeSelection.lower_dist
#print axioms SlopeSelection.polar_bound
#print axioms SlopeSelection.polar_weight
