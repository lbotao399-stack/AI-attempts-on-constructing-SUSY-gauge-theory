import SlopeSelection.Envelope

/-! Use a single volume normalization. The good point is inside
the physical interval, so the chart can be chosen independently of it. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def rise (R : ℝ) := min 1 (R/32)

def normalize (M V : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  (Real.exp (-(M*V)) : ℂ) * f z

theorem norm_normalize (M V : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖normalize M V f z‖ = Real.exp (-(M*V)) * ‖f z‖ := by
  rw [normalize, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem re_normalize (M V : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    (normalize M V f z).re = Real.exp (-(M*V)) * (f z).re := by
  rw [normalize, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem derivative_normalize (M V : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    logDeriv (normalize M V f) z = logDeriv f z :=
  logDeriv_const_mul z _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

variable {l r y R V B M : ℝ} {f : ℂ → ℂ}

theorem chart_range (lo : 0 ≤ l) (hi : r ≤ R/8) (hr : 0 < R) (hy : y ∈ Icc l r)
    {z : ℂ} (hz : z ∈ panel l r (rise R)) : ‖chart y (R/2) z‖ ≤ 1/3 := by
  have a : |(z - y).re| ≤ R/8 := by
    rw [Complex.sub_re, Complex.ofReal_re, abs_le]
    constructor <;> linarith [hy.1,hy.2,hz.1.1,hz.1.2]
  have b : |(z - y).im| ≤ R/32 := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_nonneg hz.2.1]
    exact hz.2.2.trans (min_le_right _ _)
  rw [chart, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [Complex.norm_le_abs_re_add_abs_im (z-y)]

theorem from_bounds (lo : 0 ≤ l) (hi : r ≤ R/8) (hr : 0 < R) (hv : 0 < V)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (df : DifferentiableOn ℂ f (ball 0 R))
    (bf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp (M*V))
    (hy : y ∈ Icc l r) (by' : Real.exp (-(B*V)) ≤ ‖f y‖)
    (ne : ∀ x ∈ Icc l r, f x ≠ 0) :
    Nonempty (Envelope l r (rise R) (R/2) V (M+B) (normalize M V f)) := by
  have m : MapsTo (back y (R/2)) (ball 0 1) (ball 0 R) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (lo.trans hy.1), Real.norm_of_nonneg (by positivity)]
    nlinarith [hy.2]
  have d : Differentiable ℂ (back y (R/2)) :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  refine ⟨⟨y, by positivity, hv, by positivity, by unfold rise; positivity,
    min_le_left _ _, fun _ hz => chart_range lo hi hr hy hz, ⟨?_,?_⟩, ?_, ?_⟩⟩
  · exact (differentiableOn_const _).mul (df.comp d.differentiableOn m)
  · intro z hz
    rw [Function.comp_apply, norm_normalize]
    exact (mul_le_mul_of_nonneg_left (bf _ (m hz)) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  · rw [norm_normalize, show -((M+B)*V) = -(M*V) + -(B*V) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left by' (Real.exp_pos _).le
  · exact fun x hx => mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (ne x hx)

end SlopeSelection

#print axioms SlopeSelection.norm_normalize
#print axioms SlopeSelection.re_normalize
#print axioms SlopeSelection.derivative_normalize
#print axioms SlopeSelection.chart_range
#print axioms SlopeSelection.from_bounds
