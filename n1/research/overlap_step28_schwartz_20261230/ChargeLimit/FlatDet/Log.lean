import ChargeLimit.RelativeExponential

/-! A scalar lower supporting estimate for log on a punctured interval, with logarithmic dependence on the lower endpoint. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Schatten (hs)
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

def tax (m : ℝ) := 2 + 4 * |Real.log m|

lemma tax_nn (m : ℝ) : 0 ≤ tax m := by unfold tax; positivity

lemma upper_half (h : 1/2 ≤ x) : x-1 - 2*(x-1)^2 ≤ Real.log x := by
  have hx : 0 < x := by linarith
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at ht
  have he : x-1 - 2*(x-1)^2 ≤ 1 - x⁻¹ := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-1))]
  linarith only [ht,he]

theorem log_lower (hm : 0 < m) (h : m ≤ x) :
    x-1 - tax m * (x-1)^2 ≤ Real.log x := by
  rcases le_total (1/2) x with he|he
  · have ht : 2 ≤ tax m := le_add_of_nonneg_right (by positivity)
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) _).trans (upper_half he)
  have hh : 1/4 ≤ (x-1)^2 := by nlinarith only [he,sq_nonneg (x-1/2)]
  refine le_trans ?_ (Real.log_le_log hm h)
  unfold tax
  linarith only [he,sq_nonneg (x-1),neg_le_abs (Real.log m),
    mul_le_mul_of_nonneg_left hh (abs_nonneg (Real.log m))]

end ChargeLimit.FlatDet
