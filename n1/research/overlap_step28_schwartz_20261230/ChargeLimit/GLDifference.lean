import ChargeLimit.IRScalarSmooth

/-! Smooth radial form of the actual periodic forward difference, including the zero-radius symbol. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

def diff (r : ℝ) (u : Space) (a : Fin 4) : ℂ :=
  ↑(-r * (u a * Real.sinc (r*u a/2))^2 / 2 : ℝ) + ↑(oddPart r u a) * Complex.I

lemma diff_zero (u : Space) (a : Fin 4) : diff 0 u a = ↑(u a) * Complex.I := by
  simp [diff,oddPart]

lemma diff_eq (r : ℝ) (u : Space) (a : Fin 4) :
    (r:ℂ) * diff r u a = z r u a - 1 := by
  have htt : z r u a = Complex.exp (↑(r * u a) * Complex.I) := rfl
  rw [htt]
  apply Complex.ext
  · simp [-Complex.ofReal_mul,diff,Complex.exp_ofReal_mul_I_re]
    have ht := Real.cos_two_mul' (r*u a/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
    have hh := Real.sin_sq_add_cos_sq (r*u a/2)
    rw [← Infrared.times (r*u a/2)] at hh ht
    linarith only [ht,hh]
  simp [-Complex.ofReal_mul,diff,Complex.exp_ofReal_mul_I_im,oddPart,← mul_assoc,Infrared.times]

def lap (r : ℝ) (u : Space) := 2 * evenPart r u

lemma lap_zero (u : Space) : lap 0 u = ‖u‖^2 := by
  simp only [lap,evenPart,zero_mul,zero_div,Real.sinc_zero,mul_one,← Finset.sum_div]
  rw [Annulus.squares]
  ring

lemma lap_nonnegative (r : ℝ) (u : Space) : 0 ≤ lap r u := by
  unfold lap evenPart
  positivity

lemma lap_pos (h : Infrared.Safe r u) : 0 < lap r u := by
  by_cases hr : r = 0
  · rw [hr,lap_zero]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h.1)
  have hh := Infrared.defect_pos h hr
  rw [Infrared.even_eq] at hh
  exact mul_pos (by norm_num) (pos_of_mul_pos_right hh (sq_nonneg _))

end ChargeLimit.VectorLoop
