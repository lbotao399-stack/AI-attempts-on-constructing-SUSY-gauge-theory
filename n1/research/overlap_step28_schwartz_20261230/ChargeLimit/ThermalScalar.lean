import ChargeLimit.ThermalExpansion

/-! Scalar exponential bounds that remain useful when beta times the squared amplitude is large or small. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

lemma tangent (x d : ℝ) : Real.exp (-d) * (1 + x + d) ≤ Real.exp x := by
  calc
    _ ≤ Real.exp (-d) * Real.exp (x+d) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x+d)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma exp_quad (x : ℝ) : Real.exp x ≤ 1 + x + x^2 * Real.exp |x| := by
  have he : Real.exp x - 1 ≤ x * Real.exp x := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith
  have ht : Real.exp x - 1 - x ≤ x * (Real.exp x - 1) := by linarith
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [ht,mul_le_mul_of_nonneg_left he h]
  have hl : x * (Real.exp x - 1) ≤ x^2 :=
    (mul_le_mul_of_nonpos_left (show x ≤ Real.exp x - 1 by linarith [Real.add_one_le_exp x])
      h).trans_eq (sq _).symm
  have hk : 1 ≤ Real.exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg x)
  linarith only [ht,hl,mul_le_mul_of_nonneg_left hk (sq_nonneg x)]

lemma exponent_upper {d : ℝ} (hd : 0 ≤ d) :
    1 + d + Real.exp (2*d) * d ≤ Real.exp (4*d) := by
  have he := Real.add_one_le_exp (2*d)
  have hf : 1 ≤ Real.exp (2*d) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ Real.exp (2*d) * (1 + 2*d) := by nlinarith
    _ ≤ Real.exp (2*d) * Real.exp (2*d) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma rescale (hε : 0 < ε) (x : ℝ) : x ≤ Real.exp (ε*x)/ε := by
  rw [le_div_iff₀ hε]
  linarith [Real.add_one_le_exp (ε*x)]

end ChargeLimit.Thermal
