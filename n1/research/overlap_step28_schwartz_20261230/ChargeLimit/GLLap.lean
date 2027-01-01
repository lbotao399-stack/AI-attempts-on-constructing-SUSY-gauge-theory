import ChargeLimit.GLDifference

/-! The adjoint product of the rescaled periodic finite differences has the exact lattice Laplacian as symbol. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

lemma diff_square (r : ℝ) (u : Space) (a : Fin 4) :
    star (diff r u a) * diff r u a = ↑((u a * Real.sinc (r * u a / 2))^2 : ℝ) := by
  by_cases hr : r = 0
  · subst r
    simp only [diff_zero,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I,
      zero_mul,zero_div,Real.sinc_zero,mul_one,Complex.ofReal_pow]
    linear_combination -(↑(u a):ℂ)^2 * Complex.I_sq
  have ht : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 := Infrared.unitary r u a
  have h2 : (z r u a).re = Real.cos (r*u a) := Complex.exp_ofReal_mul_I_re _
  have he : 2 - 2*Real.cos (r*u a) = r^2 * (u a * Real.sinc (r * u a / 2))^2 := by
    have h := Real.cos_two_mul' (r*u a/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    have hh := Real.sin_sq_add_cos_sq (r*u a/2)
    rw [← Infrared.times (r*u a/2)] at h hh
    linarith only [h,hh]
  have hs : z r u a + star (z r u a) = ↑(2 * Real.cos (r*u a) : ℝ) := by
    rw [Complex.star_def,Complex.add_conj,h2]
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  rw [show (r:ℂ)^2 * (star (diff r u a) * diff r u a) =
      star (↑r * diff r u a) * (↑r * diff r u a) by
      rw [star_mul',show star (r:ℂ) = r from Complex.conj_ofReal _]; ring,
    diff_eq,star_sub,star_one,← Complex.ofReal_pow,← Complex.ofReal_mul,← he,Complex.ofReal_sub,Complex.ofReal_ofNat]
  linear_combination h1 - hs

lemma diff_sum (r : ℝ) (u : Space) :
    (∑ a, star (diff r u a) * diff r u a) = ↑(lap r u) := by
  simp only [diff_square,lap,evenPart,← Finset.sum_div]
  rw [show ∀ x : ℝ, 2 * (x/2) = x by intro x;ring,Complex.ofReal_sum]

end ChargeLimit.VectorLoop
