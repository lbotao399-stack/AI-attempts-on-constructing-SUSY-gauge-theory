import ChargeLimit.Bulk.Restore

/-! Recover every coarse tree factor, leaving a single excess factor of radius cubed. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

lemma cost_bound {C : ℝ} (N : ℕ+) (hc : 1 ≤ C) (hr : 0 < r)
    (hg : Gibbs.gaussian (β/2) ≤ C*r^3) :
    orbitCost N β ≤ (Real.exp 2 * C)^count N * (r^3)^(vertices N).card := by
  have he : 1 ≤ Real.exp 2 * C :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num)) hc
  refine le_trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos 2).le
    (Gibbs.gaussian_pos _)) (mul_le_mul_of_nonneg_left hg (Real.exp_pos 2).le) _) ?_
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ he (by rw [← vertex_count]; omega)) (by positivity)

lemma powers (N : ℕ+) {A B : ℝ} (hb : 0 < B) :
    ((A/B * r^144)^count N * r^3) * (B^count N * (r^3)^(vertices N).card) =
      (A * r^147)^count N := by
  rw [mul_mul_mul_comm,← mul_pow,div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne',
    ← pow_succ',vertex_count,← mul_pow]
  congr 1
  ring

end ChargeLimit.Bulk
