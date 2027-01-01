import ChargeLimit.Bulk.Backward

/-! Extrapolate a degree less than n polynomial through a gap of Dn sites. The price is exponential in n log D. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open DiskJet (Region coefficient)
variable {n m k j D : ℕ} {A B M d : ℝ} {x : ℂ} {f : ℂ → ℂ}

lemma step_cost (hd : 1 ≤ d) (ha : 0 ≤ A) :
    (4*d)^n * (1+1/d)^(m+1) * (2*A) + (4*d)^(n+1) * (1+1/d)^m * A ≤
      (4*d)^(n+1) * (1+1/d)^(m+1) * A := by
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hb : 1+1/d ≤ 2 := by linarith only [one_div_le_one_div_of_le zero_lt_one hd]
  rw [pow_succ,pow_succ (4*d)]
  have hh := mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (4*d)^n * (1+1/d)^m * (2*A))
  refine (add_le_add_left (show (4*d)^n * ((1+1/d)^m * (1+1/d)) * (2*A) ≤ _
    from (le_of_eq (by ring)).trans hh) _).trans_eq ?_
  field_simp
  ring

end ChargeLimit.NearRay
