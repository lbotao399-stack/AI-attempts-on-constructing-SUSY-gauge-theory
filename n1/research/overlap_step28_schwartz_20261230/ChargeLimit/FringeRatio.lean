import ChargeLimit.MarginLog

/-! Quantitative perturbation of a normalized Hessian at a stationary point. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

variable {x y p q H ε : ℝ}

lemma ratio_error (hp : 0 < p) (hq : 0 < q)
    (h : 1/2 ≤ q/p) (hm : |q/p-1| ≤ ε)
    (hx : |x/p| ≤ H) (hd : |y/p-x/p| ≤ 2*H*ε) :
    |(-(y/q)) - (-(x/p))| ≤ 6*H*ε := by
  have heq : ((-(y/q)) - (-(x/p))) * (q/p) =
      (x/p)*(q/p-1)-(y/p-x/p) := by
    field_simp
    ring
  have hh : |(-(y/q)) - (-(x/p))| * (q/p) ≤ H*ε + 2*H*ε := by
    rw [← abs_of_pos (div_pos hq hp),← abs_mul,heq]
    apply (abs_sub _ _).trans (add_le_add _ hd)
    rw [abs_mul]
    exact mul_le_mul hx hm (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith only [hh,mul_le_mul_of_nonneg_left h
    (abs_nonneg ((-(y/q)) - (-(x/p))))]

end ChargeLimit.BoxLaw
