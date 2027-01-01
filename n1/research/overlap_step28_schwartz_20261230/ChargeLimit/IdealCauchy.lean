import ChargeLimit.IdealSquare

/-! Cauchy-Schwarz with the same Euclidean norm in all dimensions. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Schatten

open Matrix
variable {n : Type} [Fintype n] {A B : Matrix n n ℂ}

lemma pair (u v : n → ℂ) :
    ‖∑ i, u i * v i‖ ≤ Real.sqrt (∑ i, ‖u i‖^2) * Real.sqrt (∑ i, ‖v i‖^2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma trace (A B : Matrix n n ℂ) : ‖Matrix.trace (A * B)‖ ≤ hs A * hs B := by
  have h := pair (fun t : n × n => A t.1 t.2) (fun t => B t.2 t.1)
  simp only [Fintype.sum_prod_type,← rows A,← Pressure.expand B,← square B,
    Real.sqrt_sq (nonneg A),Real.sqrt_sq (nonneg B)] at h
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply] using h

variable [DecidableEq n]

lemma operator (A : Matrix n n ℂ) : ‖A‖ ≤ hs A := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (nonneg _) (norm_nonneg _))
  rw [mul_pow,rows,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (pair (A i) v.ofLp) 2
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact h

end ChargeLimit.Schatten
