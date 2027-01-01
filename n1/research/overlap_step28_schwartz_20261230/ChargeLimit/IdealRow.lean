import ChargeLimit.IdealProduct

/-! Right multiplication by a matrix with bounded Euclidean rows. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Schatten

open Matrix
variable {n : Type} [Fintype n] {A B : Matrix n n ℂ}

def line (A : Matrix n n ℂ) (p : n) : EuclideanSpace ℂ n := WithLp.toLp 2 (A p)

lemma line_square (A : Matrix n n ℂ) (p : n) :
    ‖line A p‖^2 = ∑ q, ‖A p q‖^2 := EuclideanSpace.norm_sq_eq _

lemma line_prod (A B : Matrix n n ℂ) (p : n) :
    line (A*B) p = ∑ q, A p q • line B q := by
  ext i
  simp [line,Matrix.mul_apply]

lemma line_price (A : Matrix n n ℂ) (p : n) {r : ℝ} (h : ∀ q, ‖line B q‖ ≤ r) :
    ‖line (A*B) p‖ ≤ (∑ q, ‖A p q‖) * r := by
  rw [line_prod,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

def load (A : Matrix n n ℂ) := ∑ p, (∑ q, ‖A p q‖)^2

lemma weighted (A : Matrix n n ℂ) {r : ℝ} (h : ∀ q, ‖line B q‖ ≤ r) :
    hs (A*B)^2 ≤ load A * r^2 := by
  rw [rows,load,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← line_square,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (line_price _ _ h) _

end ChargeLimit.Schatten
