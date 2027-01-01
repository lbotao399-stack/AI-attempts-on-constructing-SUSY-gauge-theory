import ChargeLimit.IdealCovariance

/-! Entry control after inserting an operator commuting with the covariance. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Schatten

open Matrix
variable {n : Type} [Fintype n] {A B : Matrix n n ℂ}

variable [DecidableEq n] {G : Matrix n n ℂ}

def select (p : n) : Matrix n n ℂ := Matrix.diagonal (fun i => if p = i then 1 else 0)

lemma select_apply (A : Matrix n n ℂ) (p i j : n) :
    (select p * A) i j = if p = i then A i j else 0 := by
  rw [select,Matrix.diagonal_mul]
  split <;> simp

lemma select_square (A : Matrix n n ℂ) (p : n) :
    hs (select p * A)^2 = ∑ q, ‖A p q‖^2 := by
  rw [rows,Finset.sum_eq_single p]
  · simp only [select_apply,if_true]
  · intro i _ hi
    simp [select_apply,Ne.symm hi]
  simp

lemma entry (Y : Matrix n n ℂ) (p q : n) (h : Commute (G * star G) B)
    {r : ℝ} (hp : (∑ j, ‖G p j‖^2) ≤ r^2) (hr : 0 ≤ r) :
    ‖(B*G*Y) p q‖ ≤ r * (‖B‖ * ‖Y‖) := by
  have he : hs (select p * G) ≤ r := le_of_sq_le_sq (by rwa [select_square]) hr
  have hl := each (select p * (B*G*Y)) p q
  rw [select_apply,if_pos rfl] at hl
  exact hl.trans ((sandwich _ _ h).trans
    (mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

end ChargeLimit.Schatten
