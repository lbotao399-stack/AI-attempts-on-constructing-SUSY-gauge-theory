import ChargeLimit.VertexSmooth

/-! Weighted Cauchy-Schwarz for a finite matrix with bounded absolute row and column sums. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

def size (A : Matrix J J ℝ) := ∑ i, ∑ j, (A i j)^2
def total (A : Matrix J J ℝ) := ∑ i, ∑ j, |A i j|
def rows (C : Matrix J J ℝ) (M : ℝ) := ∀ i, ∑ j, |C i j| ≤ M
def cols (C : Matrix J J ℝ) (M : ℝ) := ∀ j, ∑ i, |C i j| ≤ M

lemma cell (h : rows C M) (B : Matrix J J ℝ) (i j : J) :
    ((C*B) i j)^2 ≤ M * ∑ k, |C i k| * (B k j)^2 := by
  rw [Matrix.mul_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i)
    (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (sq_nonneg (B k j))))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    _ (fun _ _ => abs_nonneg _) (fun _ _ => by positivity)
  intro k _
  rw [mul_pow,← mul_assoc,← pow_two,sq_abs]

lemma column (hr : rows C M) (hc : cols C M) (hm : 0 ≤ M) (B : Matrix J J ℝ) (j : J) :
    ∑ i, ((C*B) i j)^2 ≤ M^2 * ∑ k, (B k j)^2 := by
  apply (Finset.sum_le_sum fun i _ => cell hr B i j).trans
  rw [← Finset.mul_sum,Finset.sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)

lemma size_le (hr : rows C M) (hc : cols C M) (hm : 0 ≤ M) (B : Matrix J J ℝ) :
    size (C*B) ≤ M^2 * size B := by
  rw [size,size,Finset.sum_comm,Finset.sum_comm (f:=fun i j => (B i j)^2),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => column hr hc hm B j

end ChargeLimit.TraceBound
