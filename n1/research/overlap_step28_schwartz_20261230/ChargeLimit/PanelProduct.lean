import ChargeLimit.PanelRows
import ChargeLimit.VertexTrace

/-! Row, column and trace estimates for products of three matrices. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

variable {D : Matrix J J ℝ} {r : ℝ}

lemma prod_rows (ha : rows A M) (hb : rows B r) (hr : 0 ≤ r) : rows (A*B) (M*r) := by
  intro i
  simp only [Matrix.mul_apply]
  apply (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (ha i) hr)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  simp only [abs_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)

lemma prod_cols (ha : cols A M) (hb : cols B r) (hm : 0 ≤ M) : cols (A*B) (M*r) := by
  have ht := prod_rows (A:=B.transpose) (B:=A.transpose) hb ha hm
  rw [← Matrix.transpose_mul,mul_comm r M] at ht
  exact ht

lemma trace_Cauchy (A B : Matrix J J ℝ) :
    |(A*B).trace|^2 ≤ size A * size B := by
  apply (pow_le_pow_left₀ (abs_nonneg _) (trace_product A B) 2).trans
  unfold size
  rw [Finset.sum_comm (f:=fun i j => (B i j)^2)]
  simp only [← Fintype.sum_prod_type']
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (J × J))
    (fun ij => |A ij.1 ij.2|) (fun ij => |B ij.2 ij.1|)

lemma cube (hr : rows A M) (hc : cols A M) (hm : 0 ≤ M) :
    |(A*A*A).trace| ≤ M * size A := by
  have hp : 0 ≤ size A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hm hp)
  rw [mul_pow,pow_two (size A),← mul_assoc]
  exact (trace_Cauchy _ _).trans (mul_le_mul_of_nonneg_right (size_le hr hc hm A) hp)

end ChargeLimit.TraceBound
