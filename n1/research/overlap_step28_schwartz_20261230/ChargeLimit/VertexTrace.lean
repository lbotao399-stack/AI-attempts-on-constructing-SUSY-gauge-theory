import ChargeLimit.VertexSchur

/-! Absolute trace bounds without a factor depending on the dimension. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

lemma trace_product (A B : Matrix J J ℝ) :
    |(A*B).trace| ≤ ∑ i, ∑ j, |A i j| * |B j i| := by
  simp only [trace,diag_apply,Matrix.mul_apply,← abs_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)

lemma trace_square (A : Matrix J J ℝ) : |(A*A).trace| ≤ size A := by
  apply (trace_product A A).trans
  calc
    _ ≤ ∑ i, ∑ j, ((A i j)^2 + (A j i)^2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (|A i j|-|A j i|),sq_abs (A i j),sq_abs (A j i)]
    _ = _ := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun i j => (A j i)^2)]
      unfold size
      ring

lemma trace_one (h : rows C M) (B : Matrix J J ℝ) : |(C*B).trace| ≤ M * total B := by
  apply (trace_product C B).trans
  rw [total,Finset.sum_comm (f:=fun i j => |B i j|),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=fun k => |C i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (h i)) (abs_nonneg _)

lemma both (hr : rows C M) (hc : cols C M) (hm : 0 ≤ M) (A B : Matrix J J ℝ) :
    |(C*B - (C*A)*(C*A)).trace| ≤ M * total B + M^2 * size A := by
  rw [trace_sub]
  exact (abs_sub _ _).trans (add_le_add (trace_one hr B)
    ((trace_square _).trans (size_le hr hc hm A)))

end ChargeLimit.TraceBound
