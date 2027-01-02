import TargetThinPressure.Inflation

/-! An edge multiplies the total cost by a square. Both signs of its coefficient share exactly the same row constraints. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

def double (b : ι → ℝ) (i j : ι) (u : ℝ) := grow j u (grow i u b)

theorem prod_double (b : ι → ℝ) (i j : ι) (u : ℝ) :
    ∏ k, double b i j u k = (1 + u)^2 * ∏ k, b k := by
  rw [double, grow_prod, grow_prod, ← mul_assoc, sq]

theorem bump {b : ι → ℝ} (hb : ∀ k, 1 ≤ b k) (hB : ∀ k, ‖vec (A * R) k‖ ≤ b k)
    {t u : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ = u * t)
    (htR : ∀ k, ‖vec (t • R) k‖ ≤ 1) (i j : ι) (hu : 0 ≤ u) :
    ∀ k, ‖vec ((A + edge i j z) * R) k‖ ≤ double b i j u k := by
  have e (k : ι) : ‖z‖ * ‖vec R k‖ ≤ u := by
    have a := htR k
    rw [vec_smul,norm_smul, Real.norm_of_nonneg ht] at a
    rw [hz, mul_assoc]
    exact mul_le_of_le_one_right hu a
  rw [edge,← add_assoc]
  exact update_row (grow_ge hb hu i) (update_row hb hB i j (e j)) j i
    (by rw [norm_neg]; exact e i)

theorem remove_slack {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u : ℝ, 0 < u → u * a ≤ (1+u) * b) : a ≤ b := by
  by_contra! p
  have e := h ((b+1)/(a-b)) (div_pos (by linarith) (sub_pos.mpr p))
  have q := div_mul_cancel₀ (b+1) (ne_of_gt (sub_pos.mpr p))
  linarith only [e,q]

end
end TargetThinPressure

#print axioms TargetThinPressure.double
#print axioms TargetThinPressure.prod_double
#print axioms TargetThinPressure.bump
#print axioms TargetThinPressure.remove_slack
