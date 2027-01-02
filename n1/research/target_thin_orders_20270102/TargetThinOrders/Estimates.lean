import TargetThinOrders.Vanish
import TargetThinOrders.Preserve

/-! The balance inequalities are homogeneous in the chosen radius. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
theorem Shape.tilt_edge (h : Shape c) (p : 0 ≤ t) (u : t ≤ 1) :
    c k*t^k + c (k+1)*t^(k+1) ≤ Head c k * t^k := by
  rw [pow_succ,← mul_assoc]
  exact (add_le_add le_rfl (mul_le_of_le_one_right
    (mul_nonneg (h.nn (k+1)) (pow_nonneg p k)) u)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h.edge (pow_nonneg p _))

theorem Shape.low (h : Shape c) (a : Balance c (range k) t) :
    ∑ i ∈ range k, c i*t^i ≤ 2^(k+1) * (Head c k * t^k) := by
  obtain ⟨p,u,au,_⟩ := a
  have n := (h.tilt t p).nn
  have sub : ∑ i ∈ range k, c i*t^i ≤ ∑ i ∈ range (k+2), c i*t^i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => n i
  refine sub.trans ?_
  rcases u.eq_or_lt with rfl|ut
  · simp only [one_pow,mul_one]
    exact le_mul_of_one_le_left h.head_nn (one_le_pow₀ (by norm_num))
  refine (left_sum (k := k) n ?_).trans ?_
  · intro i hi
    rw [pow_add]
    refine (mul_le_mul_of_nonneg_right (au ut i (mem_range.mpr hi)) (pow_nonneg p i)).trans_eq ?_
    ring
  · exact mul_le_mul (sub_le_self _ zero_le_one) (h.tilt_edge p u)
      (add_nonneg (n _) (n _)) (by positivity)

theorem Shape.high (h : Shape c) (a : Balance c (range k) t) (p : 0 < t) (n : ℕ) :
    ∑ i ∈ range n, c (k+i)*t^(k+i) ≤ 2 * (Head c k * t^k) := by
  obtain ⟨i,hi,ic,e⟩ := a.2.2.2 p
  have b := h.tilt t p.le
  refine (right_sum (k := k) b.nn ?_ n).trans
    (mul_le_mul_of_nonneg_left (h.tilt_edge p.le a.2.1) (by norm_num))
  intro j hj
  apply b.fall ((mem_range.mp hi).le.trans hj) (mul_pos ic (pow_pos p i))
  rw [pow_add]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right e (pow_nonneg p.le i))
  ring

end
end TargetThinOrders

#print axioms TargetThinOrders.Shape.tilt_edge
#print axioms TargetThinOrders.Shape.low
#print axioms TargetThinOrders.Shape.high
