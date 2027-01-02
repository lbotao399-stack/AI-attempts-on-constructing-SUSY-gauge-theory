import TargetThinQuotient.Coefficients

/-! Recover all directions from a uniformly small perturbation of any finite spanning system. The codomain is allowed to have nonzero vectors of seminorm zero. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I B E : Type} [Fintype I] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {v : I → B} {K δ κ : ℝ}
theorem control (c : cost v K) (T : B →L[ℂ] E) (k : 0 ≤ K)
    (p : 0 ≤ κ) (h : ∀ i, ‖T (v i)‖ ≤ κ) : ‖T‖ ≤ K * κ := by
  apply T.opNorm_le_bound (mul_nonneg k p)
  intro u
  obtain ⟨y,r,b⟩ := c u
  calc
    ‖T u‖ = ‖∑ i, y i • T (v i)‖ := by rw [← r,map_sum];simp only [map_smul]
    _ ≤ ∑ i, ‖y i‖ * κ := norm_sum_le_of_le _ fun i _ =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
    _ ≤ (K * ‖u‖) * κ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right b p
    _ = K * κ * ‖u‖ := by ring

theorem recover (c : cost v K) (T : B →L[ℂ] E) (k : 0 ≤ K)
    (p : 0 ≤ κ) (d : 0 ≤ δ) (s : K * δ ≤ 1/2)
    (h : ∀ i, ∃ e, ‖e‖ ≤ δ ∧ ‖T (v i + e)‖ ≤ κ) : ‖T‖ ≤ 2 * K * κ := by
  have b : ‖T‖ ≤ K * (κ + ‖T‖ * δ) := by
    apply control c T k (by positivity)
    intro i
    obtain ⟨e,a,z⟩ := h i
    have r := (T.le_opNorm e).trans (mul_le_mul_of_nonneg_left a (norm_nonneg T))
    simpa only [map_add,add_sub_cancel_right] using
      (norm_sub_le (T (v i + e)) (T e)).trans (add_le_add z r)
  nlinarith [mul_le_mul_of_nonneg_left s (norm_nonneg T)]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.control
#print axioms TargetThinQuotient.recover
