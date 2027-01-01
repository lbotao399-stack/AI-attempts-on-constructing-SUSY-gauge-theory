import TargetGradedClusters.Reconstruct

/-! Only the zeroth and the top derivative enter the final bound. Schwartz convergence uses smoothness, with no extra seminorm on the right. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
theorem distribution_bound {d : ℕ} (a : Chart (d+1)) {δ : ℝ} (b : 0 < δ)
    (T : Test (d+1) →L[ℂ] ℂ) (m : ℕ) {z B : ℝ} (hz : 0 ≤ z) (hB : 0 ≤ B)
    (h : ∀ n, z * ‖T (mode a b n)‖ ≤ B * ((radius n:ℝ) + 1)^m)
    (f : Test (d+1)) (e : tsupport ⇑f ⊆ openCube (d+1) a)
    (l : ∀ x ∈ Function.support ⇑f, ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ)
    {Y : ℝ} (y : 0 ≤ Y) (hy : ∀ x, ‖f x‖ ≤ Y)
    (j : ∀ x, ‖iteratedFDeriv ℝ (m+(d+1)+2) ⇑f x‖ ≤ Y) :
    z * ‖T f‖ ≤ B * (2 * (2:ℝ)^(d+1)) * Y := by
  have c : HasCompactSupport ⇑f :=
    HasCompactSupport.of_support_subset_isCompact (compact_closedCube a) (by
      intro x hx i hi
      exact Set.Ioo_subset_Icc_self (e (subset_closure hx) i hi))
  have hn (x : ℂ) : ‖(z:ℂ)*x‖ = z * ‖x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
  have qi : max Y (Y / Real.pi^(m+(d+1)+2)) = Y :=
    max_eq_left (div_le_self y (one_le_pow₀ (by linarith [Real.pi_gt_three])))
  rw [← hn]
  have v := (distribution_series a b f e l T).mul_left (z : ℂ)
  refine le_of_tendsto v.norm (Eventually.of_forall fun t => ?_)
  refine (norm_sum_le _ _).trans ?_
  have s (n : Fin (d+1) → ℤ) :=
    cubeCoeff_bound_compact a n ⇑f (f.smooth _) c e Y Y y hy j
  refine le_trans (Finset.sum_le_sum (s:=t) (g:=fun n => Y*B*weight (d+1) n) ?_) ?_
  · intro n _
    rw [mul_left_comm]
    have u := s n
    rw [qi] at u
    exact fourierTerm_bound _ m n y u ((hn _).trans_le (h n))
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_weight_le _ t) (mul_nonneg y hB)).trans_eq (by ring)

end
end TargetGradedClusters

#print axioms TargetGradedClusters.distribution_bound
