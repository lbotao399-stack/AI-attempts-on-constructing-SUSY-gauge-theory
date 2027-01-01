import TargetProductPeriods.TwoScales

/-! Dominate each joint Schwartz seminorm by a product of seminorms on the factors. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ}

theorem tensor_index (k : ℕ) (i : ℕ × ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Factors k,
      schwartzSeminormFamily ℂ (Sites k) ℂ i (Boundary.tensor u) ≤
        K * ∏ j, gauge (Finset.Iic i) (u j) := by
  obtain ⟨r,n⟩ := i
  obtain ⟨K,hK,H⟩ := Boundary.tensor_bound (ι := Fin k) (E := Space) r n
  refine ⟨K * (2^r)^k,by positivity,fun u => ?_⟩
  have hp := Finset.prod_nonneg (s := Finset.univ) fun (j : Fin k) _ =>
    apply_nonneg (gauge (Finset.Iic (r,n))) (u j)
  refine SchwartzMap.seminorm_le_bound ℂ r n _ (by positivity) fun x => ?_
  have hx := H u x
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← mul_assoc] at hx
  exact hx

theorem tensor_gauge (k : ℕ) (s : Orders) :
    ∃ (K : ℝ) (t : Orders), 0 ≤ K ∧ ∀ u : Factors k,
      gauge s (Boundary.tensor u) ≤ K * ∏ j, gauge t (u j) := by
  choose C hC H using tensor_index k
  let t : Orders := s.biUnion Finset.Iic
  refine ⟨∑ i ∈ s, C i,t,Finset.sum_nonneg fun i _ => hC i,fun u => ?_⟩
  have ht := Finset.prod_nonneg (s := Finset.univ) fun j _ => apply_nonneg (gauge t) (u j)
  refine Seminorm.finset_sup_apply_le
    (mul_nonneg (Finset.sum_nonneg fun i _ => hC i) ht) fun i hi => ?_
  have his : Finset.Iic i ⊆ t := fun _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  refine (H i u).trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => apply_nonneg _ _) (fun j _ => gauge_mono his (u j))) (hC i)).trans ?_)
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) hi) ht

end
end TargetReconstruction.UniformOrder
