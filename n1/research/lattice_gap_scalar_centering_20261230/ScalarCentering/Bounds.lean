import ScalarCentering.Support

namespace ScalarCentering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {a W D H : ℝ} {f : Point → E}

/-- Support counting is used for translates of a profile, never for the
absolute mass of the scalar array. -/
theorem supported_sum {ι : Type*} [Fintype ι] (s : Finset ι) (v : ι → E)
    (hs : ∀ i, i ∉ s → v i = 0) (hv : ∀ i, ‖v i‖ ≤ H) (hh : 0 ≤ H)
    (hD : a ^ 4 * (s.card : ℝ) ≤ D) : ‖(a ^ 4) • ∑ i, v i‖ ≤ D * H := by
  have he : ∑ i ∈ s, v i = ∑ i, v i :=
    Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hs i hi)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a ^ 4)]
  have hn : ‖∑ i ∈ s, v i‖ ≤ (s.card : ℝ) * H := by
    simpa [nsmul_eq_mul] using (norm_sum_le s v).trans
      (Finset.sum_le_card_nsmul s (fun i => ‖v i‖) H (fun i _ => hv i))
  exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ a ^ 4)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD hh)

variable [NeZero n]

theorem grid_bound (ha : 0 < a) (hW : 0 ≤ W) (hs : Localized (n * a) W f)
    (hv : ∀ x, ‖f x‖ ≤ H) (x : Point) : ‖gridSum n a f x‖ ≤ (W + a) ^ 4 * H := by
  obtain ⟨s, hD, hcover⟩ := local_sites ha hW hs x
  exact supported_sum s (fun k => f (x + site a k))
    (fun k h => Classical.byContradiction fun hn => h (hcover k hn))
    (fun _ => hv _) ((norm_nonneg _).trans (hv x)) hD

/-- The union of both translated supports matters for the top difference. -/
theorem grid_osc (ha : 0 < a) (hW : 0 ≤ W) (hs : Localized (n * a) W f)
    (i : Axis) (ho : ∀ u, Osc a H (fun t => f (u + step i t))) (x : Point) :
    Osc a (2 * (W + a) ^ 4 * H) (fun t => gridSum n a f (x + step i t)) := by
  intro t r hr
  obtain ⟨s, hD, hcover⟩ := local_union ha hW hs (x + step i r) (x + step i t)
  unfold gridSum
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  apply supported_sum s _ _ _ _ hD
  · intro k hk
    rw [(hcover k hk).1, (hcover k hk).2, sub_zero]
  · intro k
    simpa only [add_right_comm x (site a k)] using ho (x + site a k) t r hr
  · exact (norm_nonneg _).trans (ho x t r hr)

end ScalarCentering

#print axioms ScalarCentering.supported_sum
#print axioms ScalarCentering.grid_bound
#print axioms ScalarCentering.grid_osc
