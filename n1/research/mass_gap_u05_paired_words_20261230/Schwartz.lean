import PairedWords.Region

/-! Small translations of compactly supported profiles converge in the Schwartz topology. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

theorem translate_bound {f : Test} (hf : HasCompactSupport f) (k j : ℕ) :
    ∃ C : ℝ, ∀ v : E4, ‖v‖ ≤ 1 →
      SchwartzMap.seminorm ℂ k j (shiftT v f - f) ≤ C * ‖v‖ := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (region_compact hf 1).isBounded
  refine ⟨|r| ^ k * boundD f j,fun v hv => ?_⟩
  have hp : 0 ≤ boundD f j := apply_nonneg _ _
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro x
  by_cases h : x ∈ region f 1
  · have hl : ‖x‖ ≤ |r| := by
      apply le_trans _ (le_abs_self r)
      simpa [Metric.mem_closedBall] using hr h
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl k) (difference f j x v)
      (norm_nonneg _) (by positivity)
  · have d : x ∉ tsupport (⇑(shiftT v f - f)) := mt (@retain_supp v 1 hv f hf x) h
    have t : x ∉ tsupport (iteratedFDeriv ℝ j (⇑(shiftT v f - f))) :=
      fun e => d (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j e)
    rw [image_eq_zero_of_nmem_tsupport t,norm_zero,mul_zero]
    positivity

theorem translate_limit {f : Test} (hf : HasCompactSupport f) :
    Tendsto (fun v => shiftT v f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds]
  rintro ⟨k,j⟩ ε hε
  obtain ⟨C,hC⟩ := translate_bound hf k j
  have t : Tendsto (fun v : E4 => C * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_norm : Continuous
      (fun v : E4 => C * ‖v‖)).tendsto 0)
  filter_upwards [Metric.closedBall_mem_nhds (0:E4) zero_lt_one,
    t.eventually (gt_mem_nhds hε)] with v hv ht
  exact lt_of_le_of_lt (hC v (by simpa [Metric.mem_closedBall] using hv)) ht

#print axioms PairedWords.translate_bound
#print axioms PairedWords.translate_limit

end PairedWords
end
