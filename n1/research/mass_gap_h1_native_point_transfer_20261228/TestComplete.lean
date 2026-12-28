import D4Bridge.TestSeries

/-!
# Completeness in the test topology

Use a subsequence with increments small in a growing square of the
defining seminorms. Each fixed seminorm then sees a summable tail.
The completeness proof remains local to this argument.
-/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap Uniformity
namespace XuGap.NativeSchwartz
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem test_complete : CompleteSpace 𝓢(X, ℂ) := by
  letI : (𝓤 𝓢(X, ℂ)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  let p := schwartzSeminormFamily ℂ X ℂ
  let A (n : ℕ) := (Finset.range (n+1)).product (Finset.range (n+1))
  let W (n : ℕ) := {g : 𝓢(X, ℂ) | ∀ j ∈ A n, p j g < (1/2 : ℝ)^n}
  let V (n : ℕ) := {x : 𝓢(X, ℂ) × 𝓢(X, ℂ) | x.1 - x.2 ∈ W n}
  have hv (n : ℕ) : V n ∈ 𝓤 𝓢(X, ℂ) := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    refine preimage_mem_comap ?_
    change ∀ᶠ g in 𝓝 (0 : 𝓢(X, ℂ)), ∀ j ∈ A n, p j g < (1/2 : ℝ)^n
    rw [Filter.eventually_all_finset]
    intro j _
    exact (((schwartz_withSeminorms ℂ X ℂ).continuous_seminorm j).tendsto 0).eventually
      (gt_mem_nhds (by rw [map_zero]; positivity))
  obtain ⟨φ,hφ,hv'⟩ := CauchySeq.subseq_mem hv hu
  let a (i : ℕ) := u (φ (i+1)) - u (φ i)
  have hs (k d : ℕ) : Summable fun i => SchwartzMap.seminorm ℂ k d (a i) := by
    let m := max k d
    have sum := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    rw [← summable_nat_add_iff m] at sum ⊢
    exact Summable.of_nonneg_of_le (fun i => apply_nonneg _ _) (fun i =>
      (hv' (i+m) (k,d) (by simp [A,m]; omega)).le) sum
  obtain ⟨g,hg⟩ := test_series_limit a hs
  refine ⟨g + u (φ 0),tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  convert hg.add_const (u (φ 0)) using 1
  ext1 n
  change u (φ n) = (∑ i ∈ Finset.range n, (u (φ (i+1)) - u (φ i))) + u (φ 0)
  rw [Finset.sum_range_sub (fun i => u (φ i)),sub_add_cancel]

theorem test_barrelled : BarrelledSpace ℂ 𝓢(X, ℂ) := by
  letI : (𝓤 𝓢(X, ℂ)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI := test_complete X
  infer_instance

#print axioms XuGap.NativeSchwartz.test_complete
#print axioms XuGap.NativeSchwartz.test_barrelled
end XuGap.NativeSchwartz
