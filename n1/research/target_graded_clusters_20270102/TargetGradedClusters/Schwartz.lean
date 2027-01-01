import Mathlib

/-! Uniform convergence of the derivatives on a common compact support implies convergence in Schwartz space. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem to_schwartz {A : Type*} {l : Filter A} {S : Set E} (s : IsCompact S)
    (F : A → 𝓢(E, ℂ)) (f : 𝓢(E, ℂ))
    (hs : ∀ a, tsupport ⇑(F a - f) ⊆ S)
    (h : ∀ k : ℕ, TendstoUniformly (fun a => iteratedFDeriv ℝ k ⇑(F a))
      (iteratedFDeriv ℝ k ⇑f) l) :
    Tendsto F l (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds]
  obtain ⟨R,m⟩ := s.isBounded.exists_norm_le
  let D := max R 1
  have z : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rintro ⟨k,n⟩ ε e
  filter_upwards [(Metric.tendstoUniformly_iff.mp (h n)) (ε/2/D^k) (by positivity)] with a H
  refine (SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity : 0 ≤ ε/2) ?_).trans_lt
    (half_lt_self e)
  intro x
  by_cases v : x ∈ S
  · have t : ‖x‖ ≤ D := le_trans (m x v) (le_max_left _ _)
    change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(F a) - ⇑f) x‖ ≤ _
    rw [iteratedFDeriv_sub ((F a).smooth n) (f.smooth n),Pi.sub_apply,← dist_eq_norm,dist_comm]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) t k) (H x).le
      dist_nonneg (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have r : x ∉ tsupport (iteratedFDeriv ℝ n ⇑(F a - f)) :=
    fun hx => v (hs a (tsupport_iteratedFDeriv_subset n hx))
  rw [image_eq_zero_of_notMem_tsupport r,norm_zero,mul_zero]
  positivity

end
end TargetGradedClusters

#print axioms TargetGradedClusters.to_schwartz
