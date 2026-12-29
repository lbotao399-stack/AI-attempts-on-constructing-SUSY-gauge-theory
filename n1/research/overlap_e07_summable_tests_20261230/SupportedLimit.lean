import SupportedAtlas

/-!
# Vanishing for cutoff-dependent measured lists and test families
-/
noncomputable section
open UnitAddTorus Finset Filter Topology
namespace E07.Review
variable {A U Z V N : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {p : ℕ}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem supported_limit (l : Filter N) (h : ℕ) (s : N → Finset A) (z : Finset Z)
    (K : Z → Set (UnitAddTorus (Fin p)))
    (T : ∀ _ : N, ∀ j, A → boxSpace (K j) →ₗ[ℂ] V)
    (M : Z → Jet p) (J : N → Z → U → Jet p) (d : N → Z → A → U → ℂ)
    (C : Z → ℝ) (b : N → Z → ℝ) (hC : ∀ j ∈ z, 0 ≤ C j)
    (hb : ∀ n, ∀ j ∈ z, 0 ≤ b n j)
    (smooth : ∀ j, SmoothJet (M j))
    (off : ∀ j x, x ∉ K j → M j [] x = 0)
    (hd : ∀ n j u, SmoothJet (J n j u))
    (small : ∀ n j u x, x ∉ K j → J n j u [] x = 0)
    (plateau : ∀ n, ∀ j ∈ z, ∀ u x, J n j u [] x ≠ 0 → M j [] x = 1)
    (bound : ∀ n, ∀ j ∈ z, ∀ u a, a.length ≤ h + (p+1) → ‖J n j u a‖ ≤ C j)
    (sign : ∀ n, ∀ j ∈ z, ∀ i ∈ s n, ∀ u, ‖d n j i u‖ ≤ 1)
    (common : ∀ n, ∀ j ∈ z, BoxBound h (s n) (T n j) (b n j))
    (zero : ∀ j ∈ z, Tendsto (fun n => b n j) l (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, sSup (Set.range fun u =>
      ‖∑ j ∈ z, d n j i u • T n j i (boxTest (J n j u) (hd n j u) (small n j u))‖))
      l (𝓝 0) := by
  have lim : Tendsto (fun n => ∑ j ∈ z, b n j * liftCost h (M j) (C j))
      l (𝓝 0) := by
    have k := tendsto_finset_sum z (fun j hj => (zero j hj).mul_const (liftCost h (M j) (C j)))
    simpa only [zero_mul,sum_const_zero] using k
  refine squeeze_zero (fun n => sum_nonneg fun i _ => ?_) (fun n => ?_) lim
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨u,rfl⟩
    exact norm_nonneg _
  · exact supported_assignment h (s n) z K (T n) M (J n) (d n) C (b n) hC (hb n)
      smooth off (hd n) (small n) (plateau n) (bound n) (sign n) (common n)

#print axioms E07.Review.supported_limit
end E07.Review
