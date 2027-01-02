import WindowCompact

/-! # Countably many genuine tests for bounded sequences of linear measurements

The maps from test functions need not be injective. All representatives
are chosen in the original test family, without extending its support.
-/
namespace Paper.Occupied
open Filter TopologicalSpace
open scoped Topology
noncomputable section

theorem dense_measurements {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SeparableSpace E] {X : Type*} (g : X → E) :
    ∃ S : Set X, S.Countable ∧
      ∀ (L : ℕ → E →L[ℂ] ℂ) (M : ℝ), (∀ᶠ n in atTop, ‖L n‖ ≤ M) →
        (∀ x ∈ S, Tendsto (fun n => L n (g x)) atTop (𝓝 0)) →
          ∀ x, Tendsto (fun n => L n (g x)) atTop (𝓝 0) := by
  classical
  obtain ⟨s,hc,hd⟩ := exists_countable_dense (Set.range g)
  let pick : (Set.range g) → X := fun y => y.property.choose
  refine ⟨pick '' s,hc.image _,?_⟩
  intro L M hM hL x
  have hp : 0 ≤ M := by
    obtain ⟨n,hn⟩ := hM.exists
    exact (norm_nonneg _).trans hn
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp (hd ⟨g x,Set.mem_range_self x⟩)
    (ε / 2 / (M+1)) (by positivity)
  have hv : g (pick y) = y.val := y.property.choose_spec
  have hu : ‖g x - g (pick y)‖ * (M+1) < ε / 2 := by
    rw [hv,← dist_eq_norm]
    exact (lt_div_iff₀ (by positivity : 0 < M+1)).mp hy'
  filter_upwards [hM,(Metric.tendsto_nhds.mp (hL _ ⟨y,hy,rfl⟩) (ε/2) (by positivity))]
    with n hn ht
  rw [dist_zero_right] at ht ⊢
  calc
    _ ≤ ‖L n (g x) - L n (g (pick y))‖ + ‖L n (g (pick y))‖ := norm_le_norm_sub_add _ _
    _ < ε/2 + ε/2 := by
      refine add_lt_add ?_ ht
      rw [← map_sub]
      refine ((L n).le_opNorm _).trans_lt ?_
      rw [mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (hn.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) hu
    _ = ε := add_halves _

end
end Paper.Occupied
