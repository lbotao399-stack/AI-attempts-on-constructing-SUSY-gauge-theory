import EnergyTrace

/-! # Uniform control over all hierarchy labels by the small periods -/
namespace Paper
open Filter Set
open scoped Topology
noncomputable section

theorem energy_hierarchy_bound {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r)
    (u : ℕ → ℕ → ℝ) {E : ℕ → ℝ}
    (h₀ : ∀ i < k, BddAbove (range (u i)))
    (h : ∀ i l, u (i+k) l ≤ r * u i (l+1) + E i) :
    ∀ i, BddAbove (range (u i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < k
    · exact h₀ i hi
    obtain ⟨b,hb⟩ := ih (i-k) (by omega)
    refine ⟨r*b + E (i-k),?_⟩
    rintro _ ⟨l,rfl⟩
    have he := h (i-k) l
    rw [Nat.sub_add_cancel (by omega : k ≤ i)] at he
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (hb (mem_range_self (l+1))) hr) le_rfl)

theorem energy_hierarchy_decay {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (u : ℕ → ℕ → ℝ) {E : ℕ → ℝ}
    (h₀ : ∀ i < k, BddAbove (range (u i)))
    (hu : ∀ i l, 0 ≤ u i l) (he : Tendsto E atTop (𝓝 0))
    (h : ∀ i l, u (i+k) l ≤ r * u i (l+1) + E i) :
    Tendsto (fun i => ⨆ l, u i l) atTop (𝓝 0) := by
  have hb := energy_hierarchy_bound hk hr u h₀ h
  refine energy_period_decay hk hr hr' (fun i => (hu i 0).trans (le_ciSup (hb i) 0)) he ?_
  exact Eventually.of_forall fun i => ciSup_le fun l =>
    (h i l).trans (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hb i) (l+1)) hr) le_rfl)

end
end Paper
