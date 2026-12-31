import TargetUniformOrder.Interior

/-! On a fixed test ball one constant suffices for all large periods. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : ArrayForm X} {K : Set X} {s : Orders} {m : ℕ}

theorem fixed_ball (hK : IsClosed K) (h : PointBounds A K) (s : Orders) :
    ∃ (t : Orders) (r D : ℝ), 0 < r ∧ 0 ≤ D ∧
      ∀ᶠ m in atTop, FixedPeriod A K s m → ∀ f ∈ testsOn K, gauge t f < r →
        ∀ᶠ n in atTop, ‖A m n f‖ ≤ D := by
  obtain ⟨N,g,hg⟩ := interior_slice hK h s
  obtain ⟨t,r,hr,ht⟩ := relative_ball g hg hK
  have h₀ : g ∈ slice A K s N := interior_subset hg
  refine ⟨t,r,(N+1 : ℝ) + (N+1 : ℝ),hr,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  intro hB f hf he
  have ha := h₀ m hm hB 1 zero_lt_one
  have hb := ht f hf he m hm hB 1 zero_lt_one
  filter_upwards [ha,hb] with n hn hn'
  change ‖A m n (g.val - f)‖ ≤ _ at hn'
  calc
    ‖A m n f‖ = ‖A m n g.val - A m n (g.val - f)‖ := by rw [map_sub,sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hn hn')

end
end TargetReconstruction.UniformOrder
