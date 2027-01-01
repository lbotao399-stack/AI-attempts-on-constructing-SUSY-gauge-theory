import TargetCellBounds.GridData

/-! Enclose compact supports in axis-parallel closed boxes before choosing any cutoff or wall origin. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {D : Box k}

theorem enclosing {D : Set Space} (hD : IsCompact D) :
    ∃ l u : Space, (∀ μ, l μ ≤ u μ) ∧ D ⊆ brick l u := by
  obtain ⟨R,hR,h⟩ := local_bounds hD
  let l := WithLp.toLp 2 (fun _ : Fin 4 => -R)
  let u := WithLp.toLp 2 (fun _ : Fin 4 => R)
  refine ⟨l,u,fun μ => ?_,fun x hx μ => ?_⟩
  · change -R ≤ R
    linarith
  · change -R ≤ x μ ∧ x μ ≤ R
    exact abs_le.mp (by simpa using (PiLp.norm_apply_le x μ).trans (h x hx))

theorem enclosures (hD : ∀ i, IsCompact (D i)) :
    ∃ l u : Fin k → Space, (∀ i μ, l i μ ≤ u i μ) ∧
      ∀ b : Factors k, InBox b D → InBox b (fun i => brick (l i) (u i)) := by
  choose l u h w using fun i => enclosing (hD i)
  exact ⟨l,u,h,fun b hb i => (show tsupport (b i) ⊆ D i from hb i).trans (w i)⟩

theorem wider (l u : Fin k → Space) :
    ∃ d : ℝ, 0 < d ∧ ∀ μ, (∑ i, (u i μ - l i μ)) < d := by
  let w (μ : Fin 4) := ∑ i, (u i μ - l i μ)
  obtain ⟨R,hR⟩ := (Set.finite_range w).bddAbove
  exact ⟨max R 0 + 1,by positivity,fun μ =>
    lt_of_le_of_lt ((hR (mem_range_self μ)).trans (le_max_left _ _)) (lt_add_one _)⟩

end
end TargetReconstruction.Cells
