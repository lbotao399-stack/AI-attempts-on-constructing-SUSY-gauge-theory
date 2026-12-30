import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Function.L2Space

/-! # Two families with the same scalar products

If the vectors `u i` and `s i` have the same scalar products among themselves, and `⟨u i, x⟩ = ⟨s i, q⟩`, then `|⟨w, x⟩| ≤ ‖w‖ ‖q‖` for
each `w` in the closed span of the `u i`. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace OneVacuum

theorem gram {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {u : ι → H} {s : ι → K} (g : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪s i, s j⟫_ℂ) {x : H} {q : K} (hq : ∀ i, ⟪u i, x⟫_ℂ = ⟪s i, q⟫_ℂ)
    {w : H} (hw : w ∈ closure (Submodule.span ℂ (Set.range u) : Set H)) : ‖⟪w, x⟫_ℂ‖ ≤ ‖w‖ * ‖q‖ := by
  have cl : IsClosed {w : H | ‖⟪w, x⟫_ℂ‖ ≤ ‖w‖ * ‖q‖} := isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (fun w hw => ?_) cl hw
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  let v := c.sum fun i a => a • s i
  have n : ‖c.sum fun i a => a • u i‖ = ‖v‖ := by
    have e : ⟪c.sum fun i a => a • u i, c.sum fun i a => a • u i⟫_ℂ = ⟪v, v⟫_ℂ := by
      simp only [v, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, g]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ v, e]
  have e : ⟪c.sum fun i a => a • u i, x⟫_ℂ = ⟪v, q⟫_ℂ := by
    simp only [v, Finsupp.sum, sum_inner, inner_smul_left, hq]
  change ‖⟪c.sum fun i a => a • u i, x⟫_ℂ‖ ≤ ‖c.sum fun i a => a • u i‖ * ‖q‖
  rw [e, n]
  exact norm_inner_le_norm _ _

end OneVacuum
