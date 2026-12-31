import ChargeLimit.FreeGramNorm

/-! An optional sufficient estimate on the normalization matrix. Its constant may depend on the outer period. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

open scoped Matrix.Norms.L2Operator

structure Control (F : Flow) (δ : ℝ) : Prop where
  cutoff : IsCutoff F.grid.c
  base : 0 < F.base
  valid : ∀ᶠ x in nested, F.Valid x
  size_bound : ∀ᶠ i in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    max ‖F.slot (i,j)‖ ‖F.dual (i,j)‖ * ‖F.Z (i,j)‖ ≤
      C * (F.M (i,j)) ^ ((7:ℝ)/2+2*δ)

theorem Control.columns (h : Control F δ) : Columns F δ := by
  refine ⟨h.cutoff,h.valid,?_⟩
  filter_upwards [h.size_bound,nested_iff.mp h.valid] with i hi hv
  obtain ⟨C,hC,hb⟩ := hi
  have hp := h.base
  refine ⟨F.base^4 * C,by positivity,?_⟩
  filter_upwards [hb,hv] with j hj hx
  have ha : 0 < F.grid.a (i,j) := by
    by_contra! hn
    exact (div_nonpos_of_nonneg_of_nonpos hp.le hn).not_gt hx.ratio
  intro α
  exact ⟨coefficient_bound ha hx.ratio rfl hx.equiv _
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans hj),
    coefficient_bound ha hx.ratio rfl hx.equiv _
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans hj)⟩

end ChargeLimit.FreeGram
