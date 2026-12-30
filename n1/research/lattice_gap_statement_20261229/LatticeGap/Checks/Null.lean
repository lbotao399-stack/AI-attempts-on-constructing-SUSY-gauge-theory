import LatticeGap.Checks.Bilinear

/-! In almost every theory of a limit some field of dimension three is not zero. -/

noncomputable section
open MeasureTheory

namespace LatticeGap

theorem finrank_null_lt :
    Module.finrank ℂ ↥(freeNull ⊓ Label.dim 6) < Module.finrank ℂ ↥(Label.dim 6) := by
  obtain ⟨V, hV, h⟩ := bilinear
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_right fun e => h (e.symm ▸ hV : V ∈ freeNull ⊓ Label.dim 6).1)

theorem null_strict {tr : Trajectory} {R : Renormalization tr} {v : Vacua}
    (h : IsLatticeLimit R v) : ∀ᵐ l ∂v.μ, ∃ V ∈ Label.dim 6, v.read l V ≠ 0 := by
  filter_upwards [h.null] with l hl
  by_contra! hc
  have e : LinearMap.ker (v.read l) ⊓ Label.dim 6 = Label.dim 6 :=
    inf_eq_right.2 fun V hV => hc V hV
  have := hl 6
  rw [e] at this
  exact absurd this (not_le.2 finrank_null_lt)

end LatticeGap
