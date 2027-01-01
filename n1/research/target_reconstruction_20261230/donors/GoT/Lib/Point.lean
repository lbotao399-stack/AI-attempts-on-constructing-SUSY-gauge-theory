import GoT.Lib.Band
import GoT.Lib.Move
import GoT.Stmt.EnergyDense

/-!
# Unit bands, plateau tests at every scale, and integrals over translated tests

`q n`, `d n`: projections onto energy at most `n` and onto unit bands, with decay in `n`.
`exists_plateau`, `scale_semi`: plateau tests with polynomial seminorms.
`smear_functional`: `∫ h(x) L(tr x g) dx = L(h ∗ g)`. From the proof of `PointField`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace FourierTransform LineDeriv

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Point

/-! ## Projections onto the bands and their differences -/

section Proj

open PoincareRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

variable (sp : U.SpectrumIn forwardCone)

variable (den : Stmt.EnergyDense)

omit [CompleteSpace H] in
theorem energy_succ (k : ℕ) (v : U.smooth) :
    U.energy (k + 1) v = U.energy k v + U.P 0 (U.energy k v) := by
  simp only [energy, pow_succ', Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

omit [CompleteSpace H] in
theorem energy_zero (v : U.smooth) : U.energy 0 v = v := by simp [energy]

omit [CompleteSpace H] in
theorem gain {E : ℝ} (u : U.smooth)
    (h : E * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), (U.P 0 u : H)⟫_ℂ).re) :
    (1 + E) * ‖(u : H)‖ ≤ ‖((u + U.P 0 u : U.smooth) : H)‖ := by
  rcases eq_or_ne ‖(u : H)‖ 0 with z | z
  · rw [z, mul_zero]; exact norm_nonneg _
  have p : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
  have a : (⟪(u : H), ((u + U.P 0 u : U.smooth) : H)⟫_ℂ).re =
      ‖(u : H)‖ ^ 2 + (⟪(u : H), (U.P 0 u : H)⟫_ℂ).re := by
    rw [Submodule.coe_add, inner_add_right, add_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  have b := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (u : H) ((u + U.P 0 u : U.smooth) : H))
  rw [a] at b
  refine le_of_mul_le_mul_left ?_ p
  nlinarith

end Proj

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

end GoT.Point
