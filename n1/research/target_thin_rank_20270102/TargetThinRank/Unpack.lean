import TargetThinRank.Observable

/-! Remove the field scalar against an arbitrary fixed spectator, using precisely the same unmarked integral. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {r : ℕ+} {c : SU2 → ℝ} {β₀ : ℝ}
    {A : E →ₗ[ℂ] Observable r} {O : Observable r}

theorem cancel_scalar (hc : IsCutoff c) (β₀ : ℝ) {D R G : Observable r} {s : ℂ}
    (t : Tame R) (u : Tame G) (v : Tame O) (z : latticeIntegral β₀ c R = 0)
    (e : D = R - G - s • (1 : Observable r)) :
    pair β₀ c D O = datum β₀ c (R * O) - datum β₀ c (G * O) +
      datum β₀ c G * datum β₀ c O := by
  have p := literal hc β₀ t u v e
  have w : Tame (1 : Observable r) := tame_const _
  have a := literal hc β₀ t u w e
  simp only [mul_one,z] at a
  have b : latticeIntegral β₀ c (1 : Observable r) = vacuum r β₀ c := rfl
  rw [b] at a
  unfold pair datum
  rw [sub_eq_iff_eq_add.mp p,sub_eq_iff_eq_add.mp a]
  field_simp [vacuum_ne r β₀ hc]
  ring

theorem divided (hc : IsCutoff c) {D : Observable r} {δ : ℝ}
    (d : ‖latticeIntegral β₀ c D‖ ≤ δ * ‖vacuum r β₀ c‖) :
    ‖datum β₀ c D‖ ≤ δ := by
  rw [datum,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (vacuum_ne _ _ hc))).mpr d

theorem magnitude (hc : IsCutoff c) {D R G : Observable r} {s : ℂ} {δ : ℝ}
    (t : Tame R) (u : Tame G) (v : Tame O) (z : latticeIntegral β₀ c R = 0)
    (e : D = R - G - s • (1 : Observable r))
    (h : ‖latticeIntegral β₀ c (R * O)‖ + ‖latticeIntegral β₀ c (G * O)‖ ≤
      δ * ‖vacuum r β₀ c‖) (b : ‖latticeIntegral β₀ c G‖ ≤ δ * ‖vacuum r β₀ c‖) :
    ‖pair β₀ c D O‖ ≤ δ * (1 + ‖datum β₀ c O‖) := by
  rw [cancel_scalar hc β₀ t u v z e,mul_add,mul_one]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_sub_le ..).trans ?_) ?_
  · rw [datum,datum,norm_div,norm_div,← add_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (vacuum_ne _ _ hc))).mpr h
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (divided hc b) (norm_nonneg _)

end
end TargetThinRank

#print axioms TargetThinRank.cancel_scalar
#print axioms TargetThinRank.divided
#print axioms TargetThinRank.magnitude
