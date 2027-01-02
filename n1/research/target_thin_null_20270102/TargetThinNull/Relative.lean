import TargetThinNull.Directions

/-! Normalize nonzero directions before passing to a subsequence. A zero subspace requires no choice of direction. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H K : Submodule ℂ E} {Y : ℕ → Submodule ℂ E}

theorem relative [FiniteDimensional ℂ E] (test : directions H Y)
    {F : E →ₗ[ℂ] E} (kill : ∀ a ∈ H, F a = 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ q in atTop, ∀ x ∈ Y q, ‖F x‖ ≤ ε * ‖x‖ := by
  filter_upwards [uniform_unit test kill pos] with q h x hx
  by_cases e : x = 0
  · simp [e]
  have h₀ := norm_pos_iff.mpr e
  have k := h _ ((Y q).smul_mem (‖x‖⁻¹ : ℂ) hx) (norm_smul_inv_norm e)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h₀.le,
    inv_mul_le_iff₀ h₀,mul_comm] at k
  exact k

theorem inject {R : E →ₗ[ℂ] H} {ε : ℝ} (small : ε < 1)
    (c : ∀ x ∈ K, ‖x - (R x : E)‖ ≤ ε * ‖x‖) :
    Function.Injective (R.comp K.subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  change R x = 0 at h
  have b := c x x.2
  rw [h,Submodule.coe_zero,sub_zero] at b
  by_contra a
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (show (x : E) ≠ 0 from
    fun z => a (Subtype.ext z))) small).not_ge b

end
end TargetThinNull

#print axioms TargetThinNull.relative
#print axioms TargetThinNull.inject
