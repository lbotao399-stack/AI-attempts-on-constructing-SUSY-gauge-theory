import VacuumTests.Average

/-! On every finite dimensional subspace the original translation action is uniformly close to the identity in a neighborhood of the origin. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

omit [CompleteSpace H] in
theorem relative_move (J : JointSpectrum H) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0 : Momentum), ∀ x ∈ E, ‖J.move z x - x‖ ≤ δ * ‖x‖ := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hu : ∀ᶠ z in 𝓝 (0 : Momentum), ∀ y ∈ sphere (0:E) 1,
      ‖J.move z (y : H) - (y : H)‖ < δ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun u : Momentum × E =>
        ‖J.move u.1 (u.2 : H) - (u.2 : H)‖) :=
      ((J.move_cont continuous_fst (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_subtype_val.comp continuous_snd)).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [J.move_zero] using hδ))
  filter_upwards [hu] with z hz
  intro x hx
  by_cases h : x = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  let c : ℂ := ↑‖x‖⁻¹
  have he : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  let y : E := ⟨c • x,E.smul_mem c hx⟩
  have hy : y ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖c • x‖ = 1
    rw [norm_smul,he,inv_mul_cancel₀ hp.ne']
  have hw : ‖J.move z (c • x) - c • x‖ < δ := hz y hy
  rw [map_smul,← smul_sub,norm_smul,he,inv_mul_lt_iff₀ hp,mul_comm] at hw
  exact hw.le

#print axioms XuGap.VacuumTests.relative_move

end XuGap.VacuumTests
