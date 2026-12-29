import ClosedThreshold

/-!
# A largest admissible invariant-mass bound when the reduced step is nonzero

The zero operator case has no largest finite rate. Keep both possibilities.
-/
noncomputable section
open Filter Topology Set TopologicalSpace
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (Z : ContinuumSector S L ι)

theorem ContinuumSector.admissible_rates (gap : ‖S.buffer - S.cut 0‖ < 1) :
    (S.buffer - S.cut 0 = 0 ∧ ∀ d : ℝ, 0 < d → Z.wordDecay d) ∨
    (0 < ‖S.buffer - S.cut 0‖ ∧
      IsGreatest {d : ℝ | 0 < d ∧ Z.wordDecay d} (-Real.log ‖S.buffer - S.cut 0‖)) := by
  by_cases h : S.buffer - S.cut 0 = 0
  · refine Or.inl ⟨h,fun d hd => (Z.word_iff_step hd).mpr ?_⟩
    rw [h, norm_zero]
    exact (Real.exp_pos _).le
  have pos := norm_pos_iff.mpr h
  have he := neg_pos.mpr (Real.log_neg pos gap)
  refine Or.inr ⟨pos, ⟨he,(Z.word_iff_step he).mpr ?_⟩, ?_⟩
  · rw [neg_neg, Real.exp_log pos]
  · rintro d ⟨hd,decay⟩
    have b := (Z.word_iff_step hd).mp decay
    have a := Real.log_le_log pos b
    rw [Real.log_exp] at a
    linarith

include Z in
theorem ContinuumSector.optimal_mass [SeparableSpace L] (pos : 0 < ‖S.buffer - S.cut 0‖)
    (gap : ‖S.buffer - S.cut 0‖ < 1) :
    let e := -Real.log ‖S.buffer - S.cut 0‖
    IsGreatest {d : ℝ | 0 < d ∧ ∀ p ∈ jointSupport S.μ,
      p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2} e ∧
    S.cut e = S.cut 0 ∧
    ∀ x : H, Tendsto (fun n : ℕ => (((Real.exp e : ℂ) • (S.buffer - S.cut 0)) ^ n) x)
      atTop (𝓝 0) := by
  obtain ⟨_,greatest⟩ := (Z.admissible_rates gap).resolve_left
    (fun h => pos.ne (by rw [h.1, norm_zero]))
  obtain ⟨⟨he,hw⟩,upper⟩ := greatest
  have mass := (Z.word_iff_mass he).mp hw
  refine ⟨⟨⟨he,mass⟩, ?_⟩, Z.action.flat_at_mass he mass, Z.action.strong_at_mass he mass⟩
  rintro d ⟨hd,hm⟩
  exact upper ⟨hd, (Z.word_iff_mass hd).mpr hm⟩

#print axioms XuGap.ContinuumSector.admissible_rates
#print axioms XuGap.ContinuumSector.optimal_mass
end XuGap
