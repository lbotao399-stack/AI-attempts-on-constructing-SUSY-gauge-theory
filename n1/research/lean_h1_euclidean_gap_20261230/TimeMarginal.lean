import EnergyDensity

/-!
# The connected time reading uses precisely the off-zero marginal
-/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.time_integral (t : ℝ) (v : H) :
    ⟪v, (S.U (t,0) - S.cut 0) v⟫_ℂ = ∫ E, timePhase t E ∂S.energyPart v := by
  rw [U, cut, ← S.sub (translationWave_bounded _) (energySymbol_bounded _),
    S.measure ((translationWave_bounded _).diff (energySymbol_bounded _)),
    energyPart, Measure.restrict_map measurable_fst (measurableSet_singleton _).compl,
    integral_map measurable_fst.aemeasurable (timePhase_cont _).aestronglyMeasurable,
    ← integral_indicator ((measurableSet_singleton _).compl.preimage measurable_fst)]
  apply integral_congr_ae
  filter_upwards [S.ae_jointSupport v] with p hp
  have h0 := (norm_nonneg _).trans (S.support_future p hp)
  rcases h0.eq_or_lt with h|h
  · simp [translationWave,energySymbol, ← h,timePhase]
  · simp [translationWave,energySymbol,not_le.mpr h,h.ne',timePhase,mul_comm]

#print axioms XuGap.JointSpectrum.time_integral
end XuGap
