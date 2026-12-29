import LineDensity
import StrongBoundary

/-!
# The spectral reading on a general translation line
-/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem line_wave (x p : FourMomentum) (t : ℝ) :
    translationWave (t • x) p = timePhase t (lineFrequency x p) := by
  simp only [translationWave,lineFrequency,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,
    smul_eq_mul,timePhase]
  congr 3
  ring

theorem JointSpectrum.line_integral (x : FourMomentum) (t : ℝ) (v : H) :
    ⟪v, (S.U (t • x) - S.cut 0) v⟫_ℂ = ∫ E, timePhase t E ∂S.linePart x v := by
  have hm : MeasurableSet {p : FourMomentum | p.1 ≠ 0} :=
    (measurableSet_singleton (0:ℝ)).compl.preimage measurable_fst
  rw [U, cut, ← S.sub (translationWave_bounded _) (energySymbol_bounded _),
    S.measure ((translationWave_bounded _).diff (energySymbol_bounded _)),
    linePart, integral_map (frequency_cont x).aemeasurable (timePhase_cont _).aestronglyMeasurable,
    ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [S.ae_jointSupport v] with p hp
  have h := S.support_future p hp
  rw [line_wave]
  rcases ((norm_nonneg _).trans h).eq_or_lt with he|he
  · have h₀ : p.2 = 0 := norm_le_zero_iff.mp (h.trans he.ge)
    simp [lineFrequency,energySymbol,← he,h₀,timePhase]
  · simp [energySymbol,not_le.mpr he,he.ne']

#print axioms XuGap.line_wave
#print axioms XuGap.JointSpectrum.line_integral
end XuGap
