import TargetReconstruction.Twisted.Symmetry
import TargetReconstruction.Twisted.Pfaffian
import TargetReconstruction.Twisted.Regular

/-! Following Paper/Partition.lean, we factor the fixed mass integral out
of the twisted partition function. The remaining real integral is nonnegative. -/

namespace TargetReconstruction
open MeasureTheory Paper

theorem partitionP_nonneg (N : ℕ+) {c : SU2 → ℝ} (h : Paper.IsCutoff c) (β : ℝ) : 0 ≤ partitionP N c β := by
  have pointwise (U : GaugeField (N*2)) : ∃ r : ℝ, 0 ≤ r ∧
      (twistedWeight β c U : ℂ) *
        berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))) =
      (r : ℂ) * massIntegral N := by
    by_cases n : twistedWeight β c U = 0
    · exact ⟨0, le_rfl, by simp [n]⟩
    have reg := twisted_regular h n
    obtain ⟨r,hr,e⟩ := gaussian_nonneg_factor _ (periodic_form _ reg)
      (periodicOverlap_transpose _ reg) (periodicOverlap_conj _ reg)
    exact ⟨twistedWeight β c U * r, mul_nonneg (twistedWeight_nonneg h U) hr,
      by rw [e, Complex.ofReal_mul, mul_assoc]⟩
  choose r hr eq using pointwise
  have factor : twistedIntegral N β c =
      ((∫ U, r U ∂gaugeMeasure (N*2) : ℝ) : ℂ) * massIntegral N := by
    unfold twistedIntegral
    rw [← integral_complex_ofReal, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ eq)
  rw [partitionP, factor, mul_div_cancel_right₀ _ mass_ne, Complex.ofReal_re]
  exact integral_nonneg hr

end TargetReconstruction
