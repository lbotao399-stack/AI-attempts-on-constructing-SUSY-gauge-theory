import XuGap.WardTaperLinks
import XuGap.SeaPartition

/-!
# The actual continuous weighted density on the original link probability
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n]

def density (β : ℝ) (a : Slot n → ℝ) (U : Config n) := gaugeDensity β U * native a U
def total (β : ℝ) (a : Slot n → ℝ) := ∫ U, density β a U ∂linkMeasure n

theorem density_nn (β : ℝ) (a : Slot n → ℝ) (U : Config n) : 0 ≤ density β a U :=
  mul_nonneg (density_nonneg β U) (amplitude_nn _ _)

theorem density_cont (β : ℝ) (a : Slot n → ℝ) : Continuous (density β a) := by
  let A : Config n → Op n := fun U => (1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))
  have ht : Continuous A := continuous_const.smul (continuous_const.add
    (continuous_const.mul (polarityExtension_continuous.comp wilsonH_continuous)))
  have he : density β a = fun U => gaugeDensity β U * amplitude a (1-A U) := by
    funext U
    by_cases hu : gaugeDensity β U = 0
    · simp [density,hu]
    · simp only [density, native, overlap, A,
        polarityExtension_eq_actual β U (actual_slack_admitted β U hu)]
  rw [he]
  have hb : Continuous (fun U => base (rem a) (1-A U)) :=
    continuous_const.sub (continuous_const.mul (continuous_const.sub ht))
  exact (gaugeDensity_continuous β).mul hb.matrix_det.norm.sqrt

theorem density_int (β : ℝ) (a : Slot n → ℝ) : Integrable (density β a) (linkMeasure n) :=
  letI := links_probability n
  (density_cont β a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem density_pf (β : ℝ) {a : Slot n → ℝ} (ha : paired a) (U : Config n) :
    density β a U = gaugeDensity β U * ‖profilePf a U‖ := by
  by_cases hu : gaugeDensity β U = 0
  · simp [density,hu]
  · rw [density,profile_norm hu ha]

#print axioms XuGap.WardTaper.density
#print axioms XuGap.WardTaper.total
#print axioms XuGap.WardTaper.density_nn
#print axioms XuGap.WardTaper.density_cont
#print axioms XuGap.WardTaper.density_int
#print axioms XuGap.WardTaper.density_pf

end XuGap.WardTaper
