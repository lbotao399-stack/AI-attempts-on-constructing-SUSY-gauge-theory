import XuGap.WardDefectExtract
import XuGap.WardGramOriginal

/-!
# Original product integral with fixed truncation degree
-/

noncomputable section
open MeasureTheory
open XuGap.WardGram XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardDefect

variable {n : ℕ} [NeZero n] (β m : ℝ) (p q : ℕ) (b : ℝ)

def envelope (U : Config n) := gaugeDensity β U * reference (kernel U m) p q b

def mass (n : ℕ) [NeZero n] : ℝ := ∫ U : Config n, envelope β m p q b U ∂linkMeasure n

theorem envelope_nn (U : Config n) : 0 ≤ envelope β m p q b U :=
  mul_nonneg (density_nonneg _ _) (reference_nn _ _ _ _)

theorem envelope_continuous (hp : 0 < p) : Continuous (envelope (n := n) β m p q b) := by
  let A := fun U : Config n => orderedMatrix (majoranaExtension U m)
  have h : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun U : Config n =>
      majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have he : envelope (n := n) β m p q b =
      fun U => gaugeDensity β U * reference (A U) p q b := by
    funext U
    by_cases ha : gaugeDensity β U = 0
    · simp [envelope,ha]
    · simp only [envelope,kernel,A,majoranaExtension_eq_actual β m U
        (actual_slack_admitted β U ha)]
  rw [he]
  exact (gaugeDensity_continuous _).mul (reference_continuous p q b h hp)

theorem envelope_integrable (hp : 0 < p) : Integrable (envelope β m p q b) (linkMeasure n) :=
  letI := links_probability n
  (envelope_continuous β m p q b hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mass_nn : 0 ≤ mass β m p q b n :=
  integral_nonneg (fun _ => envelope_nn _ _ _ _ _ _)

theorem mass_full (hp : 0 < p) : mass β m p q b n ≤ comparison β m p b n := by
  apply integral_mono (envelope_integrable _ _ _ _ _ hp) (density_integrable _ _ _ _)
  exact fun U => mul_le_mul_of_nonneg_left (reference_full _ _ _ _ hp) (density_nonneg _ _)

theorem mass_zero (hp : 0 < p) : mass β m p 0 b n = comparison β m p 0 n := by
  simp only [mass,comparison,envelope,density,bare_reference _ _ hp]

#print axioms XuGap.WardDefect.envelope
#print axioms XuGap.WardDefect.mass
#print axioms XuGap.WardDefect.envelope_nn
#print axioms XuGap.WardDefect.envelope_continuous
#print axioms XuGap.WardDefect.envelope_integrable
#print axioms XuGap.WardDefect.mass_nn
#print axioms XuGap.WardDefect.mass_full
#print axioms XuGap.WardDefect.mass_zero

end XuGap.WardDefect
