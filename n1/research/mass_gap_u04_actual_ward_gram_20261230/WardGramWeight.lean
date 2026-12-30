import XuGap.WardGramSoft
import XuGap.HaarSupport

/-!
# Integrability of the auxiliary scalar on the original link law

Only the product with the gauge density is extended across the
nonadmitted set. No basis from a spectral decomposition occurs here.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
namespace XuGap.WardGram

theorem pressure_continuous {I X : Type*} [DecidableEq I] [Fintype I]
    [TopologicalSpace X] {A : X → Matrix I I ℂ} (ha : Continuous A) (p : ℕ) (t : ℝ) :
    Continuous (fun x => pressure (A x) p t) := by
  have h : Continuous fun x => smooth (A x) p t :=
    ((ha.matrix_conjTranspose.mul ha).pow p).add continuous_const
  exact h.matrix_det.norm.rpow_const (fun _ => Or.inr (by positivity))

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) (t : ℝ)

def density (U : Config n) := gaugeDensity β U * pressure (kernel U m) p t

def comparison (n : ℕ) [NeZero n] : ℝ :=
  ∫ U : Config n, density β m p t U ∂linkMeasure n

theorem density_nn (U : Config n) : 0 ≤ density β m p t U :=
  mul_nonneg (density_nonneg _ _) (pressure_nonneg _ _ _)

theorem density_continuous : Continuous (density (n := n) β m p t) := by
  let A := fun U : Config n => orderedMatrix (majoranaExtension U m)
  have h : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun U : Config n =>
      majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have he : density (n := n) β m p t =
      fun U => gaugeDensity β U * pressure (A U) p t := by
    funext U
    by_cases ha : gaugeDensity β U = 0
    · simp [density,ha]
    · simp only [density,kernel,A,majoranaExtension_eq_actual β m U
        (actual_slack_admitted β U ha)]
  rw [he]
  exact (gaugeDensity_continuous _).mul (pressure_continuous h _ _)

theorem density_integrable : Integrable (density (n := n) β m p t) (linkMeasure n) :=
  letI := links_probability n
  (density_continuous _ _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem comparison_nonneg : 0 ≤ comparison β m p t n :=
  integral_nonneg fun U => density_nn _ _ _ _ U

#print axioms XuGap.WardGram.pressure_continuous
#print axioms XuGap.WardGram.density
#print axioms XuGap.WardGram.comparison
#print axioms XuGap.WardGram.density_nn
#print axioms XuGap.WardGram.density_continuous
#print axioms XuGap.WardGram.density_integrable
#print axioms XuGap.WardGram.comparison_nonneg

end XuGap.WardGram
