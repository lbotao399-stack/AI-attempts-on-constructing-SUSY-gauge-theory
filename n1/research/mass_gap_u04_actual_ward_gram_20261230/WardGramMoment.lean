import XuGap.WardGramWeight
import XuGap.WardGramRank

/-!
# The fixed trace on actual original links
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardGram

theorem count_continuous {I X : Type*} [DecidableEq I] [Fintype I]
    [TopologicalSpace X] {A : X → Matrix I I ℂ} (ha : Continuous A)
    (p : ℕ) {t : ℝ} (ht : 0 < t) : Continuous (fun x => count (A x) p t) := by
  have h : Continuous fun x => smooth (A x) p t :=
    ((ha.matrix_conjTranspose.mul ha).pow p).add continuous_const
  have hi : Continuous fun x => (smooth (A x) p t)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_matrix_inv _ _).comp h.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (smooth_det (A x) p t ht)
  simp_rw [count_trace _ _ _ ht]
  exact continuous_const.mul (Complex.continuous_re.comp hi.matrix_trace)

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) (t : ℝ)

def measuredCount (U : Config n) : ℝ :=
  density β m p t U * count (kernel U m) p t

def moment (n : ℕ) [NeZero n] : ℝ :=
  ∫ U : Config n, measuredCount β m p t U ∂linkMeasure n

theorem measured_continuous (ht : 0 < t) :
    Continuous (measuredCount (n := n) β m p t) := by
  let A := fun U : Config n => orderedMatrix (majoranaExtension U m)
  have h : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun U : Config n =>
      majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have he : measuredCount (n := n) β m p t =
      fun U => density β m p t U * count (A U) p t := by
    funext U
    by_cases ha : gaugeDensity β U = 0
    · simp [measuredCount,density,ha]
    · simp only [measuredCount,kernel,A,majoranaExtension_eq_actual β m U
        (actual_slack_admitted β U ha)]
  rw [he]
  exact (density_continuous _ _ _ _).mul (count_continuous h _ ht)

theorem measured_integrable (ht : 0 < t) :
    Integrable (measuredCount (n := n) β m p t) (linkMeasure n) :=
  letI := links_probability n
  (measured_continuous _ _ _ _ ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

#print axioms XuGap.WardGram.count_continuous
#print axioms XuGap.WardGram.measuredCount
#print axioms XuGap.WardGram.moment
#print axioms XuGap.WardGram.measured_continuous
#print axioms XuGap.WardGram.measured_integrable

end XuGap.WardGram
