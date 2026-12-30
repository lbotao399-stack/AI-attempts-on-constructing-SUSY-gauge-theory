import XuGap.WardGramSandwich
import XuGap.WardGramMoment
import XuGap.WardGramShifted

/-!
# The actual one-column observable

Read all slots at the output of two successive resolvent filters.
The determinant factor is exactly the same one as in the comparison.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardGram

theorem resolvent_continuous {I X : Type*} [DecidableEq I] [Fintype I]
    [TopologicalSpace X] {A : X → Matrix I I ℂ} (ha : Continuous A)
    {t : ℝ} (ht : 0 < t) : Continuous (fun x => resolvent (A x) t) := by
  have h : Continuous fun x => smooth (A x) 1 t :=
    ((ha.matrix_conjTranspose.mul ha).pow 1).add continuous_const
  have hi : Continuous fun x => (smooth (A x) 1 t)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_matrix_inv _ _).comp h.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (smooth_det (A x) 1 t ht)
  exact continuous_const.smul hi

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def pointResponse (j : Fin (slotCount n)) (U : Config n) : ℝ :=
  density β m 4 t U * ∑ i, ‖(resolvent (kernel U m) t ^ 2) i j‖ ^ 2

theorem column_integrable (ht : 0 < t) (j : Fin (slotCount n)) :
    Integrable (pointResponse β m t j) (linkMeasure n) := by
  haveI := links_probability n
  let A := fun U : Config n => orderedMatrix (majoranaExtension U m)
  have h : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun U : Config n =>
      majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have he : pointResponse β m t j =
      fun U : Config n => density β m 4 t U * ∑ i, ‖(resolvent (A U) t ^ 2) i j‖ ^ 2 := by
    funext U
    by_cases ha : gaugeDensity β U = 0
    · simp [pointResponse,density,ha]
    · simp only [pointResponse,kernel,A,majoranaExtension_eq_actual β m U
        (actual_slack_admitted β U ha)]
  rw [he]
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  refine (density_continuous _ _ _ _).mul (continuous_finset_sum _ ?_)
  intro i _
  exact (((continuous_apply _).comp ((continuous_apply _).comp
    ((resolvent_continuous h ht).pow 2))).norm.pow 2)

#print axioms XuGap.WardGram.resolvent_continuous
#print axioms XuGap.WardGram.pointResponse
#print axioms XuGap.WardGram.column_integrable

end XuGap.WardGram
