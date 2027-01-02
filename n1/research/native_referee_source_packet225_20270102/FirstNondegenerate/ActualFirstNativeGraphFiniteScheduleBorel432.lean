import ActualOldNativeOriginalRepairLocalNet432
import OriginalActualRepairCompactAngle851
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp
/-! Exact proof-only rebind of current strict ScheduledPairBorel; retain canonical old graph declarations (CellComplex, gaugeFrame, clippedField, centeredReplica, generatedReference) instead of duplicate namespace imports. -/
namespace XuGap.ActualRepairReferenceMeasurable851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
open Set
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

theorem fitClosed (C:CellComplex (n := n) (Cell := Cell)) (c:Cell) (a:ℝ):
    IsClosed {x:Config n×(Site n → SU2) | fit C x.1 c x.2 a} := by
  let E := {e:Link n // e∈C.closure c}
  have hset:{x:Config n×(Site n → SU2) | fit C x.1 c x.2 a} =
    ⋂ e:E,{x:Config n×(Site n → SU2) |
      chord (x.2 e.val.1 * x.1 e.val * (x.2 (advance e.val.1 e.val.2))⁻¹)≤a} := by
    ext x
    simp [fit,E]
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_le _ continuous_const
  apply chordContinuous.comp
  fun_prop

theorem passesClosed (C:CellComplex (n := n) (Cell := Cell)) (c:Cell) (a:ℝ):
    IsClosed {U:Config n | passes C U c a} := by
  have hset:{U:Config n | passes C U c a}=
      Prod.fst '' {x:Config n×(Site n → SU2) | fit C x.1 c x.2 a} := by
    ext U
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(U,g),hg,rfl⟩
    · rintro ⟨⟨V,g⟩,hf,rfl⟩
      exact ⟨g,hf⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ (fitClosed C c a)

theorem boundaryClosed (C:CellComplex (n := n) (Cell := Cell)) (c:Cell) (a:ℝ) (f:Site n → SU2):
    IsClosed {U:Config n | boundaryFit C U c f a} := by
  let E := {e:Link n // e∈C.closure c ∧ C.owns e≠c}
  have hset:{U:Config n | boundaryFit C U c f a} =
      ⋂ e:E,{U:Config n|chord (f e.val.1 * U e.val * (f (advance e.val.1 e.val.2))⁻¹)≤a} := by
    ext U
    simp [boundaryFit,E]
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_le _ continuous_const
  apply chordContinuous.comp
  fun_prop

theorem firstFitMeasurable (C:CellComplex (n := n) (Cell := Cell)) (c:Cell) (R:ℝ)
    (l:List (Site n → SU2)):
    Measurable (fun U:Config n=>firstFit C U c R l) := by
  classical
  induction l with
  | nil=>exact measurable_const
  | cons f l ih=>
    change Measurable (fun U:Config n=>@ite _ (boundaryFit C U c f R)
      (Classical.propDecidable _) f (firstFit C U c R l))
    exact measurable_const.piecewise (boundaryClosed C c R f).measurableSet ih

end
end XuGap.ActualRepairReferenceMeasurable851
#print axioms XuGap.ActualRepairReferenceMeasurable851.fitClosed
#print axioms XuGap.ActualRepairReferenceMeasurable851.passesClosed
#print axioms XuGap.ActualRepairReferenceMeasurable851.firstFitMeasurable

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairReferenceMeasurable851 MeasureTheory
noncomputable section
variable {n:ℕ}[NeZero n]{Cell Z:Type}[MeasurableSpace Z]
variable (C:CellComplex (n := n) (Cell := Cell))
theorem actualFirstNativeRepairReferenceMeasurable432
    (U:Z → Config n) (g:Z → Frames n Cell) (hU:Measurable U) (hg:Measurable g) (a:ℝ):
    Measurable (fun z=>repairedReference C (U z) a (g z)) := by
  classical
  apply measurable_pi_lambda
  intro e
  let S:Set Z := {z|passes C (U z) (C.owns e) a}
  have hS:MeasurableSet S := (passesClosed C (C.owns e) a).measurableSet.preimage hU
  change Measurable (fun z=>if passes C (U z) (C.owns e) a then U z e else
    (g z (C.owns e) e.1)⁻¹*g z (C.owns e) (advance e.1 e.2))
  have h :=  (measurable_pi_apply (C.owns e)).comp hg
  exact ((measurable_pi_apply e).comp hU).piecewise hS
    (((measurable_pi_apply e.1).comp h).inv.mul ((measurable_pi_apply (advance e.1 e.2)).comp h))

theorem actualFirstNativeRepairScheduleFramesMeasurable432(a:ℝ) (R:ℕ → ℝ) (rank:Cell → ℕ)
    (net:Cell → List (Site n → SU2)) (K:ℕ):
    Measurable (fun U:Config n=>scheduleFrames C U a R rank net K) := by
  induction K with
  | zero=>exact measurable_const
  | succ k ih=>
    apply measurable_pi_lambda
    intro c
    by_cases h:rank c=k
    · change Measurable (fun U:Config n=> if rank c=k then
        firstFit C (repairedReference C U a (scheduleFrames C U a R rank net k)) c (R k) (net c)
        else scheduleFrames C U a R rank net k c)
      simp only [if_pos h]
      exact (firstFitMeasurable C c (R k) (net c)).comp
        (actualFirstNativeRepairReferenceMeasurable432 C id _ measurable_id ih a)
    · change Measurable (fun U:Config n=> if rank c=k then
        firstFit C (repairedReference C U a (scheduleFrames C U a R rank net k)) c (R k) (net c)
        else scheduleFrames C U a R rank net k c)
      simp only [if_neg h]
      exact (measurable_pi_apply c).comp ih
theorem actualFirstNativeGeneratedReferenceMeasurable432(a:ℝ) (R:ℕ → ℝ) (rank:Cell → ℕ)
    (net:Cell → List (Site n → SU2)) (K:ℕ):
    Measurable (fun U:Config n=>generatedReference C U a R rank net K) := 
  actualFirstNativeRepairReferenceMeasurable432 C id _ measurable_id
    (actualFirstNativeRepairScheduleFramesMeasurable432 C a R rank net K) a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGeneratedReferenceMeasurable432
