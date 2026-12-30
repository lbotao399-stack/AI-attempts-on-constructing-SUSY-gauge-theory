import OriginalActualRepairReferenceMeasurable851
import OriginalActualRepairFramedReference851
import Mathlib.Tactic

/-! Actual finite original reference pass schedule is Borel on its
raw compact gauge array at each fixed instruction record. Joint
site-frame conjugation is measurable on the same auxiliary variable;
no derivative of the predicates or independent extra frame. -/
set_option maxHeartbeats 400000
namespace XuGap.ActualRepairScheduleMeasurable851
open ActualFiniteSU2OverlapU01 ActualRepairedGaugeFrame851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualRepairReferenceGenerated851 ActualRepairFramedReference851
 ActualRepairReferenceMeasurable851
open MeasureTheory Set
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n := n) (Cell := Cell))

theorem repairedReferenceMeasurable (a:ℝ)(F:Config n→Frames n Cell)
    (hF:∀c,Measurable (fun U=>F U c)):
    Measurable (fun U:Config n=>repairedReference C U a (F U)):=by
  classical
  apply measurable_pi_lambda
  intro e
  have h1:Measurable (fun U=>F U (C.owns e) e.1):=(measurable_pi_apply e.1).comp (hF (C.owns e))
  have h2:Measurable (fun U=>F U (C.owns e) (advance e.1 e.2)):=
    (measurable_pi_apply (advance e.1 e.2)).comp (hF (C.owns e))
  unfold repairedReference
  exact (measurable_pi_apply e).piecewise (passesClosed C (C.owns e) a).measurableSet (h1.inv.mul h2)

theorem scheduleFramesMeasurable (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(k:ℕ):
    ∀c,Measurable (fun U:Config n=>scheduleFrames C U a R rank net k c):=by
  induction k with
  | zero=>intro c; exact measurable_const
  | succ k ih=>
    intro c
    simp only [scheduleFrames,updateRank]
    by_cases h:rank c=k
    · simp only [h,if_true]
      exact (firstFitMeasurable C c (R k) (net c)).comp
        (repairedReferenceMeasurable C a _ ih)
    · simp only [h,if_false]
      exact ih c

theorem generatedReferenceMeasurable (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ):
    Measurable (fun U:Config n=>generatedReference C U a R rank net K):=
  repairedReferenceMeasurable C a _ (scheduleFramesMeasurable C a R rank net K)

theorem gaugeFrameJointMeasurable:
    Measurable (fun x:(Site n→SU2)×Config n=>gaugeFrame x.1 x.2):=by
  apply measurable_pi_lambda
  intro e
  unfold gaugeFrame
  exact (((measurable_pi_apply e.1).comp measurable_fst).mul
    ((measurable_pi_apply e).comp measurable_snd)).mul
    (((measurable_pi_apply (advance e.1 e.2)).comp measurable_fst).inv)


end
end XuGap.ActualRepairScheduleMeasurable851
#print axioms XuGap.ActualRepairScheduleMeasurable851.repairedReferenceMeasurable
#print axioms XuGap.ActualRepairScheduleMeasurable851.scheduleFramesMeasurable
#print axioms XuGap.ActualRepairScheduleMeasurable851.generatedReferenceMeasurable
#print axioms XuGap.ActualRepairScheduleMeasurable851.gaugeFrameJointMeasurable
