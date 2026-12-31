import ActualOldReverseHeldRawPredictorMeasurable432
import OriginalActualRepairReferenceMeasurable851

/-! Actual repaired reference and original finite increasing-rank
selection schedule are Borel. Same original failed/passed
tests, actual net order, and previously assigned lower rank
reference. No independently selected firstFit field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap ActualFiniteSU2OverlapU01 ActualRepairReferenceCell851
  ActualRepairReferenceSchedule851 ActualRepairReferenceMeasurable851
  ActualRepairedGaugeFrame851
open Set MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n:ℕ}[NeZero n]{Cell:Type*}
variable (C:CellComplex (n:=n)(Cell:=Cell))

theorem actualOldGaugeFrameMeasurable432 (g:Z→Site n→SU2)(U:Z→Config n)
    (hg:∀x,Measurable (fun z=>g z x))(hU:Measurable U):
    Measurable (fun z=>gaugeFrame (g z) (U z)):=by
  apply measurable_pi_lambda _;intro e
  unfold gaugeFrame
  exact ((hg e.1).mul ((measurable_pi_apply e).comp hU)).mul
    (hg (advance e.1 e.2)).inv

theorem actualOldRepairedReferenceMeasurable432
    (U:Z→Config n)(g:Z→Frames n Cell)(a:ℝ)
    (hU:Measurable U)(hg:∀c x,Measurable (fun z=>g z c x)):
    Measurable (fun z=>repairedReference C (U z) a (g z)):=by
  classical
  apply measurable_pi_lambda _;intro e
  unfold repairedReference
  exact ((measurable_pi_apply e).comp hU).piecewise
    (hU (passesClosed C (C.owns e) a).measurableSet)
    ((hg (C.owns e) e.1).inv.mul (hg (C.owns e) (advance e.1 e.2)))

theorem actualOldUpdateRankMeasurable432
    (U:Z→Config n)(g:Z→Frames n Cell)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(k:ℕ)
    (hU:Measurable U)(hg:∀c x,Measurable (fun z=>g z c x))(c:Cell)(x:Site n):
    Measurable (fun z=>updateRank C (U z) a R rank net k (g z) c x):=by
  classical
  by_cases hc:rank c=k
  · simpa [updateRank,hc] using
      (measurable_pi_apply x).comp
        ((firstFitMeasurable C c (R k) (net c)).comp
          (actualOldRepairedReferenceMeasurable432 C U g a hU hg))
  · simpa [updateRank,hc] using hg c x

theorem actualOldScheduleFramesMeasurable432
    (U:Z→Config n)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(hU:Measurable U)(k:ℕ):
    ∀c x,Measurable (fun z=>scheduleFrames C (U z) a R rank net k c x):=by
  induction k with
  | zero=>intro c x;exact measurable_const
  | succ k ih=>
    intro c x
    exact actualOldUpdateRankMeasurable432 C U
      (fun z=>scheduleFrames C (U z) a R rank net k) a R rank net k hU ih c x

theorem actualOldOccupiedReferenceScheduledMeasurable432
    (U:Z→Config n)(g:Z→Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(k:ℕ)
    (hU:Measurable U)(hg:∀x,Measurable (fun z=>g z x)):
    Measurable (fun z=>actualOccupiedReferenceField (U z) (g z) C a
      (scheduleFrames C (gaugeFrame (g z) (U z)) a R rank net k)):=by
  unfold actualOccupiedReferenceField
  let V:=fun z=>gaugeFrame (g z) (U z)
  have hV:Measurable V:=actualOldGaugeFrameMeasurable432 g U hg hU
  exact actualOldGaugeFrameMeasurable432 (fun z x=>(g z x)⁻¹)
    (fun z=>repairedReference C (V z) a (scheduleFrames C (V z) a R rank net k))
    (fun x=>(hg x).inv)
    (actualOldRepairedReferenceMeasurable432 C V
      (fun z=>scheduleFrames C (V z) a R rank net k) a hV
      (actualOldScheduleFramesMeasurable432 C V a R rank net hV k))

end
end Step17Source.Occupied.Marked
