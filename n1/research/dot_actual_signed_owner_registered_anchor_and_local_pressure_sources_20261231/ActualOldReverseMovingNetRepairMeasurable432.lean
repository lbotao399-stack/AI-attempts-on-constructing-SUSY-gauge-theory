import ActualOldReverseScheduledRepairMeasurable432

/-! Actual ordered finite-net repair can depend on held
Haar frame labels: fixed original finite occurrence list
per cell, variable actual candidate frame entries. No
assumption that the transformed net itself is constant,
and no changed lower-rank selection order. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap ActualFiniteSU2OverlapU01 ActualRepairReferenceCell851
  ActualRepairReferenceSchedule851 ActualRepairReferenceMeasurable851
  ActualNativeCurvatureChord851 ActualRepairedGaugeFrame851
open Set MeasureTheory
noncomputable section
variable {Z J:Type*}[MeasurableSpace Z]
variable {n:ℕ}[NeZero n]{Cell:Type*}
variable (C:CellComplex (n:=n)(Cell:=Cell))

theorem actualOldMovingBoundaryFitMeasurable432
    (U:Z→Config n)(g:Z→Site n→SU2)(c:Cell)(R:ℝ)
    (hU:Measurable U)(hg:∀x,Measurable (fun z=>g z x)):
    MeasurableSet {z:Z|boundaryFit C (U z) c (g z) R}:=by
  classical
  let E:={e:Link n // e∈C.closure c ∧ C.owns e≠c}
  have he:{z:Z|boundaryFit C (U z) c (g z) R}=
    ⋂e:E,{z:Z|chord (g z e.val.1 * U z e.val *
      (g z (advance e.val.1 e.val.2))⁻¹)≤R}:=by
    ext z;simp [boundaryFit,E]
  rw [he]
  apply MeasurableSet.iInter;intro e
  exact measurableSet_le (chordContinuous.measurable.comp
    (((hg e.val.1).mul ((measurable_pi_apply e.val).comp hU)).mul
      (hg (advance e.val.1 e.val.2)).inv)) measurable_const

theorem actualOldMovingFirstFitMeasurable432
    (U:Z→Config n)(cand:Z→J→Site n→SU2)(c:Cell)(R:ℝ)
    (hU:Measurable U)(hg:∀j x,Measurable (fun z=>cand z j x))
    (l:List J)(x:Site n):
    Measurable (fun z=>firstFit C (U z) c R (l.map (cand z)) x):=by
  classical
  induction l with
  | nil=>exact measurable_const
  | cons j l ih=>
    simp only [List.map_cons,firstFit,ite_apply]
    exact (hg j x).piecewise (actualOldMovingBoundaryFitMeasurable432 C U
      (fun z=>cand z j) c R hU (hg j)) ih

theorem actualOldMovingScheduleFramesMeasurable432
    (U:Z→Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (keys:Cell→List J)(cand:Z→Cell→J→Site n→SU2)
    (hU:Measurable U)(hcand:∀c j x,Measurable (fun z=>cand z c j x))(k:ℕ):
    ∀c x,Measurable (fun z=>scheduleFrames C (U z) a R rank
      (fun c=>(keys c).map (cand z c)) k c x):=by
  classical
  induction k with
  | zero=>intro c x;exact measurable_const
  | succ k ih=>
    intro c x
    let g:=fun z=>scheduleFrames C (U z) a R rank
      (fun c=>(keys c).map (cand z c)) k
    let V:=fun z=>repairedReference C (U z) a (g z)
    have hV:Measurable V:=actualOldRepairedReferenceMeasurable432 C U g a hU ih
    by_cases h:rank c=k
    · simpa [scheduleFrames,updateRank,h,g,V] using
        actualOldMovingFirstFitMeasurable432 C V (fun z=>cand z c) c (R k)
          hV (hcand c) (keys c) x
    · simpa [scheduleFrames,updateRank,h,g] using ih c x

theorem actualOldMovingOccupiedReferenceMeasurable432
    (U:Z→Config n)(g:Z→Site n→SU2)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (keys:Cell→List J)(cand:Z→Cell→J→Site n→SU2)(k:ℕ)
    (hU:Measurable U)(hg:∀x,Measurable (fun z=>g z x))
    (hcand:∀c j x,Measurable (fun z=>cand z c j x)):
    Measurable (fun z=>actualOccupiedReferenceField (U z) (g z) C a
      (scheduleFrames C (gaugeFrame (g z) (U z)) a R rank
        (fun c=>(keys c).map (cand z c)) k)):=by
  unfold actualOccupiedReferenceField
  let V:=fun z=>gaugeFrame (g z) (U z)
  have hV:Measurable V:=actualOldGaugeFrameMeasurable432 g U hg hU
  exact actualOldGaugeFrameMeasurable432 (fun z x=>(g z x)⁻¹)
    (fun z=>repairedReference C (V z) a (scheduleFrames C (V z) a R rank
      (fun c=>(keys c).map (cand z c)) k)) (fun x=>(hg x).inv)
    (actualOldRepairedReferenceMeasurable432 C V
      (fun z=>scheduleFrames C (V z) a R rank
        (fun c=>(keys c).map (cand z c)) k) a hV
      (actualOldMovingScheduleFramesMeasurable432 C V a R rank keys cand hV hcand k))

end
end Step17Source.Occupied.Marked
