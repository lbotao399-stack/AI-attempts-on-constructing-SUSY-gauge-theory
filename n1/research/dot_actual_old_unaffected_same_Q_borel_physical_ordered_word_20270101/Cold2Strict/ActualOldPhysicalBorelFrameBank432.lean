import ActualOldPhysicalCompactCostBorelCore432

/-! Actual original finite ordered physical compact frame law:
the same minimizing cost and same auxiliary common-left angle
can be Borel-selected on every fixed geometry, not only weak
fields. No measurable choice of comparison gauge is needed.
Rough nonzero predictor and inverse H are not asserted. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
open Set Filter TopologicalSpace
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 5000
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]


structure ActualOldPhysicalBorelFrameBank432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder) where
  h:Config n→I→SU2
  c:(I→SU2)→SU2
  hBorel:Measurable h
  cBorel:Measurable c
  hmin:∀U q,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
    (fun _=>1/24) (h U)≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
    (fun _=>1/24) q
  cmin:∀h q,actualOldCompactMeanAngleCost432 h (c h)≤actualOldCompactMeanAngleCost432 h q

set_option maxHeartbeats 1000000 in
def actualOldPhysicalBorelFrameBank432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ActualOldPhysicalBorelFrameBank432 r lift σ:=by
  letI : MetricSpace (I→SU2):=TopologicalSpace.metrizableSpaceMetric (I→SU2)
  letI : MetricSpace SU2:=TopologicalSpace.metrizableSpaceMetric SU2
  have H:=actualOldContinuousCompactBorelArgmin432
    (fun (U:Config n) (h:I→SU2)=> totalCost
      (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)) (fun _=>1/24) h)
    (actualOldCompactFullCostJointContinuous432 r lift σ)
  have C:=actualOldContinuousCompactBorelArgmin432
    (fun (h:I→SU2)(c:SU2)=>actualOldCompactMeanAngleCost432 h c)
    (actualOldCompactMeanAngleJointContinuous432 (I:=I))
  exact ⟨Classical.choose H,Classical.choose C,(Classical.choose_spec H).1,(Classical.choose_spec C).1,
    (Classical.choose_spec H).2,(Classical.choose_spec C).2⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelFrameBank432
