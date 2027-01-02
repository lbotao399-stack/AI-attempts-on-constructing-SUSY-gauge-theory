import ActualOldNativeBareProjectionPureScalar432
import ActualOldNativeFirstPathShapes432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n:ℕ}[NeZero n]{Read:Type}
private theorem pureShapeCastLeft {I J Read:Type}{A A' B:ActualCountableColorPath I J Read}
    (e:A=A'){h:ActualOldNativeFixedCountableShape432 A' B}{f:I→SU2}{g:J→SU2}
    (hh:ActualOldNativePureScalarShape432 h f g):
    ActualOldNativePureScalarShape432 (Eq.mpr (congrArg (fun X=>ActualOldNativeFixedCountableShape432 X B) e) h) f g:=by
  cases e
  exact hh
private theorem pureShapeCastRight {I J Read:Type}{A B B':ActualCountableColorPath I J Read}
    (e:B=B'){h:ActualOldNativeFixedCountableShape432 A B'}{f:I→SU2}{g:J→SU2}
    (hh:ActualOldNativePureScalarShape432 h f g):
    ActualOldNativePureScalarShape432 (Eq.mpr (congrArg (fun X=>ActualOldNativeFixedCountableShape432 A X) e) h) f g:=by
  cases e
  exact hh
theorem actualOldNativeBareProjectionPureExactShape432(cut:NativeSite n)(g:Site n→SU2)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativePureScalarShape432
      (actualOldNativeBareProjectionShape432 cut (gaugeFrame g (fun _=>1)) (fun _=>1) rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  let U:=gaugeFrame g (fun _=>1)
  let k:=actualOldNativeBareBlockLength432
  have pH:ActualOldNativePureScalarShape432
      (actualOldNativeBareBlockShape432 (actualOldNativeBareCutH432 cut U) (actualOldNativeBareCutH432 cut (fun _=>1)) 1 rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
    rw [actualOldNativeBareFlatHColor432]
    exact actualOldNativeBareBlockPureScalar432 _ _ g _ _ _ _ (actualOldNativeBarePureHColor432 cut g)
  have pT:ActualOldNativePureScalarShape432
      (actualOldNativeBareBlockShape432 (actualOldNativeBareCutSlack432 cut U) (actualOldNativeBareCutSlack432 cut (fun _=>1)) 2 rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
    rw [actualOldNativeBareFlatTColor432]
    exact actualOldNativeBareBlockPureScalar432 _ _ g _ _ _ _ (actualOldNativeBarePureTColor432 cut g)
  have pD:ActualOldNativePureScalarShape432
      (actualOldNativeBareBlockShape432 (actualOldNativeBareCutCappedPower432 cut U k) (actualOldNativeBareCutCappedPower432 cut (fun _=>1) k) (2*k) rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
    rw [actualOldNativeBareFlatCappedColor432]
    exact actualOldNativeBareBlockPureScalar432 _ _ g _ _ _ _ (actualOldNativeBarePureCappedColor432 cut g k)
  unfold actualOldNativeBareProjectionShape432
  dsimp only
  apply ActualOldNativePureScalarShape432.scale
  apply ActualOldNativePureScalarShape432.add (ActualOldNativePureScalarShape432.one _)
  apply ActualOldNativePureScalarShape432.scale
  apply ActualOldNativePureScalarShape432.mul pH
  apply ActualOldNativePureScalarShape432.series
  intro j
  apply ActualOldNativePureScalarShape432.series
  intro r
  split
  · rename_i hr
    first
      | exact pureShapeCastLeft (if_pos hr) (pureShapeCastRight (if_pos hr) ((pD.pow j).mul (pT.pow r)))
      | exact pureShapeCastRight (if_pos hr) (pureShapeCastLeft (if_pos hr) ((pD.pow j).mul (pT.pow r)))
  · rename_i hr
    have hz:ActualOldNativePureScalarShape432
        (ActualOldNativeFixedCountableShape432.refl (ActualCountableColorPath.zero : ActualCountableColorPath
          (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)) (fun i=>g i.1) (fun i=>g i.1):=by
        intro i j p;exact Empty.elim p
    first
      | exact pureShapeCastLeft (if_neg hr) (pureShapeCastRight (if_neg hr) hz)
      | exact pureShapeCastRight (if_neg hr) (pureShapeCastLeft (if_neg hr) hz)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionPureExactShape432
