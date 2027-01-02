import ActualOldNativeGaugeShape432
import ActualOldNativeFirstPathShapes432
import ActualOldNativeBareCappedPowerGaugeBlock432
import ActualOldNativeFiberPureColor432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {n:ℕ}[NeZero n]{Read:Type}
theorem actualOldNativeBareBlockGaugeShape432(A B:Op n)(g:Site n→SU2)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀x y,actualOldNativeBareSiteBlock432 A x y=
      actualOldNativeBareFiberGauge432 g x*actualOldNativeBareSiteBlock432 B x y*(actualOldNativeBareFiberGauge432 g y)ᴴ):
    ActualOldNativeGaugeShape432 (actualOldNativeBareBlockShape432 A B rad rm stride a) (fun i=>g i.1) (fun j=>g j.1):=by
  intro i j p
  change actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 A i.1 j.1) i.2 j.2=
      adMatrix (g i.1)*actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 B i.1 j.1) i.2 j.2*adMatrix ((g j.1)⁻¹)
  rw [h,←actualOldNativeBareFiberGaugeInverse432,actualOldNativeFiberGaugeColorRight432,actualOldNativeFiberGaugeColorLeft432]

private theorem gaugeShapeCastLeft {I J Read:Type}{A A' B:ActualCountableColorPath I J Read}
    (e:A=A'){h:ActualOldNativeFixedCountableShape432 A' B}{f:I→SU2}{g:J→SU2}
    (hh:ActualOldNativeGaugeShape432 h f g):
    ActualOldNativeGaugeShape432 (Eq.mpr (congrArg (fun X=>ActualOldNativeFixedCountableShape432 X B) e) h) f g:=by
  cases e
  exact hh
private theorem gaugeShapeCastRight {I J Read:Type}{A B B':ActualCountableColorPath I J Read}
    (e:B=B'){h:ActualOldNativeFixedCountableShape432 A B'}{f:I→SU2}{g:J→SU2}
    (hh:ActualOldNativeGaugeShape432 h f g):
    ActualOldNativeGaugeShape432 (Eq.mpr (congrArg (fun X=>ActualOldNativeFixedCountableShape432 A X) e) h) f g:=by
  cases e
  exact hh

theorem actualOldNativeBareProjectionGaugeShape432(cut:NativeSite n)(U:Config n)(g:Site n→SU2)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeGaugeShape432 (actualOldNativeBareProjectionShape432 cut (gaugeFrame g U) U rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  let V:=gaugeFrame g U
  let k:=actualOldNativeBareBlockLength432
  have pH:ActualOldNativeGaugeShape432
      (actualOldNativeBareBlockShape432 (actualOldNativeBareCutH432 cut V) (actualOldNativeBareCutH432 cut U) 1 rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
    apply actualOldNativeBareBlockGaugeShape432
    intro x y
    rw [actualOldNativeBareCutHGauge432,actualOldNativeBareFiberGaugeConj432]
  have pT:ActualOldNativeGaugeShape432
      (actualOldNativeBareBlockShape432 (actualOldNativeBareCutSlack432 cut V) (actualOldNativeBareCutSlack432 cut U) 2 rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
    apply actualOldNativeBareBlockGaugeShape432
    intro x y
    rw [actualOldNativeBareCutSlackGauge432,actualOldNativeBareFiberGaugeConj432]
  have pD:ActualOldNativeGaugeShape432
      (actualOldNativeBareBlockShape432 (actualOldNativeBareCutCappedPower432 cut V k) (actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=
    actualOldNativeBareBlockGaugeShape432 _ _ g _ _ _ _ (actualOldNativeBareCappedPowerGaugeBlock432 cut g U k)
  unfold actualOldNativeBareProjectionShape432
  dsimp only
  apply ActualOldNativeGaugeShape432.scale
  apply ActualOldNativeGaugeShape432.add (ActualOldNativeGaugeShape432.one _)
  apply ActualOldNativeGaugeShape432.scale
  apply ActualOldNativeGaugeShape432.mul pH
  apply ActualOldNativeGaugeShape432.series
  intro j
  apply ActualOldNativeGaugeShape432.series
  intro r
  split
  · rename_i hr
    exact gaugeShapeCastLeft (if_pos hr) (gaugeShapeCastRight (if_pos hr) ((pD.pow j).mul (pT.pow r)))
  · rename_i hr
    have hz:ActualOldNativeGaugeShape432
        (ActualOldNativeFixedCountableShape432.refl (ActualCountableColorPath.zero : ActualCountableColorPath
          (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)) (fun i=>g i.1) (fun i=>g i.1):=by
        intro i j p;exact Empty.elim p
    exact gaugeShapeCastLeft (if_neg hr) (gaugeShapeCastRight (if_neg hr) hz)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionGaugeShape432
