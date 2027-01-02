import ActualFirstNativePrimitiveReadFixedShapeBridge432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
theorem actualNativeIdempotentFixedShapeRefl432 {I J Read:Type}{A:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A A)(hh:ActualOldNativeShapeComp432 h h h):
    h=ActualOldNativeFixedCountableShape432.refl A:=by
  apply ActualOldNativeFixedCountableShape432.actualFirstFixedShape_ext432
  funext i j
  apply Equiv.ext
  intro p
  exact (h.shape i j).injective (hh i j p)

variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF:Link n→List Read)(readC:Link m→List Read)(U V:Config n)(W:Config m)(z ζ:ℂ)
local notation "A" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W z ζ
local notation "A0" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W 0 ζ
local notation "h" => actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W U V W z 0 ζ ζ
/-- Same original physical shape's equal-field specialization in the
wave variable is the literal primitive reflux shape. -/
theorem actualNativeFirstPhysicalProductWaveShape432:
    h=actualOldNativeCompressionProductShape432
      (ActualOldNativeFixedCountableShape432.refl (actualOldNativeSmoothColorColumn432 L hL hn U cutF readX a))
      (ActualOldNativeFixedCountableShape432.refl (actualOldNativeBareInitialCutColorProjectionBank432 cutF V readF 1 a))
      (ActualOldNativeFixedCountableShape432.refl (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
      (ActualOldNativeFixedCountableShape432.refl (actualOldNativeFirstSmoothBandProjection432 L hL W cutC η K readC a))
      (ActualOldNativeFixedCountableShape432.refl (actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ U cutF readX a))
      z 0 ζ ζ:=by
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  have hS:=actualNativeIdempotentFixedShapeRefl432 _ (actualOldNativeSmoothColumnShapeComp432 L hL hn U U U cutF readX a)
  have hP:=actualNativeIdempotentFixedShapeRefl432 _ (actualOldNativeBareProjectionShapeComp432 cutF V V V readF 1 a)
  have hH:=actualNativeIdempotentFixedShapeRefl432 _ (actualOldNativeBandProjectionShapeComp432 F F F W W W cutC η K readC L a)
  have hA:=actualNativeIdempotentFixedShapeRefl432 _ (actualOldNativeCorrectorShapeComp432 1 L (by decide) hL hn ζ ζ ζ U U U cutF readX a)
  unfold actualOldNativeFirstPhysicalProductShape432
  rw [hS,hP,hH,hA]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeFirstPhysicalProductWaveShape432
