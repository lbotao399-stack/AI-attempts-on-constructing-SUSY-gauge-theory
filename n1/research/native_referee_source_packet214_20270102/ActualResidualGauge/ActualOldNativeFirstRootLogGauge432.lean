import ActualOldNativeFirstRootContourGaugeTrace432
import ActualOldNativeRootLogDifferenceCongrTrace432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q v:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
theorem actualOldNativeFirstRootLogGauge432
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (z:ℂ)(lo hi:ℝ)(i:ActualOldNativeSpinCompression432 n m)
    (r:((actualOldNativeFirstRootContourFamily432 L hL hn (actualOldNativeJointGaugeHeldPair432 p f g) cutF cutC η K a readX readF readC z).bank 0).Path i i):
    let P:=actualOldNativeJointGaugeHeldPair432 p f g
    let A:=actualOldNativeFirstRootContourFamily432 L hL hn P cutF cutC η K a readX readF readC z
    let B:=actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z
    let h:=actualOldNativeFirstResolventShape432 L hL hn P p cutF cutC η K a readX readF readC z z 0 0
    actualOldNativeRootLogPathDifference432 A (actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC)
      (actualOldNativeFirstRootContourFlatMatch432 L hL hn P cutF cutC η K a readX readF readC z) lo hi i r=
    actualOldNativeRootLogPathDifference432 B (actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC)
      (actualOldNativeFirstRootContourFlatMatch432 L hL hn p cutF cutC η K a readX readF readC z) lo hi i (h.shape i i r):=by
  dsimp only
  apply actualOldNativeRootLogDifferenceCongrTrace432
  · exact actualOldNativeFirstResolventShapeChain432 L hL hn (actualOldNativeJointGaugeHeldPair432 p f g) p actualOldNativePostFlatHeldPair432
      cutF cutC η K a readX readF readC z z 0 0 0 0 i i r
  · intro ζ
    exact actualOldNativeFirstRootContourGaugeTrace432 L hL hn p cutF cutC η K a readX readF readC f g hfg z ζ i r
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstRootLogGauge432
