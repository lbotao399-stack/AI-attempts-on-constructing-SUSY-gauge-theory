import ActualOldNativeFirstRawProductShapeChain432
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
theorem actualOldNativeFirstResidualShapeChain432(x y z ζ ξ ω:ℂ):
    ActualOldNativeShapeChain432
      (actualOldNativeFirstResidualShape432 L hL hn p q cutF cutC η K a readX readF readC x y ζ ξ)
      (actualOldNativeFirstResidualShape432 L hL hn q v cutF cutC η K a readX readF readC y z ξ ω)
      (actualOldNativeFirstResidualShape432 L hL hn p v cutF cutC η K a readX readF readC x z ζ ω):=
  actualOldNativeFirstRawProductShapeChain432 L hL hn p q v cutF cutC η K a readX readF readC x y z ζ ξ ω

theorem actualOldNativeFirstResolventShapeChain432(x y z ζ ξ ω:ℂ):
    ActualOldNativeShapeChain432
      (actualOldNativeFirstResolventShape432 L hL hn p q cutF cutC η K a readX readF readC x y ζ ξ)
      (actualOldNativeFirstResolventShape432 L hL hn q v cutF cutC η K a readX readF readC y z ξ ω)
      (actualOldNativeFirstResolventShape432 L hL hn p v cutF cutC η K a readX readF readC x z ζ ω):=by
  classical
  unfold actualOldNativeFirstResolventShape432
  apply ActualOldNativeShapeChain432.mul (by intro i j p;rfl)
  apply ActualOldNativeShapeChain432.series
  intro k
  exact (actualOldNativeFirstResidualShapeChain432 L hL hn p q v cutF cutC η K a readX readF readC x y z ζ ξ ω).pow k


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstResidualShapeChain432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstResolventShapeChain432
