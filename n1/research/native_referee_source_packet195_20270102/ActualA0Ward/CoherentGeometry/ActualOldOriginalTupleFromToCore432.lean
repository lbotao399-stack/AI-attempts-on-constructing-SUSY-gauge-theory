import ActualOldNativeCenteredForestCoordinateCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
variable {N:ℕ}[NeZero N]
theorem actualOldOrdinaryOriginalTupleFromTo432(x:Site N):fromNativeSite (toNativeSite x)=x:=by
  apply siteCoordInjective
  intro i
  exact fromNativeSiteCoord _ i
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleFromTo432
