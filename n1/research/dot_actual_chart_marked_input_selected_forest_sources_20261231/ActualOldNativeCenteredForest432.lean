import ActualOldNativeCenteredForestCore432
import ActualOccupiedHeldPhysicalRepairPair432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeAuxiliaryForest432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):ActualAuxiliaryForestPaths n where
  root:=actualOldNativeCenteredRoot432 L hL hn
  route:=actualOldNativeTreeRoute432 L tag
  endpoint:=actualOldNativeTreeRouteEnd432 L hL hn tag
  rootPath:=by
    intro x hx
    rw [←hx]
    unfold actualOldNativeCenteredRoot432
    exact actualOldNativeRouteAtFineCenter432 L hL hn tag (physicalParent L x)
  bound:=4*(L-1)
  length_bound:=actualOldNativeTreeRouteLen432 L hL tag

theorem actualOldNativeAuxiliaryForestRoots432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(y:Site m):
    (actualOldNativeAuxiliaryForest432 L hL hn tag).root (fineCenter L hL hn y)=fineCenter L hL hn y:=
  actualOldNativeRootFineCenter432 L hL hn y

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAuxiliaryForestRoots432
