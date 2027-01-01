import ActualOldNativeCenteredForestCoordinateCore432
import OriginalActualRepairCompatiblePairRebound851
import ActualOrderedLiftRouteCore432

/-! Literal ordinary old one-grid auxiliary forest, directly on
the original centered native parent coordinates. No hard16
expansion and no substitute siteEquiv. The per-block axis order
is the actual chosen ordinary tag. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathEdit948
noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeTreeRoute432(L:ℕ)(tag:Site m→FrameOrder)(x:Site n):List Step:=
  actualOrderedLiftRoute (tag (physicalParent L x)) (actualOldNativeCenteredOffset432 L x)

theorem actualOldNativeTreeRouteEnd432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(x:Site n):
    endSigned (actualOldNativeCenteredRoot432 L hL hn x) (actualOldNativeTreeRoute432 L tag x)=x:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 (endSigned _ _) j=actualOldNativeCoord432 x j
  rw [actualOldNativeCoordEndSigned432,actualOldNativeTreeRoute432,actualOrderedLiftNet]
  exact actualOldNativeRootOffset432 L hL hn x j

theorem actualOldNativeOffsetBound432(L:ℕ)(hL:0<L)(x:Site n)(j:Fin 4):
    (actualOldNativeCenteredOffset432 L x j).natAbs≤L-1:=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

theorem actualOldNativeTreeRouteLen432
    (L:ℕ)(hL:0<L)(tag:Site m→FrameOrder)(x:Site n):
    (actualOldNativeTreeRoute432 L tag x).length≤4*(L-1):=by
  unfold actualOldNativeTreeRoute432 actualOrderedLiftRoute
  simp only [List.length_append]
  have h(j:Fin 4):
      (axisRoute j (actualOldNativeCenteredOffset432 L x j)).length≤L-1:=by
    unfold axisRoute
    split <;> simp [actualOldNativeOffsetBound432 L hL x j]
  have h0:=h (tag (physicalParent L x) 0)
  have h1:=h (tag (physicalParent L x) 1)
  have h2:=h (tag (physicalParent L x) 2)
  have h3:=h (tag (physicalParent L x) 3)
  omega

theorem actualOldNativeRootFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):
    actualOldNativeCenteredRoot432 L hL hn (fineCenter L hL hn y)=fineCenter L hL hn y:=by
  unfold actualOldNativeCenteredRoot432
  rw [fineCenterParent]

theorem actualOldNativeRouteAtFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(y:Site m):
    actualOldNativeTreeRoute432 L tag (fineCenter L hL hn y)=[]:=by
  have hc:(L-1)/2<L:=by omega
  have hz:actualOldNativeCenteredOffset432 L (fineCenter L hL hn y)=(fun _=>0):=by
    funext j
    unfold actualOldNativeCenteredOffset432
    rw [fineCenterCoord]
    simp [Nat.mod_eq_of_lt hc]
  simp [actualOldNativeTreeRoute432,hz,actualOrderedLiftRoute,axisRoute]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRouteAtFineCenter432
