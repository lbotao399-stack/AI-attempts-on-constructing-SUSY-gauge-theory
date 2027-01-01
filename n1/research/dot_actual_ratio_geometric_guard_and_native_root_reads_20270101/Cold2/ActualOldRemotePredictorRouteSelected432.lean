import ActualOldRemotePhysicalFaceSelected432

/-! Literal original native route's stored link reads connect distinct
physical parent cells only via a true crossing fine edge. This is
the deterministic noise predictor potential witness: a genuine
sample/connector between the two original coarse cells has such a
stored read, even if its numerical derivative vanishes. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem actualOldRouteSameParentIfInternal432(L:ℕ)(x:Site n)(path:List Step)
    (h:∀e∈actualRouteReads x path,
      physicalParent (m:=m) L e.1=physicalParent L (advance e.1 e.2)):
    physicalParent (m:=m) L (endSigned x path)=physicalParent L x:=by
  induction path generalizing x with
  | nil=>rfl
  | cons s path ih=>
    have hread:=h (stepStoredLink x s) (by simp [actualRouteReads])
    have hstep:physicalParent (m:=m) L (stepEnd x s)=physicalParent L x:=by
      cases s with
      | inl i=>exact hread.symm
      | inr i=>simpa [stepStoredLink,stepEnd,advance_retreat] using hread
    have htail:∀e∈actualRouteReads (stepEnd x s) path,
      physicalParent (m:=m) L e.1=physicalParent L (advance e.1 e.2):=by
      intro e he
      exact h e (by simp [actualRouteReads,he])
    exact (ih (stepEnd x s) htail).trans hstep

theorem actualOldRouteCrossingRead432(L:ℕ)(x:Site n)(path:List Step)
    (h:physicalParent (m:=m) L (endSigned x path)≠physicalParent L x):
    ∃e∈actualRouteReads x path,
      physicalParent (m:=m) L e.1≠physicalParent L (advance e.1 e.2):=by
  classical
  by_contra! hno
  exact h (actualOldRouteSameParentIfInternal432 L x path hno)

theorem actualOldRemotePredictorRouteSelected432{Seed Row:Type}
    (sites:Seed→Finset(NativeSite m))(r:ℝ)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(tree:Link n→Bool)
    (htree:tree=actualOldPhysicalForestMask432 L hL hn tag)
    (potential:Row→Finset(Link n))(p:Row)(x:Site n)(path:List Step)
    (hend:physicalParent (m:=m) L (endSigned x path)≠physicalParent L x)
    (hpot:∀e∈actualRouteReads x path,e∈potential p)
    (hfar:∀e∈potential p,∀s:Seed,∀y∈sites s,
      10*r<dist (nativeCenteredParent (m:=m) L e.1) y∧
      10*r<dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y):
    actualGeneratedSelectedRow sites L r tree potential p=true:=by
  obtain ⟨e,he,hcross⟩:=actualOldRouteCrossingRead432 L x path hend
  exact actualOldRemoteCrossingSelected432 sites r L hL hn tag tree htree potential p
    e (hpot e he) hcross (hfar e (hpot e he))

end
end Step17Source.Occupied.Marked
