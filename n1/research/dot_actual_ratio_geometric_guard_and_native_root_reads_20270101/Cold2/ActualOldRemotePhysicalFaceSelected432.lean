import ActualOldCenteredPhysicalForestInternal432
import OriginalActualGeneratedAffineMask851

/-! Actual one-grid remote affine selection from the literal old
cell forest, never a nonzero coefficient test. Every stored
positive plaquette has a non-tree edge; crossing predictor
sample is a second direct source. Actual tree callback/read
registration and full remote endpoint margins remain explicit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem actualOldPhysicalForestMask_mem432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(e:Link n):
    actualOldPhysicalForestMask432 L hL hn tag e=true ↔
      ∃x:Site n,e∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x)
        (actualOldNativeTreeRoute432 L tag x):=by
  classical
  simp [actualOldPhysicalForestMask432]

theorem actualOldActualTreeOppositeWithConnector432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(hn1:1<n)(x:Site n)(i j:Fin 4)
    (hij:(tag (physicalParent (m:=m) L x)).symm i<
      (tag (physicalParent (m:=m) L x)).symm j)
    (hi:actualOldPhysicalForestMask432 L hL hn tag (x,i)=true)
    (hi':actualOldPhysicalForestMask432 L hL hn tag (advance x j,i)=true)
    (hj:actualOldPhysicalForestMask432 L hL hn tag (x,j)=true):False:=by
  obtain ⟨u,hu⟩:=(actualOldPhysicalForestMask_mem432 L hL hn tag _).1 hi
  obtain ⟨v,hv⟩:=(actualOldPhysicalForestMask_mem432 L hL hn tag _).1 hi'
  obtain ⟨w,hw⟩:=(actualOldPhysicalForestMask_mem432 L hL hn tag _).1 hj
  have hp:physicalParent (m:=m) L u=physicalParent L x:=
    (actualOldCenteredTreeReadInternal432 L hL hn tag u (x,i) hu).1.symm
  have hwp:=actualOldCenteredTreeReadInternal432 L hL hn tag w (x,j) hw
  have hc:physicalParent (m:=m) L (advance x j)=physicalParent L x:=
    hwp.2.trans hwp.1.symm
  have hq:physicalParent (m:=m) L v=physicalParent L x:=
    (actualOldCenteredTreeReadInternal432 L hL hn tag v (advance x j,i) hv).1.symm.trans hc
  unfold actualOldNativeCenteredRoot432 actualOldNativeTreeRoute432 at hu hv
  rw [hp] at hu
  rw [hq] at hv
  exact actualOldOppositeForestEdgesNotBoth432
    (tag (physicalParent L x)) _ _ (fineCenter L hL hn (physicalParent L x)) x i j
    hij hn1 hu hv

def actualOldPhysicalFaceEdges432(x:Site n)(i j:Fin 4):Finset(Link n):=
  {(x,i),(advance x i,j),(advance x j,i),(x,j)}

theorem actualOldPhysicalFaceNonTree432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(hn1:1<n)(x:Site n)(i j:Fin 4)(hij:i≠j):
    ∃e∈actualOldPhysicalFaceEdges432 x i j,actualOldPhysicalForestMask432 L hL hn tag e=false:=by
  classical
  by_contra! hall
  let tree:=actualOldPhysicalForestMask432 L hL hn tag
  have hxI:tree (x,i)=true:=by simpa using hall (x,i) (by simp [actualOldPhysicalFaceEdges432])
  have hxJ:tree (x,j)=true:=by simpa using hall (x,j) (by simp [actualOldPhysicalFaceEdges432])
  have hyI:tree (advance x j,i)=true:=by simpa using hall (advance x j,i) (by simp [actualOldPhysicalFaceEdges432])
  have hyJ:tree (advance x i,j)=true:=by simpa using hall (advance x i,j) (by simp [actualOldPhysicalFaceEdges432])
  have hne:(tag (physicalParent (m:=m) L x)).symm i≠
      (tag (physicalParent (m:=m) L x)).symm j:=
    fun he=>hij ((tag (physicalParent L x)).symm.injective he)
  rcases lt_or_gt_of_ne hne with h|h
  · exact actualOldActualTreeOppositeWithConnector432 L hL hn tag hn1 x i j h hxI hyI hxJ
  · exact actualOldActualTreeOppositeWithConnector432 L hL hn tag hn1 x j i h hxJ hyJ hxI

variable {Seed Row:Type}

theorem actualOldRemoteNonTreeActive432
    (sites:Seed→Finset(NativeSite m))(L:ℕ)(r:ℝ)
    (tree:Link n→Bool)(e:Link n)(ht:tree e=false)
    (hfar:∀s:Seed,∀ y∈sites s,10*r<dist (nativeCenteredParent (m:=m) L e.1) y∧
      10*r<dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y):
    actualActiveLink sites L r tree e=true:=by
  classical
  have hFrozen:actualFrozenLink sites L r tree e=false:=by
    unfold actualFrozenLink
    apply decide_eq_false_iff_not.mpr
    rintro ⟨_,s,y,hy,hclose⟩
    rcases hclose with hclose|hclose
    · exact (not_le_of_gt (hfar s y hy).1) hclose
    · exact (not_le_of_gt (hfar s y hy).2) hclose
  simp [actualActiveLink,ht,hFrozen]

theorem actualOldRemoteFaceSelected432
    (sites:Seed→Finset(NativeSite m))(r:ℝ)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(hn1:1<n)(tree:Link n→Bool)
    (htree:tree=actualOldPhysicalForestMask432 L hL hn tag)
    (potential:Row→Finset(Link n))(p:Row)(x:Site n)(i j:Fin 4)(hij:i≠j)
    (hpot:actualOldPhysicalFaceEdges432 x i j⊆potential p)
    (hfar:∀e∈potential p,∀s:Seed,∀y∈sites s,
      10*r<dist (nativeCenteredParent (m:=m) L e.1) y∧
      10*r<dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y):
    actualGeneratedSelectedRow sites L r tree potential p=true:=by
  classical
  obtain ⟨e,he,hT⟩:=actualOldPhysicalFaceNonTree432 L hL hn tag hn1 x i j hij
  have hp:=hpot he
  have hactive:=actualOldRemoteNonTreeActive432 sites L r tree e (by simpa [htree] using hT) (hfar e hp)
  simp only [actualGeneratedSelectedRow,decide_eq_true_eq]
  exact ⟨e,hp,hactive⟩

theorem actualOldRemoteCrossingSelected432
    (sites:Seed→Finset(NativeSite m))(r:ℝ)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(tree:Link n→Bool)
    (htree:tree=actualOldPhysicalForestMask432 L hL hn tag)
    (potential:Row→Finset(Link n))(p:Row)(e:Link n)(he:e∈potential p)
    (hc:physicalParent (m:=m) L e.1≠physicalParent L (advance e.1 e.2))
    (hfar:∀s:Seed,∀y∈sites s,10*r<dist (nativeCenteredParent (m:=m) L e.1) y∧
      10*r<dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y):
    actualGeneratedSelectedRow sites L r tree potential p=true:=by
  classical
  have hT:tree e=false:=by
    rw [htree]
    exact actualOldPhysicalForestNoCrossing432 L hL hn tag e hc
  simp only [actualGeneratedSelectedRow,decide_eq_true_eq]
  exact ⟨e,he,actualOldRemoteNonTreeActive432 sites L r tree e hT hfar⟩

end
end Step17Source.Occupied.Marked
