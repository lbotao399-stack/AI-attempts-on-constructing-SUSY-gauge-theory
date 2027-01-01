import ActualOldOrderedForestPrefixNet432
import ActualOldCenteredPhysicalParentOfLift432
import ActualOldNativeCenteredForest432

/-! The actual old centered physical auxiliary forest stays inside
each original parent cell. Both stored endpoints of every actual
signed route read have the same parent as the route target. No
crossing link is a tree link in the literal union of stored reads. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldOffsetCenteredBounds432(L:ℕ)(hL:0<L)(x:Site n)(j:Fin 4):
    0≤actualOldNativeCenteredOffset432 L x j+(((L-1)/2:ℕ):ℤ) ∧
    actualOldNativeCenteredOffset432 L x j+(((L-1)/2:ℕ):ℤ)<(L:ℤ):=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

theorem actualOldCenteredTreePrefixParent432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(x:Site n)(p q:List Step)
    (hshape:actualOldNativeTreeRoute432 L tag x=p++q):
    physicalParent (m:=m) L (endSigned (actualOldNativeCenteredRoot432 L hL hn x) p)=
      physicalParent (m:=m) L x:=by
  let y:=physicalParent (m:=m) L x
  let z:=actualOldNativeCenteredOffset432 L x
  have hp:∀j:Fin 4,min 0 (z j)≤signedNet p j∧signedNet p j≤max 0 (z j):=
    fun j=>actualOldOrderedRoutePrefixNet432 (tag y) z p q hshape j
  apply actualOldCenteredPhysicalParentOfLift432 L hL hn _ y (signedNet p)
  · intro j
    rw [actualOldNativeCoordEndSigned432]
    unfold actualOldNativeCenteredRoot432 actualOldNativeCoord432
    rw [fineCenterCoord]
    push_cast
    simp [y]
  · intro j
    have h:=hp j
    have hz:=actualOldOffsetCenteredBounds432 L hL x j
    change 0≤signedNet p j+(((L-1)/2:ℕ):ℤ)
    by_cases hs:0≤z j
    · rw [min_eq_left hs] at h
      omega
    · rw [min_eq_right (le_of_not_ge hs)] at h
      change 0≤z j+(((L-1)/2:ℕ):ℤ)∧_ at hz
      omega
  · intro j
    have h:=hp j
    have hz:=actualOldOffsetCenteredBounds432 L hL x j
    have hc:((L-1)/2:ℕ)<L:=by omega
    by_cases hs:0≤z j
    · rw [max_eq_right hs] at h
      change _∧z j+(((L-1)/2:ℕ):ℤ)<(L:ℤ) at hz
      omega
    · rw [max_eq_left (le_of_not_ge hs)] at h
      omega

theorem actualOldCenteredTreeReadInternal432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(x:Site n)(e:Link n)
    (he:e∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x)
      (actualOldNativeTreeRoute432 L tag x)):
    physicalParent (m:=m) L e.1=physicalParent L x ∧
      physicalParent (m:=m) L (advance e.1 e.2)=physicalParent L x:=by
  obtain ⟨p,q,p',q',hshape,hshape',he1,he2⟩:=actualOldStoredRouteReadBothPrefixes432 _ _ e he
  rw [he1,he2]
  exact ⟨actualOldCenteredTreePrefixParent432 L hL hn tag x p q hshape,
    actualOldCenteredTreePrefixParent432 L hL hn tag x p' q' hshape'⟩

/-- Literal union of the actual tagged forest's stored link reads.
This mask is built before selected affine rows. The actual original
Held chart must use this mask, not an arbitrary independent Bool. -/
def actualOldPhysicalForestMask432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(e:Link n):Bool:=by
  classical
  exact decide (∃x:Site n,e∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x)
    (actualOldNativeTreeRoute432 L tag x))

theorem actualOldPhysicalForestNoCrossing432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(e:Link n)
    (hc:physicalParent (m:=m) L e.1≠physicalParent L (advance e.1 e.2)):
    actualOldPhysicalForestMask432 L hL hn tag e=false:=by
  classical
  unfold actualOldPhysicalForestMask432
  apply decide_eq_false_iff_not.mpr
  rintro ⟨x,hx⟩
  obtain ⟨h1,h2⟩:=actualOldCenteredTreeReadInternal432 L hL hn tag x e hx
  exact hc (h1.trans h2.symm)

end
end Step17Source.Occupied.Marked
