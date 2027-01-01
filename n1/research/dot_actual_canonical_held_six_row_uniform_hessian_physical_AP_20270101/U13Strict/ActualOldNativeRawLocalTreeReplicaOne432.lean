import ActualOldNativeRawLocalTreePrefix432

/-! The exact raw-local original tree mask consists of internal cell
edges. Every prefix of the literal centered ordered route remains
inside the same physical cell; both stored endpoints of negative
reads are their true prefixes. Under M>1, crossing would change the
physical parent. Hence centeredReplica W is literally 1 on the mask. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldRawLocalCenteredPhysicalParentOfLift432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:Site N.val)(y:Site M.val)(q:LiftVector)
    (hcoord:∀j,actualOldNativeCoord432 x j=
      ((step.L:ℤ)*((coord y j).val:ℤ)+q j:ℤ))
    (hlo:∀j,0≤q j+(((step.L-1)/2:ℕ):ℤ))
    (hhi:∀j,q j+(((step.L-1)/2:ℕ):ℤ)<(step.L:ℤ)):
    physicalParent (m:=M.val) step.L x=y:=by
  apply siteCoordInjective
  intro j
  let u:ℤ:=(step.L:ℤ)*((coord y j).val:ℤ)+q j
  have hu:toNativeSite x j=(u:ZMod N.val):=by
    simpa [u,toNativeSite,actualOldNativeCoord432] using hcoord j
  have hp:=actualOldNativeWeakParentLiftCoord432 step hNM x j u hu
  have hLi:0<(step.L:ℤ):=by exact_mod_cast step.hL
  have hs:(q j+(((step.L-1)/2:ℕ):ℤ))/(step.L:ℤ)=0:=by
    apply Int.ediv_eq_zero_of_lt_abs (hlo j)
    simpa [abs_of_pos hLi] using hhi j
  have hq:(u+(((step.L-1)/2:ℕ):ℤ))/(step.L:ℤ)=((coord y j).val:ℤ):=by
    simp only [u]
    rw [show (step.L:ℤ)*((coord y j).val:ℤ)+q j+(((step.L-1)/2:ℕ):ℤ)=
      (q j+(((step.L-1)/2:ℕ):ℤ))+(step.L:ℤ)*((coord y j).val:ℤ) by ring,
      Int.add_mul_ediv_left _ _ hLi.ne',hs,zero_add]
  rw [hq] at hp
  unfold physicalParent
  rw [fromNativeSiteCoord]
  exact hp.trans (by norm_cast)

theorem actualOldRawLocalOffsetCenteredBounds432(L:ℕ)(hL:0<L)(x:Site N.val)(j:Fin 4):
    0≤actualOldNativeCenteredOffset432 L x j+(((L-1)/2:ℕ):ℤ) ∧
    actualOldNativeCenteredOffset432 L x j+(((L-1)/2:ℕ):ℤ)<(L:ℤ):=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

theorem actualOldRawLocalCenteredTreePrefixParent432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(x:Site N.val)(p q:List Step)
    (hshape:actualOldNativeRawLocalTreeRoute432 step.L tag x=p++q):
    physicalParent (m:=M.val) step.L (endSigned (actualOldNativeCenteredRoot432 step.L step.hL hn x) p)=
      physicalParent (m:=M.val) step.L x:=by
  let L:=step.L
  let y:=physicalParent (m:=M.val) L x
  let z:=actualOldNativeCenteredOffset432 L x
  have hp:∀j:Fin 4,min 0 (z j)≤signedNet p j∧signedNet p j≤max 0 (z j):=
    fun j=>actualOldRawLocalOrderedRoutePrefixNet432 (tag y) z p q hshape j
  apply actualOldRawLocalCenteredPhysicalParentOfLift432 step hn _ y (signedNet p)
  · intro j
    rw [actualOldNativeCoordEndSigned432]
    unfold actualOldNativeCenteredRoot432 actualOldNativeCoord432
    rw [fineCenterCoord]
    push_cast
    simp [y,L]
  · intro j
    have h:=hp j
    have hz:=actualOldRawLocalOffsetCenteredBounds432 L step.hL x j
    change 0≤signedNet p j+(((L-1)/2:ℕ):ℤ)
    by_cases hs:0≤z j
    · rw [min_eq_left hs] at h
      omega
    · rw [min_eq_right (le_of_not_ge hs)] at h
      change 0≤z j+(((L-1)/2:ℕ):ℤ)∧_ at hz
      omega
  · intro j
    have h:=hp j
    have hz:=actualOldRawLocalOffsetCenteredBounds432 L step.hL x j
    have hc:((L-1)/2:ℕ)<L:=by have hh:=step.hL;dsimp [L];omega
    change signedNet p j+(((L-1)/2:ℕ):ℤ)<(L:ℤ)
    by_cases hs:0≤z j
    · rw [max_eq_right hs] at h
      change _∧z j+(((L-1)/2:ℕ):ℤ)<(L:ℤ) at hz
      omega
    · rw [max_eq_left (le_of_not_ge hs)] at h
      omega

theorem actualOldRawLocalCenteredTreeReadInternal432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(x:Site N.val)(e:Link N.val)
    (he:e∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hn x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x)):
    physicalParent (m:=M.val) step.L e.1=physicalParent step.L x ∧
      physicalParent (m:=M.val) step.L (advance e.1 e.2)=physicalParent step.L x:=by
  obtain ⟨p,q,p',q',hshape,hshape',he1,he2⟩:=actualOldRawLocalStoredRouteReadBothPrefixes432 _ _ e he
  rw [he2,he1]
  exact ⟨actualOldRawLocalCenteredTreePrefixParent432 step hn tag x p q hshape,
    actualOldRawLocalCenteredTreePrefixParent432 step hn tag x p' q' hshape'⟩

theorem actualOldRawLocalTreeMaskNoCross432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (hPeriod:1<M.val)(tag:Site M.val→FrameOrder)(e:Link N.val)
    (he:actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true):
    ¬crosses step.L e.1 e.2:=by
  classical
  have hh:∃x:Site N.val,e∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hn x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x):=by
    simpa [actualOldNativeRawLocalTreeMask432] using he
  obtain ⟨x,hx⟩:=hh
  obtain ⟨h1,h2⟩:=actualOldRawLocalCenteredTreeReadInternal432 step hn tag x e hx
  intro hCross
  rw [actualOldNativeCopyPhysicalParentAdvance432 step.L hn,if_pos hCross] at h2
  have hfix:advance (physicalParent (m:=M.val) step.L e.1) e.2=physicalParent step.L e.1:=h2.trans h1.symm
  have hh' := actualOldNativeCoordAdvance432 (physicalParent (m:=M.val) step.L e.1) e.2 e.2
  rw [hfix,if_pos rfl] at hh'
  have hzero:(1:ZMod M.val)=0:=add_left_cancel (hh'.symm.trans (add_zero _).symm)
  have hval:=congrArg ZMod.val hzero
  rw [ZMod.val_one'' (by omega : M.val≠1),ZMod.val_zero] at hval
  omega

theorem actualOldRawLocalTreeReplicaOne432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (hPeriod:1<M.val)(tag:Site M.val→FrameOrder)(W:Config M.val)(e:Link N.val)
    (he:actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true):
    centeredReplica step.L W e=1:=by
  unfold centeredReplica
  rw [if_neg (actualOldRawLocalTreeMaskNoCross432 step hn hPeriod tag e he)]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalCenteredTreeReadInternal432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeMaskNoCross432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeReplicaOne432
