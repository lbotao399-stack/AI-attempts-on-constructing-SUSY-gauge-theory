import ActualOldNativeSignedAffineCoordinates432

/-! Actual native signed channel bank has 384 elements. The physical
stored coordinate is a genuine permutation, including negative predecessor,
with exact inverse and complete physical-coordinate support. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeAffineChannelCard432:Fintype.card H=384:=by
  norm_num [ActualOldNativeAffineChannel432,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun]

variable {n:ℕ}[NeZero n]

theorem actualOldNativeAffineSignedSiteInvLeft432(h:H)(x:Site n):
    actualOldNativeAffineSignedSiteInv432 h (actualOldNativeAffineSignedSite432 h x)=x:=by
  apply siteCoordInjective
  intro i
  unfold actualOldNativeAffineSignedSiteInv432
  rw [fromNativeSiteCoord]
  by_cases hi:h.2 i=true
  · simp only [hi,if_true,toNativeSite]
    unfold actualOldNativeAffineSignedSite432
    rw [fromNativeSiteCoord]
    simp [hi,toNativeSite]
  · simp only [hi,if_false,toNativeSite]
    unfold actualOldNativeAffineSignedSite432
    rw [fromNativeSiteCoord]
    simp [hi,toNativeSite]

theorem actualOldNativeAffineSignedSiteInvRight432(h:H)(x:Site n):
    actualOldNativeAffineSignedSite432 h (actualOldNativeAffineSignedSiteInv432 h x)=x:=by
  apply siteCoordInjective
  intro j
  unfold actualOldNativeAffineSignedSite432
  rw [fromNativeSiteCoord]
  by_cases hi:h.2 (h.1.symm j)=true
  · simp only [hi,if_true,toNativeSite]
    unfold actualOldNativeAffineSignedSiteInv432
    rw [fromNativeSiteCoord]
    simp [hi,toNativeSite]
  · simp only [hi,if_false,toNativeSite]
    unfold actualOldNativeAffineSignedSiteInv432
    rw [fromNativeSiteCoord]
    simp [hi,toNativeSite]

theorem actualOldNativeAffineSignedStoredInvLeft432(h:H)(e:Link n):
    actualOldNativeAffineSignedStoredInv432 h (actualOldNativeAffineSignedStored432 h e)=e:=by
  rcases e with ⟨x,i⟩
  by_cases hi:h.2 i=true <;>
    simp [actualOldNativeAffineSignedStored432,actualOldNativeAffineSignedStoredInv432,hi,
      actualOldNativeAffineSignedSiteInvLeft432,advance_retreat]

theorem actualOldNativeAffineSignedStoredInvRight432(h:H)(e:Link n):
    actualOldNativeAffineSignedStored432 h (actualOldNativeAffineSignedStoredInv432 h e)=e:=by
  rcases e with ⟨x,j⟩
  by_cases hi:h.2 (h.1.symm j)=true <;>
    simp [actualOldNativeAffineSignedStored432,actualOldNativeAffineSignedStoredInv432,hi,
      actualOldNativeAffineSignedSiteInvRight432,retreat_advance]

def actualOldNativeAffineSignedStoredEquiv432(h:H):Equiv.Perm (Link n) where
  toFun:=actualOldNativeAffineSignedStored432 h
  invFun:=actualOldNativeAffineSignedStoredInv432 h
  left_inv:=actualOldNativeAffineSignedStoredInvLeft432 h
  right_inv:=actualOldNativeAffineSignedStoredInvRight432 h

theorem actualOldNativeAffinePhysicalColumnOutside432(U:Config n)(h:H)
    (P:Finset (Link n))(D:(Link n×Fin 3)→ℝ)(hD:∀e d,e∉P→D (e,d)=0)
    (q:Link n×Fin 3)(hq:q.1∉P.image (actualOldNativeAffineSignedStored432 h)):
    actualOldNativeAffinePhysicalColumn432 U h D q=0:=by
  have hn:actualOldNativeAffineSignedStoredInv432 h q.1∉P:=fun hp=>
    hq (Finset.mem_image.mpr ⟨_,hp,actualOldNativeAffineSignedStoredInvRight432 h q.1⟩)
  unfold actualOldNativeAffinePhysicalColumn432
  dsimp only
  apply Finset.sum_eq_zero
  intro d _
  rw [hD _ _ hn,mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineChannelCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedStoredInvLeft432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedStoredInvRight432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffinePhysicalColumnOutside432
