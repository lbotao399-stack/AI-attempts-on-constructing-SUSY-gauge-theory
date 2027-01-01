import ActualOldNativeAllChannelAnchorInject432
import ActualOldNativeSignedAffineCoordinateInverse432

/-! The actual signed channel transformation commutes with the literal
old fine center L x in the two native periods. In particular negative
orientations use the exact physical modular integer, not an unsigned
site representative. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeSignedFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(h:ActualOldNativeAffineChannel432)(x:Site m):
    actualOldNativeAffineSignedSite432 h (fineCenter L hL hn x)=
      fineCenter L hL hn (actualOldNativeAffineSignedSite432 h x):=by
  apply siteCoordInjective
  intro j
  unfold actualOldNativeAffineSignedSite432 at *
  rw [fromNativeSiteCoord,fineCenterCoord]
  unfold toNativeSite
  rw [fineCenterCoord]
  let i:=h.1.symm j
  let u:ℤ:=(coord x i).val
  let v:ℤ:=(coord (fromNativeSite (fun j=>if h.2 (h.1.symm j) then toNativeSite x (h.1.symm j)
    else -toNativeSite x (h.1.symm j))) j).val
  have hv:(v:ZMod m)=if h.2 i then (u:ZMod m) else -(u:ZMod m):=by
    dsimp [v,u,i]
    rw [Int.cast_natCast,fromNativeSiteCoord]
    simp [toNativeSite,Int.cast_natCast]
  have hg:(if h.2 i then (((L:ℤ)*u:ℤ):ZMod n) else -(((L:ℤ)*u:ℤ):ZMod n))=
      (((L:ℤ)*v:ℤ):ZMod n):=by
    by_cases hi:h.2 i=true
    · simp only [hi,if_true] at hv ⊢
      obtain ⟨k,hk⟩:(m:ℤ)∣u-v:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hv
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      refine ⟨-k,?_⟩
      rw [show (n:ℤ)=(L:ℤ)*(m:ℤ) by exact_mod_cast hn]
      nlinarith
    · have hi':h.2 i=false:=Bool.eq_false_iff.mpr hi
      simp [hi'] at hv ⊢
      have hv':((-u:ℤ):ZMod m)=(v:ZMod m):=by simpa using hv.symm
      obtain ⟨k,hk⟩:(m:ℤ)∣v-(-u):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hv'
      have hneg:((-(L:ℤ)*u:ℤ):ZMod n)=(((L:ℤ)*v:ℤ):ZMod n):=by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        refine ⟨k,?_⟩
        rw [show (n:ℤ)=(L:ℤ)*(m:ℤ) by exact_mod_cast hn]
        nlinarith
      simpa [Int.cast_mul,Int.cast_neg] using hneg
  simpa [i,u,v,toNativeSite,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] using hg

theorem actualOldNativeSignedFineCenterParent432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(h:ActualOldNativeAffineChannel432)(x:Site m):
    nativeCenteredParent (m:=m) L (actualOldNativeAffineSignedSite432 h (fineCenter L hL hn x))=
      toNativeSite (actualOldNativeAffineSignedSite432 h x):=by
  rw [actualOldNativeSignedFineCenter432 L hL hn h x,
    ←actualOldNativePhysicalParentToNative432 L,fineCenterParent L hL hn]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineCenterParent432
