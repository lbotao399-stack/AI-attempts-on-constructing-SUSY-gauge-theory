import ActualOldNativeCenteredForestCore432
import ActualOldSignedNativeParentRadius432

/-! Direct client of the existing exact OLD centered physical parent
lift coordinate theorem. A bounded centered offset of a genuine
root remains in that physical cell, including periodic seams.
No duplicate modular quotient proof or new cell convention. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section

theorem actualOldCenteredPhysicalParentOfLift432 {n m:ℕ}[NeZero n][NeZero m]
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(y:Site m)(q:LiftVector)
    (hcoord:∀j,actualOldNativeCoord432 x j=
      ((L:ℤ)*((coord y j).val:ℤ)+q j:ℤ))
    (hlo:∀j,0≤q j+(((L-1)/2:ℕ):ℤ))
    (hhi:∀j,q j+(((L-1)/2:ℕ):ℤ)<(L:ℤ)):
    physicalParent (m:=m) L x=y:=by
  let N:ℕ+:=⟨n,NeZero.pos n⟩
  let M:ℕ+:=⟨m,NeZero.pos m⟩
  apply siteCoordInjective
  intro j
  let u:ℤ:=(L:ℤ)*((coord y j).val:ℤ)+q j
  have hu:toNativeSite x j=(u:ZMod n):=by
    simpa [u,toNativeSite,actualOldNativeCoord432] using hcoord j
  have hp:=actualOldCenteredParentLiftCoord432 (N:=N)(M:=M) L hL hn x j u hu
  have hLi:0<(L:ℤ):=by exact_mod_cast hL
  have hs:(q j+(((L-1)/2:ℕ):ℤ))/(L:ℤ)=0:=by
    apply Int.ediv_eq_zero_of_lt_abs (hlo j)
    simpa [abs_of_pos hLi] using hhi j
  have hq:(u+(((L-1)/2:ℕ):ℤ))/(L:ℤ)=((coord y j).val:ℤ):=by
    dsimp [u]
    rw [show (L:ℤ)*((coord y j).val:ℤ)+q j+(((L-1)/2:ℕ):ℤ)=
      (q j+(((L-1)/2:ℕ):ℤ))+((coord y j).val:ℤ)*(L:ℤ) by ring,
      Int.add_mul_ediv_left _ _ hLi.ne',hs,zero_add]
  rw [hq] at hp
  have hr:toNativeSite (physicalParent (m:=m) L x) j=toNativeSite y j:=by
    unfold physicalParent
    rw [fromNativeSiteCoord]
    simpa [toNativeSite] using hp
  apply Fin.ext
  have hv:=congrArg ZMod.val hr
  simpa [toNativeSite,ZMod.val_natCast,Nat.mod_eq_of_lt (coord (physicalParent (m:=m) L x) j).isLt,
    Nat.mod_eq_of_lt (coord y j).isLt] using hv

end
end Step17Source.Occupied.Marked
