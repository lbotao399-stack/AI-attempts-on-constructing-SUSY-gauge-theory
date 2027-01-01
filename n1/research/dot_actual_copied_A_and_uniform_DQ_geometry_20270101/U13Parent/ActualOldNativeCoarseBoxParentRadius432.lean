import ActualOldNativeCoarseBoxStraightGeometry432
import ActualOldNativeCoarseBoxRoster432

/-! Actual physical parent radius for the common enlarged
rectangle: native centered parent is the true integer quotient
with floor half-cell shift, modulo physical coarse side.
Lift equation is before periodic projection, so no volume
or path-shortening. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Literal parent of one actual fine centered rectangle point.
Wrapping the physical site changes the quotient by multiples
of M only. -/
theorem actualOldCoarseBoxParentCoord432
    (L p:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)
    (a:ActualStationaryRectPoint432 p)(i:Fin 4):
    nativeCenteredParent (m:=M.val) L (actualOldFramePatchSite432 (fineCenter L hL hNM y) p a) i=
      toNativeSite y i+((actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ))/(L:ℤ):ZMod M.val):=by
  let x:=actualOldFramePatchSite432 (fineCenter L hL hNM y) p a
  let u:ℤ:=(coord x i).val
  let v:ℤ:=(coord y i).val
  let z:ℤ:=actualOldFramePatchOffset432 p a i
  let c:ℤ:=((L-1)/2:ℕ)
  have hcast: (u:ZMod N.val)=(((L:ℤ)*v+z:ℤ):ZMod N.val):=by
    have h:=actualOldNativeRectSiteCoord432 (fineCenter L hL hNM y) p a i
    unfold actualOldNativeCoord432 at h
    rw [fineCenterCoord] at h
    simpa [x,u,v,z,actualRectRelativeLift432,actualOldFramePatchOffset432,Int.cast_add,Int.cast_mul] using h
  obtain ⟨k,hk⟩: (N.val:ℤ)∣((L:ℤ)*v+z)-u:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have hN:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  rw [hN] at hk
  have he:u+c=z+c+(L:ℤ)*(v-(M.val:ℤ)*k):=by linarith
  have hpos:0<(L:ℤ):=by exact_mod_cast hL
  have hdiv:(u+c)/(L:ℤ)=(z+c)/(L:ℤ)+v-(M.val:ℤ)*k:=by
    rw [he]
    rw [Int.add_mul_ediv_left _ _ hpos.ne']
    ring
  change (((((coord x i).val+(L-1)/2)/L):ℕ):ZMod M.val)=_
  rw [←Int.cast_natCast,show (((((coord x i).val+(L-1)/2)/L):ℕ):ℤ)=(u+c)/(L:ℤ) by
    simp only [Int.natCast_ediv,Int.natCast_add,u,c]]
  rw [hdiv]
  simp [u,v,z,c,toNativeSite,Int.cast_sub,Int.cast_add,Int.cast_mul,add_comm,add_left_comm,add_assoc]

/-- Exact finite physical radius determined directly from
the large rectangle width and actual block L. For p≤K L
the resulting coarse radius R=K+2 is fixed before L. -/
theorem actualOldCoarseBoxParentRadius432
    (L p K:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hp:p≤K*L)
    (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(a:ActualStationaryRectPoint432 p):
    nativeSupDist (nativeCenteredParent (m:=M.val) L
      (actualOldFramePatchSite432 (fineCenter L hL hNM y) p a)) (toNativeSite y)≤K+2:=by
  classical
  rw [actualOldNativeWeakSupSymm432]
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨fun i=>(actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ))/(L:ℤ),?_,?_⟩
  · funext i
    exact (actualOldCoarseBoxParentCoord432 L p hL hNM y a i).symm
  · intro i
    have hi: (a i).val<p:=(a i).isLt
    have hpos:0<(L:ℤ):=by exact_mod_cast hL
    have hpk:(p:ℤ)≤(K:ℤ)*(L:ℤ):=by exact_mod_cast hp
    have hzlo:-(K:ℤ)*(L:ℤ)≤actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ):=by
      unfold actualOldFramePatchOffset432
      have h0:((p-1)/2:ℕ)≤p:=by omega
      nlinarith only [hpk,show (((p-1)/2:ℕ):ℤ)≤p by exact_mod_cast h0]
    have hzhi:actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ)<
      ((K:ℤ)+2)*(L:ℤ):=by
      unfold actualOldFramePatchOffset432
      have h1:(L-1)/2≤L:=by omega
      have h2:((a i).val:ℤ)<p:=by exact_mod_cast hi
      nlinarith [show (((L-1)/2:ℕ):ℤ)≤L by exact_mod_cast h1]
    apply abs_le.mpr
    constructor
    · change -((K+2:ℕ):ℤ)≤(actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ))/(L:ℤ)
      apply (Int.le_ediv_iff_mul_le hpos).2
      rw [Nat.cast_add,Nat.cast_ofNat]
      exact (show -((K:ℤ)+2)*(L:ℤ)≤-(K:ℤ)*(L:ℤ) by nlinarith only [hpos]).trans hzlo
    · have h: (actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ))/(L:ℤ)<(K:ℤ)+2:=
        (Int.ediv_lt_iff_lt_mul hpos).2 hzhi
      change (actualOldFramePatchOffset432 p a i+(((L-1)/2:ℕ):ℤ))/(L:ℤ)≤((K+2:ℕ):ℤ)
      rw [Nat.cast_add,Nat.cast_ofNat]
      exact h.le

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldCoarseBoxParentRadius432
