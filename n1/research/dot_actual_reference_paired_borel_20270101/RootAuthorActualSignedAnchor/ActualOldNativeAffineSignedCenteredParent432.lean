import ActualOldNativeSignedAffineCoordinates432
import ActualOldNativeCenteredForestCoordinateCore432
import OriginalActualReplicaPlaquetteRebound851
/-! Exact centered quotient is equivariant under signed spatial channels
for odd L. The negative axis uses the literal nearest-block convention,
with 2*((L-1)/2)=L-1, not a quotient of unsigned representatives. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeAffineSignedCenteredParent432(L:ℕ)(hOdd:L%2=1)(hL:0<L)
    (hn:n=L*m)(h:ActualOldNativeAffineChannel432)(x:Site n):
    physicalParent (m:=m) L (actualOldNativeAffineSignedSite432 h x)=
      actualOldNativeAffineSignedSite432 h (physicalParent (m:=m) L x):=by
  apply siteCoordInjective
  intro j
  let i:=h.1.symm j
  let u:ℤ:=(coord x i).val
  let v:ℤ:=(coord (actualOldNativeAffineSignedSite432 h x) j).val
  let c:ℤ:=((L-1)/2:ℕ)
  let a:ℤ:=L
  have hpos:0<a:=by dsimp [a];exact_mod_cast hL
  have hc:2*c=a-1:=by dsimp [a,c];omega
  have hv:(v:ZMod n)=if h.2 i then (u:ZMod n) else -(u:ZMod n):=by
    dsimp [v,u,i]
    rw [Int.cast_natCast]
    unfold actualOldNativeAffineSignedSite432
    rw [fromNativeSiteCoord]
    simp [toNativeSite]
  have hpc:(∀z:Site n,∀k:Fin 4,
      ((coord (physicalParent (m:=m) L z) k).val:ZMod m)=
      ((((coord z k).val:ℤ)+c)/a:ℤ)):=by
    intro z k
    unfold physicalParent
    rw [fromNativeSiteCoord]
    unfold nativeCenteredParent
    rw [←Int.cast_natCast]
    congr 1
  rw [hpc]
  unfold actualOldNativeAffineSignedSite432
  rw [fromNativeSiteCoord]
  change (((v+c)/a:ℤ):ZMod m)=if h.2 i then
    ((coord (physicalParent (m:=m) L x) i).val:ZMod m)
    else -((coord (physicalParent (m:=m) L x) i).val:ZMod m)
  rw [hpc]
  change _=if h.2 i then (((u+c)/a:ℤ):ZMod m) else -(((u+c)/a:ℤ):ZMod m)
  cases hs:h.2 i
  · simp only [hs,Bool.false_eq_true,if_false] at hv ⊢
    have hv':(v:ZMod n)=((-u:ℤ):ZMod n):=by simpa using hv
    obtain ⟨k,hk⟩:(n:ℤ)∣v+u:=by
      simpa only [sub_neg_eq_add] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hv'.symm
    have hn':(n:ℤ)=a*(m:ℤ):=by dsimp [a];exact_mod_cast hn
    let q:ℤ:=(u+c)/a
    let s:ℤ:=(u+c)%a
    have hs0:0≤s:=Int.emod_nonneg _ hpos.ne'
    have hs1:s<a:=Int.emod_lt_of_pos _ hpos
    have hsplit:s+a*q=u+c:=Int.emod_add_mul_ediv _ _
    have he:v+c=(a-1-s)+a*((m:ℤ)*k-q):=by
      rw [hn'] at hk
      nlinarith only [hk,hsplit,hc]
    have hdiv:(v+c)/a=(m:ℤ)*k-q:=by
      rw [he,Int.add_mul_ediv_left _ _ hpos.ne']
      have hz:a-1-s≥0:=by omega
      have hp:a-1-s<a:=by omega
      rw [Int.ediv_eq_zero_of_lt hz hp,zero_add]
    rw [hdiv]
    simp [q,Int.cast_sub,Int.cast_mul]
  · simp only [hs,if_true] at hv ⊢
    have he:=congrArg ZMod.val hv
    have hv0:(v:ℤ)≥0:=by dsimp [v];positivity
    have hu0:(u:ℤ)≥0:=by dsimp [u];positivity
    have hvN:v<(n:ℤ):=by dsimp [v];exact_mod_cast (coord (actualOldNativeAffineSignedSite432 h x) j).isLt
    have huN:u<(n:ℤ):=by dsimp [u];exact_mod_cast (coord x i).isLt
    have hEq:v=u:=by
      obtain ⟨k,hk⟩: (n:ℤ)∣v-u:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hv.symm
      have hn0:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      by_cases hk0:k=0
      · rw [hk0,mul_zero] at hk;omega
      · by_cases hkp:0<k
        · nlinarith [show 1≤k by omega]
        · nlinarith [show k≤ -1 by omega]
    rw [hEq]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedCenteredParent432
