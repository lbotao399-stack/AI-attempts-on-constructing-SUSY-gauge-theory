import ActualOldNativeAffineSignedCenteredParent432
import ActualOldNativeCenteredForestCoordinateCore432
/-! Actual odd-cell centered remainder under the literal AffineChannel
signed site map. Same integer quotient/remainder decomposition as
the strict signed centered parent theorem, but preserve remainder
itself, including period-one coarse seam. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeAffineSignedCenteredOffset432(L:ℕ)(hOdd:L%2=1)(hL:0<L)
    (hn:n=L*m)(h:ActualOldNativeAffineChannel432)(x:Site n)(i:Fin 4):
    actualOldNativeCenteredOffset432 L (actualOldNativeAffineSignedSite432 h x) (h.1 i)=
      if h.2 i then actualOldNativeCenteredOffset432 L x i else -actualOldNativeCenteredOffset432 L x i:=by
  let u:ℤ:=(coord x i).val
  let v:ℤ:=(coord (actualOldNativeAffineSignedSite432 h x) (h.1 i)).val
  let c:ℤ:=((L-1)/2:ℕ)
  let a:ℤ:=L
  have hpos:0<a:=by dsimp [a];exact_mod_cast hL
  have hc:2*c=a-1:=by dsimp [a,c];omega
  have hv:(v:ZMod n)=if h.2 i then (u:ZMod n) else -(u:ZMod n):=by
    dsimp [v,u]
    rw [Int.cast_natCast]
    unfold actualOldNativeAffineSignedSite432
    rw [fromNativeSiteCoord]
    simp [toNativeSite]
  unfold actualOldNativeCenteredOffset432
  push_cast
  change (v+c)%a-c=if h.2 i then (u+c)%a-c else -((u+c)%a-c)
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
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (show 0≤a-1-s by omega) (show a-1-s<a by omega)]
    change a-1-s-c=-(s-c)
    omega
  · simp only [hs,if_true] at hv ⊢
    have hv0:(v:ℤ)≥0:=by dsimp [v];positivity
    have hu0:(u:ℤ)≥0:=by dsimp [u];positivity
    have hvN:v<(n:ℤ):=by dsimp [v];exact_mod_cast (coord (actualOldNativeAffineSignedSite432 h x) (h.1 i)).isLt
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
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedCenteredOffset432
