import ActualOldNativeScheduledPairBorel432
import ActualOldNativeSmoothColumnFullPrice432
import OriginalActualNativeFaceSelectorBall851
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1400000
local instance : BEq Step := instBEqOfDecidableEq
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCommonWeakStoredPrefix432(x:Site n)(p:List Step)(e:Link n)
 (he:e∈actualRouteReads x p):∃v:List Step,v.length≤p.length∧endSigned x v=e.1:=by
 induction p generalizing x with
 | nil => simp [actualRouteReads] at he
 | cons s p ih =>
   simp only [actualRouteReads,List.mem_cons] at he
   rcases he with he|he
   · subst e
     cases s with
     | inl j => exact ⟨[],by simp,by simp [endSigned,stepStoredLink]⟩
     | inr j => exact ⟨[.inr j],by simp,by simp [endSigned,stepEnd,stepStoredLink]⟩
   · obtain ⟨v,hv,hend⟩:=ih (stepEnd x s) he
     exact ⟨s::v,by simp only [List.length_cons];omega,by simpa [endSigned] using hend⟩
theorem actualOldNativeCommonWeakSignedNetLength432(p:List Step)(i:Fin 4):
 |signedNet p i|≤(p.length:ℤ):=by
 unfold signedNet
 have hp:=List.count_le_length (a:=(Sum.inl i : Step)) (l:=p)
 have hm:=List.count_le_length (a:=(Sum.inr i : Step)) (l:=p)
 have hp':(p.count (.inl i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hp
 have hm':(p.count (.inr i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hm
 have hp0:0≤(p.count (.inl i):ℤ):=by positivity
 have hm0:0≤(p.count (.inr i):ℤ):=by positivity
 exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem actualOldNativeCommonWeakParentLiftCoord432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:Site n)(i:Fin 4)(a:ℤ)(ha:toNativeSite x i=(a:ZMod n)):
    nativeCenteredParent (m:=m) L x i=(((a+((L-1)/2:ℕ))/(L:ℤ)):ZMod m):=by
  let v:ℕ:=(coord x i).val
  let c:ℕ:=(L-1)/2
  have ha':((v:ℤ):ZMod n)=(a:ZMod n):=by simpa [toNativeSite,v] using ha
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub (v:ℤ) a n).mp ha'
  have hv:a=(v:ℤ)+(L:ℤ)*((m:ℤ)*k):=by
    have hn':(n:ℤ)=(L:ℤ)*(m:ℤ):=by exact_mod_cast hn
    rw [hn'] at hk
    linarith only [hk]
  have hL':(L:ℤ)≠0:=by exact_mod_cast hL.ne'
  change (((v+c)/L:ℕ):ZMod m)=(((a+(c:ℤ))/(L:ℤ)):ZMod m)
  rw [hv,show (v:ℤ)+(L:ℤ)*((m:ℤ)*k)+(c:ℤ)=(v:ℤ)+(c:ℤ)+(L:ℤ)*((m:ℤ)*k) by ring]
  rw [Int.add_mul_ediv_left _ _ hL']
  rw [←Int.natCast_add,←Int.natCast_ediv]
  simp [Int.cast_add,Int.cast_mul]
  norm_cast
theorem actualOldNativeCommonWeakParentDisplacement432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (R:ℕ)(x y:Site n)(z:LiftVector)
    (hz:∀i,toNativeSite x i+(z i:ZMod n)=toNativeSite y i)
    (hR:∀i,|z i|≤(R:ℤ)):
    ∃d:LiftVector,(∀i,nativeCenteredParent (m:=m) L x i+(d i:ZMod m)=nativeCenteredParent (m:=m) L y i) ∧
      (∀i,|d i|≤((R/L+1:ℕ):ℤ)):=by
  let c:ℤ:=((L-1)/2:ℕ)
  let v:=fun i:Fin 4=>((coord x i).val:ℤ)
  let d:=fun i=>((v i+c+z i)/(L:ℤ)-(v i+c)/(L:ℤ))
  refine ⟨d,?_,?_⟩
  · intro i
    have hx:toNativeSite x i=(v i:ZMod n):=by simp [toNativeSite,v]
    have hy:toNativeSite y i=((v i+z i:ℤ):ZMod n):=by
      simpa [hx,Int.cast_add] using (hz i).symm
    unfold d
    rw [actualOldNativeCommonWeakParentLiftCoord432 L hL hn x i (v i) hx,
      actualOldNativeCommonWeakParentLiftCoord432 L hL hn y i (v i+z i) hy]
    simp [c,Int.cast_sub]
    ring_nf
  · intro i
    have hpos:0<(L:ℤ):=by exact_mod_cast hL
    have hzz:=hR i
    have he:(v i+c+z i)/(L:ℤ)=(v i+c)/(L:ℤ)+(((v i+c)%(L:ℤ)+z i)/(L:ℤ)):=by
      have hi:=Int.emod_add_mul_ediv (v i+c) L
      conv_lhs=>rw [←hi]
      rw [show (v i+c)%(L:ℤ)+(L:ℤ)*((v i+c)/(L:ℤ))+z i=
        (v i+c)%(L:ℤ)+z i+(L:ℤ)*((v i+c)/(L:ℤ)) by ring]
      rw [Int.add_mul_ediv_left _ _ hpos.ne']
      ring
    have hrem0:=Int.emod_nonneg (v i+c) hpos.ne'
    have hrem1:=Int.emod_lt_of_pos (v i+c) hpos
    have hR0:=Int.emod_nonneg (R:ℤ) hpos.ne'
    have hR1:=Int.emod_lt_of_pos (R:ℤ) hpos
    have hReq:=Int.emod_add_mul_ediv (R:ℤ) (L:ℤ)
    unfold d
    rw [he,add_sub_cancel_left]
    apply abs_le.mpr
    rw [Nat.cast_add,Nat.cast_one,Int.natCast_ediv]
    change -((R:ℤ)/(L:ℤ)+1)≤_ ∧ _≤(R:ℤ)/(L:ℤ)+1
    constructor
    · apply (Int.le_ediv_iff_mul_le hpos).mpr
      have h:=abs_le.mp hzz
      nlinarith
    · have h:((v i+c)%(L:ℤ)+z i)/(L:ℤ)<(R:ℤ)/(L:ℤ)+2:=by
        apply (Int.ediv_lt_iff_lt_mul hpos).mpr
        have hh:=abs_le.mp hzz
        nlinarith
      omega
theorem actualOldNativeCommonWeakParentReadRadius432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:Site n)(p:List Step)(e:Link n)(he:e∈actualRouteReads x p):
    ∃d:LiftVector,(∀i,nativeCenteredParent (m:=m) L x i+(d i:ZMod m)=nativeCenteredParent (m:=m) L e.1 i) ∧
      (∀i,|d i|≤((p.length/L+1:ℕ):ℤ)):=by
  obtain ⟨v,hv,hend⟩:=actualOldNativeCommonWeakStoredPrefix432 x p e he
  apply actualOldNativeCommonWeakParentDisplacement432 L hL hn p.length x e.1 (signedNet v)
  · intro i
    rw [←hend]
    exact (actualOldNativeCoordEndSigned432 x v i).symm
  · intro i
    exact (actualOldNativeCommonWeakSignedNetLength432 v i).trans (by exact_mod_cast hv)
theorem actualOldNativeSmoothParentReadRadius432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:Site n)(p:ActualOldNativeSmoothPathChoice432 L)(e:Link n)
    (he:e∈actualRouteReads x (actualOldNativeSmoothPathRoute432 L p)):
    ∃d:LiftVector,(∀i,nativeCenteredParent (m:=m) L x i+(d i:ZMod m)=nativeCenteredParent (m:=m) L e.1 i) ∧
      (∀i,|d i|≤17):=by
  obtain ⟨d,h,hD⟩:=actualOldNativeCommonWeakParentReadRadius432 L hL hn x (actualOldNativeSmoothPathRoute432 L p) e he
  refine ⟨d,h,?_⟩
  intro i
  have hdiv: (actualOldNativeSmoothPathRoute432 L p).length/L≤16:=by
    exact (Nat.div_le_iff_le_mul hL).mpr (by have hl:=actualOldNativeSmoothRouteLength432 L p;omega)
  exact (hD i).trans (by exact_mod_cast (show (actualOldNativeSmoothPathRoute432 L p).length/L+1≤17 by omega))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonWeakParentReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothParentReadRadius432
