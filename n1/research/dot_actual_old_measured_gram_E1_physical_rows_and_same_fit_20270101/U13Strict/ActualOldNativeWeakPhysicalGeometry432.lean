import ActualOldNativeCenteredForestCoordinateCore432
import ActualOldNativeRawCenteredCoordinateUnified432
import ActualOldNativeSelectorDistanceCore432

/-! Native physical local radius geometry. The weak-ball coordinate
is the original centered parent at the coarse root, not the raw
fine radius interpreted as coarse units. Negative route reads
use the true stored lower predecessor. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeWeakSupTriangle432 {n:ℕ}[NeZero n](x y z:NativeSite n):
    nativeSupDist x z≤nativeSupDist x y+nativeSupDist y z:=by
  classical
  obtain ⟨r,hr,hR⟩:=nativeSupSpec x y
  obtain ⟨s,hs,hS⟩:=nativeSupSpec y z
  have hRZ:torusShift x (fun i=>r i+s i)=z:=by
    funext i
    have hx:=congrFun hr i
    have hy:=congrFun hs i
    simp only [torusShift] at hx hy ⊢
    rw [Int.cast_add,←add_assoc,hx,hy]
  exact Nat.find_min' (existsRadius x z) ⟨fun i=>r i+s i,hRZ,fun i=>
    (abs_add_le _ _).trans (by exact_mod_cast add_le_add (hR i) (hS i))⟩

theorem actualOldNativeWeakSupSymm432 {n:ℕ}[NeZero n](x y:NativeSite n):
    nativeSupDist x y=nativeSupDist y x:=by
  classical
  have h(a b:NativeSite n):nativeSupDist a b≤nativeSupDist b a:=by
    obtain ⟨r,hr,hR⟩:=nativeSupSpec b a
    have he:torusShift a (fun i=> -r i)=b:=by
      funext i
      have hx:=congrFun hr i
      simp only [torusShift] at hx ⊢
      rw [Int.cast_neg,←hx,add_neg_cancel_right]
    exact Nat.find_min' (existsRadius a b) ⟨fun i=> -r i,he,fun i=>by simpa only [abs_neg] using hR i⟩
  exact le_antisymm (h x y) (h y x)

theorem actualOldNativeStoredReadPrefix432 {n:ℕ}[NeZero n](x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step)
    (e:Link n)(he:e∈actualRouteReads x p):
    ∃v:List Step,v.length≤p.length∧endSigned x v=e.1:=by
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

theorem actualOldNativeWeakSignedNetLength432(p:List Step)(i:Fin 4):
    |signedNet p i|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:=List.count_le_length (a:=(Sum.inl i : Step)) (l:=p)
  have hm:=List.count_le_length (a:=(Sum.inr i : Step)) (l:=p)
  have hp':(p.count (.inl i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hp
  have hm':(p.count (.inr i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hm
  have hp0:0≤(p.count (.inl i):ℤ):=by positivity
  have hm0:0≤(p.count (.inr i):ℤ):=by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actualOldNativeWeakEndpointRadius432 {n:ℕ}[NeZero n](x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step):
    nativeSupDist (toNativeSite x) (toNativeSite (endSigned x p))≤p.length:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨signedNet p,?_,?_⟩
  · funext j
    unfold torusShift
    simpa [toNativeSite,actualOldNativeCoord432] using
      (actualOldNativeCoordEndSigned432 x p j).symm
  · exact actualOldNativeWeakSignedNetLength432 p

theorem actualOldNativeWeakReadRadius432 {n:ℕ}[NeZero n](x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step)
    (e:Link n)(he:e∈actualRouteReads x p):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤p.length:=by
  obtain ⟨v,hv,hend⟩:=actualOldNativeStoredReadPrefix432 x p e he
  rw [←hend]
  exact (actualOldNativeWeakEndpointRadius432 x v).trans hv

theorem actualOldNativeWeakParentLiftCoord432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(i:Fin 4)
    (a:ℤ)(ha:toNativeSite x i=(a:ZMod N.val)):
    nativeCenteredParent (m:=M.val) step.L x i=(((a+((step.L-1)/2:ℕ))/(step.L:ℤ)):ZMod M.val):=by
  let v:ℕ:=(coord x i).val
  let c:ℕ:=(step.L-1)/2
  have ha':((v:ℤ):ZMod N.val)=(a:ZMod N.val):=by simpa [toNativeSite,v] using ha
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub (v:ℤ) a N.val).mp ha'
  have hv:a=(v:ℤ)+(step.L:ℤ)*((M.val:ℤ)*k):=by
    have hn:(N.val:ℤ)=(step.L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    rw [hn] at hk
    linarith only [hk]
  have hL:(step.L:ℤ)≠0:=by exact_mod_cast step.hL.ne'
  change (((v+c)/step.L:ℕ):ZMod M.val)=(((a+(c:ℤ))/(step.L:ℤ)):ZMod M.val)
  rw [hv,show (v:ℤ)+(step.L:ℤ)*((M.val:ℤ)*k)+(c:ℤ)=(v:ℤ)+(c:ℤ)+(step.L:ℤ)*((M.val:ℤ)*k) by ring]
  rw [Int.add_mul_ediv_left _ _ hL]
  rw [←Int.natCast_add,←Int.natCast_ediv]
  simp [Int.cast_add,Int.cast_mul]
  norm_cast

theorem actualOldNativeWeakCenteredParentDist432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (R:ℕ)(x y:XuGap.ActualFiniteSU2OverlapU01.Site N.val)
    (hd:nativeSupDist (toNativeSite x) (toNativeSite y)≤R):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (nativeCenteredParent (m:=M.val) step.L y)≤R/step.L+1:=by
  classical
  obtain ⟨z,hz,hR⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  let L:=step.L
  let c:ℤ:=((L-1)/2:ℕ)
  let v:=fun i:Fin 4=>((coord x i).val:ℤ)
  let d:=fun i=>((v i+c+z i)/(L:ℤ)-(v i+c)/(L:ℤ))
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨d,?_,?_⟩
  · funext i
    have hx:toNativeSite x i=(v i:ZMod N.val):=by simp [toNativeSite,v]
    have hy:toNativeSite y i=((v i+z i:ℤ):ZMod N.val):=by
      have hh:=congrFun hz i
      simpa [torusShift,hx,Int.cast_add] using hh.symm
    unfold torusShift d
    rw [actualOldNativeWeakParentLiftCoord432 step hNM x i (v i) hx,
      actualOldNativeWeakParentLiftCoord432 step hNM y i (v i+z i) hy]
    simp [c,L,Int.cast_sub]
    ring_nf
  · intro i
    have hpos:0<(L:ℤ):=by exact_mod_cast step.hL
    have hzz:|z i|≤(R:ℤ):=(hR i).trans (by exact_mod_cast hd)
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

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakCenteredParentDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakReadRadius432
