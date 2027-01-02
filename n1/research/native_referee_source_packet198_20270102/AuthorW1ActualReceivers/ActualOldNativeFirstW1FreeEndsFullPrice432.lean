import ActualOldNativeFirstW1CorrectorFullRow432
import ActualOldOrdinaryContourScalarGeometric432
import ActualOldNativeFirstW1FreeEndFibers432
import ActualOldNativeFirstW1FreeEndPointwise432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeFreeEndOffsetBound432(L:ℕ)(hL:0<L)(x:ActualOldNativeSpinSite432 n)(μ:Fin 4):
 (actualOldNativeCellCentered432 L (actualOldNativeFineCellIndex432 L hL x).1 μ).natAbs≤L/2:=by
 unfold actualOldNativeCellCentered432 actualOldNativeFineCellIndex432
 have h:=Nat.mod_lt ((coord x.1 μ).val+(L-1)/2) hL
 omega
theorem actualOldNativeFreeEndLiftLength432(L:ℕ)(hL:0<L)(x:ActualOldNativeSpinSite432 n)
    (d:LiftVector)(b:Bool):
 (canonicalRoute (actualOldNativeFreeEndLift432 L hL x d b)).length≤
   L*((∑μ:Fin 4,(d μ).natAbs)+2):=by
 rw [canonicalRoute_length]
 calc
   _≤∑μ:Fin 4,(L*(d μ).natAbs+L/2):=by
     apply Finset.sum_le_sum;intro μ _
     unfold actualOldNativeFreeEndLift432
     apply (Int.natAbs_add_le _ _).trans
     rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul]
     cases b <;> simpa using Nat.add_le_add_left (actualOldNativeFreeEndOffsetBound432 L hL x μ) (L*(d μ).natAbs)
   _≤_:=by rw [Nat.mul_add,Finset.sum_add_distrib,←Finset.mul_sum];simp;omega
theorem actualOldNativeFreeEndOneColorPathPrice432
    (X:Config n)(cut:NativeSite n)(x:Site n)(route:List Step)
    (z:ℂ)(F P:ℝ)(hF:0≤F)(hz:‖z‖≤F)(a:ℝ)
    (hP:Real.exp (a*route.length)≤P)(c e:Fin 3):
 ‖z*actualOldNativeCutReadPhase432 cut (actualRouteReads x route)*
      actualOldNativeAdjointBlock432 (signedTransport X x route) c e‖*
      Real.exp (a*route.length)≤F*P:=by
 rw [norm_mul,norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
 apply mul_le_mul
 · exact (mul_le_mul_of_nonneg_left (actualOldNativeCorrectorAdjointEntry432 _ c e) (norm_nonneg _)).trans (by simpa using hz)
 · exact hP
 · positivity
 · exact hF
theorem actualOldNativeFirstFreeParticleOnePrice432{Read:Type}(L:ℕ)(hL:0<L)(hn:n=L*m)
 (X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
 (F:LiftVector→ℝ)(hF:∀d,0≤F d)
 (hA:∀d j r,‖actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 1 L (by decide) hL) d j r‖≤F d)
 (i:ActualOldNativeSpinSite432 m)(j:ActualOldNativeSpinSite432 n)(d:LiftVector)(c e:Fin 3):
 let A:=actualOldNativeFreeParticleEndBank432 1 L (by decide) hL hn X cut readF a
 ‖A.coeff i j d c e‖*A.weight i j d≤
 if actualOldNativeFreeParticleHit432 L hL hn i j d then
   F d*Real.exp (a*(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2)) else 0:=by
 classical
 let x:=fineCenter L hL hn i.1
 let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true)
 have hl:route.length≤L*((∑μ:Fin 4,(d μ).natAbs)+2):=actualOldNativeFreeEndLiftLength432 L hL j d true
 have hl':(route.length:ℝ)≤(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2):=by exact_mod_cast hl
 dsimp only [actualOldNativeFreeParticleEndBank432,actualOldNativeFreeParticleHit432]
 by_cases h:endSigned x route=j.1
 · rw [if_pos h,if_pos h]
   change ‖(actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 1 L (by decide) hL) d i.2
       (actualOldNativeFineCellIndex432 L hL j)*
       actualOldNativeCutReadPhase432 cut (actualRouteReads x route))*
       actualOldNativeAdjointBlock432 (signedTransport X x route) c e‖*Real.exp (a*route.length)≤_
   exact actualOldNativeFreeEndOneColorPathPrice432 _ _ _ _ _ _ _ (hF _) (hA _ _ _) _
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hl' ha).trans_eq (by ring))) c e
 · rw [if_neg h,if_neg h]
   simp
theorem actualOldNativeFirstFreeHoleOnePrice432{Read:Type}(L:ℕ)(hL:0<L)(hn:n=L*m)
 (X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
 (F:LiftVector→ℝ)(hF:∀d,0≤F d)
 (hA:∀d j r,‖actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 1 L (by decide) hL) d r j‖≤F d)
 (i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(d:LiftVector)(c e:Fin 3):
 let A:=actualOldNativeFreeHoleEndBank432 1 L (by decide) hL hn X cut readF a
 ‖A.coeff i j d c e‖*A.weight i j d≤
 if actualOldNativeFreeHoleHit432 L hL hn i j d then
   F d*Real.exp (a*(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2)) else 0:=by
 classical
 let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false)
 have hl:route.length≤L*((∑μ:Fin 4,(d μ).natAbs)+2):=actualOldNativeFreeEndLiftLength432 L hL i d false
 have hl':(route.length:ℝ)≤(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2):=by exact_mod_cast hl
 dsimp only [actualOldNativeFreeHoleEndBank432,actualOldNativeFreeHoleHit432]
 by_cases h:endSigned i.1 route=fineCenter L hL hn j.1
 · rw [if_pos h,if_pos h]
   change ‖(actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 1 L (by decide) hL) d
       (actualOldNativeFineCellIndex432 L hL i) j.2*
       actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route))*
       actualOldNativeAdjointBlock432 (signedTransport X i.1 route) c e‖*Real.exp (a*route.length)≤_
   exact actualOldNativeFreeEndOneColorPathPrice432 _ _ _ _ _ _ _ (hF _) (hA _ _ _) _
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hl' ha).trans_eq (by ring))) c e
 · rw [if_neg h,if_neg h]
   simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeParticleOnePrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeHoleOnePrice432

namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
theorem actualOldNativeFreeEndFiniteWeightedFold432{I:Type}[Fintype I]
 (hit:LiftVector→I→Prop)(q:LiftVector→I→ℝ)(P:LiftVector→ℝ)(C:ℕ)(B:ℝ)
 (hq:∀d i,0≤q d i)(hP:∀d,0≤P d)
 (hprice:∀d i,q d i≤(if hit d i then P d else 0))
 (hcard:∀d,((Finset.univ:Finset I).filter (hit d)).card≤C)
 (hS:Summable P)(hB:(∑'d,P d)≤B):
 Summable (fun d=>∑i:I,q d i) ∧
  (∑'d,∑i:I,q d i)≤(C:ℝ)*B:=by
 classical
 have h0(d:LiftVector):0≤∑i:I,q d i:=Finset.sum_nonneg (fun i _=>hq d i)
 have hb(d:LiftVector):(∑i:I,q d i)≤(C:ℝ)*P d:=by
   calc
     _≤∑i:I,if hit d i then P d else 0:=Finset.sum_le_sum (fun i _=>hprice d i)
     _=(((Finset.univ:Finset I).filter (hit d)).card:ℝ)*P d:=by
       rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
     _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d) (hP d)
 have hSS:=hS.mul_left (C:ℝ)
 have ht:=Summable.of_nonneg_of_le h0 hb hSS
 refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
 rw [tsum_mul_left]
 exact mul_le_mul_of_nonneg_left hB (by positivity)
theorem actualOldNativeFirstFreeEndScalarWeightedPrice432 (η K L a:ℝ)
    (hη:0<η)(hK:0≤K)(hL:1≤L)(ha:0≤a)(haL:a≤η/(2*L^3)):
 let F:=fun d:LiftVector=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/(L*Real.sqrt L)
 let P:=fun d:LiftVector=>F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2))
 let B:=K*Real.exp η*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4
 Summable P ∧ (∑'d,P d)≤B/(L*Real.sqrt L):=by
 let F:=fun d:LiftVector=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/(L*Real.sqrt L)
 let P:=fun d:LiftVector=>F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2))
 let B:=K*Real.exp η*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4
 let C:=K*Real.exp η/(L*Real.sqrt L)
 let G:=fun d:LiftVector=>Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 d:ℝ))
 have hL0:0<L:=by linarith
 have hL2:1≤L^2:=by nlinarith
 have hAL:a*L≤η/2:=by
   have h1:=mul_le_mul_of_nonneg_right haL hL0.le
   have he:η/(2*L^3)*L=(η/2)/L^2:=by field_simp [hL0.ne'] <;> ring
   rw [he] at h1
   exact h1.trans (div_le_self (by positivity) hL2)
 have hP(d:LiftVector):0≤P d:=by unfold P F;positivity
 have hb(d:LiftVector):P d≤C*G d:=by
   let D:ℝ:=actualOrdinaryEllCoverLength432 d
   have hD:0≤D:=by dsimp [D];positivity
   have he:-η*D+a*L*(D+2)≤η-(η/2)*D:=by
     nlinarith [mul_le_mul_of_nonneg_right hAL hD]
   have hEq:(∑μ:Fin 4,((d μ).natAbs:ℝ))=D:=by simp [D,actualOrdinaryEllCoverLength432,Nat.cast_sum]
   dsimp [P,F,C,G]
   rw [hEq]
   change K*Real.exp (-η*D)/(L*Real.sqrt L)*Real.exp (a*L*(D+2))≤_
   calc
     _=(K/(L*Real.sqrt L))*Real.exp (-η*D+a*L*(D+2)):=by rw [Real.exp_add];ring
     _≤(K/(L*Real.sqrt L))*Real.exp (η-(η/2)*D):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
     _=_:=by rw [sub_eq_add_neg,Real.exp_add];dsimp [D];ring
 have hs:Summable G:=by
   unfold G
   simpa [actualOldOrdinaryContourLiftNormEq432] using actualOldLiftExpGeometricSummable432 (η/2) (by positivity)
 have hs':Summable (fun d=>C*G d):=hs.mul_left _
 have ht:=Summable.of_nonneg_of_le hP hb hs'
 refine ⟨ht,(ht.tsum_le_tsum hb hs').trans ?_⟩
 rw [tsum_mul_left]
 have hh:(∑'d,G d)=((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4:=by
   unfold G
   simpa [actualOldOrdinaryContourLiftNormEq432] using actualOldLiftExpGeometricSum432 (η/2) (by positivity)
 rw [hh]
 dsimp [B,C]
 ring_nf
 exact le_rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeEndScalarWeightedPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeEndFiniteWeightedFold432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1800000
theorem actualOldNativeFirstW1FreeEndsFullPrice432:
 ∃η C:ℝ,0<η ∧ 0≤C ∧
 ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
  ∀(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)
   (Read:Type)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ),
    0≤a→a≤η/(2*(L:ℝ)^3)→
  ∀(i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(c e:Fin 3),
  let P:=actualOldNativeFreeParticleEndBank432 1 L (by decide) hL hn X cut readF a
  let H:=actualOldNativeFreeHoleEndBank432 1 L (by decide) hL hn X cut readF a
  (Summable (fun d:LiftVector=>∑k:ActualOldNativeSpinSite432 n,‖P.coeff j k d c e‖*P.weight j k d) ∧
    (∑'d:LiftVector,∑k:ActualOldNativeSpinSite432 n,‖P.coeff j k d c e‖*P.weight j k d)≤C*(L:ℝ)^4/((L:ℝ)*Real.sqrt L)) ∧
  (Summable (fun d:LiftVector=>∑k:ActualOldNativeSpinSite432 m,‖P.coeff k i d c e‖*P.weight k i d) ∧
    (∑'d:LiftVector,∑k:ActualOldNativeSpinSite432 m,‖P.coeff k i d c e‖*P.weight k i d)≤C/((L:ℝ)*Real.sqrt L)) ∧
  (Summable (fun d:LiftVector=>∑k:ActualOldNativeSpinSite432 m,‖H.coeff i k d c e‖*H.weight i k d) ∧
    (∑'d:LiftVector,∑k:ActualOldNativeSpinSite432 m,‖H.coeff i k d c e‖*H.weight i k d)≤C/((L:ℝ)*Real.sqrt L)) ∧
  (Summable (fun d:LiftVector=>∑k:ActualOldNativeSpinSite432 n,‖H.coeff k j d c e‖*H.weight k j d) ∧
    (∑'d:LiftVector,∑k:ActualOldNativeSpinSite432 n,‖H.coeff k j d c e‖*H.weight k j d)≤C*(L:ℝ)^4/((L:ℝ)*Real.sqrt L)):=by
 classical
 obtain ⟨η,K,hη,hK,hF⟩:=actualOldNativeFirstW1FreeEndPointwise432
 let B:=K*Real.exp η*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4
 have hB:0≤B:=by unfold B;positivity
 refine ⟨η,4*B,hη,by positivity,?_⟩
 intro L hL hodd h3 n m _ _ hn Read X cut readF a ha haL i j c e
 let F:=fun d:LiftVector=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/((L:ℝ)*Real.sqrt L)
 let W:=fun d:LiftVector=>F d*Real.exp (a*(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+2))
 let P:=actualOldNativeFreeParticleEndBank432 1 L (by decide) hL hn X cut readF a
 let H:=actualOldNativeFreeHoleEndBank432 1 L (by decide) hL hn X cut readF a
 have hL1:1≤(L:ℝ):=by exact_mod_cast (show 1≤L by omega)
 have hF0(d:LiftVector):0≤F d:=by unfold F;positivity
 have hP0(d:LiftVector):0≤W d:=by unfold W;positivity
 obtain ⟨hS,hSum⟩:=actualOldNativeFirstFreeEndScalarWeightedPrice432 η K L a hη hK hL1 ha haL
 have hAP(d)(j:Fin 4)(r:ActualOldNativeCellSpin432 L):
   ‖actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 1 L (by decide) hL) d j r‖≤F d:=(hF L hL hodd h3 j r d).1
 have hAH(d)(j:Fin 4)(r:ActualOldNativeCellSpin432 L):
   ‖actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 1 L (by decide) hL) d r j‖≤F d:=(hF L hL hodd h3 j r d).2
 have hPR:=actualOldNativeFreeEndFiniteWeightedFold432
   (fun d k=>actualOldNativeFreeParticleHit432 L hL hn j k d)
   (fun d k=>‖P.coeff j k d c e‖*P.weight j k d) W (4*L^4) _
   (fun d k=>mul_nonneg (norm_nonneg _) (P.weight_nonneg j k d)) hP0
   (fun d k=>actualOldNativeFirstFreeParticleOnePrice432 L hL hn X cut readF a ha F hF0 hAP j k d c e)
   (actualOldNativeFirstFreeParticleTargetCard432 L hL hn j) hS hSum
 have hPC:=actualOldNativeFreeEndFiniteWeightedFold432
   (fun d k=>actualOldNativeFreeParticleHit432 L hL hn k i d)
   (fun d k=>‖P.coeff k i d c e‖*P.weight k i d) W 4 _
   (fun d k=>mul_nonneg (norm_nonneg _) (P.weight_nonneg k i d)) hP0
   (fun d k=>actualOldNativeFirstFreeParticleOnePrice432 L hL hn X cut readF a ha F hF0 hAP k i d c e)
   (actualOldNativeFirstFreeParticleSourceCard432 L hL hn i) hS hSum
 have hHR:=actualOldNativeFreeEndFiniteWeightedFold432
   (fun d k=>actualOldNativeFreeHoleHit432 L hL hn i k d)
   (fun d k=>‖H.coeff i k d c e‖*H.weight i k d) W 4 _
   (fun d k=>mul_nonneg (norm_nonneg _) (H.weight_nonneg i k d)) hP0
   (fun d k=>actualOldNativeFirstFreeHoleOnePrice432 L hL hn X cut readF a ha F hF0 hAH i k d c e)
   (actualOldNativeFirstFreeHoleTargetCard432 L hL hn i) hS hSum
 have hHC:=actualOldNativeFreeEndFiniteWeightedFold432
   (fun d k=>actualOldNativeFreeHoleHit432 L hL hn k j d)
   (fun d k=>‖H.coeff k j d c e‖*H.weight k j d) W (4*L^4) _
   (fun d k=>mul_nonneg (norm_nonneg _) (H.weight_nonneg k j d)) hP0
   (fun d k=>actualOldNativeFirstFreeHoleOnePrice432 L hL hn X cut readF a ha F hF0 hAH k j d c e)
   (actualOldNativeFirstFreeHoleSourceCard432 L hL hn j) hS hSum
 refine ⟨⟨hPR.1,hPR.2.trans_eq ?_⟩,⟨hPC.1,hPC.2.trans_eq ?_⟩,
   ⟨hHR.1,hHR.2.trans_eq ?_⟩,⟨hHC.1,hHC.2.trans_eq ?_⟩⟩ <;>
  push_cast <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1FreeEndsFullPrice432
