import ActualOldNativeScheduledPairBorel432
import ActualOldNativeSmoothColumnPaths432
import ActualOldNativeFirstW1CorrectorFullRow432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
def actualOldNativeSmoothColumnHit432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L):Prop:=
 endSigned x.1 (actualOldNativeSmoothPathRoute432 L p)=fineCenter L hL hn y.1 ∧ x.2=y.2
def actualOldNativeSmoothFirstThree432(L:ℕ)(p:ActualOldNativeSmoothPathChoice432 L):
 (Fin 3→Fin 4→Fin L)×FrameOrder:=
 (fun j=>p.1 j.castSucc,p.2)
theorem actualOldNativeSmoothHitResidue432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L)
 (h:actualOldNativeSmoothColumnHit432 L hL hn x y p)(μ:Fin 4):
  ((coord x.1 μ).val:ZMod L)+(actualOldNativeSmoothTotalOffset432 L p.1 μ:ZMod L)=0:=by
 have hd:L∣n:=⟨m,hn⟩
 have hc:=congrArg (fun q:Site n=>actualOldNativeCoord432 q μ) h.1
 rw [actualOldNativeCoordEndSigned432] at hc
 unfold actualOldNativeSmoothPathRoute432 at hc
 rw [actualOrderedLiftNet] at hc
 unfold actualOldNativeCoord432 at hc
 rw [fineCenterCoord] at hc
 have hh:=congrArg (ZMod.castHom hd (ZMod L)) hc
 change ZMod.castHom hd (ZMod L) (((coord x.1 μ).val:ZMod n)+(actualOldNativeSmoothTotalOffset432 L p.1 μ:ZMod n))=
   ZMod.castHom hd (ZMod L) ((L*(coord y.1 μ).val:ℕ):ZMod n) at hh
 simpa only [map_add,map_mul,map_natCast,map_intCast,Nat.cast_mul,ZMod.natCast_self,zero_mul] using hh
theorem actualOldNativeSmoothLastDrawUnique432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (x:ActualOldNativeSpinSite432 n)(y z:ActualOldNativeSpinSite432 m)
 (p q:ActualOldNativeSmoothPathChoice432 L)
 (hp:actualOldNativeSmoothColumnHit432 L hL hn x y p)
 (hq:actualOldNativeSmoothColumnHit432 L hL hn x z q)
 (hf:actualOldNativeSmoothFirstThree432 L p=actualOldNativeSmoothFirstThree432 L q):p=q:=by
 have hs: p.2=q.2:=congrArg (fun a:(Fin 3→Fin 4→Fin L)×FrameOrder=>a.2) hf
 have hD:∀a:Fin 3,∀μ:Fin 4,p.1 a.castSucc μ=q.1 a.castSucc μ:=by
   intro a μ
   exact congrFun (congrFun (congrArg (fun a:(Fin 3→Fin 4→Fin L)×FrameOrder=>a.1) hf) a) μ
 apply Prod.ext _ hs
 funext a μ
 fin_cases a
 · exact hD 0 μ
 · exact hD 1 μ
 · exact hD 2 μ
 · have h1:=actualOldNativeSmoothHitResidue432 L hL hn x y p hp μ
   have h2:=actualOldNativeSmoothHitResidue432 L hL hn x z q hq μ
   have he:(actualOldNativeSmoothTotalOffset432 L p.1 μ:ZMod L)=
       (actualOldNativeSmoothTotalOffset432 L q.1 μ:ZMod L):=add_left_cancel (h1.trans h2.symm)
   have h0:p.1 0 μ=q.1 0 μ:=hD 0 μ
   have h1':p.1 1 μ=q.1 1 μ:=hD 1 μ
   have h2':p.1 2 μ=q.1 2 μ:=hD 2 μ
   unfold actualOldNativeSmoothTotalOffset432 at he
   simp only [Fin.sum_univ_four,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,h0,h1',h2'] at he
   have hlast:((p.1 3 μ).val:ZMod L)=((q.1 3 μ).val:ZMod L):=by
      linear_combination he
   letI:NeZero L:=⟨hL.ne'⟩
   apply Fin.ext
   have hv:=congrArg ZMod.val hlast
   simpa [ZMod.val_natCast_of_lt (p.1 3 μ).isLt,ZMod.val_natCast_of_lt (q.1 3 μ).isLt] using hv
theorem actualOldNativeSmoothFineHitInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (x:ActualOldNativeSpinSite432 n):
 Set.InjOn (fun q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L=>actualOldNativeSmoothFirstThree432 L q.2)
  {q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L|
   actualOldNativeSmoothColumnHit432 L hL hn x q.1 q.2}:=by
 intro p hp q hq hh
 have hP:actualOldNativeSmoothColumnHit432 L hL hn x p.1 p.2:=hp
 have hQ:actualOldNativeSmoothColumnHit432 L hL hn x q.1 q.2:=hq
 have hpath:=actualOldNativeSmoothLastDrawUnique432 L hL hn x p.1 q.1 p.2 q.2 hP hQ hh
 have hs:fineCenter L hL hn p.1.1=fineCenter L hL hn q.1.1:=by
   have he:=hP.1
   rw [hpath] at he
   exact he.symm.trans hQ.1
 have hy:p.1.1=q.1.1:=by
   have h:=congrArg (physicalParent (m:=m) L) hs
   simpa [fineCenterParent] using h
 exact Prod.ext (Prod.ext hy (hP.2.symm.trans hQ.2)) hpath
theorem actualOldNativeSmoothCoarseHitInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (y:ActualOldNativeSpinSite432 m):
 Set.InjOn (fun q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L=>q.2)
  {q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L|
   actualOldNativeSmoothColumnHit432 L hL hn q.1 y q.2}:=by
 intro p hp q hq hh
 have hP:actualOldNativeSmoothColumnHit432 L hL hn p.1 y p.2:=hp
 have hQ:actualOldNativeSmoothColumnHit432 L hL hn q.1 y q.2:=hq
 have hs:p.1.1=q.1.1:=by
   apply siteCoordInjective
   intro μ
   have h:=hP.1
   change p.2=q.2 at hh
   rw [hh] at h
   have hc:=congrArg (fun z:Site n=>actualOldNativeCoord432 z μ) (h.trans hQ.1.symm)
   rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432] at hc
   exact add_right_cancel hc
 exact Prod.ext (Prod.ext hs (hP.2.trans hQ.2.symm)) hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothLastDrawUnique432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothFineHitInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothCoarseHitInjective432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeSmoothFineHitCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (x:ActualOldNativeSpinSite432 n):
 ((Finset.univ:Finset (ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L)).filter
    (fun q=>actualOldNativeSmoothColumnHit432 L hL hn x q.1 q.2)).card≤L^12*24:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L)).filter
    (fun q=>actualOldNativeSmoothColumnHit432 L hL hn x q.1 q.2))
 have hi:Set.InjOn (fun q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L=>actualOldNativeSmoothFirstThree432 L q.2)
    (S:Set (ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L)):=by
   intro p hp q hq h
   exact actualOldNativeSmoothFineHitInjective432 L hL hn x
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
   (by simp [FrameOrder,Fintype.card_perm,Fintype.card_prod,←pow_mul];norm_num)
theorem actualOldNativeSmoothCoarseHitCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (y:ActualOldNativeSpinSite432 m):
 ((Finset.univ:Finset (ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L)).filter
    (fun q=>actualOldNativeSmoothColumnHit432 L hL hn q.1 y q.2)).card≤L^16*24:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L)).filter
    (fun q=>actualOldNativeSmoothColumnHit432 L hL hn q.1 y q.2))
 have hi:Set.InjOn (fun q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L=>q.2)
    (S:Set (ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L)):=by
   intro p hp q hq h
   exact actualOldNativeSmoothCoarseHitInjective432 L hL hn y
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
   (by simp [ActualOldNativeSmoothPathChoice432,ActualOldNativeSmoothOffsetChoice432,FrameOrder,Fintype.card_perm,Fintype.card_prod,←pow_mul];norm_num)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothFineHitCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothCoarseHitCard432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeSmoothTotalOffsetBound432(L:ℕ)(p:ActualOldNativeSmoothPathChoice432 L)(μ:Fin 4):
 (actualOldNativeSmoothTotalOffset432 L p.1 μ).natAbs≤4*L:=by
 have h0:=(p.1 0 μ).isLt
 have h1:=(p.1 1 μ).isLt
 have h2:=(p.1 2 μ).isLt
 have h3:=(p.1 3 μ).isLt
 unfold actualOldNativeSmoothTotalOffset432
 simp only [Fin.sum_univ_four]
 omega
theorem actualOldNativeSmoothRouteLength432(L:ℕ)(p:ActualOldNativeSmoothPathChoice432 L):
 (actualOldNativeSmoothPathRoute432 L p).length≤16*L:=by
 unfold actualOldNativeSmoothPathRoute432 actualOrderedLiftRoute
 simp only [List.length_append,axisRoute,List.length_replicate]
 have h0:=actualOldNativeSmoothTotalOffsetBound432 L p (p.2 0)
 have h1:=actualOldNativeSmoothTotalOffsetBound432 L p (p.2 1)
 have h2:=actualOldNativeSmoothTotalOffsetBound432 L p (p.2 2)
 have h3:=actualOldNativeSmoothTotalOffsetBound432 L p (p.2 3)
 omega
theorem actualOldNativeSmoothColumnScalarNorm432(L:ℕ):
 ‖actualOldNativeSmoothColumnScalar432 L‖=((L:ℝ)*Real.sqrt L)/((L:ℝ)^16*24):=by
 unfold actualOldNativeSmoothColumnScalar432
 rw [norm_div,norm_mul,norm_pow,Complex.norm_real]
 simp [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
theorem actualOldNativeSmoothColumnOnePrice432{Read:Type}(L:ℕ)(hL:0<L)(hn:n=L*m)
 (U:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
 (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L)(c e:Fin 3):
 let S:=actualOldNativeSmoothColorColumn432 L hL hn U cut readF a
 ‖S.coeff x y p c e‖*S.weight x y p≤
 if actualOldNativeSmoothColumnHit432 L hL hn x y p then
   ((L:ℝ)*Real.sqrt L)/((L:ℝ)^16*24)*Real.exp (a*(16*L)) else 0:=by
 classical
 let route:=actualOldNativeSmoothPathRoute432 L p
 have hl:route.length≤16*L:=actualOldNativeSmoothRouteLength432 L p
 have hl':(route.length:ℝ)≤16*(L:ℝ):=by exact_mod_cast hl
 dsimp only [actualOldNativeSmoothColorColumn432,actualOldNativeSmoothColumnHit432]
 by_cases h:endSigned x.1 route=fineCenter L hL hn y.1 ∧ x.2=y.2
 · rw [if_pos h,if_pos h]
   change ‖(actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut
     (actualRouteReads x.1 route))*actualOldNativeAdjointBlock432 (signedTransport U x.1 route) c e‖*
     Real.exp (a*route.length)≤_
   rw [norm_mul,norm_mul,actualOldNativeSmoothColumnScalarNorm432,actualOldNativeCorrectorAPNorm432,mul_one]
   apply mul_le_mul
   · exact mul_le_of_le_one_right (by positivity) (actualOldNativeCorrectorAdjointEntry432 _ c e)
   · apply Real.exp_le_exp.mpr
     exact mul_le_mul_of_nonneg_left hl' ha
   · positivity
   · positivity
 · rw [if_neg h,if_neg h]
   simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothColumnOnePrice432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeSmoothColumnFullPrice432{Read:Type}(L:ℕ)(hL:0<L)(hn:n=L*m)
 (U:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
 (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)(c e:Fin 3):
 let S:=actualOldNativeSmoothColorColumn432 L hL hn U cut readF a
 (∑j:ActualOldNativeSpinSite432 m,∑p:ActualOldNativeSmoothPathChoice432 L,‖S.coeff x j p c e‖*S.weight x j p)≤
   Real.exp (a*(16*L))*Real.sqrt L/(L:ℝ)^3 ∧
 (∑i:ActualOldNativeSpinSite432 n,∑p:ActualOldNativeSmoothPathChoice432 L,‖S.coeff i y p c e‖*S.weight i y p)≤
   Real.exp (a*(16*L))*(L:ℝ)*Real.sqrt L:=by
 classical
 let S:=actualOldNativeSmoothColorColumn432 L hL hn U cut readF a
 let P:=((L:ℝ)*Real.sqrt L)/((L:ℝ)^16*24)*Real.exp (a*(16*L))
 have hP:0≤P:=by unfold P;positivity
 have hLr:0<(L:ℝ):=by exact_mod_cast hL
 constructor
 · calc
    _=∑q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L,
      ‖S.coeff x q.1 q.2 c e‖*S.weight x q.1 q.2:=by exact (Fintype.sum_prod_type (fun q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L=>‖S.coeff x q.1 q.2 c e‖*S.weight x q.1 q.2)).symm
    _≤∑q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L,
      if actualOldNativeSmoothColumnHit432 L hL hn x q.1 q.2 then P else 0:=
      Finset.sum_le_sum (fun q _=>actualOldNativeSmoothColumnOnePrice432 L hL hn U cut readF a ha x q.1 q.2 c e)
    _=(((Finset.univ:Finset (ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 L)).filter
       (fun q=>actualOldNativeSmoothColumnHit432 L hL hn x q.1 q.2)).card:ℝ)*P:=by
       rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _≤((L:ℝ)^12*24)*P:=mul_le_mul_of_nonneg_right
       (by exact_mod_cast actualOldNativeSmoothFineHitCard432 L hL hn x) hP
    _=_:=by dsimp [P];field_simp [hLr.ne'] <;> ring
 · calc
    _=∑q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L,
      ‖S.coeff q.1 y q.2 c e‖*S.weight q.1 y q.2:=by exact (Fintype.sum_prod_type (fun q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L=>‖S.coeff q.1 y q.2 c e‖*S.weight q.1 y q.2)).symm
    _≤∑q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L,
      if actualOldNativeSmoothColumnHit432 L hL hn q.1 y q.2 then P else 0:=
      Finset.sum_le_sum (fun q _=>actualOldNativeSmoothColumnOnePrice432 L hL hn U cut readF a ha q.1 y q.2 c e)
    _=(((Finset.univ:Finset (ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 L)).filter
       (fun q=>actualOldNativeSmoothColumnHit432 L hL hn q.1 y q.2)).card:ℝ)*P:=by
       rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _≤((L:ℝ)^16*24)*P:=mul_le_mul_of_nonneg_right
       (by exact_mod_cast actualOldNativeSmoothCoarseHitCard432 L hL hn y) hP
    _=_:=by dsimp [P];field_simp [hLr.ne'] <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothColumnFullPrice432
