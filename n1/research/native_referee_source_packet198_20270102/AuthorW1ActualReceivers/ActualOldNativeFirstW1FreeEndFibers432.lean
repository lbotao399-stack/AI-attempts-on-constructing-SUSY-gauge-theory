import ActualOldNativeFirstPhysicalSharpCoeffMeasurable432
import ActualOldNativeScheduledPairBorel432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
def actualOldNativeFreeParticleHit432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinSite432 m)(j:ActualOldNativeSpinSite432 n)(d:LiftVector):Prop:=
 endSigned (fineCenter L hL hn i.1) (canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true))=j.1
def actualOldNativeFreeHoleHit432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(d:LiftVector):Prop:=
 endSigned i.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false))=fineCenter L hL hn j.1
theorem actualOldNativeFirstFreeParticleTargetInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinSite432 m)(d:LiftVector):
 Set.InjOn (actualOldNativeFineCellIndex432 L hL)
  {j:ActualOldNativeSpinSite432 n|actualOldNativeFreeParticleHit432 L hL hn i j d}:=by
 intro x hx y hy hc
 have he:actualOldNativeFreeEndLift432 L hL x d true=actualOldNativeFreeEndLift432 L hL y d true:=by
   unfold actualOldNativeFreeEndLift432
   rw [hc]
 have hx':endSigned (fineCenter L hL hn i.1) (canonicalRoute (actualOldNativeFreeEndLift432 L hL x d true))=x.1:=hx
 have hy':endSigned (fineCenter L hL hn i.1) (canonicalRoute (actualOldNativeFreeEndLift432 L hL y d true))=y.1:=hy
 rw [he] at hx'
 exact Prod.ext (hx'.symm.trans hy') (congrArg (fun t:ActualOldNativeCellSpin432 L=>t.2) hc)
theorem actualOldNativeFirstFreeParticleSourceInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (j:ActualOldNativeSpinSite432 n)(d:LiftVector):
 Set.InjOn (fun i:ActualOldNativeSpinSite432 m=>i.2)
  {i:ActualOldNativeSpinSite432 m|actualOldNativeFreeParticleHit432 L hL hn i j d}:=by
 intro x hx y hy hc
 have hx':endSigned (fineCenter L hL hn x.1) (canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true))=j.1:=hx
 have hy':endSigned (fineCenter L hL hn y.1) (canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true))=j.1:=hy
 have hs:fineCenter L hL hn x.1=fineCenter L hL hn y.1:=by
   apply siteCoordInjective
   intro μ
   have hh:=congrArg (fun q:Site n=>actualOldNativeCoord432 q μ) (hx'.trans hy'.symm)
   rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432] at hh
   exact add_right_cancel hh
 have hs':x.1=y.1:=by
   have hh:=congrArg (physicalParent (m:=m) L) hs
   simpa [fineCenterParent] using hh
 exact Prod.ext hs' hc
theorem actualOldNativeFirstFreeHoleTargetInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinSite432 n)(d:LiftVector):
 Set.InjOn (fun j:ActualOldNativeSpinSite432 m=>j.2)
  {j:ActualOldNativeSpinSite432 m|actualOldNativeFreeHoleHit432 L hL hn i j d}:=by
 intro x hx y hy hc
 have hx':endSigned i.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false))=fineCenter L hL hn x.1:=hx
 have hy':endSigned i.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false))=fineCenter L hL hn y.1:=hy
 have hs:fineCenter L hL hn x.1=fineCenter L hL hn y.1:=hx'.symm.trans hy'
 have hs':x.1=y.1:=by
   have hh:=congrArg (physicalParent (m:=m) L) hs
   simpa [fineCenterParent] using hh
 exact Prod.ext hs' hc
theorem actualOldNativeFirstFreeHoleSourceInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (j:ActualOldNativeSpinSite432 m)(d:LiftVector):
 Set.InjOn (actualOldNativeFineCellIndex432 L hL)
  {i:ActualOldNativeSpinSite432 n|actualOldNativeFreeHoleHit432 L hL hn i j d}:=by
 intro x hx y hy hc
 have he:actualOldNativeFreeEndLift432 L hL x d false=actualOldNativeFreeEndLift432 L hL y d false:=by
   unfold actualOldNativeFreeEndLift432
   rw [hc]
 have hx':endSigned x.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL x d false))=fineCenter L hL hn j.1:=hx
 have hy':endSigned y.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL y d false))=fineCenter L hL hn j.1:=hy
 rw [he] at hx'
 have hs:x.1=y.1:=by
   apply siteCoordInjective
   intro μ
   have hh:=congrArg (fun q:Site n=>actualOldNativeCoord432 q μ) (hx'.trans hy'.symm)
   rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432] at hh
   exact add_right_cancel hh
 exact Prod.ext hs (congrArg (fun t:ActualOldNativeCellSpin432 L=>t.2) hc)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeParticleTargetInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeParticleSourceInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeHoleTargetInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeHoleSourceInjective432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeFirstFreeParticleTargetCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinSite432 m)(d:LiftVector):
 ((Finset.univ:Finset (ActualOldNativeSpinSite432 n)).filter
  (fun j=>actualOldNativeFreeParticleHit432 L hL hn i j d)).card≤4*L^4:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinSite432 n)).filter
  (fun j=>actualOldNativeFreeParticleHit432 L hL hn i j d))
 have hi:Set.InjOn (fun j:ActualOldNativeSpinSite432 n=>actualOldNativeFineCellIndex432 L hL j)
   (S:Set (ActualOldNativeSpinSite432 n)):=by
   intro x hx y hy h
   exact actualOldNativeFirstFreeParticleTargetInjective432 L hL hn i d
     (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
   (by simp [ActualOldNativeCellSpin432,HistAlias,Fintype.card_prod,mul_comm])
theorem actualOldNativeFirstFreeParticleSourceCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (j:ActualOldNativeSpinSite432 n)(d:LiftVector):
 ((Finset.univ:Finset (ActualOldNativeSpinSite432 m)).filter
  (fun i=>actualOldNativeFreeParticleHit432 L hL hn i j d)).card≤4:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinSite432 m)).filter
  (fun i=>actualOldNativeFreeParticleHit432 L hL hn i j d))
 have hi:Set.InjOn (fun i:ActualOldNativeSpinSite432 m=>i.2) (S:Set (ActualOldNativeSpinSite432 m)):=by
   intro x hx y hy h
   exact actualOldNativeFirstFreeParticleSourceInjective432 L hL hn j d
     (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans (by simp)
theorem actualOldNativeFirstFreeHoleTargetCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinSite432 n)(d:LiftVector):
 ((Finset.univ:Finset (ActualOldNativeSpinSite432 m)).filter
  (fun j=>actualOldNativeFreeHoleHit432 L hL hn i j d)).card≤4:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinSite432 m)).filter
  (fun j=>actualOldNativeFreeHoleHit432 L hL hn i j d))
 have hi:Set.InjOn (fun j:ActualOldNativeSpinSite432 m=>j.2) (S:Set (ActualOldNativeSpinSite432 m)):=by
   intro x hx y hy h
   exact actualOldNativeFirstFreeHoleTargetInjective432 L hL hn i d
     (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans (by simp)
theorem actualOldNativeFirstFreeHoleSourceCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (j:ActualOldNativeSpinSite432 m)(d:LiftVector):
 ((Finset.univ:Finset (ActualOldNativeSpinSite432 n)).filter
  (fun i=>actualOldNativeFreeHoleHit432 L hL hn i j d)).card≤4*L^4:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinSite432 n)).filter
  (fun i=>actualOldNativeFreeHoleHit432 L hL hn i j d))
 have hi:Set.InjOn (fun i:ActualOldNativeSpinSite432 n=>actualOldNativeFineCellIndex432 L hL i)
   (S:Set (ActualOldNativeSpinSite432 n)):=by
   intro x hx y hy h
   exact actualOldNativeFirstFreeHoleSourceInjective432 L hL hn j d
     (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
   (by simp [ActualOldNativeCellSpin432,HistAlias,Fintype.card_prod,mul_comm])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeParticleTargetCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeParticleSourceCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeHoleTargetCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFreeHoleSourceCard432
