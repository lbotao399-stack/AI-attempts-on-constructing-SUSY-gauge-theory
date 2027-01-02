import Step05ActualNativeSignedLiftedPullback432
import Step05ActualNativeP2RowGramCauchy432
import Step05ActualNativeGaugeLiftedCell432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
variable {N:ℕ+}
local instance p2RowLiftN:NeZero N.val:=⟨N.ne_zero⟩
def rawTopNativeSignedLiftInverseSite432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(z:LiftVector):LiftVector:=
  let u:=rawTopNativeSignedLiftOrigin432 cut center
  fun i=>u i+(if h.2 i then z (h.1 i)-u (h.1 i) else -(z (h.1 i)-u (h.1 i)))
theorem rawTopNativeSignedLiftInverseSiteRead432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(z:LiftVector):
    (rawTopNativeSignedSiteEquiv432 (N:=N) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h).symm
      (rawTopNativePeriodizeLiftSite432 z)=
      rawTopNativePeriodizeLiftSite432 (rawTopNativeSignedLiftInverseSite432 cut center h z):=by
  let E:=rawTopNativeSignedSiteEquiv432 (N:=N) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
  apply E.injective
  rw [E.apply_symm_apply]
  change rawTopNativePeriodizeLiftSite432 z=rawTopOrdinarySignedNativeSite432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h (rawTopNativePeriodizeLiftSite432 (rawTopNativeSignedLiftInverseSite432 cut center h z))
  rw [rawTopNativeSignedLiftSitePeriodize432]
  congr 1
  funext j
  unfold rawTopNativeSignedLiftSite432 rawTopNativeSignedLiftInverseSite432 rawTopNativeSignedLiftOrigin432
  simp only [Equiv.apply_symm_apply]
  by_cases hb:h.2 (h.1.symm j)<;>simp [hb,rawTopNativeSignedLiftOrigin432]<;>ring

theorem rawTopNativeP2RowLiftedFine432(step:ActualOrdinaryHistoryStep)(n:ℕ)
    (cut center:LiftVector)(y:LiftVector)(h:RawTopOrdinarySignedChannel432)(r:MidResidue step.L)
    (a:HistTwo)(c:Fin 3)(b:Bool):
    rawTopNativeP2RowExpandSlot432 step n (fun j=>(cut j:ZMod (rawTopNativeExpandFine432 step n).val))
      (fun j=>(center j:ZMod (rawTopNativeExpandFine432 step n).val)) y (.inl (h,r,a,c,b))=
    .inl (h,((rawTopNativePeriodizeLiftSite432 (n:=(rawTopNativeExpandFine432 step n).val)
      (rawTopNativeSignedLiftInverseSite432 cut center h (rawTopNativeGaugeLiftedCellCoord432 step.L y r)),a,c),b)):=by
  let NF:=rawTopNativeExpandFine432 step n
  let MC:=rawTopNativeExpandCoarse432 n
  letI:NeZero NF.val:=⟨NF.ne_zero⟩
  letI:NeZero MC.val:=⟨MC.ne_zero⟩
  have he:=congrArg Prod.fst (rawTopNativeGaugeLiftedCell432 (N:=NF) (M:=MC) (step:=step) (hNM:=rfl) y r c)
  rw [rawTopNativeLiftedNativeCoord432] at he
  change Sum.inl (h,(( (rawTopNativeSignedSiteEquiv432 (N:=NF) (fun j=>(cut j:ZMod NF.val))
      (fun j=>(center j:ZMod NF.val)) h).symm
      ((rawTopNativeGaugeCellEquiv432 (N:=NF) (M:=MC) (step:=step) (hNM:=rfl)).symm
        ((fun j=>(y j:ZMod MC.val)),r,c)).1,a,c),b))=_
  rw [he]
  unfold rawTopNativeLiftedGaugeSlot432
  rw [rawTopNativeSignedLiftInverseSiteRead432]

theorem rawTopNativeP2RowLiftedNoise432(step:ActualOrdinaryHistoryStep)(n:ℕ)
    (cut center:LiftVector)(y:LiftVector)(j:Fin 4)(c:Fin 3):
    rawTopNativeP2RowExpandSlot432 step n (fun j=>(cut j:ZMod (rawTopNativeExpandFine432 step n).val))
      (fun j=>(center j:ZMod (rawTopNativeExpandFine432 step n).val)) y (.inr (j,c))=
    .inr ((rawTopNativePeriodizeLiftSite432 (n:=(rawTopNativeExpandCoarse432 n).val) y,j),c):=by
  let MC:=rawTopNativeExpandCoarse432 n
  letI:NeZero MC.val:=⟨MC.ne_zero⟩
  have hcoord:toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=MC.val) y)=(fun j=>(y j:ZMod MC.val)):=rawTopNativeLiftedNativeCoord432 y
  change Sum.inr (((actualOldNativeSiteEquiv432 MC).symm (fun j=>(y j:ZMod MC.val)),j),c)=_
  rw [←hcoord]
  exact congrArg (fun x:Site MC.val=>Sum.inr ((x,j),c)) ((actualOldNativeSiteEquiv432 MC).symm_apply_apply _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedLiftInverseSiteRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowLiftedFine432
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowLiftedNoise432
