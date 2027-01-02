import Step05ActualNativeSignedAverageRootCore432
import Step05ActualNativeLiftedBasisNoAlias432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N:ℕ+}
local instance signedLiftN:NeZero N.val:=⟨N.ne_zero⟩
def rawTopNativeSignedLiftOrigin432(cut center:LiftVector):LiftVector:=fun j=>center j-cut j-1
def rawTopNativeSignedLiftSite432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector):LiftVector:=
  let u:=rawTopNativeSignedLiftOrigin432 cut center
  fun j=>let i:=h.1.symm j
    u j+(if h.2 i then x i-u i else -(x i-u i))
def rawTopNativeSignedLiftInverseSlot432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(q:RawTopNativeLiftedJetSlot432):
    RawTopNativeLiftedJetSlot432:=
  let u:=rawTopNativeSignedLiftOrigin432 cut center
  let i:=h.1.symm q.1.2
  let z:=fun j=>q.1.1 j+(if h.2 i then 0 else if q.1.2=j then 1 else 0)
  ((fun a=>u a+(if h.2 a then z (h.1 a)-u (h.1 a) else -(z (h.1 a)-u (h.1 a))),i),q.2)

theorem rawTopNativeSignedLiftSitePeriodize432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector):
    rawTopOrdinarySignedNativeSite432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
      (rawTopNativePeriodizeLiftSite432 x)=
    rawTopNativePeriodizeLiftSite432 (rawTopNativeSignedLiftSite432 cut center h x):=by
  apply (actualOldNativeSiteEquiv432 N).injective
  funext j
  change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
  unfold rawTopOrdinarySignedNativeSite432
  rw [rawTopNativeRawOfCoordInv432]
  simp only [rawTopOrdinaryCutCoord432,rawTopNativeRawCoordEq432]
  have hc(z:LiftVector)(i:Fin 4):actualOldNativeCoord432 (rawTopNativePeriodizeLiftSite432 (n:=N.val) z) i=(z i:ZMod N.val):=
    congrFun (rawTopNativeLiftedNativeCoord432 (n:=N.val) z) i
  rw [hc,hc]
  unfold rawTopNativeSignedLiftSite432 rawTopNativeSignedLiftOrigin432
  dsimp only
  by_cases hb:h.2 (h.1.symm j)<;>simp [hb,Int.cast_sub,Int.cast_add] <;> ring

theorem rawTopNativeSignedLiftInverseSlotRead432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)
    (q:RawTopNativeLiftedJetSlot432):
    rawTopNativeSignedStoredSlot432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
      (rawTopNativePeriodizeLiftJet432 (rawTopNativeSignedLiftInverseSlot432 cut center h q))=
      rawTopNativePeriodizeLiftJet432 q:=by
  classical
  let i:=h.1.symm q.1.2
  let z:=fun j=>q.1.1 j+(if h.2 i then 0 else if q.1.2=j then 1 else 0)
  let v:=rawTopNativeSignedLiftInverseSlot432 cut center h q
  have hi:v.1.2=i:=rfl
  have hc:v.2=q.2:=rfl
  have hs:rawTopNativeSignedLiftSite432 cut center h v.1.1=z:=by
    funext j
    unfold rawTopNativeSignedLiftSite432 rawTopNativeSignedLiftOrigin432 v rawTopNativeSignedLiftInverseSlot432 z i
    simp only [Equiv.apply_symm_apply]
    by_cases hb:h.2 (h.1.symm j)<;> simp [hb,rawTopNativeSignedLiftOrigin432] <;> ring
  have hij:h.1 i=q.1.2:=h.1.apply_symm_apply _
  have hsite:rawTopOrdinarySignedNativeSite432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
    (rawTopNativePeriodizeLiftSite432 v.1.1)=rawTopNativePeriodizeLiftSite432 z:=by
    rw [rawTopNativeSignedLiftSitePeriodize432,hs]
  unfold rawTopNativeSignedStoredSlot432 rawTopNativePeriodizeLiftJet432
  change (if h.2 v.1.2 then ((rawTopOrdinarySignedNativeSite432 N _ _ h (rawTopNativePeriodizeLiftSite432 v.1.1),h.1 v.1.2),v.2)
    else ((retreat (rawTopOrdinarySignedNativeSite432 N _ _ h (rawTopNativePeriodizeLiftSite432 v.1.1)) (h.1 v.1.2),h.1 v.1.2),v.2))=_
  rw [hi,hij,hc,hsite]
  by_cases hb:h.2 i
  · have hz:z=q.1.1:=by funext j;simp [z,hb]
    simp [hb,hz]
  · simp [hb]
    apply (actualOldNativeSiteEquiv432 N).injective
    funext j
    change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
    rw [actualOldNativeCoordRetreat432]
    have hc(z:LiftVector):actualOldNativeCoord432 (rawTopNativePeriodizeLiftSite432 (n:=N.val) z) j=(z j:ZMod N.val):=
      congrFun (rawTopNativeLiftedNativeCoord432 (n:=N.val) z) j
    rw [hc,hc]
    by_cases hj:q.1.2=j
    · subst j; simp [z,hb,Int.cast_add]
    · have hj':j≠q.1.2:=Ne.symm hj
      simp [z,hb,hj,hj',Int.cast_add]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedLiftSitePeriodize432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedLiftInverseSlotRead432
