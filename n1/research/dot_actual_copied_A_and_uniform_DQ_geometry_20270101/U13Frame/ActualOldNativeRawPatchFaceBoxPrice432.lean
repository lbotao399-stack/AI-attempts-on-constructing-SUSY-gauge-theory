import ActualOldNativeRawPatchFaceBoxSum432
import ActualOldNativeRawPatchFaceBoxGeometry432
import OriginalActualPhysicalRowInputCore851
import ActualOldNativeCoarseBoxSortedFaceIndex432
import ActualOldNativeRawSharedInternalEdgeEquiv432

/-! Literal RawGeo original fallback eligibility FACE sum
is a subset of the exact positive physical enlarged coarse
Box, through its true lifted four vertices. No numerical
weak branch or fake extra incident face. Source-only. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))

variable (p:ℕ)(eP:It≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)

include hLift
theorem actualOldRawPatchFaceBoxPrice432
    (X:XuGap.ActualPhysicalRowPriceBinding851.Input (n:=N.val) (m:=M.val) (F:=(RegisteredFace N.val)) (B:=RegisteredBond M.val) (C:=(RegisteredFace M.val)) (K:=RegisteredComplement M.val))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)(f:(RegisteredFace M.val))(k:Fin 4)
    (hSite:Function.Injective (fun i:It=>endSigned (fineCenter step.L step.hL hNM (actualOldNativeCoarseBoundaryVertex432 f k)) (canonicalRoute (T.lift i)))):
    let y:=actualOldNativeCoarseBoundaryVertex432 f k
    (∑q:ActualOldRawPatchFace432 T.lift,chord (plaquetteGroup X.U (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift q.val.1))) q.val.2.1 q.val.2.2))≤
      ∑q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f,chord (X.fineGroup q):=by
  classical
  dsimp only
  let y:=actualOldNativeCoarseBoundaryVertex432 f k
  let e:=actualOldRawPatchPhysicalFace432 (hNM:=hNM) T y
  have hread:∀q:ActualOldRawPatchFace432 T.lift,chord (plaquetteGroup X.U (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift q.val.1))) q.val.2.1 q.val.2.2)=
      chord (X.fineGroup (e q)):=by
    intro q
    unfold Input.fineGroup
    rw [(hFine (e q)).1,(hFine (e q)).2.1,(hFine (e q)).2.2]
    have hi:=actualOldSortedFacePlaneAxis432 q.val.2.1 q.val.2.2 q.property.1
    change chord (plaquetteGroup X.U (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift q.val.1))) q.val.2.1 q.val.2.2)=
      chord (plaquetteGroup X.U (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift q.val.1))) (orderedFaceAxis (actualOldSortedFacePlane432 q.val.2.1 q.val.2.2 q.property.1) 0)
        (orderedFaceAxis (actualOldSortedFacePlane432 q.val.2.1 q.val.2.2 q.property.1) 1))
    rw [hi.1,hi.2]
  have heq:(∑q:ActualOldRawPatchFace432 T.lift,chord (plaquetteGroup X.U (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift q.val.1))) q.val.2.1 q.val.2.2))=∑q,chord (X.fineGroup (e q)):=Finset.sum_congr rfl (fun q _=>hread q)
  rw [heq]
  exact actualOldRawPatchFaceBoxSum432 (hNM:=hNM) T p eP hLift hp K hLarge f k hSite
    (fun q=>chord (X.fineGroup q)) (fun q=>Real.sqrt_nonneg _)

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldRawPatchFaceBoxPrice432
