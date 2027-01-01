import ActualOldNativeRawPatchFaceBoxGeometry432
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
/-- Exact physical registered sum for one true original lifted patch, any nonnegative weight. -/
theorem actualOldRawPatchFaceBoxSum432(hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)
    (f:RegisteredFace M.val)(k:Fin 4)
    (hSite:Function.Injective (fun i:It=>endSigned (fineCenter step.L step.hL hNM (actualOldNativeCoarseBoundaryVertex432 f k)) (canonicalRoute (T.lift i))))
    (w:RegisteredFace N.val→ℝ)(hw:∀q,0≤w q):
    (∑q:ActualOldRawPatchFace432 T.lift,w (actualOldRawPatchPhysicalFace432 (hNM:=hNM) T (actualOldNativeCoarseBoundaryVertex432 f k) q))≤
      ∑q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f,w q:=by
  classical
  let y:=actualOldNativeCoarseBoundaryVertex432 f k
  let e:=actualOldRawPatchPhysicalFace432 (hNM:=hNM) T y
  have hsub:Finset.univ.image e⊆actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f:=by
    intro q hq
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hq
    exact actualOldRawPatchPhysicalFaceBox432 (hNM:=hNM) T p eP hLift hp K hLarge f k a
  have hsum:(∑f∈Finset.univ.image e,w f)=∑q:ActualOldRawPatchFace432 T.lift,w (e q):=by
    rw [Finset.sum_image]
    exact fun _ _ _ _ hh=>actualOldRawPatchPhysicalFaceInjective432 (hNM:=hNM) T y hSite hh
  have hle:(∑q∈Finset.univ.image e,w q)≤∑q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f,w q:=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _=>hw q)
  calc
    _=_:=hsum.symm
    _≤_:=hle
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawPatchFaceBoxSum432
