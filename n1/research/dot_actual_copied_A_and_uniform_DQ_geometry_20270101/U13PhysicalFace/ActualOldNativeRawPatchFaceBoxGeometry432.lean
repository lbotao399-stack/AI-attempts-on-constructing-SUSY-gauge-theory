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
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))

local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "RF" => ActualOldRawPatchFace432 T.lift
variable (p:ℕ)(eP:It≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)

def actualOldRawPatchPhysicalFace432(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(q:ActualOldRawPatchFace432 T.lift):RegisteredFace N.val:=
  (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift q.val.1)),actualOldSortedFacePlane432 q.val.2.1 q.val.2.2 q.property.1)

theorem actualOldRawPatchPhysicalFaceInjective432
    (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)
    (hSite:Function.Injective (fun i:It=>endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i)))):
    Function.Injective (actualOldRawPatchPhysicalFace432 (hNM:=hNM) T y):=by
  intro q q' h
  apply Subtype.ext
  apply Prod.ext
  · exact hSite (congrArg Prod.fst h)
  · apply Prod.ext
    · have he:=congrArg (fun f:RegisteredFace N.val=>orderedFaceAxis f.2 0) h
      change orderedFaceAxis (actualOldSortedFacePlane432 q.val.2.1 q.val.2.2 q.property.1) 0=
        orderedFaceAxis (actualOldSortedFacePlane432 q'.val.2.1 q'.val.2.2 q'.property.1) 0 at he
      rw [(actualOldSortedFacePlaneAxis432 _ _ q.property.1).1,(actualOldSortedFacePlaneAxis432 _ _ q'.property.1).1] at he
      exact he
    · have he:=congrArg (fun f:RegisteredFace N.val=>orderedFaceAxis f.2 1) h
      change orderedFaceAxis (actualOldSortedFacePlane432 q.val.2.1 q.val.2.2 q.property.1) 1=
        orderedFaceAxis (actualOldSortedFacePlane432 q'.val.2.1 q'.val.2.2 q'.property.1) 1 at he
      rw [(actualOldSortedFacePlaneAxis432 _ _ q.property.1).2,(actualOldSortedFacePlaneAxis432 _ _ q'.property.1).2] at he
      exact he

include hLift

theorem actualOldRawPatchPhysicalFaceBox432
    (hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)(f:RegisteredFace M.val)(k:Fin 4)(q:ActualOldRawPatchFace432 T.lift):
    actualOldRawPatchPhysicalFace432 (hNM:=hNM) T
      (actualOldNativeCoarseBoundaryVertex432 f k) q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f:=by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ _
  · let x:=eP q.val.1
    let a:=actualOldCoarseBoxPatchEmbed432 p step.L (actualOldCoarseBoxCornerBits432 f k) x
    have he:((actualOldRawPatchPhysicalFace432 (hNM:=hNM) T (actualOldNativeCoarseBoundaryVertex432 f k) q).1)=
      actualOldFramePatchSite432 (fineCenter step.L step.hL hNM f.1) (p+2*step.L) a:=by
      rw [actualOldCoarseBoxPatchSite432 p step.L hp step.hL hNM f k x]
      unfold actualOldFramePatchSite432
      rw [hLift]
      rfl
    change nativeSupDist (nativeCenteredParent (m:=M.val) step.L ((actualOldRawPatchPhysicalFace432 (hNM:=hNM) T (actualOldNativeCoarseBoundaryVertex432 f k) q).1)) _≤K+2
    rw [he]
    exact actualOldCoarseBoxParentRadius432 step.L (p+2*step.L) K step.hL hNM hLarge f.1 a


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawPatchPhysicalFaceInjective432
#print axioms Step17Source.Occupied.Marked.actualOldRawPatchPhysicalFaceBox432
