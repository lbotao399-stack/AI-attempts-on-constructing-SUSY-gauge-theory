import Step05ActualNativeActualMeshRootedPolarization432
import Step05ActualNativeTranslatedAnchoredMass432

/-! Exact actual original anchored link-cover mesh read: the literal
"cut+1" registration is a common coarse translation of true lifted
relative stored link/color labels. The final anchor is precisely the
last numbered zero-displacement slot, with no independent fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ



local notation "H"=>RawTopOrdinarySignedChannel432
local notation "R"=>H×Site N.val
local notation "W"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq W:=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))



local notation "Z"=>Link M.val×Fin 3
local instance :DecidableEq Z:=Classical.decEq _


local notation "Mesh"=>RawTopOriginalOrdinaryMesh432 (Patch:=I) (Order:=FrameOrder)
  (TagA:=TagA) (TagB:=TagB) (Box:=Fin 4→Fin step.L)
  (Edge:=ActualOldRawPatchEdge432 T.lift) (Face:=ActualOldRawPatchFace432 T.lift) step


open XuGap.ActualGeneratedSeedGeometry851
local instance actualMeshRelativeMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeMeshReadSlotTranslation432(cutC:RawTopOrdinaryCoordinate432 M)
    (z:LiftVector)(i:Fin 4)(c:Fin 3):
    rawTopNativeMeshReadSlot432 (M:=M) cutC z i c=
      rawTopNativeTranslateCoarseSlot432 (n:=M.val) (fun j=>-cutC j-1)
        (rawTopNativePeriodizeLiftJet432 (n:=M.val) ((z,i),c)):=by
  unfold rawTopNativeMeshReadSlot432 rawTopNativeTranslateCoarseSlot432 rawTopNativePeriodizeLiftJet432 rawTopNativePeriodizeLiftSite432
  simp only [Equiv.coe_fn_mk,actualA0OriginalNativeCoordSite432]
  congr 2
  apply congrArg actualA0OriginalNativeSiteOfCoord432
  funext j
  ring

theorem rawTopNativeActualMeshAnchoredPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    {k:ℕ}{Rt:Type}[Fintype Rt](F:Rt→(Fin (k+1)→Z)→ℝ)(P:RawTopPhysicalPotential432 M.val→ℝ)
    (hP:∀B,P B=rawTopNativeTensorPolynomial432 F (fun q:Z=>B q.1 q.2))
    (z:Fin k→LiftVector)(i:Fin (k+1)→Fin 4)(c:Fin (k+1)→Fin 3):
    let D:=rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC
    let q:=fun j:Fin k=>rawTopNativePeriodizeLiftJet432 (n:=M.val) ((z j,i j.castSucc),c j.castSucc)
    let q0:=rawTopNativePeriodizeLiftJet432 (n:=M.val) ((0,i (Fin.last k)),c (Fin.last k))
    rawTopOriginalPolarized432 P (fun j=>rawTopOriginalMeshUnit432 step D
      (if hj:j.val<k then z ⟨j.val,hj⟩ else 0) (i j) (c j))=
      rawTopNativeTranslatedAnchoredCoefficient432 (fun j=>-cutC j-1) q0 F q:=by
  intro D q q0
  let z':Fin (k+1)→LiftVector:=fun j=>if hj:j.val<k then z ⟨j.val,hj⟩ else 0
  rw [rawTopNativeActualMeshPolarizedRootTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    rad a b hδQ cutF cutC F P hP z' i c]
  unfold rawTopNativeTranslatedAnchoredCoefficient432 rawTopNativeSymRootedCoefficient432
  have h:(fun j:Fin (k+1)=>rawTopNativeMeshReadSlot432 (M:=M) cutC (z' j) (i j) (c j))=
      Fin.snoc (fun j=>rawTopNativeTranslateCoarseSlot432 (fun j=>-cutC j-1) (q j))
        (rawTopNativeTranslateCoarseSlot432 (fun j=>-cutC j-1) q0):=by
    funext j
    refine Fin.lastCases ?_ (fun t=>?_) j
    · rw [Fin.snoc_last]
      have hz:z' (Fin.last k)=0:=by simp [z']
      rw [hz]
      exact rawTopNativeMeshReadSlotTranslation432 cutC 0 _ _
    · rw [Fin.snoc_castSucc]
      have hz:z' t.castSucc=z t:=by simp [z']
      rw [hz]
      exact rawTopNativeMeshReadSlotTranslation432 cutC _ _ _
  rw [h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMeshReadSlotTranslation432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualMeshAnchoredPolynomial432
