import Step05ActualNativeActualRegisteredMeshData432
import Step05ActualNativeActualCoarseOutgoingTensor432
import Step05ActualNativeTensorPolynomialScale432

/-! The exact original ordinary finite mesh instantiated with the
same actual registered protected geometry, cut and radius. This
does not introduce a numeric emitter or fitted coefficient. -/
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

theorem rawTopNativeActualRegisteredC3Residual432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3:RawTopDirectC3Bank432)(B:RawTopPhysicalPotential432 M.val):
    rawTopOriginalC3Residual432 step steps row
      (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC) old3 B=
    rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cutF old3 B-
      rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B:=by unfold rawTopOriginalC3Residual432; rfl

theorem rawTopNativeActualRegisteredC4Residual432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(B:RawTopPhysicalPotential432 M.val):
    rawTopOriginalC4Residual432 step steps row
      (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC) old3 new3 old4 B=
    rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cutF old3 old4 B-
      rawTopOrdinaryFineP4_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B-
        rawTopDirectC3Quartic432 M cutC 0 new3 B:=by unfold rawTopOriginalC4Residual432; rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualRegisteredC3Residual432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualRegisteredC4Residual432
