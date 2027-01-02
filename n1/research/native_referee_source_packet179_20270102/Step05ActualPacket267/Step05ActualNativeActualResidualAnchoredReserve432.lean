import Step05ActualNativeActualResidualAnchoredMass432

/-! One common positive reserve from the genuine original physical rooted residual bounds pays the actual complete finite anchored mesh coefficient mass. -/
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


local notation "Mesh"=>RawTopOriginalOrdinaryMesh432 (Patch:=I) (Order:=FrameOrder)
  (TagA:=TagA) (TagB:=TagB) (Box:=Fin 4→Fin step.L)
  (Edge:=ActualOldRawPatchEdge432 T.lift) (Face:=ActualOldRawPatchFace432 T.lift) step


local notation "CR"=>RawTopOrdinarySignedChannel432×Site M.val
local instance actualResidualAnchorReserveInnerFintype:Fintype (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M):=inferInstance
local instance actualResidualAnchorReserveOuterFintype:Fintype (CR⊕CR):=inferInstance

open XuGap.ActualGeneratedSeedGeometry851
local instance actualResidualAnchorReserveMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeActualResidualAnchoredReserve432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (τ C3 C4:ℝ)(hτ:0<τ)
    (h3:rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC3ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) τ
      (rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3) C3)
    (h4:rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC4ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) τ
      (rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4) C4)
    (i:Fin 4)(c:Fin 3):
    let ρ:=τ/5
    let t:NativeSite M.val:=fun j=>-cutC j-1
    let q0:Z:=rawTopNativePeriodizeLiftJet432 (n:=M.val) ((0,i),c)
    let T3:=rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3
    let T4:=rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4
    (∑q:Fin 2→Z,rawTopNativePhysicalRelativeWeight432 ρ q*
      |rawTopNativeTranslatedAnchoredCoefficient432 t q0 T3 q|)≤C3 ∧
    (∑q:Fin 3→Z,rawTopNativePhysicalRelativeWeight432 ρ q*
      |rawTopNativeTranslatedAnchoredCoefficient432 t q0 T4 q|)≤C4:=by
  intro ρ t q0 T3 T4
  have hρ:0≤ρ:=by unfold ρ;positivity
  have h3W:=rawTopNativeRootPinWeak432 _ _ (4*ρ) τ (by unfold ρ;linarith) _ C3 h3
  have h4W:=rawTopNativeRootPinWeak432 _ _ (5*ρ) τ (by unfold ρ;linarith) _ C4 h4
  exact rawTopNativeActualResidualAnchoredMass432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    steps row cutF cutC old3 new3 old4 ρ C3 C4 hρ h3W h4W i c
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualResidualAnchoredReserve432
