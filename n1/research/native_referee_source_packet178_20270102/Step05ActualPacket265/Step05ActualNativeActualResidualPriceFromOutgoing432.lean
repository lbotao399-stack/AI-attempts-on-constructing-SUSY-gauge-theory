import Step05ActualNativeActualCoarseResidualRootPin432
import Step05ActualNativeActualCoarseOutgoingPriceComplete432

/-! Actual appended bare and fresh inherited C3 prices are paid from their own original admitted weighted banks. No independent residual cap callback. -/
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


local notation "CR"=>RawTopOrdinarySignedChannel432×Site M.val
local instance residualBaseInnerFintype:Fintype (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M):=inferInstance
local instance residualBaseOuterFintype:Fintype (CR⊕CR):=inferInstance

open XuGap.ActualGeneratedSeedGeometry851
local instance actualResidualBaseMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeActualResidualPriceFromOutgoing432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (J':ℕ)(hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')
    (κmin:ℝ)(hmin:0<κmin)(hκ':∀s∈steps++[step],κmin≤s.κ)
    (hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (u:ℝ)(hu:0<u)(hNew3:rawTopActualC3PriorWeighted432 new3 u)
    (ρ O3 O4:ℝ)(hρ:0<ρ)
    (hO3:rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cutF)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3) O3)
    (hO4:rawTopNativeRootPinBound432 (rawTopNativeActualCoarseQuarticAnchor432 (N:=N) (M:=M) (step:=step) cutF)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3 old4) O4):
    let σB:=actualOldHistUniformContourWidth432 J' κmin (rawTopOriginalOutputRow432 row)/4/16
    let σF:=rawTopNativeJetAbsorbRate432 u 2
    let w:=min ρ (min (σB/4) (σF/4))
    let B3:=rawTopNativeActualFineCubicBudget432 J' κmin (rawTopOriginalOutputRow432 row)
    let B4:=rawTopNativeActualFineQuarticBudget432 J' κmin (rawTopOriginalOutputRow432 row)
    let F4:=rawTopNativePriorC3QuarticBudget432 u new3
    0<w∧rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC3ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) w
      (rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3)
      (O3+1*((Real.exp w)^3*B3))∧
    rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC4ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) w
      (rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4)
      (O4+(1*((Real.exp w)^4*B4)+1*((Real.exp w)^4*F4))):=by
  intro σB σF w B3 B4 F4
  have hW:0<actualOldHistUniformContourWidth432 J' κmin (rawTopOriginalOutputRow432 row):=
    (actualOldDiagonalHistoryUniformContourAnalyticSafe432 J' (steps++[step]) hA' hJ' κmin hmin hκ'
      (rawTopOriginalOutputRow432 row) hRow' 0).1
  have hB:0<σB:=by unfold σB;positivity
  have hF:0<σF:=by unfold σF rawTopNativeJetAbsorbRate432;positivity
  have hw:0<w:=lt_min hρ (lt_min (by positivity) (by positivity))
  have hwρ:w≤ρ:=min_le_left _ _
  have hwB:4*w≤σB:=by have h:w≤σB/4:=(min_le_right _ _).trans (min_le_left _ _);linarith
  have hwF:4*w≤σF:=by have h:w≤σF/4:=(min_le_right _ _).trans (min_le_right _ _);linarith
  have h3:=rawTopNativeRootPinWeak432 _ _ w ρ hwρ _ O3 hO3
  have h4:=rawTopNativeRootPinWeak432 _ _ w ρ hwρ _ O4 hO4
  let r0:=nativeCenteredParent (n:=M.val) (m:=M.val) 1
  let i0:=fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1
  have hb3:rawTopNativeRootPinBound432 r0 i0 σB (rawTopNativeFineP3RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) B3:=by
    convert rawTopNativeFineP3CompleteRootPin432 M J' (steps++[step]) hA' hJ' κmin hmin hκ' (rawTopOriginalOutputRow432 row) hRow' using 1 <;> first | rfl | apply Subsingleton.elim
  have hb4:rawTopNativeRootPinBound432 r0 i0 σB (rawTopNativeFineP4RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) B4:=by
    convert rawTopNativeFineP4CompleteRootPin432 M J' (steps++[step]) hA' hJ' κmin hmin hκ' (rawTopOriginalOutputRow432 row) hRow' using 1 <;> first | rfl | apply Subsingleton.elim
  have hf4:rawTopNativeRootPinBound432 r0 i0 σF (rawTopNativeActualC3PriorQuarticTensor432 (N:=M) new3) F4:=by
    convert rawTopNativePriorFineMetricC3QuarticRootPin432 M u hu new3 hNew3 using 1 <;> first | rfl | apply Subsingleton.elim
  have h:=rawTopNativeActualCoarseResidualRootPin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    steps row cutF cutC old3 new3 old4 w O3 O4 B3 B4 F4 hw.le h3 h4
      (rawTopNativeRootPinWeak432 r0 i0 (4*w) σB hwB _ B3 hb3)
      (rawTopNativeRootPinWeak432 r0 i0 (4*w) σB hwB _ B4 hb4)
      (rawTopNativeRootPinWeak432 r0 i0 (4*w) σF hwF _ F4 hf4)
  exact ⟨hw,h⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualResidualPriceFromOutgoing432
