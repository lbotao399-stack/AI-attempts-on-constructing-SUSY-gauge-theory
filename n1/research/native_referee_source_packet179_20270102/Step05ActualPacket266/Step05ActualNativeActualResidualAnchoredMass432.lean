import Step05ActualNativeActualCoarseResidualRootPin432
import Step05ActualNativeActualMeshAnchoredPolynomial432

/-! Exact finite actual outgoing coefficient arrays use the literal
coarse-cut shift and genuine residual rooted tensor, including the
fresh C3 subtraction in degree four. Complete relative pinned mass. -/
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
local instance actualResidualAnchorInnerFintype:Fintype (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M):=inferInstance
local instance actualResidualAnchorOuterFintype:Fintype (CR⊕CR):=inferInstance

open XuGap.ActualGeneratedSeedGeometry851
local instance actualResidualAnchoredMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeActualResidualAnchoredMass432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (ρ C3 C4:ℝ)(hρ:0≤ρ)
    (h3:rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC3ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) (4*ρ)
      (rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3) C3)
    (h4:rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC4ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) (5*ρ)
      (rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4) C4)
    (i:Fin 4)(c:Fin 3):
    let t:NativeSite M.val:=fun j=>-cutC j-1
    let q0:Z:=rawTopNativePeriodizeLiftJet432 (n:=M.val) ((0,i),c)
    let T3:=rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3
    let T4:=rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4
    (∑q:Fin 2→Z,rawTopNativePhysicalRelativeWeight432 ρ q*
      |rawTopNativeTranslatedAnchoredCoefficient432 t q0 T3 q|)≤C3 ∧
    (∑q:Fin 3→Z,rawTopNativePhysicalRelativeWeight432 ρ q*
      |rawTopNativeTranslatedAnchoredCoefficient432 t q0 T4 q|)≤C4:=by
  intro t q0 T3 T4
  have hzero:toNativeSite q0.1.1=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) 0):=rfl
  have e3:((((2+1:ℕ):ℝ)+1)*ρ)=4*ρ:=by norm_num
  have e4:((((3+1:ℕ):ℝ)+1)*ρ)=5*ρ:=by norm_num
  exact ⟨rawTopNativeTranslatedAnchoredMass432
    (rawTopNativeActualCoarseC3ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      ρ hρ T3 C3 (by rw [e3];exact h3.2.2) t q0 hzero,
    rawTopNativeTranslatedAnchoredMass432
    (rawTopNativeActualCoarseC4ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      ρ hρ T4 C4 (by rw [e4];exact h4.2.2) t q0 hzero⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualResidualAnchoredMass432
