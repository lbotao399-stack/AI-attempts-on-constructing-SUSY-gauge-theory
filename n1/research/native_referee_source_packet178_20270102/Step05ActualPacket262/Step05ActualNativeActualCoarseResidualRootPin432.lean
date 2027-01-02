import Step05ActualNativeActualRegisteredResidualTensor432
import Step05ActualNativeActualCoarseOutgoingRootPin432

/-! Genuine actual outgoing C3/C4 residual rooted caps: append the
same physical bare row, subtract the genuine fresh C3 transport in
quartic exactly once, preserve all numbered roots and pins. -/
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
local instance residualPriceInnerFintype:Fintype (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M):=inferInstance
local instance residualPriceOuterFintype:Fintype (CR⊕CR):=inferInstance

open XuGap.ActualGeneratedSeedGeometry851
local instance actualResidualPriceMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def rawTopNativeActualCoarseC3ResidualAnchor432(cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M):
    (((R⊕R)⊕Link M.val)⊕CR)→NativeSite M.val:=
  Sum.elim (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cutF)
    (rawTopNativeSignedAverageAnchor432 M M 1 cutC 0)

def rawTopNativeActualCoarseC4ResidualAnchor432(cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M):
    ((((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M)⊕(CR⊕CR))→NativeSite M.val:=
  Sum.elim (rawTopNativeActualCoarseQuarticAnchor432 (N:=N) (M:=M) (step:=step) cutF)
    (Sum.elim (rawTopNativeSignedAverageAnchor432 M M 1 cutC 0) (rawTopNativeSignedAverageAnchor432 M M 1 cutC 0))

theorem rawTopNativeCoarseSignedRootPin432(k:ℕ)(ρ σ B:ℝ)(hρ:0≤ρ)(hσ:4*ρ≤σ)
    (cutC:RawTopOrdinaryCoordinate432 M)(U:Site M.val→(Fin k→Z)→ℝ)
    (h:rawTopNativeRootPinBound432 (nativeCenteredParent (m:=M.val) 1)
      (fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1) σ U B):
    rawTopNativeRootPinBound432 (rawTopNativeSignedAverageAnchor432 M M 1 cutC 0)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeSignedAverageRootTensor432 M U cutC 0) ((Real.exp ρ)^k*B):=by
  have he:(fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1)=rawTopNativeCoarseSourceAnchor432 (M:=M):=by
    funext q j
    unfold rawTopNativeCoarseSourceAnchor432 nativeCenteredParent toNativeSite
    simp
  rw [←he]
  have hstd:@rawTopNativeRootPinBound432 (Site M.val) Z (NativeSite M.val) _ _
      (fun a b=>instDecidableEqProd a b) actualResidualPriceMetric k (nativeCenteredParent (m:=M.val) 1)
      (fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1) σ U B:=by
    convert h using 1 <;> first | rfl | apply Subsingleton.elim
  have hb:=rawTopNativeSignedAverageFromFineRootPin432 M M 1 (by simp) ρ σ hρ hσ cutC 0 U B hstd
  convert hb using 1 <;> first | rfl | apply Subsingleton.elim

theorem rawTopNativeActualCoarseResidualRootPin432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (ρ O3 O4 B3 B4 F4:ℝ)(hρ:0≤ρ)
    (hO3:rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cutF)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3) O3)
    (hO4:rawTopNativeRootPinBound432 (rawTopNativeActualCoarseQuarticAnchor432 (N:=N) (M:=M) (step:=step) cutF)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3 old4) O4)
    (hB3:rawTopNativeRootPinBound432 (nativeCenteredParent (m:=M.val) 1)
      (fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1) (4*ρ)
      (rawTopNativeFineP3RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) B3)
    (hB4:rawTopNativeRootPinBound432 (nativeCenteredParent (m:=M.val) 1)
      (fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1) (4*ρ)
      (rawTopNativeFineP4RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) B4)
    (hF4:rawTopNativeRootPinBound432 (nativeCenteredParent (m:=M.val) 1)
      (fun q:Z=>nativeCenteredParent (m:=M.val) 1 q.1.1) (4*ρ)
      (rawTopNativeActualC3PriorQuarticTensor432 (N:=M) new3) F4):
    rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC3ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3)
      (O3+1*((Real.exp ρ)^3*B3))∧
    rawTopNativeRootPinBound432 (rawTopNativeActualCoarseC4ResidualAnchor432 (N:=N) (M:=M) (step:=step) cutF cutC)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4)
      (O4+(1*((Real.exp ρ)^4*B4)+1*((Real.exp ρ)^4*F4))):=by
  let z0:=rawTopNativeCoarseSourceAnchor432 (M:=M)
  let r0:=rawTopNativeSignedAverageAnchor432 M M 1 cutC 0
  have hb3:=rawTopNativeCoarseSignedRootPin432 3 ρ (4*ρ) B3 hρ le_rfl cutC _ hB3
  have hb4:=rawTopNativeCoarseSignedRootPin432 4 ρ (4*ρ) B4 hρ le_rfl cutC _ hB4
  have hf4:=rawTopNativeCoarseSignedRootPin432 4 ρ (4*ρ) F4 hρ le_rfl cutC _ hF4
  have hc3:=rawTopNativeRootPinScale432 r0 z0 ρ _ (-1) _ hb3
  have hc4:=rawTopNativeRootPinScale432 r0 z0 ρ _ (-1) _ hb4
  have hd4:=rawTopNativeRootPinScale432 r0 z0 ρ _ (-1) _ hf4
  have h3:=rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _ hO3 hc3
  have h4:=rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _ hO4
    (rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _ hc4 hd4)
  exact ⟨by simpa only [abs_neg,abs_one,neg_one_mul,rawTopNativeActualCoarseC3ResidualAnchor432,rawTopNativeActualCoarseC3ResidualTensor432] using h3,
    by simpa only [abs_neg,abs_one,neg_one_mul,rawTopNativeActualCoarseC4ResidualAnchor432,rawTopNativeActualCoarseC4ResidualTensor432] using h4⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseSignedRootPin432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseResidualRootPin432
