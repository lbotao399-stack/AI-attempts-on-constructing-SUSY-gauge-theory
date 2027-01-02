import Step05ActualNativeActualCoarseOutgoingTensor432
import Step05ActualNativeActualPhysicalRootedP3P4Price432
import Step05ActualNativeRootPinCubicExchange432
import Step05ActualNativeRootPinSubstitution432
import Step05ActualNativeActualQ0WeightedInverse432

/-! Actual original emitted coarse stationary tensors, including the
same true quartic Q0 inverse exchange; full weighted root and all
external numbered pins. The physical choices and coefficients remain
literal, and no output bank has been independently fitted. -/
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
local instance :DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))



local notation "Z"=>Link M.val×Fin 3
local instance :DecidableEq Z:=Classical.decEq _

open XuGap.ActualGeneratedSeedGeometry851
local instance outgoingPriceMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def rawTopNativeActualCoarseQuarticAnchor432(cut:RawTopOrdinaryCoordinate432 N):
    (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M)→NativeSite M.val:=
  Sum.elim (rawTopNativeActualPhysicalQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut)
    (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)

theorem rawTopNativeActualCoarseOutgoingRootPin432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(ρ B3 B4 BA BI:ℝ)(hρ:0≤ρ)
    (h3:rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) (4*ρ)
      (rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3) B3)
    (h4:rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ
      (rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4) B4)
    (hA0:rawTopNativeRectCap432 (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) (rawTopNativeCoarseSourceAnchor432 (M:=M))
      ρ (rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step) BA)
    (hInv:rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
      (2*ρ) (rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut)⁻¹ BI):
    rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3) (B3*BA^3)∧
    rawTopNativeRootPinBound432 (rawTopNativeActualCoarseQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4)
      (B4*BA^4+|( -(1/2:ℝ))| *((3*B3)*((3*B3)*BI)*BA^4)):=by
  let j0:=rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L
  let i0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
  let z0:=rawTopNativeCoarseSourceAnchor432 (M:=M)
  let r3:=rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cut
  let r4:=rawTopNativeActualPhysicalQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut
  let P3:=rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3
  let P4:=rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4
  let A0:=rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step
  let Q0:=rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
  let emb:=rawTopNativeJointTangentEmbed432 N M
  let F:=rawTopNativeRestrictedCubicForceKernel432 P3 emb
  have hi:i0=j0∘emb:=by funext q;cases q <;> rfl
  have hf:=rawTopNativeRestrictedCubicForcePrice432 r3 j0 ρ hρ P3 emb B3 h3.2.2
  have hforce:rawTopNativeRootPinBound432 i0 j0 ρ (fun i (q:Fin 2→W)=>F i (q 0) (q 1)) (3*B3):=by
    rw [hi]
    exact rawTopNativeCubicForceRootPin432 _ _ ρ F (3*B3) (by linarith [h3.1]) hf.1 hf.2
  have hE:=rawTopNativeQuarticExchangeRootPin432 i0 j0 ρ hρ F Q0⁻¹ (3*B3) BI hforce hInv
  have h3' := rawTopNativeRootPinWeak432 r3 j0 ρ (4*ρ) (by linarith) P3 B3 h3
  have hO3:=rawTopNativeRootPinSubstitution432 r3 j0 z0 ρ hρ P3 A0 B3 BA h3' hA0
  have hO4:=rawTopNativeRootPinSubstitution432 r4 j0 z0 ρ hρ P4 A0 B4 BA h4 hA0
  have hOE:=rawTopNativeRootPinSubstitution432 i0 j0 z0 ρ hρ _ A0 _ BA hE hA0
  exact ⟨hO3,rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _ hO4
    (rawTopNativeRootPinScale432 _ _ ρ _ (-(1/2:ℝ)) _ hOE)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseOutgoingRootPin432
