import Step05ActualNativeTensorPolynomialScale432
import Step05ActualNativeActualRootedStationaryEmitter432
import Step05ActualNativeA0ActualAllStrikeMatrix432
import Step05ActualNativeTensorSubstitutionPolynomial432
import Step05ActualNativeCubicExchangePolynomial432
import Step05ActualNativeJointTangentEmbed432

/-! Actual outgoing stationary scalar has exact numbered coarse
link tensor polynomial after the true A0+coarse identity all-strike
matrix substitution and same original Q0 inverse exchange. The
internal Q0 roster excludes the independent coarse B strike. -/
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

def rawTopNativeActualCoarseCubicTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432):
    ((R⊕R)⊕Link M.val)→(Fin 3→Z)→ℝ:=
  rawTopNativeTensorSubst432 (rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      rad a b hδQ steps row cut old3) (rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step)

def rawTopNativeActualCoarseQuarticTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432):
    (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M)→(Fin 4→Z)→ℝ:=
  let P3:=rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3
  let P4:=rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4
  let A0:=rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step
  let L0:=rawTopOriginalL0432 N M G rad step
  let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut+L0ᵀ*L0
  let F:=rawTopNativeRestrictedCubicForceKernel432 P3 (rawTopNativeJointTangentEmbed432 N M)
  let E:=rawTopNativeQuarticExchangeRooted432 F Q⁻¹
  rawTopNativeTensorRootSum432 (rawTopNativeTensorSubst432 P4 A0) (fun r q=>-(1/2:ℝ)*rawTopNativeTensorSubst432 E A0 r q)

theorem rawTopNativeActualCoarseOutgoingTensorPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|))
    (B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    let P3:=rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3
    let P4:=rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4
    let A0:=rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step
    let L0:=rawTopOriginalL0432 N M G rad step
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut+L0ᵀ*L0
    let F:=rawTopNativeRestrictedCubicForceKernel432 P3 (rawTopNativeJointTangentEmbed432 N M)
    let E:=rawTopNativeQuarticExchangeRooted432 F Q⁻¹
    let O3:=rawTopNativeTensorSubst432 P3 A0
    let O4:=rawTopNativeTensorRootSum432 (rawTopNativeTensorSubst432 P4 A0) (fun r q=>-(1/2:ℝ)*rawTopNativeTensorSubst432 E A0 r q)
    rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cut old3 B=
      rawTopNativeTensorPolynomial432 O3 (fun q:Z=>B q.1 q.2)∧
    rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cut old3 old4 B=
      rawTopNativeTensorPolynomial432 O4 (fun q:Z=>B q.1 q.2):=by
  intro P3 P4 A0 L0 Q F E O3 O4
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  let p:=rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B)
  let f:=fun i:RawTopOriginalJointTangent432 N M=>rawTopNativeTensorForce432 P3 p (rawTopNativeJointTangentSlot432 (N:=N) (M:=M) i)
  let z:=fun q:Z=>B q.1 q.2
  have hA0:A0*ᵥz=p:=rawTopNativeActualA0AllStrikeMatrixAction432 (N:=N) (M:=M) steps step hAbs B
  have h:=rawTopNativeActualRootedStationaryEmitter432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    J steps hA hJ κmin hmin hκ row hRow cut old3 old4 u hu hOld3 hOld4 B hs
  have hf:f=(fun i:RawTopOriginalJointTangent432 N M=>∑a:W,∑b:W,F i a b*p a*p b):=by
    funext i
    exact rawTopNativeRestrictedCubicForceRead432 P3 (rawTopNativeJointTangentEmbed432 N M) p i
  have hEx:dotProduct f (Q⁻¹*ᵥf)=rawTopNativeTensorPolynomial432 E p:=by
    rw [hf]
    exact (rawTopNativeQuarticExchangePolynomial432 F Q⁻¹ p).symm
  have hSub3:rawTopNativeTensorPolynomial432 P3 p=rawTopNativeTensorPolynomial432 O3 z:=by
    rw [←hA0]
    exact rawTopNativeTensorSubstitutionPolynomial432 P3 A0 z
  have hSub4:rawTopNativeTensorPolynomial432 P4 p=rawTopNativeTensorPolynomial432 (rawTopNativeTensorSubst432 P4 A0) z:=by
    rw [←hA0]
    exact rawTopNativeTensorSubstitutionPolynomial432 P4 A0 z
  have hSubE:rawTopNativeTensorPolynomial432 E p=rawTopNativeTensorPolynomial432 (rawTopNativeTensorSubst432 E A0) z:=by
    rw [←hA0]
    exact rawTopNativeTensorSubstitutionPolynomial432 E A0 z
  refine ⟨h.1.trans hSub3,?_⟩
  rw [h.2,hSub4,hEx,hSubE]
  unfold O4
  rw [rawTopNativeTensorRootSumPolynomial432]
  rw [rawTopNativeTensorPolynomialScale432]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseOutgoingTensorPolynomial432
