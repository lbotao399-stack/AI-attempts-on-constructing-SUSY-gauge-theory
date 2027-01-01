import Step05ActualNativeJointGaugeMatrixKernel432
import Step05ActualNativeStationaryGaugeReceiver432
import Step05ActualNativeCompletedQ0Positive432
import Step05ActualNativeP2StationarityReceiver432
import Step05ActualNativeStationaryAugmentedReceiver432
import Step05ActualNativeJointKernelGauge432
import Step05ActualNativeL0GaugeCompletionCore432
import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ActualNativeCompletedGramPositive432
import ActualOldUniformEllWeightedCover432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualUnaugmentedStationaryGauge432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (B:RawTopPhysicalPotential432 M.val):
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
    let LL:=rawTopOriginalL0432 N M G rad step
    let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
    let p:=(Q+LLᵀ*LL)⁻¹*ᵥ(step.κ • (Dᵀ*ᵥβ))
    Q*ᵥp=step.κ • (Dᵀ*ᵥβ)∧LL*ᵥp=0:=by
  intro Q LL D β p
  have hQ0:(Q+LLᵀ*LL).PosDef:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd hκ hcap hMember hParent
  have hQ:Q.PosSemidef:=rawTopNativeJointqPSD432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap
  let R:=rawTopOriginalRtot432 N M G
  let G0:=rawTopOriginalG0432 N step
  have hKer:Q*R=0∧D*R=0:=rawTopNativeJointGaugeMatrixKernel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap
  have hX:=rawTopNativeX0RtotGaugeIdentity432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall hParent
  have hLR:LL*R=G0:=rawTopActualL0Rtot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad hX
  have hG:IsUnit G0.det:=(Matrix.isUnit_iff_isUnit_det _).mp (rawTopActualG0Positive432 (N:=N) step).isUnit
  exact rawTopNativeStationaryGaugeReceiver432 Q LL R G0 D step.κ β
    (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) hKer.1 hKer.2 hLR hG hQ0

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualUnaugmentedStationaryGauge432
