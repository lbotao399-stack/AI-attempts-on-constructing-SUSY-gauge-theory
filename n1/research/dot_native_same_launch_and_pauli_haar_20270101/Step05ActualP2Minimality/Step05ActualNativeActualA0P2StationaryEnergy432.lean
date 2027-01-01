import Step05ActualNativeActualA0GaugeRepresentative432
import Step05ActualNativeSemidefStationaryEnergy432
import Step05ActualNativeA0AdmittedActualNormal432
import Step05ActualNativeStationaryGaugeRepresentative432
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


theorem rawTopNativeActualA0P2StationaryEnergy432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκhist:∀s∈steps,0<s.κ)
    (hL':3≤step.L)(hOdd':step.L%2=1)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (B:RawTopPhysicalPotential432 M.val):
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    ∀w:Y,
      rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut w B-
        rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v B=
          (1/2)*((w-v)⬝ᵥ(Q*ᵥ(w-v))) ∧
        0≤rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut w B-
          rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v B:=by
  intro Q v w
  let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
  let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
  let F:=step.κ • (Dᵀ*ᵥβ)
  have hQ:Q.PosSemidef:=rawTopNativeJointqPSD432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap
  have hv:Q*ᵥv=F:=
    rawTopNativeA0AdmittedActualNormal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent
      J hA hJ κmin hmin hκmin hRow hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs B
  have hforce(p:Y):step.κ*(β⬝ᵥ(D*ᵥp))=F⬝ᵥp:=rawTopNativeP2LinearReadAdjoint432 D β p step.κ
  have hEqP2(p:Y):rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p B=
      rawTopNativeAugmentedEnergy432 Q F p+(step.κ/2)*(β⬝ᵥβ):=by
    rw [rawTopNativeP2Expansion432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd.le hκ.le hcap]
    change (1/2)*(p⬝ᵥ(Q*ᵥp))-step.κ*(β⬝ᵥ(D*ᵥp))+(step.κ/2)*(β⬝ᵥβ)=_
    rw [hforce]
    rfl
  rw [hEqP2 w,hEqP2 v]
  rw [show rawTopNativeAugmentedEnergy432 Q F w+(step.κ/2)*(β⬝ᵥβ)-
      (rawTopNativeAugmentedEnergy432 Q F v+(step.κ/2)*(β⬝ᵥβ))=
      rawTopNativeAugmentedEnergy432 Q F w-rawTopNativeAugmentedEnergy432 Q F v by ring]
  exact rawTopNativeSemidefStationaryEnergy432 Q F v hQ hv w

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0P2StationaryEnergy432
