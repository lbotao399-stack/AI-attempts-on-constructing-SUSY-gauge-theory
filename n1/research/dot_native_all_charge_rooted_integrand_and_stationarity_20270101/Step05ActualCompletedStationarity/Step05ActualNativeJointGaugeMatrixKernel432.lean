import Step05ActualNativeJointKernelGauge432
import Step05ActualNativeSignedGradient432
import Step05ActualNativeP2StationarityReceiver432
import Step05ActualNativeKernelCurl432
import Step05ActualNativeHarmonicBond432
import Step05ActualNativeHarmonicMeanZero432
import Step05ActualNativeJointBondGaugeDerivative432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter XuGap.ActualNativeAdditiveAxialCurl851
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


theorem rawTopNativeGradientCurl432(q:Site N.val→ℝ)(x:Site N.val)(i j:Fin 4):
    curl (fun e:Link N.val=>q e.1-q (advance e.1 e.2)) x i j=0:=by
  unfold curl
  dsimp only
  rw [advance_comm x i j]
  ring

theorem rawTopNativeJointGaugeMatrixKernel432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0≤row.cdfine)(hκ:0≤step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|)):
    let R:=rawTopOriginalRtot432 N M G
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
    let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    Q*R=0∧D*R=0:=by
  classical
  intro R Q D
  let C:=rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap
  have hRead(q:RawTopOriginalGaugeSite432 N→ℝ):C*ᵥ(R*ᵥq)=0:=by
    let p:=R*ᵥq
    let Af:=rawTopOriginalJointFine432 N M p
    have hGrad:Af=(fun e c=>q (e.1,c)-q (advance e.1 e.2,c)):=by
      funext e c
      exact rawTopNativeRtotFineAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q (e,c)
    funext k
    unfold C
    rw [rawTopNativeP2ReadMatrixAction432]
    cases k with
    | inr z=>
      rcases z with ⟨e,c⟩
      change Real.sqrt step.κ*rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p=0
      rw [rawTopNativeJointBondLinearGaugeZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos]
      ring
    | inl z=>
      rcases z with ⟨h,e,t⟩
      let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
      let U:=rawTopOrdinarySignedPotential432 N cut center h Af
      have hU:U=(fun e c=>q (rawTopOrdinarySignedNativeSite432 N cut center h e.1,c)-
        q (rawTopOrdinarySignedNativeSite432 N cut center h (advance e.1 e.2),c)):=by
        unfold U
        rw [hGrad]
        funext l c
        exact rawTopNativeSignedGradient432 cut center h (fun x c=>q (x,c)) l c
      have hc:∀x i j c,curl (fun l=>U l c) x i j=0:=by
        intro x i j c
        rw [hU]
        exact rawTopNativeGradientCurl432 (fun x=>q (rawTopOrdinarySignedNativeSite432 N cut center h x,c)) x i j
      cases t
      · change Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
          rawTopOrdinaryPhysicalFineTaylorF432 N U e 1=0
        rw [rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432,hc,mul_zero]
      · change Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
          rawTopOrdinaryPhysicalFineTaylorE432 N steps row U e 1=0
        unfold rawTopOrdinaryPhysicalFineTaylorE432
        simp_rw [rawTopPhysicalCovFaceCoeffOne432,hc,mul_zero,Finset.sum_const_zero,tsum_zero,mul_zero]
  have hCR:C*R=0:=by
    ext i j
    have h:=congrFun (hRead (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec,rawTopMatrixUnitRead432] at h
    exact h
  have hDR:D*R=0:=by
    ext i j
    have h:=rawTopNativeJointBondLinearGaugeZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
       (Pi.single j 1) i.1 i.2
    rw [←rawTopNativeBondReadMatrixAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ,Matrix.mulVec_mulVec,rawTopMatrixUnitRead432] at h
    exact h
  refine ⟨?_,hDR⟩
  unfold Q
  rw [rawTopNativeJointqGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd hκ hcap]
  change Cᵀ*C*R=0
  rw [Matrix.mul_assoc,hCR,Matrix.mul_zero]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointGaugeMatrixKernel432
