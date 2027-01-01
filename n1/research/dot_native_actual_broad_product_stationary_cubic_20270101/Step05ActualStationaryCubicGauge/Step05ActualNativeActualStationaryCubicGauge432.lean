import Step05ActualNativeJointGaugeOrbitAction432
import Step05ActualNativeJointGaugeOrbitPacking432
import Step05ActualNativeJointFineNoiseRegression432
import Step05ActualNativeJointFineNoiseFirstZero432
import Step05ActualNativeJointP2StationaryCross432
import Step05ActualNativeStationaryCubicGaugeOrbit432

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



local notation "X" => RawTopActualJointAllInput432 N M
theorem rawTopNativeActualStationaryCubicGauge432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (B:RawTopPhysicalPotential432 M.val)(v:Y)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (hNormal:rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut *ᵥv=
      step.κ • ((rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ)ᵀ*ᵥ
        (fun ec:Link M.val×Fin 3=>B ec.1 ec.2))):
    let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let R:=rawTopOriginalRtot432 N M G
    iteratedFDeriv ℝ 3 F 0 (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) (v+R*ᵥq) B)=
      iteratedFDeriv ℝ 3 F 0 (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) v B):=by
  intro F R
  let A0:A:=fun p=>v (.inl p)
  let χ:=rawTopOriginalJointFrame432 N M v
  let c:=rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ (fun p=>B p.1 p.2) q ψ
  let v':Y:=v+R*ᵥq
  let w:=rawTopNativePackJoint432 (N:=N) (M:=M) v' B
  let x:=rawTopNativePackJoint432 (N:=N) (M:=M) v B
  let u:=iteratedFDeriv ℝ 2 c 0 (fun _=>1)
  let u':Y:=rawTopNativeUnpackJoint432 u
  let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
  let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
  let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
  have hKer:Q*R=0∧D*R=0:=rawTopNativeJointGaugeMatrixKernel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap
  have hGauge:Q*ᵥ(R*ᵥq)=0:=by rw [Matrix.mulVec_mulVec,hKer.1,Matrix.zero_mulVec]
  have hv':Q*ᵥv'=step.κ • (Dᵀ*ᵥβ):=by
    unfold v'
    rw [Matrix.mulVec_add,hGauge,add_zero]
    exact hNormal
  have hF:ContDiffAt ℝ 3 F 0:=rawTopNativeJointFineNoiseActionSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ
    (by filter_upwards [he] with p hp y;exact (hp y).1) hδ hsmall hQpos J steps hA hJ κmin hmin hκmin row hRow cut
  have hc:ContDiffAt ℝ 3 c 0:=(rawTopNativeJointGaugeOrbitCurveSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    A0 χ (fun p=>B p.1 p.2) q ψ hψ0 hψ).of_le (by simp)
  have hc0:c 0=0:=rawTopNativeJointGaugeOrbitCurveZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    A0 χ (fun p=>B p.1 p.2) q ψ hψ0
  have hder:=rawTopNativeJointGaugeOrbitCurveDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    A0 χ (fun p=>B p.1 p.2) q rad ψ hψ0 hψ he hδ hsmall
  have hc1:iteratedFDeriv ℝ 1 c 0 (fun _=>1)=w:=by
    rw [iteratedFDeriv_one_apply]
    have hh:deriv c 0=w:=hder.deriv.trans (rawTopNativeJointGaugeOrbitTangentPack432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v B q)
    rw [fderiv_apply_one_eq_deriv]
    exact hh
  have hu0:rawTopNativeJointCoarseProjection432 (N:=N) (M:=M) u=0:=
    rawTopNativeJointGaugeOrbitAccelerationCoarseZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ (fun p=>B p.1 p.2) q ψ hψ0 hψ
  have huc:rawTopNativeUnpackCoarse432 u=0:=rawTopNativeCoarseProjectionUnpack432 u hu0
  have hup:rawTopNativePackJoint432 (N:=N) (M:=M) u' 0=u:=by
    rw [←huc]
    exact rawTopNativePackUnpackJoint432 u
  have huw:rawTopNativePackJoint432 (N:=N) (M:=M) (v'+u') B=w+u:=by
    rw [rawTopNativePackJointAdd432,hup]
  have hP2(p:Y)(b0:RawTopPhysicalPotential432 M.val):
      iteratedFDeriv ℝ 2 F 0 (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) p b0)/(Nat.factorial 2:ℝ)=
        rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p b0:=
    (rawTopNativeJointFineNoiseQuadraticCubic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ (by filter_upwards [he] with p hp y;exact (hp y).1) hδ hsmall hQpos J steps hA hJ κmin hmin hκmin row hRow cut
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) b0).1
  have hcross:=rawTopNativeActualJointP2StationaryCross432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd hκ hcap B v' u' hv'
  rw [←hP2 (v'+u') B,←hP2 v' B,←hP2 u' 0,huw,hup] at hcross
  have hSecond:iteratedFDeriv ℝ 2 F 0 (fun _=>w+u)=
      iteratedFDeriv ℝ 2 F 0 (fun _=>w)+iteratedFDeriv ℝ 2 F 0 (fun _=>u):=by
    norm_num at hcross
    linarith
  have hcenter(y:Site M.val):rawTopOriginalCenter432 G rad U0 y=1:=by
    have hh:=(he.self_of_nhds y).1
    simpa [actualOldPhysicalInsertedFieldZero432,hψ0,actualOldFrameExpZero432] using hh
  have hFirst:iteratedFDeriv ℝ 1 F 0=0:=rawTopNativeJointFineNoiseFirstZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      steps row cut hcd.le hκ.le hδ hsmall hQpos hcenter
  have hOrbit:(F∘c)=ᶠ[𝓝 (0:ℝ)]fun s=>F (s•x):=rawTopNativeJointFineNoiseActionGaugeOrbit432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn A0 χ (fun p=>B p.1 p.2) q rad ψ hψ0 hψ he hδ hsmall a b hδQ steps row cut hcap
  exact rawTopNativeStationaryCubicGaugeOrbit432 F c x w hF hc hc0 hc1 hFirst hSecond hOrbit
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualStationaryCubicGauge432
