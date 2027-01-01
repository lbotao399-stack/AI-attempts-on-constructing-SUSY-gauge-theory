import Step05ActualNativeActualA0CubicWard432
import Step05ActualNativeActualCubicDifferentiable432
import Step05ActualNativeGaugeForceDerivative432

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
theorem rawTopNativeActualA0CubicForceNeutral432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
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
    (old3:RawTopDirectC3Bank432)(hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|old3 z f c|))(B:RawTopPhysicalPotential432 M.val):
    let R:=rawTopOriginalRtot432 N M G
    let f:=rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B
    Rᵀ*ᵥf=0:=by
  intro R f
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  let P:=fun p:Y=>rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 p B
  have hp: Differentiable ℝ P:=rawTopNativeActualCubicDifferentiable432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ J hA hJ κmin hmin hκmin hRow old3 hAbs B
  have hW(q:RawTopOriginalGaugeSite432 N→ℝ):P (v+R*ᵥq)=P v:=
    rawTopNativeActualA0CubicWard432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent
      J hA hJ κmin hmin hκmin hRow hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs old3 B q
  have hWard(q:RawTopOriginalGaugeSite432 N→ℝ)(s:ℝ):P (v+s•(R*ᵥq))=P v:=by
    simpa [Matrix.mulVec_smul] using hW (s•q)
  have hEq(j:RawTopOriginalJointTangent432 N M):rawTopOriginalNativeUnit432 N M j=Pi.single j (1:ℝ):=by
    funext i
    simp [rawTopOriginalNativeUnit432,Pi.single_apply]
  have hf:f=(fun j=>fderiv ℝ (fun s:ℝ=>P (v+s•Pi.single j (1:ℝ))) 0 1):=by
    funext j
    unfold f rawTopOriginalNativeCubicForce432
    rw [hEq]
  rw [hf]
  exact rawTopNativeGaugeForceDerivative432 P v R (hp v) hWard

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0CubicForceNeutral432
