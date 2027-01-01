import Step05ActualNativeActualStationaryCubicGauge432
import Step05ActualNativePriorCubicSignedPoly432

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
theorem rawTopNativeActualCubicDifferentiable432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (old3:RawTopDirectC3Bank432)(hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|old3 z f c|))
    (B:RawTopPhysicalPotential432 M.val):
    Differentiable ℝ (fun p:Y=>rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 p B):=by
  let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
  let C:=iteratedFDeriv ℝ 3 F 0
  have hFine:Differentiable ℝ (fun p:Y=>fun i:Link N.val×Fin 3=>p (Sum.inl i)):=by
    exact differentiable_pi.mpr (fun i=>differentiable_apply (Sum.inl i:RawTopOriginalJointTangent432 N M))
  have hFrame:Differentiable ℝ (fun p:Y=>fun i:Site M.val×Fin 3=>p (Sum.inr i)):=by
    exact differentiable_pi.mpr (fun i=>differentiable_apply (Sum.inr i:RawTopOriginalJointTangent432 N M))
  have hCoarse:Differentiable ℝ (fun _p:Y=>fun i:Link M.val×Fin 3=>B i.1 i.2):=differentiable_const _
  have hPackDiff:Differentiable ℝ (fun p:Y=>rawTopNativePackJoint432 (N:=N) (M:=M) p B):=by
    exact hFine.prodMk (hFrame.prodMk hCoarse)
  have hFinePhysical:Differentiable ℝ (rawTopOriginalJointFine432 N M):=by
    apply differentiable_pi.mpr
    intro e
    exact differentiable_pi.mpr (fun c=>differentiable_apply (Sum.inl (e,c):RawTopOriginalJointTangent432 N M))
  have hDiag:Differentiable ℝ (fun p:Y=>fun _:Fin 3=>rawTopNativePackJoint432 (N:=N) (M:=M) p B):=
    differentiable_pi.mpr (fun _=>hPackDiff)
  have hC:Differentiable ℝ C:=fun x=>C.analyticAt.differentiableAt
  have hCubic:Differentiable ℝ (fun p:Y=>C (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) p B)/(Nat.factorial 3:ℝ)):=
    by
      simp only [div_eq_mul_inv]
      have hCD:Differentiable ℝ (fun p:Y=>C (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) p B)):=hC.comp hDiag
      exact hCD.mul_const ((Nat.factorial 3:ℝ)⁻¹)
  have hPrior:Differentiable ℝ (fun p:Y=>rawTopDirectC3Leading432 N cut 0 old3 (rawTopOriginalJointFine432 N M p)):=
    (rawTopNativePriorCubicSignedPolynomialDifferentiable432 N old3 hAbs cut 0).comp hFinePhysical
  have hEq:(fun p:Y=>rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 p B)=
      (fun p:Y=>C (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) p B)/(Nat.factorial 3:ℝ)+
        rawTopDirectC3Leading432 N cut 0 old3 (rawTopOriginalJointFine432 N M p)):=by
    funext p
    have h:=(rawTopNativeJointFineNoiseQuadraticCubic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ (by filter_upwards [he] with p hp y;exact (hp y).1) hδ hsmall hQpos J steps hA hJ κmin hmin hκmin row hRow cut
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) B).2
    unfold rawTopOriginalNativeJointP3_432 C
    change iteratedFDeriv ℝ 3 F 0 (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) p B)/(Nat.factorial 3:ℝ)=_ at h
    rw [h]
  rw [hEq]
  exact hCubic.add hPrior

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCubicDifferentiable432
