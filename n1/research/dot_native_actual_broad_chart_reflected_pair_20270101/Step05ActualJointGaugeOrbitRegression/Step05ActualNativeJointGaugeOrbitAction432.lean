import Step05ActualNativeJointGaugeOrbitCurve432
import Step05ActualNativeJointFineNoiseSemantic432

/-! The exact nonlinear gauge orbit preserves the full original
physical fine+noise scalar as a germ, on the same actual selected
predictor and all physical fields. No formal substitute for the
actual gauge orbit or its Hessian correction. -/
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

local notation "X" => RawTopActualJointAllInput432 N M


theorem rawTopNativeFineExtractPhysicalRead432(p:X):
    rawTopPhysicalRealFrame432 (rawTopNativeJointFineExtractCLM432 p) 1=V p.1:=by
  funext e
  unfold rawTopPhysicalRealFrame432 actualOldPhysicalInsertedField432
  simp [rawTopNativeJointFineExtractCLM432,rawTopNativeJointFineExtractLM432]

theorem rawTopNativeJointFineNoiseActionGaugeOrbit432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|)):
    (fun s=>rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
      (rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ s))=ᶠ[𝓝 0]
      (fun s:ℝ=>rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
        (s • ((A0,((fun p=>χ p.1 p.2),B)):X))) :=by
  filter_upwards [rawTopNativeGaugeOrbitFineLogExact432 A0 q,
    rawTopNativeGaugeOrbitFrameExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q rad ψ hψ0 hψ he,
    rawTopNativeGaugeOrbitFrameLogExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ0 hψ] with s hFine hFrame hLog
  let U:=V (s•A0)
  let g:=rawTopNativeGaugeCurve432 q s
  let Φ:=fun y=>actualFrameExpGroup (fun c=>s*χ y c)
  let Φ' :=rawTopNativeGaugeCompensatedFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad g U Φ
  have hPhi:(fun y=>actualFrameExpGroup (fun c=>rawTopNativeGaugeOrbitFrameLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y c))=Φ':=by
    funext y
    change actualFrameExpGroup (rawTopNativeGaugeOrbitFrameLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y)=_
    rw [hLog y]
    exact congrFun hFrame y
  unfold rawTopNativeJointFineNoiseAction432
  simp_rw [rawTopNativeFineExtractPhysicalRead432]
  unfold rawTopNativeJointGaugeOrbitCurve432
  simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  unfold rawTopNativeGaugeOrbitFine432 at hFine
  rw [hFine]
  rw [rawTopNativeSignedFineGroupGauge432 N steps row hcap cut _ _ _]
  unfold rawTopNativeJointNoiseField432
  simp only [Prod.fst,Prod.snd,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  rw [hFine,hPhi]
  exact congrArg (fun z:ℝ=>rawTopNativeSignedFineGroupScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) U+z)
    (rawTopNativeJointNoiseGaugeExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad g U Φ
      (fun e=>actualFrameExpGroup (fun c=>s*B (e,c))) hδ hsmall a b hδQ)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineNoiseActionGaugeOrbit432
