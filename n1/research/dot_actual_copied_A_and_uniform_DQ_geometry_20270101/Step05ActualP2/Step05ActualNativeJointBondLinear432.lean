import Step05ActualNativeJointBondField432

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

def rawTopNativeJointBondRead432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(c:Fin 3)(p:Y):ℝ:=
  actualOldQuaternionRead432 (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ p e) c

def rawTopNativeJointBondLinear432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(c:Fin 3):Y→ₗ[ℝ]ℝ:=
  (fderiv ℝ (rawTopNativeJointBondRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c) 0).toLinearMap

theorem rawTopNativeJointBondLinearRadial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (e:Link M.val)(c:Fin 3)(p:Y):
    deriv (fun s:ℝ=>actualOldQuaternionRead432
      (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e) c) 0=
    rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p:=by
  let F:=rawTopNativeJointBondRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c
  have hF:ContDiffAt ℝ ⊤ F 0:=by
    have hh:=rawTopNativeJointBondFieldSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ he hδ hsmall hQpos e
    fin_cases c
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 1)
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (hh 0 1)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 0)
  have hsc:HasDerivAt (fun s:ℝ=>s • p) p 0:=by
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const p)
  have hs0:(0:ℝ) • p=0:=zero_smul _ _
  have hh:=hF.differentiableAt (by simp)
  rw [←hs0] at hh
  have hd:=hh.hasFDerivAt.comp_hasDerivAt 0 hsc
  simpa only [Function.comp_def,hs0,F,rawTopNativeJointBondRead432,rawTopNativeJointBondLinear432,
    ContinuousLinearMap.coe_coe] using hd.deriv

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondLinearRadial432
