import Step05ActualNativeRawRootedFlat432
import Step05UnifiedPhysicalCenter432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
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

theorem actualOldNativeRawCenterFlatSmooth432(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let U0:=fun (_:Link N.val)=>(1:SU2)
    let Unew:=actualOldPhysicalInsertedField432 U0
    ∃rad:ℝ,0<rad ∧ ∃ψ:A→(Fin 3→ℝ),ψ 0=0∧ContDiffAt ℝ ⊤ ψ 0∧
      (∀ᶠ a in 𝓝 (0:A),rawTopOriginalCenter432 G rad (Unew a) y=actualFrameExpGroup (ψ a)):=by
  let U0:=fun (_:Link N.val)=>(1:SU2)
  let V:=actualOldPhysicalInsertedField432 U0
  have h0:∀d:Fin step.J→(Fin 4→Fin step.L),
      rawRootedMin432 G (V 0) y (rawTopOriginalCenterSample432 G y d)=1:=by
    intro d
    rw [show V 0=U0 from actualOldPhysicalInsertedFieldZero432 U0]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall _
  have hOK:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hQ:∀(d:Fin step.J→(Fin 4→Fin step.L))(i j:Fin 2),ContDiffAt ℝ ⊤
      (fun a:A=>fundamental (rawRootedMin432 G (V a) y (rawTopOriginalCenterSample432 G y d)) i j) 0:=by
    intro d i j
    exact actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 y
      hδ.le hsmall hOK (rawTopOriginalCenterSample432 G y d) i j
  exact rawTopOriginalCenterPhysicalSmooth432 G V 0 y h0 hQ

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawCenterFlatSmooth432
