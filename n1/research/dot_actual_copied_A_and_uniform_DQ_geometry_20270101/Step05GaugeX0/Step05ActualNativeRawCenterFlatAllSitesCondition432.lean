import Step05ActualNativeRawRootedFlat432
import Step05UnifiedPhysicalCenterAllCondition432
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

theorem actualOldNativeRawCenterFlatAllSmallCondition432(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let U0:=fun (_:Link N.val)=>(1:SU2)
    let Unew:=actualOldPhysicalInsertedField432 U0
    ∃rad:ℝ,0<rad ∧ ∃ψ:A→(Fin 3→ℝ),ψ 0=0∧ContDiffAt ℝ ⊤ ψ 0∧
      ∀ r0 : ℝ, 0 < r0 → r0 ≤ rad → (∀ᶠ a in 𝓝 (0:A),rawTopOriginalCenter432 G r0 (Unew a) y=actualFrameExpGroup (ψ a)∧rawTopOriginalCenterCondition432 G r0 (Unew a) y (rawTopOriginalCenter432 G r0 (Unew a) y)):=by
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
  exact rawTopOriginalCenterPhysicalAllSmallCondition432 G V 0 y h0 hQ

theorem actualOldNativeRawCenterFlatAllSitesCondition432(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let U0:=fun (_:Link N.val)=>(1:SU2)
    let Unew:=actualOldPhysicalInsertedField432 U0
    ∃rad:ℝ,0<rad∧∃ψ:Site M.val→A→(Fin 3→ℝ),
      (∀y,ψ y 0=0)∧(∀y,ContDiffAt ℝ ⊤ (ψ y) 0)∧
      (∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (Unew a) y=actualFrameExpGroup (ψ y a)∧rawTopOriginalCenterCondition432 G rad (Unew a) y (rawTopOriginalCenter432 G rad (Unew a) y)):=by
  classical
  let V:=actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1)
  have h:∀y:Site M.val,∃rad:ℝ,0<rad ∧ ∃ψ:A→(Fin 3→ℝ),ψ 0=0∧ContDiffAt ℝ ⊤ ψ 0∧
      ∀ r0 : ℝ, 0 < r0 → r0 ≤ rad → (∀ᶠ a in 𝓝 (0:A),rawTopOriginalCenter432 G r0 (V a) y=actualFrameExpGroup (ψ a)∧rawTopOriginalCenterCondition432 G r0 (V a) y (rawTopOriginalCenter432 G r0 (V a) y)):=
    fun y=>actualOldNativeRawCenterFlatAllSmallCondition432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall
  choose radius hr ψ hz hψ he using h
  obtain ⟨y0,_,hy0⟩:=Finset.exists_min_image (Finset.univ:Finset (Site M.val)) radius Finset.univ_nonempty
  refine ⟨radius y0,hr y0,ψ,hz,hψ,?_⟩
  rw [Filter.eventually_all]
  exact fun y=>he y (radius y0) (hr y0) (hy0 y (Finset.mem_univ y))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawCenterFlatAllSmallCondition432

#print axioms Step17Source.Occupied.Marked.actualOldNativeRawCenterFlatAllSitesCondition432
