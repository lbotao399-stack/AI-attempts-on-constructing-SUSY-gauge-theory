import Step05ActualNativeFixedSampleCenterReentry432
import Step05ActualNativeRawCenterFlatAllSitesCondition432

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

theorem rawTopNativeActualFixedSampleCenterAllSites432(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let U0:=fun (_:Link N.val)=>(1:SU2)
    let V:=actualOldPhysicalInsertedField432 U0
    ∃rad:ℝ,0<rad ∧ ∃φ:((Fin step.J→(Fin 4→Fin step.L))→(Fin 3→ℝ))→(Fin 3→ℝ),
      φ 0=0∧ContDiffAt ℝ ⊤ φ 0∧
      let ell:=fun y:Site M.val=>fun a:A=>fun d:Fin step.J→(Fin 4→Fin step.L)=>
        actualOldCompactLogVector432 (rawRootedMin432 G (V a) y (rawTopOriginalCenterSample432 G y d))
      (∀y,ell y 0=0∧ContDiffAt ℝ ⊤ (ell y) 0)∧
      (∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (φ (ell y a))∧
        rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y)):=by
  intro U0 V
  let D:=Fin step.J→(Fin 4→Fin step.L)
  obtain ⟨rad,hr,φ,hφ0,hφ,hU⟩:=rawTopNativeFixedSampleCenter432 (D:=D)
  refine ⟨rad,hr,φ,hφ0,hφ,?_⟩
  let ell:=fun y:Site M.val=>fun a:A=>fun d:D=>actualOldCompactLogVector432
    (rawRootedMin432 G (V a) y (rawTopOriginalCenterSample432 G y d))
  have hs(y:Site M.val):ell y 0=0∧ContDiffAt ℝ ⊤ (ell y) 0∧∀ᶠ a in 𝓝 (0:A),
      rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (φ (ell y a))∧
        rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y):=by
    have h0:∀d:D,rawRootedMin432 G (V 0) y (rawTopOriginalCenterSample432 G y d)=1:=by
      intro d
      rw [show V 0=U0 from actualOldPhysicalInsertedFieldZero432 U0]
      exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall _
    have hOK:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
    have hQ:∀d:D,∀i j:Fin 2,ContDiffAt ℝ ⊤
        (fun a:A=>fundamental (rawRootedMin432 G (V a) y (rawTopOriginalCenterSample432 G y d)) i j) 0:=by
      intro d i j
      exact actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 y
        hδ.le hsmall hOK (rawTopOriginalCenterSample432 G y d) i j
    exact rawTopNativeFixedSampleCenterPhysicalReentry432 G rad φ hU V 0 y h0 hQ
  exact ⟨fun y=>⟨(hs y).1,(hs y).2.1⟩,eventually_all.2 (fun y=>(hs y).2.2)⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFixedSampleCenterAllSites432
