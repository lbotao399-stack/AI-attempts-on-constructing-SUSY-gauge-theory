import Step05ActualNativeChosenLogMultivariateSmooth432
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

theorem actualOldNativeRawRootedPhysicalSmooth432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hOK:rawSiteOK432 G U y)(i:I)(j k:Fin 2):
    ContDiffAt ℝ ⊤ (fun t:A=>fundamental (rawRootedMin432 G (Ut t) y i) j k) 0:=by
  classical
  let h:=fun t:A=>Classical.choose (actualOldCompactFrameMinExists432 (actualOldOrderedCompactBasedPair432 (Ut t) Wt) (fun _=>1/24))
  have hm:∀t q,totalCost (actualOldOrderedCompactBasedPair432 (Ut t) Wt) (fun _=>1/24) (h t)≤
      totalCost (actualOldOrderedCompactBasedPair432 (Ut t) Wt) (fun _=>1/24) q:=
    fun t=>Classical.choose_spec (actualOldCompactFrameMinExists432 (actualOldOrderedCompactBasedPair432 (Ut t) Wt) (fun _=>1/24))
  let c:=fun t:A=>Classical.choose (actualOldCompactMeanAngleMinExists432 (h t))
  have hcm:∀t q,actualOldCompactMeanAngleCost432 (h t) (c t)≤actualOldCompactMeanAngleCost432 (h t) q:=
    fun t=>Classical.choose_spec (actualOldCompactMeanAngleMinExists432 (h t))
  let z:=fun t:A=>fun p:FrameSlot I=>actualOldCompactLogVector432 (c t*h t p.1) p.2
  have hz:ContDiffAt ℝ ⊤ z 0:=actualOldNativeChosenLogMultivariateSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U y hδ hsmall hOK h c hm hcm
  have hOKevent:∀ᶠ t in 𝓝 (0:A),rawSiteOK432 G (Ut t) y:=by
    have hopen:IsOpen {U:Config N.val|rawSiteOK432 G U y}:=
      actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    exact (actualOldPhysicalInsertedFieldContinuous432 U).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simpa [actualOldPhysicalInsertedFieldZero432] using hOK))
  have hSource:ContDiffAt ℝ ⊤ (fun t:A=>actualFirstProtectedRootFrameMatrix432 U r T.lift σ t (z t) T.r0 i j k) 0:=by
    change ContDiffAt ℝ ⊤ ((fun az:A×FrameVec I=>actualFirstProtectedRootFrameMatrix432 U r T.lift σ az.1 az.2 T.r0 i j k) ∘
      (fun t:A=>(t,z t))) 0
    exact (actualOldProtectedRootFrameEntrySmooth432 U r T.lift σ T.r0 i j k).contDiffAt.comp _ (contDiffAt_id.prodMk hz)
  apply hSource.congr_of_eventuallyEq
  filter_upwards [hOKevent] with t ht
  have hspec:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hspec.2.2.1 δF hδ hsmall
  have hu:=actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (Ut t) y hδ actualOldNativeRawBorelUniformRadius432 hερ hsm hBρ hBπ (hspec.2.2.2 I) ht
  have hmin:=actualOldNativeChosenLogBasedMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (Ut t) y hδ hsmall ht (h t) (c t) (hm t) (hcm t)
  let aa:Site M.val→TagA:=fun _=>Classical.choice inferInstance
  have he:=actualOldNativeRawSelectedFrameFromBasedLogs432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    aa (Ut t) y (z t) hmin ht hu i
  rw [show rawSelectedFrame432 G (Ut t) aa y i=rawRootedMin432 G (Ut t) y i from by simp [rawSelectedFrame432,ht]] at he
  rw [he]
  simp only [fund_mul,actualFrameExpGroupMatrix,actualFirstProtectedRootFrameMatrix432]
  unfold rawRoot432
  rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
  rw [←actualOldRawFramePathGroupAtZero432,actualOldPhysicalPathGroupInsertion432,actualFramePathGroupRead432]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawRootedPhysicalSmooth432
