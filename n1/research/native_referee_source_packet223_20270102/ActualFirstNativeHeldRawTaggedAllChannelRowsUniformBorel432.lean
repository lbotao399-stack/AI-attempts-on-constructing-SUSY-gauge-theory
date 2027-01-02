import ActualFirstNativeRawTaggedAllChannelRowsBorel432
import ActualFirstNativeRawTaggedBorel432
import ActualFirstNativeFieldToPaper432
import ActualOldNativeHeldRawFieldBorel432
import ActualOldReverseRawPredictorBondMeasurable432
import ActualOldNativeRawUniformPredictorLikelihoodBorel432
/-! Literal original first all H signed raw input bank, with one actual
positive Q from the same shared first protected site table and tags.
Same actual raw U, copied Ubar and coarse W; every signed channel
uses their true signed physical pullback. No reselected Q per H. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+) (step:ActualOrdinaryHistoryStep) (hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N) (cutOut:Paper.Lattice M)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I := I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val → TagA → I×FrameOrder)
variable (member:Link M.val → TagB → I)
variable (decode:Link M.val → (Fin step.J → Fin 4 → Fin step.L) → TagB)
variable (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4 → Fin step.L) := ⟨fun _=>⟨0,step.hL⟩⟩
variable (hard:ActualHardRowConstants) (soft:ActualFirstSoftConstants)
variable (v:ActualPhysicalRowScalars)
variable {Iraw Rraw:Type}[Fintype Iraw][DecidableEq Iraw][Fintype Rraw]
variable (win:Windows Iraw (Link (N*2).val×Fin 3))
variable (A:XuGap.Sprint19.Rows (Link (N*2).val×Fin 3) Rraw)
variable (y:ℝ) (Ubar UF:Config (N*2).val) (frozen:Link (N*2).val → Bool)
variable (used:Finset Iraw) (unused:Iraw → ℝ) (W:Config M.val)
variable (a:Site M.val → TagA) (b:Link M.val → TagB) (hδ:δQ≤1) (R:ℕ)
local notation "Geom" => actualOldNativeRawSharedSiteGeometry432 (step := step) (hNM := hNM) T
  axialDecode member decode δF δQ Cn
local notation "Uheld" => fun z:used → ℝ=>actualHeldNativeField win A (Real.sqrt y)⁻¹ Ubar UF frozen
  (actualHeldCompletion used z unused)

/-- The literal first all-channel input of the same completed used
coordinate Gaussian field. Neither a second physical field nor a new
fitted chart is introduced by entering the original Paper gauge type. -/
theorem actualFirstNativeHeldRawTaggedAllChannelRowsUniformBorel432
    (h:ActualFirstSignedChannel432)
    (hδF:0≤δF) (hThreshold:δF≤actualOldNativeUniformDeltaF432):
    ActualRowsFieldsBorel432 (fun z:used → ℝ=>
      (actualFirstNativeRawTaggedAllChannelInput432 N M step hNM cutF cutN cutOut T
        axialDecode member decode δF δQ Cn hard soft v
        (actualFirstNativeFieldToPaper432 (N*2) cutF (Uheld z))
        (actualFirstNativeFieldToPaper432 (N*2) cutF Ubar)
        (actualFirstNativeFieldToPaper432 M cutOut W) a b hδ R h).eval) := by
  have hBorel := actualOldNativeRawUniformPredictorLikelihoodBorel432 (hNM := hNM) T
    axialDecode member decode δF δQ Cn a b hδ hδF hThreshold
  have hU:Measurable (fun z:used → ℝ=>sourceConfig (N*2) cutF
      (actualFirstNativeFieldToPaper432 (N*2) cutF (Uheld z))) := by
    simp_rw [actualFirstNativeFieldSourceInverse432]
    exact actualOldNativeHeldUsedRawFieldBorel432 win A y Ubar UF frozen used unused
  exact actualFirstNativeRawTaggedAllChannelRowsBorel432 N M step hNM cutF cutN cutOut T
    axialDecode member decode δF δQ Cn hard soft v
    (fun z=>actualFirstNativeFieldToPaper432 (N*2) cutF (Uheld z))
    (actualFirstNativeFieldToPaper432 (N*2) cutF Ubar)
    (actualFirstNativeFieldToPaper432 M cutOut W) a b hδ R h hU hBorel.1
theorem actualFirstNativeHeldRawTaggedLikelihoodUniformBorel432
    (hδF:0≤δF) (hThreshold:δF≤actualOldNativeUniformDeltaF432)
    (hδQ:δQ≤1) (k:ActualReferenceTag M):
    Measurable (fun z:used → ℝ=>actualFirstNativeRawTaggedLikelihood432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn
      (actualFirstNativeFieldToPaper432 (N*2) cutF (Uheld z)) a b k) := by
  have hBorel := actualOldNativeRawUniformPredictorLikelihoodBorel432 (hNM := hNM) T
    axialDecode member decode δF δQ Cn a b hδQ hδF hThreshold
  have hU:Measurable (fun z:used → ℝ=>sourceConfig (N*2) cutF
      (actualFirstNativeFieldToPaper432 (N*2) cutF (Uheld z))) := by
    simp_rw [actualFirstNativeFieldSourceInverse432]
    exact actualOldNativeHeldUsedRawFieldBorel432 win A y Ubar UF frozen used unused
  exact actualFirstNativeRawTaggedLikelihoodBorel432 N M step hNM cutF cutN T
    axialDecode member decode δF δQ Cn
    (fun z=>actualFirstNativeFieldToPaper432 (N*2) cutF (Uheld z)) a b hU hBorel.2 k

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHeldRawTaggedAllChannelRowsUniformBorel432

#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHeldRawTaggedLikelihoodUniformBorel432
