import ActualFirstNativeRawTaggedBorel432
import ActualOldNativeRawUniformPredictorLikelihoodBorel432
/-! FIRST raw Q on the same original shared protected physical site
table and step.L/J tag geometry. The live MID field is the literal
two-hard-link raw product, not the copied chosen frame. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z:Type}[MeasurableSpace Z]
variable (N M:ℕ+) (step:ActualOrdinaryHistoryStep) (hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N)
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
local notation "Geometry" => (actualOldNativeRawSharedSiteGeometry432 (step := step) (hNM := hNM) T
  axialDecode member decode δF δQ Cn)

variable (U:Z → Paper.GaugeField (N*2)) (a:Site M.val → TagA) (b:Link M.val → TagB)

theorem actualFirstNativeRawUniformTaggedBorel432(hδ:δQ≤1) (hδF:0≤δF)
    (hThreshold:δF≤actualOldNativeUniformDeltaF432)
    (hU:Measurable (fun z=>sourceConfig (N*2) cutF (U z))):
    Measurable (fun z=>actualFirstNativeRawTaggedNoise432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn (U z) a b hδ)∧
    (∀k:ActualReferenceTag M,Measurable (fun z=>actualFirstNativeRawTaggedLikelihood432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn (U z) a b k)) := by
  have hb := actualOldNativeRawUniformPredictorLikelihoodBorel432 (hNM := hNM) T
    axialDecode member decode δF δQ Cn a b hδ hδF hThreshold
  exact ⟨actualFirstNativeRawTaggedNoiseBorel432 N M step hNM cutF cutN T
    axialDecode member decode δF δQ Cn U a b hδ hU hb.1,
    fun k=>actualFirstNativeRawTaggedLikelihoodBorel432 N M step hNM cutF cutN T
      axialDecode member decode δF δQ Cn U a b hU hb.2 k⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawUniformTaggedBorel432
