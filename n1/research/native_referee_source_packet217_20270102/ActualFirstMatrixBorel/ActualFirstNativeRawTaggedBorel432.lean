import ActualFirstNativeRawTaggedNoiseRead432
import ActualFirstNativeRawTaggedLikelihoodRead432
import ActualFirstRawMIDFromNativeMeasurable432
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
variable (N M:ℕ+)(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "Geometry" => (actualOldNativeRawSharedSiteGeometry432 (step:=step) (hNM:=hNM) T
  axialDecode member decode δF δQ Cn)

variable (U:Z→Paper.GaugeField (N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)

theorem actualFirstNativeRawTaggedNoiseBorel432(hδ:δQ≤1)
    (hU:Measurable (fun z=>sourceConfig (N*2) cutF (U z)))
    (hQ:Measurable (fun Umid:Config N.val=>rawPredictor432 Geometry Umid a b hδ)):
    Measurable (fun z=>actualFirstNativeRawTaggedNoise432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn (U z) a b hδ):=
  hQ.comp (actualFirstRawMIDFromNativeMeasurable432 N cutF cutN U hU)

theorem actualFirstNativeRawTaggedLikelihoodBorel432
    (hU:Measurable (fun z=>sourceConfig (N*2) cutF (U z)))
    (hLike:∀l:Site M.val×Option (Fin 4),Measurable (fun Umid:Config N.val=>
      actualOldNativeRawReverseLikelihood432 Geometry Umid a b l))
    (k:ActualReferenceTag M):
    Measurable (fun z=>actualFirstNativeRawTaggedLikelihood432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn (U z) a b k):=by
  have hm:=actualFirstRawMIDFromNativeMeasurable432 N cutF cutN U hU
  cases k with
  | tree y=>exact measurable_const
  | frame y=>exact (hLike (fromNativeSite y,none)).comp hm
  | connector y j=>exact (hLike (fromNativeSite y,some j)).comp hm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedNoiseBorel432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedLikelihoodBorel432

