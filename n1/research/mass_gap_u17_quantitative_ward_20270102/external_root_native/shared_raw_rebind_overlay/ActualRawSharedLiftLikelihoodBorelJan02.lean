import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualOldNativeRawReverseLikelihoodBorel432
import ActualOldNativeRawReverseLikelihoodKeys432

/-! Exact old current master shared predictor wrapper, in the
one staged common source environment. The literal held map U
is composed with the strict native fixed-tag Borel theorem,
not a separately supplied likelihood function. Native replay
pending for this new adapter. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open MeasureTheory
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
variable {Z:Type*}[MeasurableSpace Z]
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn

theorem actualRawSharedLiftLikelihoodBorelJan02
    (U:Z→Config N.val)(hU:Measurable U)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (l:ActualOldNativeReverseLikelihoodKey432 M.val):
    Measurable (fun z=>actualOldNativeRawReverseLikelihoodKey432 G (U z) a b l):=by
  rw [actualOldRawSharedLiftPredictorNativeEqJan02 T axialDecode member decode δF δQ Cn]
  unfold actualOldNativeRawReverseLikelihoodKey432
  exact (actualOldNativeRawReverseLikelihoodBorel432 (hNM:=hNM)
    (T.sites actualFirstIdentityChannel432) axialDecode member decode δF δQ Cn
    a b hδF hF (fromNativeSite l.1,l.2)).comp hU

end
end Step17Source.Occupied.Marked
