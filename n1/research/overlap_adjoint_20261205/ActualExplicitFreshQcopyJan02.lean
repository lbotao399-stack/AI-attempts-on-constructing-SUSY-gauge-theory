import ActualExplicitOuterSampleChartJan02
import ActualCorrectedLiteralT0ReferenceJan02
import ActualOldNativeRawSharedSiteGeometry432
import ActualNativePaperSelectedRowsJan02

/-! Fresh original copied predictor from the exact documented total
rawPredictor432, at the actual centered replica of the same V and
the actual sample's site, bond and frame-order tags. On a strict
weak bond this is its original normalized connector mean. On a
failed site or bond it is the original axial/selected-connector
fallback already used by rawPredictor432, not new identity or a
globally nonzero normalization requirement. Use before fit only;
do not overwrite an existing Qcopy. Source-only pending replay. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualCompleteRepairTreeLiftSeamSource XuGap.ActualReplicaPlaquette851
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{TagA TagB Pad:Type}
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(V:Config M.val)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "Tn"=>actualOldNativeAllChannelLiteralT0432 (N:=N)(M:=M)(step:=step)(hNM:=hNM)
  (actualExplicitOuterSampleFrameOrderJan02 sample)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "a"=>actualExplicitOuterSampleSiteTagJan02 sample
local notation "b"=>actualExplicitOuterSampleBondTagJan02 sample
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
  (Tn actualFirstIdentityChannel432) axialDecode member decode δF δQ Cn

def actualExplicitFreshQcopyJan02:Config M.val:=
  rawPredictor432 G Ubar a b hδQ

theorem actualExplicitFreshQcopyAtPhysicalStoredJan02(e:Link M.val):
    actualExplicitFreshQcopyJan02 sample step hNM V axialDecode member decode δF δQ Cn hδQ e=
      rawPredictor432 G Ubar a b hδQ e:=rfl

-- The exact master selected receipt is immediate on the true
-- fresh source, including all signed stored representatives.
theorem actualExplicitFreshQcopySelectedJan02(h:ActualFirstSignedChannel432)(e:Link M.val):
    let p:=actualOldNativeAffineSignedStored432 h e
    actualExplicitFreshQcopyJan02 sample step hNM V axialDecode member decode δF δQ Cn hδQ p=
      rawPredictor432 G Ubar a b hδQ p:=rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualExplicitFreshQcopyAtPhysicalStoredJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitFreshQcopySelectedJan02
