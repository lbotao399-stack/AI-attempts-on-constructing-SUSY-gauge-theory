import ActualOldNativeRawSixFiniteGauge432
import ActualOldNativeMandatoryRawActionCore432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeAffineSignedWeakGauge432
import ActualOldNativeRawLocalTreePredictorInvariant432
/-! Actual complete all-H raw six-row scalar from the original finite
physical cuts is invariant in the original local tree gauge. Exact
signed field gauge at positive and inverse predecessor links, and
same literal Q invariant by actual root1. No Pauli profile coordinate
cut is asserted gauge invariant before tree quotient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualEnergyOccurrence851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1AllRawGaugeNW9451:NeZero N.val:=⟨N.ne_zero⟩
local instance b1AllRawGaugeMW9451:NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1AllRawGaugeNEW9451:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
 (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
 (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Draw"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
 a β hδQ steps row v cut

theorem actualOldNativeAllChannelRawActionGauge432(g:Site N.val→SU2)(U:Config N.val)(w:H→ℝ)
    (hQ:rawPredictor432 G (actualOldLocalGaugeField432 g U) a β hδQ=rawPredictor432 G U a β hδQ):
    actualOldNativeMandatoryRawAction432 (Draw (actualOldLocalGaugeField432 g U)) w=
      actualOldNativeMandatoryRawAction432 (Draw U) w:=by
  unfold actualOldNativeMandatoryRawAction432
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun z:ℝ=>w h*z)
  have hSigned:actualOldNativeAffineSignedField432 (actualOldLocalGaugeField432 g U) h=
      actualOldLocalGaugeField432 (g∘actualOldNativeAffineSignedSite432 h) (actualOldNativeAffineSignedField432 U h):=by
    funext e
    exact (actualOldNativeAffineSignedGaugeField432 h U g e).symm
  unfold actualOldNativeAllChannelMovingEnergy432 actualOldNativeAllChannelMovingInput432
  rw [hSigned,hQ]
  exact actualOldNativeRegisteredRawSixGauge432 S step row v
    (actualOldNativeAffineSignedField432 U h) (actualOldNativeAffineSignedField432 Ubar h)
    (actualOldNativeAffineSignedField432 V h)
    (actualOldNativeAffineSignedField432 (rawPredictor432 G U a β hδQ) h) cut
    (g∘actualOldNativeAffineSignedSite432 h)

theorem actualOldNativeAllChannelTreeRawActionGauge432(tag:Site M.val→FrameOrder)(U:Config N.val)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeUniformDeltaF432)(w:H→ℝ):
    actualOldNativeMandatoryRawAction432
      (Draw (actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)) w=
      actualOldNativeMandatoryRawAction432 (Draw U) w:=
  actualOldNativeAllChannelRawActionGauge432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U w
    (actualOldNativeRawLocalTreePredictorInvariant432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
      tag U a β hδQ hF hFsmall)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawActionGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelTreeRawActionGauge432
