import ActualOldNativeSharedRawFullLocal432
import ActualOldNativeRawFullReadBallCard432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
  (δF δQ Cn:ℝ)
local notation "G" => (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn)

theorem actualOldNativeSharedRawFullNativeKeyCard432
    (key:ActualOldNativeReverseLikelihoodKey432 M.val)(P:ℕ)
    (hLift:∀i k,|T.lift i k|≤(P:ℤ)):
    let D:=2*((step.L+8*P)/step.L)+3
    (actualOldNativeRawFullLikelihoodKeyReads432 G key).card≤(2*D+1)^4*(4*step.L^4):=by
  dsimp only
  exact (Finset.card_le_card (actualOldNativeSharedRawFullNativeKeyRadius432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn key P hLift)).trans
      (actualOldNativeRawFullReadBallCard432 N M step.L step.hL hNM key.1 _)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawFullNativeKeyCard432
