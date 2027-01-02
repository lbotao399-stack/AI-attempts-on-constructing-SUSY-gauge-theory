import ActualOldNativeStationaryTreeFrame432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p530NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p530MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p530NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

def actualOldNativeStationaryTreeLiftFine432 (g:Site N.val→SU2)(X:Config N.val):Config N.val :=
  actualOldLocalGaugeField432 (fun x=>(g x)⁻¹) X

theorem actualOldNativeStationaryTreeLiftCancel432 (g:Site N.val→SU2)(X:Config N.val):
    actualOldLocalGaugeField432 g (actualOldNativeStationaryTreeLiftFine432 g X)=X:=by
  funext e
  unfold actualOldNativeStationaryTreeLiftFine432 actualOldLocalGaugeField432
  group

theorem actualOldNativeStationaryTreeLiftAnchor432(g:Site N.val→SU2)(U:Config N.val):
    actualOldNativeStationaryTreeLiftFine432 g (actualOldLocalGaugeField432 g U)=U:=by
  funext e
  unfold actualOldNativeStationaryTreeLiftFine432 actualOldLocalGaugeField432
  group

theorem actualOldNativeStationaryTreeLiftPredictor432(tag:Site M.val→FrameOrder)(U:Config N.val)(F:Site M.val→SU2)(X:Config N.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδF:0≤δF)
    (hF:δF≤actualOldNativeUniformDeltaF432)(e:Link M.val):
    rawPredictor432 G X a b hδQ e=
      F e.1 * rawPredictor432 G
        (actualOldNativeStationaryTreeLiftFine432 (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U F) X)
         a b hδQ e * (F (advance e.1 e.2))⁻¹:=by
  let g:=actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U F
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  have h:=actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeUniformRho432 hδF hερ hsmall hBρ hBπ (hs.2.2.2 I)
      g (actualOldNativeStationaryTreeLiftFine432 g X) a b hδQ e
  rw [actualOldNativeStationaryTreeLiftCancel432] at h
  unfold g at h
  rw [actualOldNativeStationaryTreeFrameCenter432,actualOldNativeStationaryTreeFrameCenter432] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeLiftCancel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeLiftAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeLiftPredictor432
