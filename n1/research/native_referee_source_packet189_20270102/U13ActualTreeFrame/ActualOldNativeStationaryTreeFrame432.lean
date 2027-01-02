import ActualOldNativeRawLocalTreePredictorInvariant432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p529NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p529MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p529NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

def actualOldNativeStationaryTreeFrame432(tag:Site M.val→FrameOrder)(U:Config N.val)(F:Site M.val→SU2)(x:Site N.val):SU2 :=
  F (physicalParent (m:=M.val) step.L x)*actualOldNativeRawLocalTreeGauge432 step hNM tag U x

theorem actualOldNativeStationaryTreeFrameCenter432(tag:Site M.val→FrameOrder)(U:Config N.val)(F:Site M.val→SU2)(y:Site M.val):
    actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U F (fineCenter step.L step.hL hNM y)=F y:=by
  unfold actualOldNativeStationaryTreeFrame432
  rw [fineCenterParent,actualOldNativeRawLocalTreeGaugeFineCenterOne432,mul_one]

theorem actualOldNativeStationaryTreeFrameMask432(tag:Site M.val→FrameOrder)(U:Config N.val)(F:Site M.val→SU2)(e:Link N.val)
    (he:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag e=true):
    actualOldLocalGaugeField432 (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U F) U e=1:=by
  classical
  have hR:∃x:Site N.val,e∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x):=by
    simpa [actualOldNativeRawLocalTreeMask432] using he
  obtain ⟨x,hx⟩:=hR
  obtain ⟨hp,hq⟩:=actualOldRawLocalCenteredTreeReadInternal432 step hNM tag x e hx
  unfold actualOldLocalGaugeField432 actualOldNativeStationaryTreeFrame432
  rw [hp,hq]
  calc
    _ = F (physicalParent (m:=M.val) step.L x) *
       (actualOldNativeRawLocalTreeGauge432 step hNM tag U e.1 * U e *
       (actualOldNativeRawLocalTreeGauge432 step hNM tag U (advance e.1 e.2))⁻¹) *
       (F (physicalParent (m:=M.val) step.L x))⁻¹ := by group
    _=1:=by rw [actualOldNativeRawLocalTreeGaugeMaskOne432 step hNM tag U e he]; group

theorem actualOldNativeStationaryTreeFramePredictor432(tag:Site M.val→FrameOrder)(U:Config N.val)(F:Site M.val→SU2)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδF:0≤δF)
    (hF:δF≤actualOldNativeUniformDeltaF432)(e:Link M.val):
    rawPredictor432 G (actualOldLocalGaugeField432 (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U F) U) a b hδQ e =
      F e.1 * rawPredictor432 G U a b hδQ e * (F (advance e.1 e.2))⁻¹ :=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  have h:=actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeUniformRho432 hδF hερ hsmall hBρ hBπ (hs.2.2.2 I)
      (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U F) U a b hδQ e
  rw [actualOldNativeStationaryTreeFrameCenter432,actualOldNativeStationaryTreeFrameCenter432] at h
  exact h

theorem actualOldNativeStationaryTreeFrameSection432(tag:Site M.val→FrameOrder)(U:Config N.val)
    (hTree:∀e,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag e=true→U e=1):
    actualOldLocalGaugeField432 (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U (fun _=>1)) U=U:=by
  have ht:=actualOldNativeRawLocalTreeGaugeDepends432 step hNM tag U (fun _=>1) hTree
  have hOne (r:Site N.val)(p:List Step):signedTransport (fun _=> (1:SU2)) r p=1 := by
    induction p generalizing r with
    | nil=>rfl
    | cons s p ih=>cases s <;> simp [signedTransport,stepUnit,stepEnd,ih]
  have hg:∀x,actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag U (fun _=>1) x=1:=by
    intro x
    unfold actualOldNativeStationaryTreeFrame432
    rw [ht]
    simp [actualOldNativeRawLocalTreeGauge432,hOne]
  funext e
  unfold actualOldLocalGaugeField432
  simp [hg]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeFrameCenter432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeFrameMask432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeFramePredictor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeFrameSection432
