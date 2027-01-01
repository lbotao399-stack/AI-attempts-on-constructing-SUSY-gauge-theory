import ActualOldNativeOrderedRowAnchorRebind432
import ActualOldNativePhysicalParentMetricUnified432
import ActualOldNativeFineCenterCore432
import ActualOldNativePhysicalRootTransferFull432
/-! Actual p118 weighted Gram/source root type is the original
physical column roster. Represent a physical row anchor by one
literal centered fine link/color label; only its physical parent
metric is used (no assertion it is active or a selected source).
Exact physical root equality, not a surrogate row metric. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851
open scoped Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualOldNativePhysicalAnchorColumn432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(z:NativeSite M.val):ActualOldDirectCol432 N:=
  ((fineCenter step.L step.hL hNM (fromNativeSite z),0),0)

theorem actualOldNativePhysicalAnchorColumnParent432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(z:NativeSite M.val):
    actualOldNativePhysicalColumnAnchor432 N M step.L
      (actualOldNativePhysicalAnchorColumn432 step hNM z)=z:=by
  rw [actualOldNativeOrderedPhysicalColumnAnchor432 step]
  unfold actualOldNativePhysicalAnchorColumn432
  dsimp only
  rw [fineCenterParent]
  funext j;exact fromNativeSiteCoord z j

def actualOldNativeOrderedGramRowAnchor432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:ActualOldNativeAllChannelInputRow432 N M):ActualOldDirectCol432 N:=
  actualOldNativePhysicalAnchorColumn432 step hNM (actualOldNativeAllChannelRowAnchor432 N M step.L q)

theorem actualOldNativeOrderedGramRowAnchorParent432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:ActualOldNativeAllChannelInputRow432 N M):
    actualOldNativePhysicalColumnAnchor432 N M step.L (actualOldNativeOrderedGramRowAnchor432 step hNM q)=
      actualOldNativeAllChannelRowAnchor432 N M step.L q:=
  actualOldNativePhysicalAnchorColumnParent432 step hNM _

theorem actualOldNativeOrderedGramRowAnchorDist432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N):
    actualOldNativeColumnDist432 N M step.L (actualOldNativeOrderedGramRowAnchor432 step hNM q) p=
      dist (actualOldNativeAllChannelRowAnchor432 N M step.L q) (actualOldNativePhysicalColumnAnchor432 N M step.L p):=by
  change dist (actualOldNativePhysicalColumnAnchor432 N M step.L (actualOldNativeOrderedGramRowAnchor432 step hNM q))
    (actualOldNativePhysicalColumnAnchor432 N M step.L p)=_
  rw [actualOldNativeOrderedGramRowAnchorParent432 step hNM]

theorem actualOldNativeOrderedGramRootTransfer432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(o:NativeSite M.val)(P k:ℕ)
    (q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N):
    (actualOldNativeRootWeight432 o (actualOldNativePhysicalColumnAnchor432 N M step.L
      (actualOldNativeOrderedGramRowAnchor432 step hNM q)) P)^k≤
      (actualOldNativeRootWeight432 o (actualOldNativePhysicalColumnAnchor432 N M step.L p) P)^k*
      (1+actualOldNativeColumnDist432 N M step.L (actualOldNativeOrderedGramRowAnchor432 step hNM q) p)^(P*k):=by
  rw [actualOldNativeOrderedGramRowAnchorParent432 step hNM,actualOldNativeOrderedGramRowAnchorDist432 step hNM]
  have h:=actualOldNativePhysicalRootTransferFull432 o
    (actualOldNativePhysicalColumnAnchor432 N M step.L p) (actualOldNativeAllChannelRowAnchor432 N M step.L q)
    P k k le_rfl
  simpa [dist_comm] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalAnchorColumnParent432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedGramRowAnchorDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedGramRootTransfer432
