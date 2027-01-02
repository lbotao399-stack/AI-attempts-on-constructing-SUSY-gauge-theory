import B7ActualOldOrdinarySharedReferenceTable432
import ActualOldNativeAllChannelLiteralT0Chosen432
import ActualOldNativeAllChannelLiteralT0Borel432
import ActualOldNativeAllChannelLiteralT0SignedPredictor432

/-! Original literal chosen physical T0, reentered into the old
Paper-copied shared-reference table required by the fresh gauge
compiler. The exact native/Paper copied-field coordinate seam is
kept as a literal equality; do not substitute an arbitrary table.
Source candidate, not native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (cutF:Paper.Lattice N)(V:Config M.val)
variable (order:Site M.val→FrameOrder)
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "H" => ActualFirstSignedChannel432
local notation "T" => actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M)
  (step:=step) (hNM:=hNM) order

def actualCorrectedLiteralCopiedFieldSeamJan02 : Prop :=
  ∀ h:H,actualOldOrdinarySignedCopyNative432 step cutF V h=
    actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h

def actualCorrectedLiteralT0ReferenceJan02
    (hs:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V) :
    ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V where
  sites h:=actualOldNativeAffineChosenTable432 (step:=step) (hNM:=hNM) T V h
  stationary h y:=by
    rw [hs h]
    exact (actualOldNativeAllChannelLiteralT0Chosen432 (step:=step) (hNM:=hNM) order V h y).2.2

theorem actualCorrectedLiteralT0MemberJan02
    (hs:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V)
    (h:H)(d:ActualFirstVariableOffsetChoice step.L step.J):
    ((actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF V order hs).sites h).member d =
      (actualOldNativeT0BondDecode432 step.L step.J d).val := by
  rfl

end
end Step17Source.Occupied.Marked
