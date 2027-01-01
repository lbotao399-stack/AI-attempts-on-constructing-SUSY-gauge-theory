import Step05ActualNativeFineGaugeAnchor432
import Step05ActualNativeJointCellEquiv432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance jShellN:NeZero N.val:=⟨N.ne_zero⟩
local instance jShellM:NeZero M.val:=⟨M.ne_zero⟩
local instance jShellMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "Y" => RawTopOriginalJointTangent432 N M

def rawTopNativeJointAnchor432(L:ℕ):Y→NativeSite M.val:=
  Sum.elim (rawTopNativeFineSlotAnchor432 N M L) (fun y=>toNativeSite y.1)

theorem rawTopNativeJointCellAnchor432(p:Y):
    rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p=
      ((rawTopNativeJointCellEquiv432 (hNM:=hNM)) p).1:=by
  cases p with
  | inl x=>
    rcases x with ⟨⟨x,j⟩,c⟩
    change nativeCenteredParent (m:=M.val) step.L x=_
    change _=actualOldNativeSiteEquiv432 M ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent (m:=M.val) step.L x))
    rw [Equiv.apply_symm_apply]
  | inr x=>rfl


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointCellAnchor432
