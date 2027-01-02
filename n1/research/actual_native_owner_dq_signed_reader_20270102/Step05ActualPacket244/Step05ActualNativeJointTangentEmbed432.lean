import Step05ActualNativeActualEmitterTensorForceReceiver432
import Step05ActualNativeJointAllCellShell432

/-! The exact original joint fine/frame tangent is the subset of
the complete all-strike input, excluding only the given external
coarse B. Its native anchor is exactly the all-strike anchor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)
local instance jointEmbedN:NeZero N.val:=⟨N.ne_zero⟩
local instance jointEmbedM:NeZero M.val:=⟨M.ne_zero⟩
local notation "Y"=>RawTopOriginalJointTangent432 N M
local notation "W"=>RawTopNativeJointAllSlot432 N M

def rawTopNativeJointTangentEmbed432:Y↪W:=
  ⟨rawTopNativeJointTangentSlot432 (N:=N) (M:=M),by
    intro x y h
    cases x <;> cases y <;> simp_all [rawTopNativeJointTangentSlot432]⟩

theorem rawTopNativeJointTangentAnchorEq432(L:ℕ)(p:Y):
    rawTopNativeJointAllAnchor432 (N:=N) (M:=M) L (rawTopNativeJointTangentEmbed432 N M p)=
      rawTopNativeJointAnchor432 (N:=N) (M:=M) L p:=by
  cases p <;>rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointTangentAnchorEq432
