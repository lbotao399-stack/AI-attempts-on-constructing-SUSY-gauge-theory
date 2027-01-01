import Step05ActualNativeRectangularWeightedAdd432
import Step05ActualNativeJointCellShell432
import Step05ReboundOriginalL0Core432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance pfWeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance pfWeightM:NeZero M.val:=⟨M.ne_zero⟩
local instance pfWeightMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativePfineWeightedCap432(L:ℕ)(ρ:ℝ):
    rawTopNativeRectCap432 (rawTopNativeFineSlotAnchor432 N M L) (rawTopNativeJointAnchor432 (N:=N) (M:=M) L) ρ
      (rawTopOriginalPfine432 N M) 1:=by
  classical
  have h(e:RawTopOriginalFineSlot432 N)(j:RawTopOriginalJointTangent432 N M):
      rawTopNativeRectWeight432 (rawTopNativeFineSlotAnchor432 N M L) (rawTopNativeJointAnchor432 (N:=N) (M:=M) L) ρ
      (rawTopOriginalPfine432 N M) e j=(if j=.inl e then 1 else 0):=by
    unfold rawTopNativeRectWeight432 rawTopOriginalPfine432
    by_cases hj:j=.inl e
    · subst j;simp [rawTopNativeJointAnchor432]
    · simp [hj]
  refine ⟨by norm_num,?_,?_⟩
  · intro e;simp_rw [h];simp
  · intro j
    cases j with
    | inl e=>simp_rw [h];simp
    | inr y=>simp_rw [h];simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePfineWeightedCap432
