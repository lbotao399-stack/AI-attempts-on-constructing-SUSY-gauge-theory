import ActualOldNativeAllChannelFrozenProfile432
/-! Original frozen vector reads exactly the same actual stored UF
link and its literal copied coarse link. Actual frozen geometry gate
and compact log/profile unchanged. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance b1FreezeLocalN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1FreezeLocalM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1FreezeLocalMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}
theorem actualOldNativeCanonicalFrozenVecValueLocal432(L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (tree:Link N.val→Bool)(V W:Config M.val)(UF WF:Config N.val)(dchart cfrozen t:ℝ)(χ:ℝ→ℝ)
    (q:ActualOldOrdinaryNativeCol432 N)(h:UF q.1=WF q.1)
    (hV:V (physicalParent (m:=M.val) L q.1.1,q.1.2)=W (physicalParent (m:=M.val) L q.1.1,q.1.2)):
    actualOldNativeCanonicalFrozenVec432 L sites r tree V UF dchart cfrozen t χ q=
      actualOldNativeCanonicalFrozenVec432 L sites r tree W WF dchart cfrozen t χ q:=by
  have hcopy:centeredReplica L V q.1=centeredReplica L W q.1:=by
    unfold centeredReplica
    rw [hV]
  unfold actualOldNativeCanonicalFrozenVec432 actualOldNativeFrozenRawLogVec432
  rw [h,hcopy]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFrozenVecValueLocal432
