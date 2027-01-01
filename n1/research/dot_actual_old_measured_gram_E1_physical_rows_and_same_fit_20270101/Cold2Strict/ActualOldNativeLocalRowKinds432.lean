import ActualOldNativeOriginalRowPatchOutside432

/-! Exactly every row of original all-color local selected
Poincare patch is direct fine slot0 or noise identity channel.
Used by actual fixed-stage physical row numeric reentry. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
variable {H:Type}[DecidableEq H]
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq RT:=Classical.decEq _

theorem actualOldNativeLocalRowKinds432(hL:0<L)(hNM:N.val=L*M.val)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(e:Link N.val)(a:RT)
    (ha:a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 e):
    (∃f:RegisteredFace N.val,∃c:Fin 3,a=(h0,.inl (f,0,c)))∨
      (∃b:Link M.val,∃c:Fin 3,a=(h0,.inr (b,c))) :=by
  obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp ha
  unfold actualOldNativeSelectedPhysicalRowPatch432 at hc
  split at hc
  · rcases Finset.mem_insert.mp hc with he|he
    · exact Or.inr ⟨_,c,he⟩
    · obtain ⟨f,_,heq⟩:=Finset.mem_map.mp he
      exact Or.inl ⟨f,c,heq.symm⟩
  · obtain ⟨f,_,heq⟩:=Finset.mem_map.mp hc
    exact Or.inl ⟨f,c,heq.symm⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalRowKinds432
