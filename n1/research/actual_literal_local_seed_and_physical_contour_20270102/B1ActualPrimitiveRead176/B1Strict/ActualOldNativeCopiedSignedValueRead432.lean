import ActualOldNativeAllChannelCopiedAffineRows432
/-! Actual copied signed physical Ubar reads literal centered parent
coarse link of each true signed stored occurrence. Interior factors
stay exact identity; negative orientation reads same inverse. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}
local instance b1CopyReadLocalN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1CopyReadLocalM:NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeCopiedSignedCoarseReadSet432(L:ℕ)(h:ActualOldNativeAffineChannel432)(P:Finset (Link N.val)):Finset (Link M.val):=
  P.image (fun e=>let p:=actualOldNativeAffineSignedStored432 h e;(physicalParent (m:=M.val) L p.1,p.2))

theorem actualOldNativeCopiedSignedValueRead432(L:ℕ)(h:ActualOldNativeAffineChannel432)(P:Finset (Link N.val))(V W:Config M.val)
    (hV:∀e∈actualOldNativeCopiedSignedCoarseReadSet432 L h P,V e=W e):
    ∀e∈P,actualOldNativeAffineSignedField432 (centeredReplica L V) h e=
      actualOldNativeAffineSignedField432 (centeredReplica L W) h e:=by
  intro e he
  let p:=actualOldNativeAffineSignedStored432 h e
  have hp:V (physicalParent (m:=M.val) L p.1,p.2)=W (physicalParent (m:=M.val) L p.1,p.2):=
    hV _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have hcopy:centeredReplica L V p=centeredReplica L W p:=by
    unfold centeredReplica
    rw [hp]
  unfold actualOldNativeAffineSignedField432
  rw [hcopy]

theorem actualOldNativeSignedValueRead432(h:ActualOldNativeAffineChannel432)(P:Finset (Link M.val))(V W:Config M.val)
    (hV:∀e∈P.image (actualOldNativeAffineSignedStored432 h),V e=W e):
    ∀e∈P,actualOldNativeAffineSignedField432 V h e=actualOldNativeAffineSignedField432 W h e:=by
  intro e he
  unfold actualOldNativeAffineSignedField432
  rw [hV _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedSignedValueRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedValueRead432
