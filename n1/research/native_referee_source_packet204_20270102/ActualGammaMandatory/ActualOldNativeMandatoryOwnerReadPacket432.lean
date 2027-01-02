import ActualOldCurrentReadPacketWindowCore432
import OriginalActualGeneratedComponentIntegrated851
namespace Step17Source.Occupied.Marked
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualGeneratedOwnerData851
  XuGap.ActualGeneratedOwnerModulus851
noncomputable section
-- Exact membership of a complete packet union fold, separated from
-- dependent owner indices. The actual union and projections below are fixed.
variable {T X P0:Type}[DecidableEq X]
theorem actualOldNativePacketFoldInitialSubset432
    (join:P0→P0→P0)(proj:P0→Finset X)
    (hUnion:∀a b,proj (join a b)=proj a∪proj b)
    (source:T→P0)(l:List T)(P:P0):
    proj P⊆proj (l.foldl (fun acc t=>join acc (source t)) P):=by
  induction l generalizing P with
  | nil=>exact Finset.Subset.rfl
  | cons t l ih=>
    have h:proj P⊆proj (join P (source t)):=by
      rw [hUnion]
      exact Finset.subset_union_left
    exact h.trans (ih _)

theorem actualOldNativePacketFoldMemberSubset432
    (join:P0→P0→P0)(proj:P0→Finset X)
    (hUnion:∀a b,proj (join a b)=proj a∪proj b)
    (source:T→P0)(l:List T)(P:P0)(t:T)(ht:t∈l):
    proj (source t)⊆proj (l.foldl (fun acc t=>join acc (source t)) P):=by
  induction l generalizing P with
  | nil=>simp at ht
  | cons a l ih=>
    rcases List.mem_cons.mp ht with hEq|ht
    · subst a
      have h:proj (source t)⊆proj (join P (source t)):=by
        rw [hUnion]
        exact Finset.subset_union_right
      exact h.trans (actualOldNativePacketFoldInitialSubset432 join proj hUnion source l _)
    · exact ih _ ht

section OwnerPacket
variable {n m:ℕ}[NeZero n][NeZero m]{I:Type}[DecidableEq I]
local notation "Packet"=>ActualOldCurrentReadPacket432 n m I
variable {Seed F B C K A H De Tag Pr:Type}
  [Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
local instance b7MandatoryPacketMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (G:ActualOwnerGeometry (Y:=NativeSite m) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (Fr:=Link n) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (mandatorySource:PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K) (De:=De) (Tag:=Tag) (Pr:=Pr) G.selected→ActualOldCurrentReadPacket432 n m I)
-- Exact original complete owner fold. Each mandatorySource is its own actual completed
-- energy/local determinant/likelihood/profile source including column read closure.
def actualOldNativeCurrentMandatoryOwnerReadPacket432 (o:originalFullSeedComponent851 G.sites G.r):ActualOldCurrentReadPacket432 n m I:=by
  classical
  let qs:=originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o
  let fs:=originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o
  exact qs.toList.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc (mandatorySource q)) {raw:=fs}

theorem actualOldNativeMandatoryOwnerReadPacketFrozenMem432 (o:originalFullSeedComponent851 G.sites G.r)
    (l:Link n)(hl:l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o):
    l∈(actualOldNativeCurrentMandatoryOwnerReadPacket432 G mandatorySource o).raw:=by
  unfold actualOldNativeCurrentMandatoryOwnerReadPacket432
  exact actualOldNativePacketFoldInitialSubset432 actualOldCurrentReadPacketUnion432 (fun P:ActualOldCurrentReadPacket432 n m I=>P.raw) (fun _ _=>rfl)
    mandatorySource _ _ hl

theorem actualOldNativeMandatoryOwnerReadPacketMemberSubset432 (o:originalFullSeedComponent851 G.sites G.r)
    (q:PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K) (De:=De) (Tag:=Tag) (Pr:=Pr) G.selected)(hq:q∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o)
    (f:ActualOldCurrentReadPacket432 n m I→Finset X)(hf:∀a b:ActualOldCurrentReadPacket432 n m I,f (actualOldCurrentReadPacketUnion432 a b)=f a∪f b):
    f (mandatorySource q)⊆f (actualOldNativeCurrentMandatoryOwnerReadPacket432 G mandatorySource o):=by
  unfold actualOldNativeCurrentMandatoryOwnerReadPacket432
  exact actualOldNativePacketFoldMemberSubset432 actualOldCurrentReadPacketUnion432 f hf mandatorySource _ _ q
    (Finset.mem_toList.mpr hq)
end OwnerPacket
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMandatoryOwnerReadPacketFrozenMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMandatoryOwnerReadPacketMemberSubset432
