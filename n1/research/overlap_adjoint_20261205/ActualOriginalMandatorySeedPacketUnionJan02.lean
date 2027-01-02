import ActualExplicitGaugeMasterReadsJan02

/-! Exact set union of the original mandatory owner query/frozen
rosters over true member seeds. Read metadata is idempotent; numerical
owner factors are NOT multiplied once per seed. Original owner query
uniqueness and one frozen factor remain unchanged. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {X Seed Label L2:Type}
  [PseudoMetricSpace X][Fintype X][DecidableEq X][Fintype Seed][Fintype Label][DecidableEq Label][DecidableEq L2]
variable (sites:Seed→Finset X)(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)

def actualOriginalMandatoryOwnerMembersJan02(o:Owner):Finset Seed:=by
  classical
  exact Finset.univ.filter (fun s=>originalFullSeedOwner851 sites r s=o)

def actualOriginalMandatoryQueriesAtSeedJan02(s:Seed):Finset Label:=by
  classical
  exact Finset.univ.filter (fun l=>originalFullMandatoryNear851 sites r kind anchors l s)

theorem actualOriginalMandatoryOwnerQueriesUnionJan02(o:Owner):
    originalFullMandatoryQueries851 sites r kind anchors o=
    (actualOriginalMandatoryOwnerMembersJan02 sites r o).biUnion
      (actualOriginalMandatoryQueriesAtSeedJan02 sites r kind anchors):=by
  classical
  ext l
  simp only [originalFullMandatoryQueries851,actualOriginalMandatoryOwnerMembersJan02,
    actualOriginalMandatoryQueriesAtSeedJan02,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_biUnion]

variable (frozen:Finset L2)(fsite:L2→X)
def actualOriginalFrozenAtSeedJan02(s:Seed):Finset L2:=by
  classical
  exact frozen.filter (fun l=>fsite l∈originalFullSeedHalo851 sites r s)

theorem actualOriginalOwnerFrozenUnionJan02(o:Owner):
    originalFullFrozenFor851 sites r frozen fsite o=
    (actualOriginalMandatoryOwnerMembersJan02 sites r o).biUnion
      (actualOriginalFrozenAtSeedJan02 sites r frozen fsite):=by
  classical
  ext l
  simp only [originalFullFrozenFor851,actualOriginalMandatoryOwnerMembersJan02,
    actualOriginalFrozenAtSeedJan02,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
  constructor
  · rintro ⟨hf,s,hs,hh⟩
    exact ⟨s,hs,hf,hh⟩
  · rintro ⟨s,hs,hf,hh⟩
    exact ⟨hf,s,hs,hh⟩

section Packets
variable {n m:ℕ}{Act A B:Type}
  [DecidableEq A][DecidableEq B][DecidableEq Act]
local notation "Packet"=>ActualOldCurrentReadPacket432 n m Act
def actualOriginalReadPacketBiUnionJan02(s:Finset A)(P:A→Packet):Packet:=
  {raw:=s.biUnion fun a=>(P a).raw,
   held:=s.biUnion fun a=>(P a).held,
   columns:=s.biUnion fun a=>(P a).columns,
   z:=s.biUnion fun a=>(P a).z,
   siteTags:=s.biUnion fun a=>(P a).siteTags,
   bondTags:=s.biUnion fun a=>(P a).bondTags}

theorem actualOriginalReadPacketBiUnionComposeJan02
    (s:Finset A)(t:A→Finset B)(P:B→Packet):
    actualOriginalReadPacketBiUnionJan02 (s.biUnion t) P=
    actualOriginalReadPacketBiUnionJan02 s
      (fun a=>actualOriginalReadPacketBiUnionJan02 (t a) P):=by
  classical
  unfold actualOriginalReadPacketBiUnionJan02
  congr 1 <;> ext x <;> simp [Finset.mem_biUnion]

/-- Fold in any actual original list order has exactly the six
metadata set unions, without asserting any numerical product
reordering. -/
theorem actualOriginalReadPacketFoldUnionJan02
    (l:List A)(P:A→Packet)(b:Packet):
    l.foldl (fun acc a=>actualOldCurrentReadPacketUnion432 acc (P a)) b=
    actualOldCurrentReadPacketUnion432 b
      (actualOriginalReadPacketBiUnionJan02 l.toFinset P):=by
  classical
  induction l generalizing b with
  | nil =>
    cases b
    simp [actualOriginalReadPacketBiUnionJan02,actualOldCurrentReadPacketUnion432]
  | cons a l ih =>
    rw [List.foldl_cons,ih,List.toFinset_cons]
    cases b; cases ha:P a
    simp [actualOriginalReadPacketBiUnionJan02,actualOldCurrentReadPacketUnion432,
      Finset.biUnion_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm,ha]

-- This theorem is the exact metadata fold of the actual
-- original owner source, with P the actual exported single-query
-- packet. The numerical original owner factor is NOT replaced
-- by a product of the seed packets.
theorem actualOriginalMandatoryOwnerPacketUnionJan02
    (P:Label→Packet)(frozenLinks:Finset (Link n))(frozenSite:Link n→X)(o:Owner):
    (originalFullMandatoryQueries851 sites r kind anchors o).toList.foldl
      (fun acc l=>actualOldCurrentReadPacketUnion432 acc (P l))
      {raw:=originalFullFrozenFor851 sites r frozenLinks frozenSite o}=
    actualOriginalReadPacketBiUnionJan02
      (actualOriginalMandatoryOwnerMembersJan02 sites r o)
      (fun s=>actualOldCurrentReadPacketUnion432
        {raw:=actualOriginalFrozenAtSeedJan02 sites r frozenLinks frozenSite s}
        (actualOriginalReadPacketBiUnionJan02
          (actualOriginalMandatoryQueriesAtSeedJan02 sites r kind anchors s) P)):=by
  classical
  rw [actualOriginalReadPacketFoldUnionJan02]
  simp only [Finset.toList_toFinset]
  rw [
    actualOriginalMandatoryOwnerQueriesUnionJan02,actualOriginalOwnerFrozenUnionJan02,
    actualOriginalReadPacketBiUnionComposeJan02]
  unfold actualOriginalReadPacketBiUnionJan02 actualOldCurrentReadPacketUnion432
  congr 1 <;> ext x <;> simp [Finset.mem_biUnion] <;> aesop

end Packets
end
end Step17Source.Occupied.Marked
