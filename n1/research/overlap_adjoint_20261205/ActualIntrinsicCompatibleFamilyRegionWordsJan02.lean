import ActualIntrinsicCanonicalRegionPickedCoverageJan02
import Mathlib.Data.List.Nodup

/-! Original picked region word roster of a compatible family.
Region ownership is the literal raw H500 owner key. Each successful
local region parser has one actual word per genuine owner; disjoint
component key sets prevent repeated owner keys. The full assembled
region roster is the union of those exact words. Global sampled
priority is reapplied by the original rank/FromKeep decoder, not by
concatenation order or a new chosen ordinal. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {L Owner Word:Type*}[DecidableEq L][DecidableEq Owner]
variable (family:Finset L)(owners:L→Finset Owner)(words:L→List Word)(ownerOf:Word→Owner)
variable (hOwners:∀l∈family,((words l).map ownerOf).toFinset=owners l)
variable (hUnique:∀l∈family,((words l).map ownerOf).Nodup)
variable (hSep:∀l∈family,∀l'∈family,l≠l'→Disjoint (owners l) (owners l'))

def actualIntrinsicFamilyRegionWordsJan02:List Word:=family.toList.flatMap words

theorem actualIntrinsicFamilyRegionOwnerCoverJan02:
    ((actualIntrinsicFamilyRegionWordsJan02 family words).map ownerOf).toFinset=
      family.biUnion owners:=by
  classical
  ext o
  simp only [actualIntrinsicFamilyRegionWordsJan02,List.mem_toFinset,List.mem_map,
    List.mem_flatMap,Finset.mem_toList,Finset.mem_biUnion]
  constructor
  · rintro ⟨w,⟨l,hl,hw⟩,rfl⟩
    exact ⟨l,hl,(hOwners l hl) ▸
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)⟩
  · rintro ⟨l,hl,ho⟩
    rw [←hOwners l hl] at ho
    obtain ⟨w,hw,he⟩:=List.mem_map.mp (List.mem_toFinset.mp ho)
    exact ⟨w,⟨l,hl,hw⟩,he⟩

theorem actualIntrinsicFamilyRegionOwnerNodupJan02:
    ((actualIntrinsicFamilyRegionWordsJan02 family words).map ownerOf).Nodup:=by
  classical
  unfold actualIntrinsicFamilyRegionWordsJan02
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro l hl
    exact hUnique l (Finset.mem_toList.mp hl)
  · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList family)
    intro l l' hl hl' hne
    apply List.disjoint_left.mpr
    intro o ho ho'
    exact Finset.disjoint_left.mp
      (hSep l (Finset.mem_toList.mp hl) l' (Finset.mem_toList.mp hl') hne)
      ((hOwners l (Finset.mem_toList.mp hl)) ▸ List.mem_toFinset.mpr ho)
      ((hOwners l' (Finset.mem_toList.mp hl')) ▸ List.mem_toFinset.mpr ho')

/-- Unique physical owner lookup of the exact previously selected
word, independent of the new global region rank. -/
theorem actualIntrinsicFamilyRegionWordUniqueJan02(w w':Word)
    (hw:w∈actualIntrinsicFamilyRegionWordsJan02 family words)
    (hw':w'∈actualIntrinsicFamilyRegionWordsJan02 family words)
    (he:ownerOf w=ownerOf w'):w=w':=by
  have hn:=actualIntrinsicFamilyRegionOwnerNodupJan02 family owners words ownerOf
    hOwners hUnique hSep
  exact List.inj_on_of_nodup_map hn hw hw' he

end
end Step17Source.Occupied.Marked
