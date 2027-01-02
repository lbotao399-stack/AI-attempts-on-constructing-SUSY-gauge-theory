import ActualIntrinsicCompatibleFamilySeedReplayJan02

/-! Full primary seed selection is the raw-owner union of the actual
compatible family. Each successful original local Option identifies
its owned Bad raw labels with literal assigned D. Requiring the
actual assigned D coverage of the physical Bad field is therefore
exact coverage of the raw Bad seed summand. Fine/noise remain the
original finite expansion sector, not another reference sample. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualChosenSeedSector851
noncomputable section
variable {L F B Site:Type*}
 [DecidableEq L][DecidableEq F][DecidableEq B][DecidableEq Site]
local notation "RawSeed"=>F⊕(B⊕Site)
variable (family:Finset L)(own:L→Finset RawSeed)(D:L→Finset Site)
local notation "G"=>actualIntrinsicFamilyOwnUnionJan02 family own
variable (Bad:Finset Site)

theorem actualIntrinsicFamilyBadPartUnionJan02
    (hLocal:∀l∈family,actualSeedBadPartJan02 (own l)=D l):
    actualSeedBadPartJan02 G=family.biUnion D:=by
  classical
  ext x
  rw [actualSeedBadPartMemJan02]
  constructor
  · intro hx
    obtain ⟨l,hl,hx⟩:=Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l,hl,(hLocal l hl) ▸
      (actualSeedBadPartMemJan02 (own l) x).mpr hx⟩
  · intro hx
    obtain ⟨l,hl,hx⟩:=Finset.mem_biUnion.mp hx
    rw [←hLocal l hl] at hx
    exact Finset.mem_biUnion.mpr ⟨l,hl,(actualSeedBadPartMemJan02 (own l) x).mp hx⟩

/-- Same actual disjoint marked family covers the complete literal
original type of primary seeds, with the same Bad(V). The only
primary fine/noise sets are the original raw-owner union projections. -/
theorem actualIntrinsicFamilyPrimarySectorExactJan02
    (hLocal:∀l∈family,actualSeedBadPartJan02 (own l)=D l)
    (hCover:family.biUnion D=Bad):
    actualChosenSeeds (actualSeedFinePartJan02 G) (actualSeedNoisePartJan02 G) Bad=G:=by
  have hBad:= (actualIntrinsicFamilyBadPartUnionJan02 family own D hLocal).trans hCover
  ext s
  rcases s with s|⟨s|s⟩
  · simp [actualChosenSeeds,actualSeedFinePartMemJan02]
  · simp [actualChosenSeeds,actualSeedNoisePartMemJan02]
  · simp [actualChosenSeeds,←hBad,actualSeedBadPartMemJan02]

end
end Step17Source.Occupied.Marked
