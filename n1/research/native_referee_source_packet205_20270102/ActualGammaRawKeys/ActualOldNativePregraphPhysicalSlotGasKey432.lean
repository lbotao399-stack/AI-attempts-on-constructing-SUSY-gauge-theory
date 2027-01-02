import ActualOldNativeValidBasisProvenanceOwner432
import ActualOldNativeOwnedPricedWordCore432
import ActualOldNativeFilteredRoleInverse432
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart Region Key Role:Type}[Fintype F][DecidableEq F][LinearOrder F]
 [LinearOrder (SignedSlot F)]
local notation "Basis" => Finset (SignedSlot F)
def actualOldLaterPhysicalKeyOwner432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (word:ActualOldOwnedPricedWord432 F Read Chart Region)
    (hC:C⊆word.value.raw.toFinset):
    ActualSlots F→Option (Fin bs.length⊕Region)
  | .inl _=>none
  | .inr (.inl a)=>if ha:a∈A then
      some (.inl (actualOldProvenanceOwner432 A bs hv ⟨a,ha⟩)) else none
  | .inr (.inr a)=>if ha:a∈C then
      some (.inr (actualOldComparisonCanonicalRegionOwner432 word C hC ⟨a,ha⟩)) else none

theorem actualOldLaterPhysicalKeyOwner_old432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (word:ActualOldOwnedPricedWord432 F Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(a:↥A):
    actualOldLaterPhysicalKeyOwner432 A C bs hv word hC (.inr (.inl a.val))=
      some (.inl (actualOldProvenanceOwner432 A bs hv a)):=by
  simp [actualOldLaterPhysicalKeyOwner432,a.property]

theorem actualOldLaterPhysicalKeyOwner_comparison432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (word:ActualOldOwnedPricedWord432 F Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(a:↥C):
    actualOldLaterPhysicalKeyOwner432 A C bs hv word hC (.inr (.inr a.val))=
      some (.inr (actualOldComparisonCanonicalRegionOwner432 word C hC a)):=by
  simp [actualOldLaterPhysicalKeyOwner432,a.property]

-- The decoder is the strict actualOldComponentInheritedRole432 for the selected
-- literal Bank; keeping it explicit avoids elaborating that giant dependent key.
def actualOldNativePregraphPhysicalSlotGasKey432
    (decode:Key→Option Role)(keys:List Key)(regionKey:Region→Key)
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=(keys.filterMap decode).length)
    (word:ActualOldOwnedPricedWord432 F Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(k:ActualSlots F):Option Key:=
  (actualOldLaterPhysicalKeyOwner432 A C bs hv word hC k).map fun x=>
    actualOldNativeFilteredProvenanceKey432 decode keys regionKey (x.map (Fin.cast hlen) id)

theorem actualOldNativePregraphPhysicalSlotGasKeyCover432
    (decode:Key→Option Role)(keys:List Key)(regionKey:Region→Key)
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=(keys.filterMap decode).length)
    (word:ActualOldOwnedPricedWord432 F Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(hRegion:∀r,regionKey r∈keys)
    (k:ActualSlots F)
    (hSlot:(∃a:↥A,k=.inr (.inl a.val)) ∨ (∃a:↥C,k=.inr (.inr a.val))):
    ∃j∈keys,actualOldNativePregraphPhysicalSlotGasKey432 decode keys regionKey A C bs hv
      hlen word hC k=some j:=by
  rcases hSlot with ⟨a,ha⟩|⟨c,hc⟩
  · let o:Fin (keys.filterMap decode).length⊕Region:=.inl (Fin.cast hlen (actualOldProvenanceOwner432 A bs hv a))
    refine ⟨actualOldNativeFilteredProvenanceKey432 decode keys regionKey o,
      actualOldNativeFilteredProvenanceKeyMem432 decode keys regionKey hRegion o,?_⟩
    simp [actualOldNativePregraphPhysicalSlotGasKey432,ha,actualOldLaterPhysicalKeyOwner_old432,o]
  · let o:Fin (keys.filterMap decode).length⊕Region:=.inr (actualOldComparisonCanonicalRegionOwner432 word C hC c)
    refine ⟨actualOldNativeFilteredProvenanceKey432 decode keys regionKey o,
      actualOldNativeFilteredProvenanceKeyMem432 decode keys regionKey hRegion o,?_⟩
    simp [actualOldNativePregraphPhysicalSlotGasKey432,hc,actualOldLaterPhysicalKeyOwner_comparison432,o]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLaterPhysicalKeyOwner_old432
#print axioms Step17Source.Occupied.Marked.actualOldLaterPhysicalKeyOwner_comparison432
#print axioms Step17Source.Occupied.Marked.actualOldNativePregraphPhysicalSlotGasKeyCover432
