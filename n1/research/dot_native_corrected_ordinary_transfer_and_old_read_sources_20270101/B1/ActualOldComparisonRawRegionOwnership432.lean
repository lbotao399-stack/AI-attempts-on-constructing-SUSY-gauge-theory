import ActualOldComparisonCanonicalSurvivorSupport432

/-! Original Regions §2–3 raw comparison region ownership is
computed before the whole CAR symbol. At a shared raw coordinate
all original regions join, including opposite signs and even
when exact CAR reduction deletes both letters. Surviving slot
decoration uses first same-sign occurrence only afterwards. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
noncomputable section
variable {F Read Chart Region Site:Type}[Fintype F][DecidableEq F][LinearOrder F]

def actualOldComparisonUnderlyingCoord432 (a:SignedSlot F):F:=Sum.elim id id a

def actualOldComparisonRawRegionCoord432
    (w:ActualOldOwnedPricedWord432 F Read Chart Region)(r:Region)(f:F):Prop:=
  ∃i:Fin w.letters.length,(w.letters.get i).1=r∧
    actualOldComparisonUnderlyingCoord432 (w.letters.get i).2=f

/-- Both full raw regions must have this site in the original
base support even when the raw two letters disappear. First
same-sign owner of a surviving slot is not the sole read owner. -/
theorem actualOldComparisonRawRegionsShareSite432
    (w:ActualOldOwnedPricedWord432 F Read Chart Region)(site:F→Site)
    (supp:Region→Set Site)
    (hRead:∀i:Fin w.letters.length,site (actualOldComparisonUnderlyingCoord432 (w.letters.get i).2)∈
      supp (w.letters.get i).1)
    (r r':Region)(f:F)(hr:actualOldComparisonRawRegionCoord432 w r f)
    (hr':actualOldComparisonRawRegionCoord432 w r' f):
    site f∈supp r∩supp r':=by
  obtain ⟨i,hi,hfi⟩:=hr
  obtain ⟨j,hj,hfj⟩:=hr'
  exact ⟨by simpa [hi,hfi] using hRead i,by simpa [hj,hfj] using hRead j⟩

/-- A surviving sign on canonical C has one actual original
owner, but all raw occurrences remain in the whole word's
support/selection read roster. Decoder uses only structural raw
word membership, not a numerical chart coefficient. -/
def actualOldComparisonCanonicalRegionOwner432
    [LinearOrder (SignedSlot F)](w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (C:Finset (SignedSlot F))(hC:C⊆w.value.raw.toFinset)(a:↥C):Region:=
  actualOldComparisonSurvivorRegion432 w a.val (List.mem_toFinset.mp (hC a.property))

end
end Step17Source.Occupied.Marked
