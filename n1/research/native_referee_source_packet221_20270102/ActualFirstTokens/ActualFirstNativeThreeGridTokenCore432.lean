import ActualOldPhysicalReadTokenCore432
import Mathlib.Data.PNat.Basic
/-! Exact original FIRST three-grid token declaration/filter-map
prefix. Raw 2N links/sites are distinct from MID N typed links/sites;
never send raw mandatory physical faces into a MID one-grid bank. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
inductive ActualFirstPhysicalRead432 (N M:ℕ+) where
  | raw (e:Link (N*2).val)
  | midRaw (e:Link N.val)
  | column (e:Link N.val)
  | incoming (e:Link N.val)
  | compatible (e:Link N.val)
  | coarse (e:Link M.val)
  | rawSite (x:Site (N*2).val)
  | midSite (x:Site N.val)
  | coarseSite (x:Site M.val)

namespace ActualFirstPhysicalRead432
def rawRead:ActualFirstPhysicalRead432 N M→Option (Link (N*2).val)
  | .raw e=>some e
  | _=>none
def midRawRead:ActualFirstPhysicalRead432 N M→Option (Link N.val)
  | .midRaw e=>some e
  | _=>none
def columnRead:ActualFirstPhysicalRead432 N M→Option (Link N.val)
  | .column e=>some e
  | _=>none
def incomingRead:ActualFirstPhysicalRead432 N M→Option (Link N.val)
  | .incoming e=>some e
  | _=>none
def compatibleRead:ActualFirstPhysicalRead432 N M→Option (Link N.val)
  | .compatible e=>some e
  | _=>none
def coarseRead:ActualFirstPhysicalRead432 N M→Option (Link M.val)
  | .coarse e=>some e
  | _=>none
def rawSiteRead:ActualFirstPhysicalRead432 N M→Option (Site (N*2).val)
  | .rawSite x=>some x
  | _=>none
def midSiteRead:ActualFirstPhysicalRead432 N M→Option (Site N.val)
  | .midSite x=>some x
  | _=>none
def coarseSiteRead:ActualFirstPhysicalRead432 N M→Option (Site M.val)
  | .coarseSite x=>some x
  | _=>none
def rawSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (rawRead N M)).toFinset
def midRawSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (midRawRead N M)).toFinset
def columnSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (columnRead N M)).toFinset
def incomingSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (incomingRead N M)).toFinset
def compatibleSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (compatibleRead N M)).toFinset
def coarseSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (coarseRead N M)).toFinset
def rawSiteSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (rawSiteRead N M)).toFinset
def midSiteSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (midSiteRead N M)).toFinset
def coarseSiteSet(r:List (ActualFirstPhysicalRead432 N M)):= (r.filterMap (coarseSiteRead N M)).toFinset
end ActualFirstPhysicalRead432

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualFirstPhysicalRead432.rawSet
#print axioms Step17Source.Occupied.Marked.ActualFirstPhysicalRead432.midRawSet
#print axioms Step17Source.Occupied.Marked.ActualFirstPhysicalRead432.compatibleSet

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- The literal seven corrected W1 roles embed into the original
first three-grid nine-role roster; no raw2N role is invented. -/
def actualFirstNativeW1OriginalToken432:
    (ActualOldPhysicalRead432 N.val M.val ⊕ Link N.val)→ActualFirstPhysicalRead432 N M
  | .inl (.raw e)=>.midRaw e
  | .inl (.column e)=>.column e
  | .inl (.incoming e)=>.incoming e
  | .inl (.coarse e)=>.coarse e
  | .inl (.fineSite x)=>.midSite x
  | .inl (.coarseSite x)=>.coarseSite x
  | .inr e=>.compatible e

theorem actualFirstNativeW1OriginalTokenInjective432:
    Function.Injective (actualFirstNativeW1OriginalToken432 N M):=by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · cases a <;> cases b <;> simp_all [actualFirstNativeW1OriginalToken432]
  · cases a <;> simp_all [actualFirstNativeW1OriginalToken432]
  · cases b <;> simp_all [actualFirstNativeW1OriginalToken432]
  · simpa [actualFirstNativeW1OriginalToken432] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalTokenInjective432
