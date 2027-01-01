import B7ActualOldWholeSiteClassOrdinal432
import B7ActualOldWholeSiteActualBranchAdmission432

/-! Actual class of a surviving coordinate uses genuine
signed site/list side, actual original owner from pregraph
slot decoder, and any original extra source identity.
Choice of fibre ordinal is proof-only. Nothing here
recovers deleted comparison support from survivors.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}{Owner Source:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [Fintype Owner][DecidableEq Owner][Fintype Source][DecidableEq Source]
variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))
variable (own:ActualSlots (Slot N.val)→Option Owner)
variable (hOwner:∀i:Fin k,∃o,own (key i)=some o)
variable (source:Fin k→Source)

abbrev ActualOldWholeSiteActualClass432:Type:=
  ActualSlots (Site N.val)×Owner×Source

def actualOldWholeSiteActualOwner432(i:Fin k):Owner:=
  Classical.choose (hOwner i)

theorem actualOldWholeSiteActualOwner_eq432(i:Fin k):
    own (key i)=some (actualOldWholeSiteActualOwner432 key own hOwner i):=
  Classical.choose_spec (hOwner i)

def actualOldWholeSiteActualClass432(i:Fin k):
    ActualOldWholeSiteActualClass432 (N:=N)(Owner:=Owner)(Source:=Source):=
  (actualOldWholeSiteThreeListSlot432 (key i),actualOldWholeSiteActualOwner432 key own hOwner i,source i)

local notation "f"=>actualOldWholeSiteActualClass432 key own hOwner source
abbrev ActualOldWholeSiteActualLeg432:Type:=ActualOldWholeSiteClassLeg432 f

def actualOldWholeSiteActualLegEquiv432:
    Fin k≃ActualOldWholeSiteActualLeg432 key own hOwner source:=
  actualOldWholeSiteClassLegEquiv432 f

@[simp] theorem actualOldWholeSiteActualLegSite432(i:Fin k):
    ((actualOldWholeSiteActualLegEquiv432 key own hOwner source i).1).1=
      actualOldWholeSiteThreeListSlot432 (key i):=rfl

@[simp] theorem actualOldWholeSiteActualLegOwner432(i:Fin k):
    own (key i)=some (((actualOldWholeSiteActualLegEquiv432 key own hOwner source i).1).2.1):=
  actualOldWholeSiteActualOwner_eq432 key own hOwner i

@[simp] theorem actualOldWholeSiteActualLegSource432(i:Fin k):
    (((actualOldWholeSiteActualLegEquiv432 key own hOwner source i).1).2).2=source i:=rfl

end
end Step17Source.Occupied.Marked
