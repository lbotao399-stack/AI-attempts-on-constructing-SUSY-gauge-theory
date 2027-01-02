import ActualFirstNativeThreeGridTokenCore432
import ActualFirstNativeW1TokenSupport432
/-! W1's seven typed numerical tokens inject into the original nine
FIRST roles. The missing raw2N link/site labels come from mandatory
owner/marker/guard provenance, never from numerical W1 relabeling. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N)
variable {FineCell CoarseCell:Type}
variable (CF:CellComplex (n := (N*2).val) (Cell := FineCell))
variable (CC:CellComplex (n := M.val) (Cell := CoarseCell))
variable (forest:ActualAuxiliaryForestPaths N.val) (L:ℕ)
def actualFirstNativeOriginalTokenRawReads432:
    ActualFirstPhysicalRead432 N M → Finset (Link (N*2).val)
  | .raw e=>{e}
  | .midRaw e=>actualFirstMIDHardReadSet432 N cutF cutN e
  | .column e=>actualFirstNativeVcolumnRawReads432 N cutF cutN forest e
  | .incoming e=>actualFirstNativeScheduledReferenceMIDReads432 N cutF cutN CF e
  | .compatible e=>actualFirstNativeVfRawReads432 N cutF cutN CF forest e
  | _=>∅
def actualFirstNativeOriginalTokenHeldReads432:
    ActualFirstPhysicalRead432 N M → Finset (Link M.val)
  | .column e=>actualFirstNativeMIDColumnHeldReads432 N M CC L e
  | .compatible e=>actualFirstNativeMIDColumnHeldReads432 N M CC L e
  | .coarse e=>CC.closure (CC.owns e)
  | _=>∅
def actualFirstNativeOriginalTokenRawSites432:
    ActualFirstPhysicalRead432 N M → Finset (Site (N*2).val)
  | .rawSite x=>{x}
  | .midSite x=>{(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN x))}
  | _=>∅
def actualFirstNativeOriginalTokenCoarseSites432:
    ActualFirstPhysicalRead432 N M → Finset (NativeSite M.val)
  | .coarseSite x=>{toNativeSite x}
  | _=>∅

theorem actualFirstNativeW1OriginalRawReadEq432(t:(ActualOldPhysicalRead432 N.val M.val ⊕ Link N.val)):
    actualFirstNativeOriginalTokenRawReads432 N M cutF cutN CF forest (actualFirstNativeW1OriginalToken432 N M t)=
      actualFirstNativeW1TokenRawReads432 N M cutF cutN CF forest t := by
  rcases t with t|t
  · cases t <;> rfl
  · rfl
theorem actualFirstNativeW1OriginalHeldReadEq432(t:(ActualOldPhysicalRead432 N.val M.val ⊕ Link N.val)):
    actualFirstNativeOriginalTokenHeldReads432 N M CC L (actualFirstNativeW1OriginalToken432 N M t)=
      actualFirstNativeW1TokenHeldReads432 N M CC L t := by
  rcases t with t|t
  · cases t <;> rfl
  · rfl
theorem actualFirstNativeW1OriginalRawSiteEq432(t:(ActualOldPhysicalRead432 N.val M.val ⊕ Link N.val)):
    actualFirstNativeOriginalTokenRawSites432 N M cutF cutN (actualFirstNativeW1OriginalToken432 N M t)=
      actualFirstNativeW1TokenFineSites432 N M cutF cutN t := by
  rcases t with t|t
  · cases t <;> rfl
  · rfl
theorem actualFirstNativeW1OriginalCoarseSiteEq432(t:(ActualOldPhysicalRead432 N.val M.val ⊕ Link N.val)):
    actualFirstNativeOriginalTokenCoarseSites432 N M (actualFirstNativeW1OriginalToken432 N M t)=
      actualFirstNativeW1TokenCoarseSites432 N M t := by
  rcases t with t|t
  · cases t <;> rfl
  · rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalRawReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalHeldReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalRawSiteEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalCoarseSiteEq432
