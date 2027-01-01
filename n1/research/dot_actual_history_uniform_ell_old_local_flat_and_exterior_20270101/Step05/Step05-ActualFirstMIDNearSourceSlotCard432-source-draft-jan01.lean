import Step05ActualFirstThreeListPhysicalNearSlotCard432
import ActualOldCenteredParentFiberCard432
import ActualKernelReindex

/-! Fixed first MID N=L*M parent roster; use original centered
child digits and actual cut map, not raw 2N fine child count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualFirstMIDNearSiteRoster432 (L:ℕ)(cutN:Paper.Lattice N)
    (B:Finset (NativeSite M.val)):Finset (Paper.Lattice N):=by
  classical
  exact Finset.univ.filter fun x=>nativeCenteredParent (m:=M.val) L
    ((siteEquiv N cutN).symm x)∈B

def actualFirstMIDNearSiteCodes432 (L:ℕ)(hL:0<L)(cutN:Paper.Lattice N)
    (B:Finset (NativeSite M.val)):
    actualFirstMIDNearSiteRoster432 L cutN B→(↑B:Type)×(Fin 4→Fin L):=fun x=>
  let q:Site N.val:=(siteEquiv N cutN).symm x.1
  (⟨nativeCenteredParent (m:=M.val) L q,by
      simpa [actualFirstMIDNearSiteRoster432,q] using x.2⟩,
    nativeChildOffset L hL q)

theorem actualFirstMIDNearSiteCard432 (L:ℕ)(hL:0<L)(hn:N.val=L*M.val)
    (cutN:Paper.Lattice N)(B:Finset (NativeSite M.val)):
    (actualFirstMIDNearSiteRoster432 L cutN B).card≤B.card*L^4:=by
  classical
  have hi:Function.Injective (actualFirstMIDNearSiteCodes432 L hL cutN B):=by
    intro x y h
    apply Subtype.ext
    apply (siteEquiv N cutN).symm.injective
    apply nativeCenteredDigitInjective L hL hn
    exact Prod.ext (congrArg (fun z=>z.1.val) h) (congrArg Prod.snd h)
  have h:=Fintype.card_le_of_injective _ hi
  simpa [Fintype.card_pi] using h

theorem actualFirstMIDNearSourceSlotCard432 (L:ℕ)(hL:0<L)(hn:N.val=L*M.val)
    (cutN:Paper.Lattice N)(B:Finset (NativeSite M.val))
    {n:ℕ}(key:Fin n↪OriginalActualThreeListArgumentMatrices948.ActualSlots
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N))
    (near:Finset (Fin n))
    (hnear:∀i∈near,actualFirstThreeListSite432 N (key i)∈
      actualFirstMIDNearSiteRoster432 L cutN B):
    near.card≤60*(B.card*L^4):=by
  exact (actualFirstThreeListSiteNearCard432 N key _ near hnear).trans
    (Nat.mul_le_mul_left 60 (actualFirstMIDNearSiteCard432 L hL hn cutN B))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstMIDNearSourceSlotCard432
