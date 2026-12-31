import ActualOldNativeSignedAPStoredSeam432
import ActualOwnerOriginalHeldHaar432

/-! Literal old same-grid signed physical native field value:
actual stored link reindex is a bijection, reversed axes
use the inverse of that actual same link. AP phase belongs
only to spin rows, not to the raw U. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldSignedNativeStoredEquiv432(cut:Paper.Lattice N)
    (h:ActualFirstSignedChannel432):Equiv.Perm (Link N.val) where
  toFun:=actualOldOrdinarySignedNativeStored432 cut h
  invFun:=actualOldOrdinarySignedNativeStoredInv432 cut h
  left_inv:=actualOldOrdinarySignedNativeStoredInv_left432 cut h
  right_inv:=actualOldOrdinarySignedNativeStoredInv_right432 cut h

theorem actualOldNativeSignedStoredValue432(cut:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(U:Config N.val)(e:Link N.val):
    actualOldOrdinarySignedNativeField432 N cut U h e=
      if h.2 e.2 then U (actualOldOrdinarySignedNativeStored432 cut h e)
      else (U (actualOldOrdinarySignedNativeStored432 cut h e))⁻¹:=by
  let V:=actualNativeFieldToPaper N cut U
  let q:=actualFirstSignedMidStoredAt432 N h (cut+1) (siteEquiv N cut e.1,e.2)
  have hq:sourceLink (V q)=U ((siteEquiv N cut).symm q.1,q.2):=by
    have he:=congrArg (fun W:Config N.val=>W ((siteEquiv N cut).symm q.1,q.2))
      (actualNativeFieldToPaper_reindex N cut U)
    simpa [V,sourceConfig] using he
  unfold actualOldOrdinarySignedNativeField432 sourceConfig
    actualFirstSignedMidPullFieldAt432
  by_cases hs:h.2 e.2
  · simp [hs,actualOldOrdinarySignedNativeStored432,q,V,hq]
  · simp only [hs,if_false]
    change sourceLink ((V q)⁻¹)=(U ((siteEquiv N cut).symm q.1,q.2))⁻¹
    let f:=HeldHaar.ownerSourceMulEquiv
    change f ((V q)⁻¹)=_
    rw [f.map_inv]
    exact congrArg Inv.inv hq

end
end Step17Source.Occupied.Marked
