import ActualOldNativeInstalledDetLocalLog432
import ActualOldNativeGroupedColorLinearCancel432
/-! Original physical midpoint window contains all three colors of
each retained link. Exact equivalence to a physical link roster times
Fin3 preserves members and the center; no independent window. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
open Matrix
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativeDetPhysicalLinkWindow432(L:ℕ)(r:ℝ)(e:Link N.val):Finset (Link N.val):=
  Finset.univ.filter fun q=>nativeSupDist (actualOldOrdinaryMidpoint432 N e)
    (actualOldOrdinaryMidpoint432 N q)≤actualOldOrdinaryWindowRadius432 L r
theorem actualOldNativeDetWindowAllColor432(L:ℕ)(r:ℝ)(e q:Link N.val)(c d:Fin 3):
    (q,c)∈actualOldNativeDetWindowPatch432 L r (e,d)↔
      q∈actualOldNativeDetPhysicalLinkWindow432 L r e:=by
  simp [actualOldNativeDetWindowPatch432,actualOldOrdinaryMidpointWindow432,actualOldNativeDetPhysicalLinkWindow432]
def actualOldNativeDetWindowColorEquiv432(L:ℕ)(r:ℝ)(e:Link N.val)(c:Fin 3):
    actualOldNativeDetWindowPatch432 L r (e,c)≃(actualOldNativeDetPhysicalLinkWindow432 L r e)×Fin 3 where
  toFun i:=⟨⟨i.val.1,(actualOldNativeDetWindowAllColor432 L r e i.val.1 i.val.2 c).1 i.property⟩,i.val.2⟩
  invFun i:=⟨(i.1.val,i.2),(actualOldNativeDetWindowAllColor432 L r e i.1.val i.2 c).2 i.1.property⟩
  left_inv i:=by apply Subtype.ext; cases i.val;rfl
  right_inv i:=by cases i;rfl
theorem actualOldNativeDetWindowColorEquivValue432(L:ℕ)(r:ℝ)(e:Link N.val)(c:Fin 3)
    (i:(actualOldNativeDetPhysicalLinkWindow432 L r e)×Fin 3):
    ((actualOldNativeDetWindowColorEquiv432 L r e c).symm i).val=(i.1.val,i.2):=rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowAllColor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowColorEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowColorEquivValue432
