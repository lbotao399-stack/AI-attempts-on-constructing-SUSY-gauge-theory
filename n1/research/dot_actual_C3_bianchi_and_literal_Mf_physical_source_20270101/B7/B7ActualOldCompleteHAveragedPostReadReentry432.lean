import B7ActualOldCompleteHAveragedNativePostOrbit432
import B7ActualOldOccupiedPhysicalOrbitReadRegister432

/-! Complete physical original H orbit of every actual
selected averaged post key is attached before graph and
Used construction. Existing nonpost selected keys retain
their own original packet, no extra new gas factor.
Same physical orbit key must be the direct native averaged
post decoder; no arbitrary reindex after selection.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {N M:ℕ+}{Key Orbit J:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (Q:ActualOldOccupiedPostOrbitRegister432 N M Orbit)
variable (orbit:Key→Option Orbit)
variable (orbPacket:Orbit→ActualOldCurrentReadPacket432 N.val M.val J)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (packet0:Key→ActualOldCurrentReadPacket432 N.val M.val J)

/-- The actual baseline source remains: all prior/other
current original roles keep their own guards and labels.
One whole H-orbit dependency union, not another numeric
exponent or independent auxiliary observer. -/
def actualOldCompleteHAveragedPostDecoratedRead432(k:Key):
    ActualOrdinaryDecoratedRead N.val M.val:=
  match orbit k with
  | none=>read0 k
  | some q=>actualOldOccupiedPostDecoratedUnion432 (read0 k)
      (actualOldOccupiedPostOrbitPhysicalRead432 Q q)

def actualOldCompleteHAveragedPostPacket432(k:Key):
    ActualOldCurrentReadPacket432 N.val M.val J:=
  match orbit k with
  | none=>packet0 k
  | some q=>actualOldCurrentReadPacketUnion432 (packet0 k) (orbPacket q)

theorem actualOldCompleteHAveragedPostReadChannel432(L:ℕ)(k:Key)(q:Orbit)
    (h:orbit k=some q)(a:ActualStationaryHChannel):
    ordinaryOutputCompleteSupport L (Q.physicalRead a q)⊆
      ordinaryOutputCompleteSupport L (actualOldCompleteHAveragedPostDecoratedRead432 Q orbit read0 k):=by
  unfold actualOldCompleteHAveragedPostDecoratedRead432
  rw [h,actualOldOccupiedPostOrbitUnionSupport432]
  exact (actualOldOccupiedPostOrbitReadSubset432 Q L q a).trans Finset.subset_union_right

theorem actualOldCompleteHAveragedPostReadBaseline432(L:ℕ)(k:Key):
    ordinaryOutputCompleteSupport L (read0 k)⊆
      ordinaryOutputCompleteSupport L (actualOldCompleteHAveragedPostDecoratedRead432 Q orbit read0 k):=by
  cases h:orbit k with
  | none=>simp [actualOldCompleteHAveragedPostDecoratedRead432,h]
  | some q=>
    unfold actualOldCompleteHAveragedPostDecoratedRead432
    rw [h,actualOldOccupiedPostOrbitUnionSupport432]
    exact Finset.subset_union_left

end
end Step17Source.Occupied.Marked
