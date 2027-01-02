import B7ActualOldChronologicalOneUsedClassical432

/-! Fresh names for the total-independent *read* projection
of the tracked original chronological C3/C4 source.
The historical Total module is unavailable. The pure read
definitions do not depend on a chart, normalizer or sampled
coordinates, so retain exactly the tracked original functions.
This supplies only their actual downstream read uses, not a
claim of historical total numerical law identity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Read J:Type}
  [Fintype J][Nonempty J][DecidableEq J]

def actualOldChronologicalPriorC3ReadsTotal432
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (k:ActualClassicalC3CoverKey432 N×ActualStationaryHChannel):
    List (ActualStationaryLink N):=
  actualOldChronologicalPriorC3Reads432 S k

def actualOldChronologicalPriorC4ReadsTotal432
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (k:ActualClassicalC4CoverKey432 N×ActualStationaryHChannel):
    List (ActualStationaryLink N):=
  actualOldChronologicalPriorC4Reads432 S k

theorem actualFreshChronologicalPriorC3ReadsTotalEq432
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (k:ActualClassicalC3CoverKey432 N×ActualStationaryHChannel):
    actualOldChronologicalPriorC3ReadsTotal432 S k=
      actualOldChronologicalPriorC3Reads432 S k := rfl

theorem actualFreshChronologicalPriorC4ReadsTotalEq432
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (k:ActualClassicalC4CoverKey432 N×ActualStationaryHChannel):
    actualOldChronologicalPriorC4ReadsTotal432 S k=
      actualOldChronologicalPriorC4Reads432 S k := rfl

end
end Step17Source.Occupied.Marked
