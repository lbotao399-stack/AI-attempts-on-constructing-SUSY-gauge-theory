import ActualOldHistorySymmetricPhysicalBandLiftIso432
import ActualOldRectangularPathLiftIso432

/-! Chosen original final symmetric sign extension for every
old same-X primitive in the actual chronology. Both fine P0
and independently repaired P1 use the identical extension,
with coarse H at extended history and actual stride L.
The pre-existing literal smooth column and flat cell corrector
are unchanged. Source-only; old literal unsym base preserved. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X Vs:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)

def actualOldHistorySymCurrentP0432:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldHistorySymmetricProjectionBank432 hs X cutF η K readX 1 a
def actualOldHistorySymCurrentP1432:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldHistorySymmetricProjectionBank432 hs Vs cutF η K readVs 1 a
def actualOldHistorySymCurrentH432:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualOldHistorySymmetricProjectionBank432 (hs++[s]) Ustar cutC η K readC s.L a
def actualOldHistorySymCurrentB432:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  ActualCountableColorPath.one.add
    (actualColorStationaryC Gin (actualOldHistorySymCurrentP0432 hs X cutF η K a readX))
end
end Step17Source.Occupied.Marked
