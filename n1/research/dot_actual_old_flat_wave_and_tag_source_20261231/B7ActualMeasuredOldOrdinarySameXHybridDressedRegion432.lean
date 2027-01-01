import B7ActualOldOrdinarySameXMeasuredTemplateHeld432
import B7ActualMeasuredOrdinarySameXHybridDressedRegion432
import ActualOldCumulativeHybridScalarDifference432

/-! Actual OLD Wilson-start selected SAME-X measured region.
The true existing spin/number raw comparison algebra is valid
for either genuine spin history; here use the old template's
literal common spin/previous Gin fields only. The scalar region
takes the OLD Wilson-start measured prior metric donor, NOT
the hard2 counterpart. Geometry/owner/guard/per-term prices
remain genuine selected input, no replay. -/
namespace Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOrdinaryHeld
open XuGap.ActualFiniteSU2OverlapU01 (liftSpin spinJ)
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]

variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (B:ActualOrdinaryCumulativeHeldBundle N M Read)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readVs query:(Paper.Lattice N×Fin 4)→List Read)
local notation "rX" => T.common.spinReadX
local notation "rVs" => (readVs ∘ actualCenteredFineRead N T.common.spinStep.L T.common.cutF)
local notation "SIGN" stage =>
  actualOldCumulativeHybridSignBank432 T.common.spinHs T.common.spinStep T.common.cutF
    B.located.X B.located.Vstar regionOf stage rX rVs query T.common.η T.common.K T.common.a
local notation "GRAPH" stage =>
  actualOldCumulativeHybridGraphBank432 T.common.spinHs T.common.spinStep T.common.cutF
    B.located.X B.located.Vstar regionOf stage rX rVs query
    T.common.η T.common.K T.common.a T.common.Gin

/-- Actual old measured bundle's native comparison region words.
The numerical spin source contains no gauge carrier substitution.
Selected finite terms and number-Duhamel choices belong to the
literal same old physical X/Vstar and genuine region query. -/
def actualMeasuredOldBundleDressedRegionWords
    (j:Fin q)
    (keepS:∀i l,Finset ((SIGN (j.val+1)).Path i l))
    (terms:List (List (ActualOldSameBareDuhamelPath432
      (actualMeasuredBundleHybridSignNewest T.common B regionOf readVs query j keepS).bank)))
    (guard:List Read)
    (keepG:∀i l,Finset ((GRAPH (j.val+1)).Path i l))
    (choose:List (ActualOldDressedRegionChoice432
      (actualMeasuredBundleBareRotationRegion T.common B regionOf readVs query j keepS terms guard)
      (liftSpin spinJ) (actualMeasuredBundleHybridGraphNewest T.common B regionOf
        readVs query j keepG).bank)):
    List (ActualOldDuhamelReadWord432 (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read) :=
  actualMeasuredBundleDressedRegionWords T.common B regionOf readVs query j
    keepS terms guard keepG choose

/-- Actual measured old region's true scalar difference Iprev−Inew:
use literal old cumulative metric, and the very same old measured
prior scalar. Both genuine endpoint read lists are retained. -/
def actualMeasuredOldBundleHybridScalarDifference
    (j:Fin q)(σin:ℝ)(incIn:ActualStationaryAxisIncidence N)
    (Rin:ActualStationaryScalarTensor N)
    (keepR:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (i:Slot N)
    (p:(actualOldCumulativeHybridScalar432 T.common.spinStep T.common.cutF
      B.located.X B.located.Vstar regionOf (j.val+1)
      T.common.gaugeHs σin incIn Rin T.common.a keepR keepJ).Path i i):ℂ :=
  actualOldCumulativeHybridScalarDifference432 T.common.spinStep T.common.cutF
    B.located.X B.located.Vstar regionOf j T.common.gaugeHs σin incIn Rin T.common.a
    keepR keepJ i p

def actualMeasuredOldBundleHybridScalarDifferenceReads
    (j:Fin q)(σin:ℝ)(incIn:ActualStationaryAxisIncidence N)
    (Rin:ActualStationaryScalarTensor N)
    (keepR:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (i:Slot N)
    (p:(actualOldCumulativeHybridScalar432 T.common.spinStep T.common.cutF
      B.located.X B.located.Vstar regionOf (j.val+1)
      T.common.gaugeHs σin incIn Rin T.common.a keepR keepJ).Path i i):List Read :=
  actualOldCumulativeHybridScalarDifferenceReads432 T.common.spinStep T.common.cutF
    B.located.X B.located.Vstar regionOf j T.common.gaugeHs σin incIn Rin T.common.a
    keepR keepJ rX rVs query i p

end
end Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
