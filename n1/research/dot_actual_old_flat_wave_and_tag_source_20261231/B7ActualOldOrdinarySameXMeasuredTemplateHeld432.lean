import B7ActualOldOrdinaryStationaryMeasuredFromPhysical432
import ActualOrdinaryCumulativeHeldPhysical432
import ActualOldOrdinaryCumulativeScalarReentry432
/-! Exact original OLD Wilson-start ordinary selected SAME-X source.
One true old measured template supplies actual prior/output G and
full Rout2, actual fiber/forest/cuts/physical row history. Use
literal original old scalar metric/parent/read source, not hard2.
Raw Scl is the actual full nonlinear raw physical U action and
retains its own source. Native source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open Matrix
open scoped BigOperators Matrix

variable {N M:ℕ+}{Read Key J I R FineCell CoarseCell:Type}
  [Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)

/-- Direct physical selected bundle with the true old measured Gout.
The common field is structural actual OLD input, not numeric
hard2. Actual A/T selected source and cut relation required. -/
def actualMeasuredOldOrdinarySameXAll
    (_hcut:A.cut=T.common.cutF)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)
    (incOut:ActualStationaryAxisIncidence M)
    (wave:ℂ)(z:A.used→ℝ):ActualOrdinaryCumulativeHeldBundle N M Read :=
  A.sameXAll T.common.spinHs T.common.spinStep T.common.cutC U gf gc CF CC fitF fitC
    aF aC d0 χ T.common.forest T.common.η T.common.K T.common.a T.common.readX readVs T.common.readC
    T.common.Gin (T.measuredGraphData incOut) wave z


/-- Current old scalar uses exact previous old metric and same actual
new measured Rout2, with one existing native relative contour log
and raw Scl. B must be the exact selected old bundle; direct client
below binds it concretely. -/
def actualMeasuredOldOrdinarySameXScalar
    (B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (σin σout:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (incOut:ActualStationaryAxisIncidence M)(lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Scl:PathMatrix (Slot M) (Slot M)):
    PathMatrix (Slot M) (Slot M) :=
  let Iin := actualOldOrdinaryIncomingScalarOnX432 T.common.spinStep B T.common.cutF T.common.cutC
    T.common.gaugeHs σin incIn Rin T.common.a keepRin keepJin
  actualOldOrdinaryCumulativeScalarComplete432 T.common.spinStep B T.common.cutC
    (T.common.gaugeHs++[T.common.gaugeStep]) σout incOut (T.measuredRout2 σin incIn Rin lo hi)
    T.common.a lo hi keepRout keepJout keepLog Iin Scl

def actualMeasuredOldOrdinarySelectedScalar
    (hcut:A.cut=T.common.cutF)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)
    (incOut:ActualStationaryAxisIncidence M)
    (wave:ℂ)(z:A.used→ℝ)
    (σin σout:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey
      (actualMeasuredOldOrdinarySameXAll A T hcut U gf gc CF CC fitF fitC
        aF aC d0 χ readVs incOut wave z)))
    (Scl:PathMatrix (Slot M) (Slot M)):
    PathMatrix (Slot M) (Slot M) :=
  actualMeasuredOldOrdinarySameXScalar T
    (actualMeasuredOldOrdinarySameXAll A T hcut U gf gc CF CC fitF fitC
      aF aC d0 χ readVs incOut wave z)
    σin σout incIn Rin incOut lo hi keepRin keepJin keepRout keepJout keepLog Scl


/-- Exact original old scalar read decoder on the same actual measured
bundle and actual source fields. Prior read uses actual old shift and
physical parent key via existing native full old decoder. Raw Scl
retains its independent true raw read list. -/
def actualMeasuredOldOrdinarySameXScalarReads
    (B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (σin σout:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (incOut:ActualStationaryAxisIncidence M)(lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Scl:PathMatrix (Slot M) (Slot M))
    (rCl:∀i j,Scl.Path i j→List Read)
    (i j:Slot M)
    (p:(actualMeasuredOldOrdinarySameXScalar T B σin σout incIn Rin
      incOut lo hi keepRin keepJin keepRout keepJout keepLog Scl).Path i j):
    List Read :=
  let Iin := actualOldOrdinaryIncomingScalarOnX432 T.common.spinStep B T.common.cutF T.common.cutC
    T.common.gaugeHs σin incIn Rin T.common.a keepRin keepJin
  let rI := actualOldOrdinaryIncomingScalarReads432 T.common.spinStep B
    T.common.cutF T.common.cutC T.common.gaugeHs σin incIn Rin T.common.a
    keepRin keepJin T.common.spinReadX
  actualOldOrdinaryCumulativeScalarReads432 T.common.spinStep B T.common.cutC
    (T.common.gaugeHs++[T.common.gaugeStep]) σout incOut (T.measuredRout2 σin incIn Rin lo hi)
    T.common.a lo hi keepRout keepJout keepLog Iin Scl
    T.common.spinReadC rI rCl i j p

end Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
