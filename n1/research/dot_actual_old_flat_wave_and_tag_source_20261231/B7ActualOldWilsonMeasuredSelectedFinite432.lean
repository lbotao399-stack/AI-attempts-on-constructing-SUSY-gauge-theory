import B7ActualOldWilsonMeasuredSharedRow432
import B7ActualOldOrdinarySameXMeasuredHeldFiniteFamilies432

/-! Direct actual old Wilson chronological measured state consumer
for the held finite primitive/graph/scalar families. The actual
shared prior/output row and scalar unit metric are fixed by S. The compiler
must not supply a second independent prior Rin, Gin, inc or metric
at this selected client. Same original physical A/complete read
receipt remains required. Native source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.MeasuredOldWilsonFinite
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
variable {N M:ℕ+}{Read J I R FineCell CoarseCell:Type}
  [Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
variable (hcut:A.cut=S.source.measured.template.common.cutF)
variable (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)(wave:ℂ)

/-- All downstream roles read the SAME already populated actual
chronological measured graph and unchanged same A physical chart. -/
def actualOldWilsonMeasuredSelectedAll432:
    (A.used→ℝ)→ActualOrdinaryCumulativeHeldBundle N M Read :=
  actualMeasuredOldOrdinarySameXAll A S.source.measured.template hcut U gf gc CF CC fitF fitC
    aF aC d0 χ readVs S.source.measured.incOut wave

local notation "B" => actualOldWilsonMeasuredSelectedAll432 A S hcut U gf gc CF CC fitF fitC
    aF aC d0 χ readVs wave
local notation "z0" => (0:A.used→ℝ)

def actualOldWilsonMeasuredSelectedWick432
    (keep:ActualWickPrimitiveKeep (B z0).wick):
    ActualHeldWickPrimitiveFamilies (A.used→ℝ) N M :=
  actualMeasuredOldOrdinaryHeldCompletePrimitives A S.source.measured.template
    hcut U gf gc CF CC fitF fitC aF aC d0 χ readVs S.source.measured.incOut wave keep

def actualOldWilsonMeasuredSelectedGraph432
    (keep:∀i j,Finset ((B z0).graph.Path i j)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  actualMeasuredOldOrdinaryHeldGraphFamily A S.source.measured.template
    hcut U gf gc CF CC fitF fitC aF aC d0 χ readVs S.source.measured.incOut wave keep

/-- Same scalar path role with true previous and current measured
stationary coefficients already carried by S. Actual nonlinear raw
Scl and complete physical reads are separately registered. -/
def actualOldWilsonMeasuredSelectedScalar432
    (keepRin:Finset (ActualFirstStationaryScalarRootKey S.source.measured.incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey S.source.measured.incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey (B z0)))
    (Scl:ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  actualMeasuredOldOrdinaryHeldScalarFamily A S.source.measured.template
    hcut U gf gc CF CC fitF fitC aF aC d0 χ readVs S.source.measured.incOut wave
    S.source.measured.σin S.source.measured.σout S.source.measured.incIn S.source.measured.Rin
    S.source.measured.lo S.source.measured.hi keepRin keepJin keepRout keepJout keepLog Scl

end Step17Source.Occupied.Marked.MeasuredOldWilsonFinite
