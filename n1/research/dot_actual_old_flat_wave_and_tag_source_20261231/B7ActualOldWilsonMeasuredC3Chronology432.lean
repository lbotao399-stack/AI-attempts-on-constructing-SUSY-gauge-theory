import B7ActualOldMeasuredStationaryChronology432
import ActualFlagshipBareWilsonTopC3C4Initializer432

/-! Actual original old Wilson initialization and chronological C3
bank reentry into the measured matter source. The prior classical
bank is the already constructed represented-Wilson matching bank,
not empty. Every ordinary advance uses the same physical previous
step/row and its true admitted ideal rectangle mesh source.
No hard-two gauge step is inserted. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.VariableHistory
open XuGap.ActualFiniteSU2OverlapU01

abbrev ActualOldMeasuredC3Key432 (N:ℕ+):Type:=
  ActualClassicalC3CoverKey432 N×ActualStationaryHChannel

variable {N M:ℕ+}{Read I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- The actual top Wilson row may be supplied separately from the
current ordinary comparison row. Its true choice is fixed in the
original unmasked trajectory, not fitted at this measurement. -/
def actualOldWilsonTopFirstMeasured432
    (topRow:ActualOrdinaryRowConstants)(topMeshes:ActualFlagshipWilsonTopFamily432)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (forest:ActualAuxiliaryForestPaths N.val)
    (incIn:ActualStationaryAxisIncidence N)(incOut:ActualStationaryAxisIncidence M)
    (σin σout:ℝ)(lo hi:ℝ)(η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldMeasuredStationaryState N M Read (ActualOldMeasuredC3Key432 N) I :=
  actualOldBareFirstMeasuredStationaryState step hNM row data cutF cutC forest
    incIn incOut (actualFlagshipBareRectWilsonPrior3_432 topRow topMeshes [])
    σin σout lo hi η K a readX readC

/-- The physical previous measured state, with its actual original
classical C3 incoming roster already bound to one chronological
represented Wilson source. C4 is part of that same classical fold;
the current stationary matter force needs its C3 only. -/
structure ActualOldWilsonMeasuredState432
    (N M:ℕ+)(Read I:Type)[Fintype I][Nonempty I][DecidableEq I] where
  topRow:ActualOrdinaryRowConstants
  topMeshes:ActualFlagshipWilsonTopFamily432
  before:List ActualFlagshipBareRectStage432
  measured:ActualOldMeasuredStationaryState N M Read (ActualOldMeasuredC3Key432 N) I
  history_eq:measured.template.common.gaugeHs=before.map ActualFlagshipBareRectStage432.step
  priorC3_eq:measured.template.common.priorC3=
    actualFlagshipBareRectWilsonPrior3_432 topRow topMeshes before

def actualOldWilsonTopState432
    (topRow:ActualOrdinaryRowConstants)(topMeshes:ActualFlagshipWilsonTopFamily432)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (forest:ActualAuxiliaryForestPaths N.val)
    (incIn:ActualStationaryAxisIncidence N)(incOut:ActualStationaryAxisIncidence M)
    (σin σout:ℝ)(lo hi:ℝ)(η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldWilsonMeasuredState432 N M Read I where
  topRow:=topRow
  topMeshes:=topMeshes
  before:=[]
  measured:=actualOldWilsonTopFirstMeasured432 topRow topMeshes step hNM row data
    cutF cutC forest incIn incOut σin σout lo hi η K a readX readC
  history_eq:=rfl
  priorC3_eq:=rfl

namespace ActualOldWilsonMeasuredState432
variable {P:ℕ+}{PrevRead PrevI:Type}
  [Fintype PrevI][Nonempty PrevI][DecidableEq PrevI]

/-- The exact previous step and previous row already used in its
measured matter source, with the actual same ideal rectangle
mesh family registered once for this stage. -/
def appendStage
    (prev:ActualOldWilsonMeasuredState432 P N PrevRead PrevI)
    (meshes:ActualFlagshipBareRectangleMeshFamily432 prev.measured.template.common.gaugeStep):
    List ActualFlagshipBareRectStage432 :=
  prev.before++[⟨prev.measured.template.common.gaugeStep,
    prev.measured.template.common.row,meshes⟩]

def next
    (prev:ActualOldWilsonMeasuredState432 P N PrevRead PrevI)
    (meshes:ActualFlagshipBareRectangleMeshFamily432 prev.measured.template.common.gaugeStep)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutC:Paper.Lattice M)(forest:ActualAuxiliaryForestPaths N.val)
    (incOut:ActualStationaryAxisIncidence M)(σout:ℝ)(lo hi:ℝ)
    (η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldWilsonMeasuredState432 N M Read I where
  topRow:=prev.topRow
  topMeshes:=prev.topMeshes
  before:=prev.appendStage meshes
  measured:=actualOldNextMeasuredStationaryState prev.measured step hNM row data
    cutC forest (actualFlagshipBareRectWilsonPrior3_432 prev.topRow prev.topMeshes
      (prev.appendStage meshes)) incOut σout lo hi η K a readX readC
  history_eq:=by
    change prev.measured.gaugeOut=(prev.appendStage meshes).map ActualFlagshipBareRectStage432.step
    simp [appendStage,ActualOldMeasuredStationaryState.gaugeOut,prev.history_eq]
  priorC3_eq:=rfl

end ActualOldWilsonMeasuredState432
end Step17Source.Occupied.Marked
