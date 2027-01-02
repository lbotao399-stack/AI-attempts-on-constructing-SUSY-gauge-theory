import B7ActualOldWilsonMeasuredSharedRow432
import ActualExplicitStationaryMeasuredChronologyJan02
import ActualExplicitGaugeChartJan02

/-! Physical gauge-only chronological carrier of original represented
single-grid Wilson source. Classical C3/C4 Scl, gauge owner and
optional sources need this carrier, not historical canonical
stationary G/I. The row constants and actual meshes are exactly
the original chronology. Source-only pending native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open XuGap.ActualFiniteSU2OverlapU01

variable {N M : ℕ+} {Read I : Type} [Fintype I][Nonempty I][DecidableEq I]

structure ActualExplicitClassicalGaugeCarrierJan02 (N M : ℕ+) (Read I : Type)
    [Fintype I][Nonempty I][DecidableEq I] where
  topRow : ActualOrdinaryRowConstants
  topMeshes : ActualFlagshipWilsonTopFamily432
  before : List ActualFlagshipBareRectStage432
  template : ActualOldOrdinaryStationaryPhysicalTemplate N M Read (ActualOldMeasuredC3Key432 N) I
  history_eq : template.common.gaugeHs=before.map ActualFlagshipBareRectStage432.step
  priorC3_eq : template.common.priorC3=
    actualFlagshipBareRectWilsonPrior3_432 topRow topMeshes before
  topRow_eq : topRow=(before.map ActualFlagshipBareRectStage432.row).headD template.common.row
  rowChain : actualOldMeasuredRowChain432 (before.map ActualFlagshipBareRectStage432.row)
    template.common.row

namespace ActualExplicitClassicalGaugeCarrierJan02
/-- Audit projection of historical carrier: proves which fields
are used, but new fit constructs this gauge-only carrier directly.
No measured G/I value follows into the projection. -/
def fromLegacy (S : ActualOldWilsonMeasuredSharedRowState432 N M Read I) :
    ActualExplicitClassicalGaugeCarrierJan02 N M Read I :=
  ⟨S.source.topRow,S.source.topMeshes,S.source.before,S.source.measured.template,
   S.source.history_eq,S.source.priorC3_eq,S.topRow_eq,S.rowChain⟩

variable (P : ActualExplicitClassicalGaugeCarrierJan02 N M Read I)
def appendStage
    (meshes : ActualFlagshipBareRectangleMeshFamily432 P.template.common.gaugeStep) :
    List ActualFlagshipBareRectStage432 :=
  P.before++[⟨P.template.common.gaugeStep,P.template.common.row,meshes⟩]

/-- Physical tree is the original literal actual per-cell forest mask,
not the old canonical stationary graph. -/
def tree := actualOldOrdinaryForestTreeMask432 P.template.common.forest

end ActualExplicitClassicalGaugeCarrierJan02
end Step17Source.Occupied.Marked
end
