import MnuScale
import RowEnd

/-!
# Finite central readings characterize scalar obstructions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

theorem report_iff (C : Central T) : ReportTests C ↔ BatchTests C := by
  simp only [ReportTests,BatchTests,Report,Batch,failure_sum]

theorem reports : ReportClaim := by
  intro T l f C F g
  exact ⟨report_iff C,((report_iff C).trans (batches l f C ⟨F,g⟩).2).trans
    (scalar_criterion l f g)⟩

#print axioms SourcedLimits.report_iff
#print axioms SourcedLimits.reports
end SourcedLimits
