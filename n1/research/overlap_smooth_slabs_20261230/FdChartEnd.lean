import FdChartReg
import FdRegEnd

/-!
# Disjoint half-space supports suffice for the reflected approximation test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
open SectorValue ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory}

theorem chart_cone : ChartConeClaim := by
  intro T L P R M A h E i a b k w e
  exact regular_letters (T := T) E h (basic A) w k
    (chart_regular A h a (chart_phase A h i b) w e)

theorem chart_cover : ChartCoverClaim := by
  intro T L P R M A h E a b k l w ε e
  obtain ⟨c,u,v⟩ := l w ε e
  refine ⟨c,Submodule.span_mono (Set.image_mono ?_) u,v⟩
  exact fun y z => Or.inr (regular_letters (T := T) E h (basic A) y k
    (chart_regular A h a b y z))

#print axioms FieldReconstruction.chart_cone
#print axioms FieldReconstruction.chart_cover
end FieldReconstruction
