import FdGraph
import FdStar

/-!
# Graph closures, adjoints and regularity of smeared fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem regular : RegularClaim := by
  intro T W d r b a
  have j : Dense (T.U.smooth : Set T.H) := by
    apply Dense.mono _ d
    rintro _ ⟨x,_,rfl⟩
    exact x.2
  have k := adjoints W r b a
  refine ⟨j,fun V f => ?_⟩
  have c := closable j k V f
  exact ⟨c,c.closure_isClosed,graph_core b r c,
    fun g u => (inclusion j (formal k V u)).2,continuous_field b V⟩

#print axioms FieldReconstruction.regular
end FieldReconstruction
