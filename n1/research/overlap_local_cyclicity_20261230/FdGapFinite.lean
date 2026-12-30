import FdGapClaim
import FdConeTests

/-!
# The ordinary one- and two-column tests already imply the separate diagonal estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction


theorem finite_letters : FiniteLetterClaim := by
  intro L R h U b n l g u X H Z e r d a
  obtain ⟨M,m⟩ := (d.compact.prod d.compact).exists_bound_of_continuousOn d.pair
  refine ⟨n,l,g,X,H,√M,e,r,d.compact,d.weight,d.inside,d.entry,d.original,?_⟩
  intro f j k
  refine ⟨u f,a f j k,?_,fun i => d.one i f j⟩
  apply Real.sqrt_le_sqrt
  refine (Complex.re_le_norm _).trans ?_
  rw [d.two f f j j]
  exact cone_pair_bound d.compact (doubled_box j) d.pair m

#print axioms FieldReconstruction.finite_letters
end FieldReconstruction
