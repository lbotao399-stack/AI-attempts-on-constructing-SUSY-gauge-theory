import CyOnly
import CyWitness

/-!
# The multiplicity-one model on the whole invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

theorem cyclic : CyclicClaim := by
  intro T s a X _ _ _ _ _ S g μ b r
  haveI := r.2.1
  obtain ⟨U,w⟩ := extend g r
  exact ⟨U,realize g w s a b r,fun _ k => only g w r k⟩

#print axioms CyclicSpectrum.cyclic
end CyclicSpectrum
