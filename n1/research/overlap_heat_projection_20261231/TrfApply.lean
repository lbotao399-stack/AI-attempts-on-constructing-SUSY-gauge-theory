import TrfData
import ThrEnd
import TcrEnd

/-!
# The two transfers to the all-decompositions leaf and to mixed moments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments

theorem one : OneClaim := by
  intro P E l c h
  have g := Recon.builtLattice P E l c
  apply scaling (fun s _ => (g s).fields)
  intro s z n
  obtain ⟨p,A,i,j,D,d,u⟩ := h s z n
  have b := g s
  exact ⟨p,A,i,j,(criterion _ _ _ b.fields b.relativity.spectrum d).mpr u⟩

theorem moments : ExactClaim := by
  intro P h s z n
  obtain ⟨p,A,i,j,u⟩ := h s z n
  exact ⟨p,A,i,j,matched u⟩

#print axioms HeatLimit.one
#print axioms HeatLimit.moments
end HeatLimit
