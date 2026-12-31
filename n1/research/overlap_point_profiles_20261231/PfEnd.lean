import PfBound

/-!
# Transfer from ordered point readings of the given reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon

theorem transfer : TransferClaim := by
  intro M S G o b m p P
  obtain ⟨κ,hk⟩ := heatExists
  obtain ⟨A,a,_⟩ := allPointVectors M.T (core b.fields b.relativity.spectrum) κ hk
  refine ⟨profile κ P,liftTest κ P,(fun _ hr => lift_scale κ P hr),?_,?_⟩
  · exact fun _ hr => lift_integral hk P hr
  intro r hr W V
  exact ⟨gram_two b hk a hr P W V,fun _ hd _ e => transfer_bound b hk a hr hd P W V e⟩

#print axioms PointProfiles.transfer
end PointProfiles
