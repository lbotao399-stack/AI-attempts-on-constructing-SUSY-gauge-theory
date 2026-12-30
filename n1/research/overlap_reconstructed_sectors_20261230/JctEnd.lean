import JctLaws

/-!
# A joint central model and a unitary space of polynomial sections for the same reconstructed theory
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open SectorSpectrum SectorIntegral SectorGNS SectorLInfinity StandardSpectrum CyclicSpectrum TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem model : ModelClaim := by
  intro T l d
  obtain ⟨s,a,e,n,_⟩ := d
  refine ⟨SectorSeparable.hilbert s e l.dim_finite l.dim_top,?_⟩
  obtain ⟨X,t,m,c,y,b,S,g,μ,h,i,r,u,w,q,z⟩ := spectrum_model s a n
  letI := t
  letI := m
  letI := c
  letI := y
  letI := b
  obtain ⟨j,k⟩ := BorelCoordinates.standard s a e l.dim_finite l.dim_top g μ h i r
  obtain ⟨F,Q,L,v,f,p,g',m'⟩ := SectorIntegral.total g s a h r (proj T) (canonical T)
  exact ⟨X,t,m,c,y,b,S,g,μ,h,i,r,u,w,q,z,j,k,proj T,F,Q,L,canonical T,v,f,p,g',m' i⟩

#print axioms ReconstructedSectors.model
end ReconstructedSectors
