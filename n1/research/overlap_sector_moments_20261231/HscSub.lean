import HscClaim

/-!
# Canonical size survives any choice of the scale sequence
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem size_sub {n : ℕ} (p : Profiles n) (u : ℕ → ℕ) :
    CanonicalSize (p.r ∘ u) (p.change ∘ u) := by
  obtain ⟨A,v,w,b⟩ := p.size
  refine ⟨A ∘ u,(fun q => v (u q)),(fun q => w (u q)),?_⟩
  intro ε e k V l
  obtain ⟨C,t⟩ := b ε e k V l
  exact ⟨C,fun q => t (u q)⟩

#print axioms SectorMoments.size_sub
end SectorMoments
