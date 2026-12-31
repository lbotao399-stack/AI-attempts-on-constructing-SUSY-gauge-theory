import HscSub
import HcnEnd

/-!
# Building the native sector limit for all decompositions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem scaling : ScaleClaim := by
  intro P h l s z D d
  rw [ae_all_iff]
  intro n
  obtain ⟨p,A,c,t,a⟩ := l s z n
  obtain ⟨u,r,g⟩ := concentrate (labels n) p.h (readings (P.limit s) p) A (h s z) d t a
  filter_upwards [g] with x hx
  exact ⟨p.r ∘ u,p.change ∘ u,p.m,p.g,p.h ∘ u,form (labels n) A,fun q => p.pos (u q),
    p.zero.comp r.tendsto_atTop,size_sub p u,fun q => p.scale (u q),
    fun q => p.integral (u q),fun V W => hx W V,c⟩

#print axioms SectorMoments.scaling
end SectorMoments
