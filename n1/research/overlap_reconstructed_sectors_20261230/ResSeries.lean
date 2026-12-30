import ResClaim
import SelEnd

/-!
# A common full-measure set for all orders and the designated chiral expansion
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
namespace ReconstructedSectors
variable {T : Theory}

theorem series : SeriesClaim := by
  intro T s t o D d S V ξ h
  have a : ∀ᵐ x ∂D.μ, MatchesSeries D S x := by
    unfold MatchesSeries
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    exact expansion T s t o D d n m (S n m)
  filter_upwards [d.operators,d.unique,a,expansion T s t o D d 6 6 V] with x f u p v
  obtain ⟨W,c,b⟩ := v
  exact ⟨f,u,p,W,c,b,h.sector _ W c b⟩

theorem injectivity (h : Fields T) (d : NoNumber T) : FieldInjective T := by
  intro V z
  have e := field_zero h V z
  apply d V 0
  intro f v
  rw [e]
  simp

#print axioms ReconstructedSectors.series
#print axioms ReconstructedSectors.injectivity
end ReconstructedSectors
