import TexCenter
import HgmPair

/-!
# Equation (14) for the Gram form of a finite family of Schwartz smears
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

theorem variance_identity : VarianceIdentity := by
  intro T D h sp d m f W V z hz
  rw [gram_eq (F := whole T) h]
  refine Eq.trans (integral_congr_ae ?_) (centered_square h sp d (prod_approx h d f W V) hz)
  filter_upwards [good_fields d] with x hx
  rw [gram_eq (F := D.F x) hx]
  rfl

#print axioms HeatLimit.variance_identity
end HeatLimit
