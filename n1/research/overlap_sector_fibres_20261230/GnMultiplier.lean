import GnTransport

/-!
# Spectral coordinates act on the source of every unitary into the physical space
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]

variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (U : K ≃ₗᵢ[ℂ] T.H)

def multiplier : C(X,ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  (conjugate U).comp (S.subtype.comp (g.symm : C(X,ℂ) →⋆ₐ[ℂ] S))

theorem multiplier_through (f : C(X,ℂ)) (x : K) :
    U (multiplier g U f x) = (g.symm f).val (U x) := through U _ _

theorem multiplier_norm (f : C(X,ℂ)) :
    ‖multiplier g U f‖ = ‖(g.symm f).val‖ := norm_pull U _

#print axioms SectorIntegral.multiplier
#print axioms SectorIntegral.multiplier_through
#print axioms SectorIntegral.multiplier_norm
end SectorIntegral
