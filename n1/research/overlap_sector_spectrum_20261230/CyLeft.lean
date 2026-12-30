import CyClaim

/-!
# The adjoint is the inverse on the isometric range
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem inverse (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (f : Lp ℂ 2 μ) :
    U.toContinuousLinearMap.adjoint (U f) = f := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_map v f

#print axioms CyclicSpectrum.inverse
end CyclicSpectrum
