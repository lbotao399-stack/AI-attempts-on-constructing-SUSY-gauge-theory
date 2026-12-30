import CyClaim
import VcEnd

/-!
# The square-integrable coordinate isometry and its adjoint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {μ : Measure X} {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}

theorem invariant (r : Realization T g μ U) (f : Lp ℂ 2 μ) : Fixed T (U f) :=
  (r.1 _).mpr ⟨f,rfl⟩

omit [TopologicalSpace X] in
theorem inverse_left (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (f : Lp ℂ 2 μ) :
    U.toContinuousLinearMap.adjoint (U f) = f := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_map y f

theorem inverse_right (r : Realization T g μ U) (v : T.H) :
    U (U.toContinuousLinearMap.adjoint v) = (proj T v : T.H) := by
  refine fixed_eq (invariant r _) (fixed_proj v) ?_
  intro w p
  rw [test_proj p]
  obtain ⟨f,rfl⟩ := (r.1 _).mp p
  rw [U.inner_map_map,ContinuousLinearMap.adjoint_inner_right]
  rfl

def compress (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T.H →L[ℂ] T.H :=
  U.toContinuousLinearMap.comp (A.comp U.toContinuousLinearMap.adjoint)

theorem supported (r : Realization T g μ U) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Supported T (compress (T := T) U A) := by
  refine ⟨fun _ => invariant r _,fun v => ?_⟩
  rw [compress,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  exact invariant r _

#print axioms SectorLInfinity.invariant
#print axioms SectorLInfinity.inverse_left
#print axioms SectorLInfinity.inverse_right
#print axioms SectorLInfinity.compress
#print axioms SectorLInfinity.supported
end SectorLInfinity
