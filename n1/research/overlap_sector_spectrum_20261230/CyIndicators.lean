import CyEnd

/-!
# Measurable sets act as central indicator tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

open scoped Classical
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
  {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}

def flag (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) : Lp ℂ 2 μ :=
  if h : MeasurableSet A then indicatorConstLp 2 h (measure_ne_top μ A) 1 else 0

omit [TopologicalSpace X] in
theorem full_flag (μ : Measure X) [IsFiniteMeasure μ] :
    flag μ univ =ᵐ[μ] fun _ => 1 := by
  rw [flag,dif_pos MeasurableSet.univ]
  have h : ⇑(indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)) =ᵐ[μ]
      univ.indicator (fun _ => 1) := indicatorConstLp_coeFn
  rwa [Set.indicator_univ] at h

omit [TopologicalSpace X] in
theorem read_flag (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (A : Set X) (h : MeasurableSet A) (v : T.H) :
    ⟪U (flag μ A),v⟫_ℂ = ∫ x in A, U.toContinuousLinearMap.adjoint v x ∂μ := by
  change ⟪U.toContinuousLinearMap (flag μ A),v⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,flag,dif_pos h]
  exact L2.inner_indicatorConstLp_one _ _ _

theorem vacuum (p : Realization T g μ U) :
    U.toContinuousLinearMap.adjoint T.Ω =ᵐ[μ] (fun _ => 1) := by
  have w := full_flag μ
  have k : U.toContinuousLinearMap.adjoint T.Ω = flag μ univ := by
    rw [← p.2.1 _ w,inverse]
  rw [k]
  exact w

#print axioms CyclicSpectrum.flag
#print axioms CyclicSpectrum.full_flag
#print axioms CyclicSpectrum.read_flag
#print axioms CyclicSpectrum.vacuum
end CyclicSpectrum
