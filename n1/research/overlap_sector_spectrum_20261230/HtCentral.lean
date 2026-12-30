import HtData

/-! Central indicator tests follow from the canonical L² coefficient. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues CyclicSpectrum SectorRank
namespace SectorHeat
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}
  {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}

omit [TopologicalSpace X] in
theorem indicator_tests (Y : T.H) {f : X → ℂ}
    (e : f =ᵐ[μ] coefficient (T := T) U Y) : CentralTests U Y f := by
  have h : Integrable (coefficient (T := T) U Y) μ :=
    (Lp.memLp (U.toContinuousLinearMap.adjoint Y)).integrable (by norm_num)
  refine ⟨h.congr e.symm,?_⟩
  intro s hs
  rw [integral_congr_ae (ae_restrict_of_ae e)]
  exact (L2.inner_indicatorConstLp_one hs (measure_ne_top μ s)
    (U.toContinuousLinearMap.adjoint Y)).symm.trans
    (ContinuousLinearMap.adjoint_inner_right U.toContinuousLinearMap _ Y)

theorem unit_vacuum (r : Realization T g μ U) :
    U (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) 1) = (T.Ω : T.H) := by
  apply r.2.1
  exact indicatorConstLp_coeFn.trans (by simp)

#print axioms SectorHeat.indicator_tests
#print axioms SectorHeat.unit_vacuum
end SectorHeat
