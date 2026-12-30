import CyClaim
import GsEnd
import PvEnd

/-!
# The continuous functions act isometrically in the vacuum norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    {μ : Measure X}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

def orbit (T : Theory) {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (e : S ≃⋆ₐ[ℂ] C(X,ℂ)) : C(X,ℂ) →ₗ[ℂ] T.H where
  toFun f := (e.symm f).val T.Ω
  map_add' f k := by
    have t : e.symm (f+k) = e.symm f + e.symm k := e.symm.map_add' _ _
    rw [t]
    rfl
  map_smul' c f := by
    have t : e.symm (c • f) = c • e.symm f := e.symm.map_smul' _ _
    rw [t]
    rfl

theorem orbit_inner [IsFiniteMeasure μ] (h : Readout T g μ) (f k : C(X,ℂ)) :
    ⟪orbit T g f,orbit T g k⟫_ℂ =
      ⟪ContinuousMap.toLp 2 μ ℂ f,ContinuousMap.toLp 2 μ ℂ k⟫_ℂ := by
  have u := h.2.2 (star (g.symm f) * g.symm k)
  rw [map_mul,map_star,g.apply_symm_apply,g.apply_symm_apply] at u
  change _ = ⟪(T.Ω : T.H),(g.symm f).val.adjoint ((g.symm k).val T.Ω)⟫_ℂ at u
  rw [ContinuousLinearMap.adjoint_inner_right] at u
  rw [ContinuousMap.inner_toLp]
  refine u.symm.trans (integral_congr_ae (Eventually.of_forall ?_))
  exact fun x => mul_comm _ _

theorem orbit_norm [IsFiniteMeasure μ] (h : Readout T g μ) (f : C(X,ℂ)) :
    ‖orbit T g f‖ = ‖ContinuousMap.toLp 2 μ ℂ f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (orbit T g f),orbit_inner g h,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

#print axioms CyclicSpectrum.orbit
#print axioms CyclicSpectrum.orbit_inner
#print axioms CyclicSpectrum.orbit_norm
end CyclicSpectrum
