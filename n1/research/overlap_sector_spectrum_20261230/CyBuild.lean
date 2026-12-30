import CyIso

/-!
# The isometric extension from the continuous functions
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

variable [T2Space X] [IsFiniteMeasure μ]

theorem test_dense (h : Readout T g μ) :
    DenseRange (ContinuousMap.toLp 2 μ ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 μ) := by
  haveI := h.1
  exact ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)

theorem extend (r : Readout T g μ) :
    ∃ U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H, ∀ f, U (ContinuousMap.toLp 2 μ ℂ f) = orbit T g f := by
  let q := (ContinuousMap.toLp 2 μ ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 μ)
  have d := test_dense g r
  obtain ⟨W,_,h⟩ := DominatedState.factor q.toLinearMap d (orbit T g)
    zero_le_one (fun f => by rw [one_mul,orbit_norm g r];exact le_rfl)
  have t : (fun f => ‖W f‖) = fun f => ‖f‖ := by
    refine d.equalizer (by fun_prop) (by fun_prop) ?_
    funext f
    exact (congrArg norm (h f)).trans (orbit_norm g r f)
  exact ⟨⟨W.toLinearMap,fun f => congrFun t f⟩,h⟩

#print axioms CyclicSpectrum.test_dense
#print axioms CyclicSpectrum.extend
end CyclicSpectrum
