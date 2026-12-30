import CyDiagonal

/-!
# The invariant subspace is unitarily identified with scalar L²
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
  {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}
  (w : ∀ f : C(X,ℂ), U (ContinuousMap.toLp 2 μ ℂ f) = orbit T g f)

include w in
theorem realize (s : Seed T) (a : Graded T) (b : AlgebraOf T S) (r : Readout T g μ) :
    Realization T g μ U := by
  refine ⟨fun v => ⟨from_fixed g w s a b v,?_⟩,?_,?_⟩
  · rintro ⟨f,rfl⟩
    exact to_fixed g w s b r f
  · intro f h
    have e : f = ContinuousMap.toLp 2 μ ℂ (g 1) := by
      rw [map_one]
      exact Lp.ext (h.trans ((1 : C(X,ℂ)).coeFn_toLp (p := 2) (𝕜 := ℂ) μ).symm)
    rw [e,generator g w]
    rfl
  · intro B f h
    have l := diagonal g w r B f
    obtain ⟨k,y⟩ := from_fixed g w s a b _
      (sent s ((b _).mp B.2) (to_fixed g w s b r f))
    rw [← y,inverse] at l
    rw [← y,U.injective.eq_iff]
    exact ⟨fun e => Lp.ext (e.trans l.symm),fun e => e.symm ▸ l⟩

#print axioms CyclicSpectrum.realize
end CyclicSpectrum
