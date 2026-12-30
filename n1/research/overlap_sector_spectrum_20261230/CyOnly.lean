import CyRange

/-!
# Uniqueness of cyclic coordinates from the image of the unit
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

omit [T2Space X] in
theorem continuous_test (p : Realization T g μ U) (f : C(X,ℂ)) :
    U (ContinuousMap.toLp 2 μ ℂ f) = orbit T g f := by
  let j := ContinuousMap.toLp 2 μ ℂ (1 : C(X,ℂ))
  have u : j =ᵐ[μ] fun _ => 1 := (1 : C(X,ℂ)).coeFn_toLp (p := 2) (𝕜 := ℂ) μ
  have e : ContinuousMap.toLp 2 μ ℂ f =ᵐ[μ] fun x => g (g.symm f) x * j x := by
    filter_upwards [u,f.coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with x hx t
    rw [hx,g.apply_symm_apply,t,mul_one]
  have h := (p.2.2 (g.symm f) j _).mp e
  rw [p.2.1 _ u] at h
  exact h

include w in
theorem only (r : Readout T g μ) {V : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}
    (k : Realization T g μ V) : V = U := by
  have h : (fun x => V x) = fun x => U x := by
    apply (test_dense g r).equalizer V.continuous U.continuous
    funext f
    exact (continuous_test g k f).trans (w f).symm
  exact DFunLike.coe_injective h

#print axioms CyclicSpectrum.continuous_test
#print axioms CyclicSpectrum.only
end CyclicSpectrum
