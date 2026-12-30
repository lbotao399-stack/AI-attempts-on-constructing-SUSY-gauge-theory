import SdMeasure

/-!
# Intertwining of the full diagonal algebra after passage to the factor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {μ : Measure X} {ν : Measure Y} {π : X → Y} {z : S →ₗ[ℂ] Lp ℂ 2 ν}

theorem factor_action {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H} (k : MeasurePreserving π μ ν)
    (u : Realization T g μ U) (d : ∀ B, z B ∘ π =ᵐ[μ] g B)
    (W : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (e : ∀ f, W f =ᵐ[μ] f ∘ π) :
    Acts T ν z (U.comp W.toLinearIsometry) := by
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [u.1]
    exact ⟨fun ⟨f,h⟩ => ⟨W.symm f,by change U (W (W.symm f)) = _;rwa [W.apply_symm_apply]⟩,
      fun ⟨f,h⟩ => ⟨W f,h⟩⟩
  · intro f h
    exact u.2.1 (W f) ((e f).trans ((pull_eq k (measured _) measurable_const).mp h))
  · intro B f h
    change _ ↔ U (W h) = B.val (U (W f))
    rw [← u.2.2, pull_eq k (measured _) ((measured (z B)).mul (measured f))]
    have t : (fun y => z B y * f y) ∘ π =ᵐ[μ] (fun x => g B x * W f x) := by
      filter_upwards [d B,e f] with x a b
      exact congrArg₂ (· * ·) a b.symm
    exact ⟨fun a => ((e h).trans a).trans t,fun a => ((e h).symm.trans a).trans t.symm⟩

#print axioms StandardSpectrum.factor_action
end StandardSpectrum
