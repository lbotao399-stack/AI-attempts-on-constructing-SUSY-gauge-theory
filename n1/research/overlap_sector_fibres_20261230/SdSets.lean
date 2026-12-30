import SdClaim

/-!
# Measurable sets modulo null sets from the range of a pullback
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

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {π : X → Y}

theorem pull_sets [IsFiniteMeasure μ] (W : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (e : ∀ f, W f =ᵐ[μ] f ∘ π) : AllSets μ π := by
  intro A hA
  let u := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  have a : ⇑u =ᵐ[μ] A.indicator (fun _ => 1) := indicatorConstLp_coeFn
  let v := W.symm u
  have b : ⇑u =ᵐ[μ] v ∘ π := by
    have k := e v
    rw [show W v = u from W.apply_symm_apply _] at k
    exact k
  refine ⟨{y | v y = 1},measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable
    measurable_const,?_⟩
  filter_upwards [a,b] with x j k
  have z : v (π x) = A.indicator (fun _ => (1 : ℂ)) x := k.symm.trans j
  change (x ∈ A) = (v (π x) = 1)
  rw [z]
  by_cases u : x ∈ A <;> simp [Set.indicator,u]

theorem resolve [IsFiniteMeasure μ] (h : MeasurePreserving π μ ν)
    (p : Function.Surjective
      (Lp.compMeasurePreservingₗᵢ ℂ π h : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ)) :
    Resolution μ ν π := by
  let W := LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ π h : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ) p
  have e (f : Lp ℂ 2 ν) : W f =ᵐ[μ] f ∘ π := Lp.coeFn_compMeasurePreserving f h
  refine ⟨h,pull_sets W e,W,e,?_⟩
  intro D d
  exact LinearIsometryEquiv.ext fun f => Lp.ext ((d f).trans (e f).symm)

#print axioms StandardSpectrum.pull_sets
#print axioms StandardSpectrum.resolve
end StandardSpectrum
