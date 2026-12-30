import LiBalance

/-!
# The vacuum expectation is countably additive on almost disjoint events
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
    {μ : Measure X} {P : Set X → S} {A B : Set X}

variable {ι : Type} [Countable ι] {E : ι → Set X}

theorem sum_mass (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (d : ∀ i, NullMeasurableSet (E i) μ)
    (m : ∀ i j, i ≠ j → μ (E i ∩ E j) = 0) :
    HasSum (fun i => ⟪(T.Ω : T.H),(P (E i)).val T.Ω⟫_ℂ)
      ⟪(T.Ω : T.H),(P (⋃ i, E i)).val T.Ω⟫_ℂ := by
  haveI : IsProbabilityMeasure μ := r.2.1
  have k : μ (⋃ i, E i) = ∑' i, μ (E i) := measure_iUnion₀ (fun i j h => m i j h) d
  have z : ∑' i, μ (E i) ≠ ∞ := k ▸ measure_ne_top μ (⋃ i, E i)
  simp_rw [fun i => mass s b r p (d i),mass s b r p (.iUnion d),measureReal_def]
  rw [k,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact Complex.hasSum_ofReal.mpr (ENNReal.hasSum_toReal z)

omit [Countable ι] in
theorem sum_apply (D : ι → S) (t : Finset ι) (v : T.H) :
    (∑ i ∈ t, D i).val v = ∑ i ∈ t, (D i).val v := by
  have k : (∑ i ∈ t, D i).val = ∑ i ∈ t, (D i).val := map_sum S.subtype D t
  rw [k,ContinuousLinearMap.sum_apply]

#print axioms SectorLInfinity.sum_mass
#print axioms SectorLInfinity.sum_apply
end SectorLInfinity
