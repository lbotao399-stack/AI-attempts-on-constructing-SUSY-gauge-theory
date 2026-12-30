import SdDense

/-!
# Closed range of the pullback contains the chosen dense family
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

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem pull_onto (π : X → ℕ → ℂ) (h : MeasurePreserving π μ (μ.map π))
    (d : ℕ → C(X,ℂ)) (v : ∀ n x, π x n = d n x)
    (q : DenseRange (fun n => ContinuousMap.toLp 2 μ ℂ (d n))) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ π h : Lp ℂ 2 (μ.map π) →ₗᵢ[ℂ] Lp ℂ 2 μ) := by
  let W := (Lp.compMeasurePreservingₗᵢ ℂ π h : Lp ℂ 2 (μ.map π) →ₗᵢ[ℂ] Lp ℂ 2 μ)
  intro f
  change f ∈ Set.range W
  refine closure_minimal ?_ W.isometry.isClosedEmbedding.isClosed_range (q f)
  rintro _ ⟨n,rfl⟩
  let b := fun y : ℕ → ℂ => y n
  have e : b ∘ π = d n := funext (v n)
  have a : MemLp b 2 (μ.map π) := by
    rw [memLp_map_measure_iff (measurable_pi_apply n).aestronglyMeasurable h.measurable.aemeasurable,e]
    exact (memLp_congr_ae ((d n).coeFn_toLp (𝕜 := ℂ) (p := 2) μ)).mp (Lp.memLp _)
  refine ⟨a.toLp b,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving _ h).trans
    ((ae_eq_comp h.measurable.aemeasurable a.coeFn_toLp).trans
      (e.symm ▸ ((d n).coeFn_toLp (p := 2) (𝕜 := ℂ) μ).symm))

#print axioms StandardSpectrum.pull_onto
end StandardSpectrum
