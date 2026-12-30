import SdMeasure

/-!
# A scalar multiplication law on a standard measure space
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

open scoped ENNReal

theorem lift_laws [CompactSpace X] [BorelSpace X]
    (k : MeasurePreserving π μ ν) (h : Readout T g μ)
    (d : ∀ B, z B ∘ π =ᵐ[μ] g B) : Scalars T g μ ν π z := by
  have mem (f : Y → ℂ) (mf : Measurable f) (b : MemLp (f ∘ π) ∞ μ) :
      MemLp f ∞ ν := by
    rw [← k.map_eq]
    exact (memLp_map_measure_iff mf.aestronglyMeasurable k.aemeasurable).mpr b
  have int (f : Y → ℂ) (mf : Measurable f) : (∫ y, f y ∂ν) = ∫ x, f (π x) ∂μ := by
    rw [← k.map_eq,integral_map k.aemeasurable mf.aestronglyMeasurable]
  haveI := h.2.1
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · intro B
    have w : MemLp (z B ∘ π) ∞ μ :=
      (memLp_congr_ae (d B)).mpr ((g B).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    exact mem _ (measured _) w
  · intro B
    rw [int _ (measured (z B))]
    exact (integral_congr_ae (d B)).trans (h.2.2 B)
  · apply (pull_eq k (measured _) measurable_const).mpr
    filter_upwards [d 1] with x a
    rw [a,map_one]
    rfl
  · intro B
    apply (pull_eq k (measured _) (Complex.continuous_conj.measurable.comp (measured (z B)))).mpr
    filter_upwards [d (star B),d B] with x a b
    rw [a,map_star]
    exact congrArg (star : ℂ → ℂ) b.symm
  · intro A B
    apply (pull_eq k (measured _) ((measured (z A)).mul (measured (z B)))).mpr
    filter_upwards [d (A * B),d A,d B] with x a b c
    rw [a,map_mul]
    exact congrArg₂ (· * ·) b.symm c.symm

#print axioms StandardSpectrum.lift_laws
end StandardSpectrum
