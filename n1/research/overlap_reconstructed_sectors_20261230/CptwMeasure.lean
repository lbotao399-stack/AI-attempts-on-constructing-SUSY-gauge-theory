import DtrClaim
import Mathlib.Probability.Process.PartitionFiltration
import Mathlib.Probability.Martingale.Convergence

/-!
# Cell averages on one fixed finite filtration
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

variable {X : Type} [MeasurableSpace X] [CountablyGenerated X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem cell_positive (n : ℕ) : ∀ᵐ x ∂μ, μ.real (countablePartitionSet n x) ≠ 0 := by
  have q : ∀ᵐ x ∂μ, ∀ D : countablePartition X n, μ D.val = 0 → x ∉ D.val := by
    rw [ae_all_iff]
    intro D
    by_cases h : μ D.val = 0
    · have a : ∀ᵐ x ∂μ, x ∉ D.val := by simpa only [ae_iff,not_not,setOf_mem_eq] using h
      exact a.mono fun _ x _ => x
    exact .of_forall fun _ z => (h z).elim
  filter_upwards [q] with x h
  exact (ENNReal.toReal_pos
    (fun e => h ⟨_,countablePartitionSet_mem n x⟩ e (mem_countablePartitionSet n x))
    (measure_ne_top μ _)).ne'

theorem cell_constant {g : X → ℝ} {n : ℕ}
    (h : Measurable[countableFiltration X n] g) (x : X)
    {y : X} (hy : y ∈ countablePartitionSet n x) : g y = g x := by
  have s := h (measurableSet_singleton (g x))
  obtain ⟨S,u,w⟩ := (measurableSet_generateFrom_countablePartition_iff _ _).mp s
  have a : x ∈ g ⁻¹' {g x} := rfl
  rw [w] at a
  obtain ⟨E,hE,hx⟩ := mem_sUnion.mp a
  have e := (countablePartitionSet_eq_iff x (u hE)).mpr hx
  change y ∈ g ⁻¹' {g x}
  rw [w]
  exact mem_sUnion.mpr ⟨E,hE,e ▸ hy⟩

theorem cell_real {f : X → ℝ} (hf : Integrable f μ) (n : ℕ) :
    ∀ᵐ x ∂μ, (μ.real (countablePartitionSet n x))⁻¹ * (∫ y in countablePartitionSet n x, f y ∂μ)
      = (μ[f | countableFiltration X n]) x := by
  filter_upwards [cell_positive (μ := μ) n] with x hx
  let D := countablePartitionSet n x
  have d := measurableSet_countableFiltration_countablePartitionSet n x
  have h : (∫ y in D, f y ∂μ) = μ.real D * (μ[f | countableFiltration X n]) x := by
    rw [← setIntegral_condExp ((countableFiltration X).le n) hf d]
    have a : MeasurableSet D := measurableSet_countablePartitionSet _ _
    rw [setIntegral_congr_fun a (g := fun _ => (μ[f | countableFiltration X n]) x)
      (fun _ hy => cell_constant stronglyMeasurable_condExp.measurable x hy),
      setIntegral_const,smul_eq_mul]
  exact (congrArg ((μ.real D)⁻¹ * ·) h).trans (inv_mul_cancel_left₀ hx _)

#print axioms SourcedLimits.cell_positive
#print axioms SourcedLimits.cell_constant
#print axioms SourcedLimits.cell_real
end SourcedLimits
