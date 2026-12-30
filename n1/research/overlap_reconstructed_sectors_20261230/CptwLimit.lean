import CptwMeasure

/-!
# Almost-sure recovery of complex integrable readings on a standard Borel space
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


theorem recover_real {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (μ.real (countablePartitionSet n x))⁻¹ *
      (∫ y in countablePartitionSet n x, f y ∂μ)) atTop (𝓝 (f x)) := by
  have q := tendsto_ae_condExp (μ := μ) (ℱ := countableFiltration X) f
  rw [iSup_countableFiltration] at q
  have e := condExp_of_aestronglyMeasurable' le_rfl hf.aestronglyMeasurable hf
  have u := ae_all_iff.mpr fun n => cell_real hf n
  filter_upwards [q,e,u] with x a b h
  rw [b] at a
  exact a.congr fun n => (h n).symm

theorem recover_complex {f : X → ℂ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (μ.real (countablePartitionSet n x))⁻¹ •
      (∫ y in countablePartitionSet n x, f y ∂μ)) atTop (𝓝 (f x)) := by
  filter_upwards [recover_real hf.re,recover_real hf.im] with x a b
  have q := a.ofReal.add (b.ofReal.mul_const Complex.I)
  have e (D : Set X) : (∫ y in D, RCLike.re (f y) ∂μ) = (∫ y in D, f y ∂μ).re :=
    integral_re hf.integrableOn
  have v (D : Set X) : (∫ y in D, RCLike.im (f y) ∂μ) = (∫ y in D, f y ∂μ).im :=
    integral_im hf.integrableOn
  have k (z : ℂ) : (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I = z :=
    Complex.re_add_im z
  rw [k] at q
  apply q.congr
  intro n
  rw [e,v]
  simp only [Complex.real_smul,Complex.ofReal_mul,mul_assoc,← mul_add,Complex.re_add_im]

#print axioms SourcedLimits.recover_real
#print axioms SourcedLimits.recover_complex
end SourcedLimits
