import DtrClaim

/-!
# Recover pointwise errors from all subevent integrals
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
open ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {E : Set X} {ε : ℝ}

theorem real_bound {f : X → ℝ} (hf : Integrable f μ) (e : MeasurableSet E)
    (h : ∀ D, MeasurableSet D → D ⊆ E → |∫ x in D, f x ∂μ| ≤ μ.real D * ε) :
    ∀ᵐ x ∂μ.restrict E, |f x| ≤ ε := by
  have u : 0 ≤ᵐ[μ.restrict E] fun x => ε - f x := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter
      ((integrable_const ε).sub hf).integrableOn ?_
    intro s hs _
    rw [integral_sub (integrable_const ε) hf.integrableOn,setIntegral_const,smul_eq_mul,sub_nonneg]
    exact (abs_le.mp (h _ (hs.inter e) inter_subset_right)).2
  have v : 0 ≤ᵐ[μ.restrict E] fun x => ε + f x := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter
      ((integrable_const ε).add hf).integrableOn ?_
    intro s hs _
    rw [integral_add (integrable_const ε) hf.integrableOn,setIntegral_const,smul_eq_mul]
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (h _ (hs.inter e) inter_subset_right)).1
  filter_upwards [u,v] with x a b
  change 0 ≤ ε + f x at b
  rw [add_comm] at b
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr b,sub_nonneg.mp a⟩

theorem complex_bound {f : X → ℂ} (hf : Integrable f μ) (e : MeasurableSet E)
    (h : ∀ D, MeasurableSet D → D ⊆ E → ‖∫ x in D, f x ∂μ‖ ≤ μ.real D * ε) :
    ∀ᵐ x ∂μ.restrict E, ‖f x‖ ≤ ε + ε := by
  have a : ∀ᵐ x ∂μ.restrict E, |(f x).re| ≤ ε := by
    apply real_bound hf.re e
    intro D d s
    rw [integral_re hf.integrableOn]
    exact (Complex.abs_re_le_norm _).trans (h D d s)
  have b : ∀ᵐ x ∂μ.restrict E, |(f x).im| ≤ ε := by
    apply real_bound hf.im e
    intro D d s
    rw [integral_im hf.integrableOn]
    exact (Complex.abs_im_le_norm _).trans (h D d s)
  filter_upwards [a,b] with x hx hy
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)

#print axioms SourcedLimits.real_bound
#print axioms SourcedLimits.complex_bound
end SourcedLimits
