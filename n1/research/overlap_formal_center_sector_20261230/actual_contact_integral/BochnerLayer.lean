import GaugeBase
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Support

/-! Bochner realization for a finite measure and for its pullback to a
measurable support. Pointwise bounds permit precomposition by arbitrary
measurable maps, including maps into null sets. All equalities below
use the original measure, with no division by the support mass. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace Gauge1655

variable {X : Type}

/-- A total representative of an observable defined only on the support. -/
def extendZero {s : Set X} (f : s → ℂ) (x : X) : ℂ := by
  classical
  exact if hx : x ∈ s then f ⟨x, hx⟩ else 0

theorem extendZero_val {s : Set X} (f : s → ℂ) (x : s) :
    extendZero f x.val = f x := by
  simp [extendZero, x.property]

variable [MeasurableSpace X]

def boundedMeasurable (f : X → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem bounded_integrable (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (h : boundedMeasurable f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := h
  exact (integrable_const (μ := μ) C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

def bochner (μ : Measure X) [IsFiniteMeasure μ] : IntGood X where
  good := boundedMeasurable
  const z := ⟨measurable_const, ‖z‖, fun _ => le_rfl⟩
  add := by
    intro f g hf hg
    obtain ⟨hm, A, ha⟩ := hf
    obtain ⟨hn, B, hb⟩ := hg
    exact ⟨hm.add hn, A + B, fun x =>
      (norm_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩
  mul := by
    intro f g hf hg
    obtain ⟨hm, A, ha⟩ := hf
    obtain ⟨hn, B, hb⟩ := hg
    refine ⟨hm.mul hn, A * B, fun x => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (ha x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (ha x))
  integrate f := ∫ x, f x ∂μ
  additive := by
    intro f g hf hg
    exact integral_add (bounded_integrable μ hf) (bounded_integrable μ hg)
  scale := by
    intro z f _
    exact integral_const_mul z f

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem good_integrable {f : X → ℂ} (h : (bochner μ).good f) :
    Integrable f μ := bounded_integrable μ h

theorem good_of_bound {f : X → ℂ} (hm : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : (bochner μ).good f :=
  ⟨hm, C, hC⟩

theorem good_precomp {Y : Type} [MeasurableSpace Y]
    {q : X → Y} (hq : Measurable q) {f : Y → ℂ} (hf : Measurable f)
    (hb : Bornology.IsBounded (Set.range f)) :
    (bochner μ).good (fun x => f (q x)) := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact good_of_bound μ (hf.comp hq) (C := C) (fun x => hC _ ⟨q x, rfl⟩)

theorem good_continuous [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {f : X → ℂ} (hf : Continuous f) : (bochner μ).good f := by
  have hc : IsCompact (Set.univ : Set X) := isCompact_univ
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact good_of_bound μ hf.measurable (C := C) (fun x => hC x (Set.mem_univ x))

theorem integral_bound {f : X → ℂ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    ‖(bochner μ).integrate f‖ ≤ C * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h)

/-- Restriction without normalization. Measurability of the set is required
in the comparison with the ambient integral. -/
def onSupport (s : Set X) : IntGood s := bochner (μ.comap (Subtype.val : s → X))

theorem good_restrict (s : Set X) {f : X → ℂ} (hf : (bochner μ).good f) :
    (onSupport μ s).good (fun x => f x.val) := by
  change boundedMeasurable f at hf
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.comp measurable_subtype_coe, C, fun x => hC x.val⟩

theorem good_continuousOn [TopologicalSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : IsCompact s) {f : X → ℂ} (hf : ContinuousOn f s) :
    (onSupport μ s).good (fun x => f x.val) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  exact ⟨(continuousOn_iff_continuous_restrict.mp hf).measurable, C,
    fun x => hC x.val x.property⟩

theorem support_integral {s : Set X} (hs : MeasurableSet s) (f : X → ℂ) :
    (onSupport μ s).integrate (fun x => f x.val) = ∫ x in s, f x ∂μ :=
  integral_subtype_comap hs f

theorem good_extend {s : Set X} (hs : MeasurableSet s) {f : X → ℂ}
    (hz : ∀ x, x ∉ s → f x = 0)
    (hf : (onSupport μ s).good (fun x => f x.val)) : (bochner μ).good f := by
  change boundedMeasurable (fun x : s => f x.val) at hf
  obtain ⟨hm, C, hC⟩ := hf
  have hc : sᶜ.restrict f = (fun _ => (0 : ℂ)) := funext fun x => hz x.val x.property
  refine ⟨measurable_of_restrict_of_restrict_compl hs hm ?_, max C 0, ?_⟩
  · rw [hc]
    exact measurable_const
  · intro x
    by_cases hx : x ∈ s
    · exact (hC ⟨x, hx⟩).trans (le_max_left C 0)
    · rw [hz x hx, norm_zero]
      exact le_max_right C 0

/-- A function controlled on the support and zero elsewhere has a genuine
ambient integral equal to its subtype integral, also for zero mass. -/
theorem support_zero {s : Set X} (hs : MeasurableSet s) {f : X → ℂ}
    (hz : ∀ x, x ∉ s → f x = 0)
    (hf : (onSupport μ s).good (fun x => f x.val)) :
    Integrable f μ ∧ (onSupport μ s).integrate (fun x => f x.val) = ∫ x, f x ∂μ := by
  have hi := good_integrable μ (good_extend μ hs hz hf)
  have a : Integrable f (μ.restrict s) := hi.mono_measure Measure.restrict_le_self
  have b : Integrable f (μ.restrict sᶜ) := hi.mono_measure Measure.restrict_le_self
  have z : (∫ x in sᶜ, f x ∂μ) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem hs.compl).mono fun x hx => hz x hx)
  have split := integral_add_measure a b
  rw [Measure.restrict_add_restrict_compl hs, z, add_zero] at split
  exact ⟨hi, (support_integral μ hs f).trans split.symm⟩

theorem extendZero_integral {s : Set X} (hs : MeasurableSet s)
    {f : s → ℂ} (hf : (onSupport μ s).good f) :
    Integrable (extendZero f) μ ∧
    (onSupport μ s).integrate f = ∫ x, extendZero f x ∂μ := by
  have hz : ∀ x, x ∉ s → extendZero f x = 0 := by
    intro x hx
    simp [extendZero, hx]
  have eq : (fun x : s => extendZero f x.val) = f := funext (extendZero_val f)
  have hr : (onSupport μ s).good (fun x => extendZero f x.val) := eq.symm ▸ hf
  have result := support_zero μ hs hz hr
  rw [eq] at result
  exact result

/-- Only the restriction of the observable to the closed support of the
continuous real weight needs a measurability and boundedness proof. -/
theorem weighted_collar [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {w : X → ℝ} (hw : Continuous w) {f : X → ℂ}
    (hf : (onSupport μ (tsupport w)).good (fun x => f x.val)) :
    Integrable (fun x => (w x : ℂ) * f x) μ ∧
    (onSupport μ (tsupport w)).integrate (fun x => (w x.val : ℂ) * f x.val) =
      ∫ x, (w x : ℂ) * f x ∂μ := by
  apply support_zero μ (isClosed_tsupport w).measurableSet (f := fun x => (w x : ℂ) * f x)
  · intro x hx
    have hz : w x = 0 := by
      by_contra hn
      exact hx (subset_closure (Function.mem_support.mpr hn))
    simp [hz]
  · exact (onSupport μ (tsupport w)).mul
      (good_restrict μ _ (good_continuous μ (Complex.continuous_ofReal.comp hw))) hf

#print axioms bounded_integrable
#print axioms good_integrable
#print axioms good_of_bound
#print axioms good_precomp
#print axioms good_continuous
#print axioms integral_bound
#print axioms good_restrict
#print axioms good_continuousOn
#print axioms support_integral
#print axioms good_extend
#print axioms support_zero
#print axioms extendZero_val
#print axioms extendZero_integral
#print axioms weighted_collar

end Gauge1655
