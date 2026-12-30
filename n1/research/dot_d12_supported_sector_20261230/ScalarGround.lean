import VacuumWeight
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.L2Space

open Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace DotD12Scalar
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.normedSpace Lp.simpleFunc.isBoundedSMul
variable {X K : Type*} [MeasurableSpace X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The embedding of actual scalar simple functions into L² of
the normalized original sector measure. -/
noncomputable def simpleInclusion (μ : Measure X) :
    Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
  (Lp.simpleFunc.coeToLp X ℂ ℂ : Lp.simpleFunc ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).toLinearMap

theorem inclusion_dense (μ : Measure X) : DenseRange (simpleInclusion μ) :=
  Lp.simpleFunc.denseRange (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

/-- The actual scalar section map on the simple functions extends
to all scalar L² through the dense inclusion. -/
noncomputable def completeRead (μ : Measure X) (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K) :
    Lp ℂ 2 μ →L[ℂ] K :=
  A.extendOfNorm (simpleInclusion μ)

theorem complete_read_simple (μ : Measure X) (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖) (f : Lp.simpleFunc ℂ 2 μ) :
    completeRead μ A (simpleInclusion μ f) = A f := by
  apply LinearMap.extendOfNorm_eq (inclusion_dense μ)
  refine ⟨1,fun g => ?_⟩
  rw [hn,one_mul]

/-- The scalar norm identity extends from the simple sections
to the complete L² space. -/
theorem complete_read_norm (μ : Measure X) (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖) :
    ∀ f, ‖completeRead μ A f‖ = ‖f‖ := by
  intro f
  have hm : ∀ g ∈ Set.range (simpleInclusion μ), ‖completeRead μ A g‖ = ‖g‖ := by
    rintro _ ⟨g,rfl⟩
    rw [complete_read_simple μ A hn,hn]
  exact (inclusion_dense μ).induction hm
    (isClosed_eq (completeRead μ A).continuous.norm continuous_norm) f

noncomputable def scalarIsometry (μ : Measure X) (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖) : Lp ℂ 2 μ →ₗᵢ[ℂ] K :=
  { (completeRead μ A).toLinearMap with norm_map' := complete_read_norm μ A hn }

/-- A ground cyclic word is the image of its actual scalar L²
coordinate, from the shared norm read against every simple section.
It is not necessary to assume that the word itself is a simple
function. -/
theorem word_read_from_simple_distances (μ : Measure X)
    (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖)
    (a : Lp ℂ 2 μ) (v : K)
    (h : ∀ f, ‖A f - v‖ = ‖simpleInclusion μ f - a‖) :
    completeRead μ A a = v := by
  have hm : ∀ g ∈ Set.range (simpleInclusion μ),
      ‖completeRead μ A g - v‖ = ‖g - a‖ := by
    rintro _ ⟨g,rfl⟩
    rw [complete_read_simple μ A hn]
    exact h g
  have hclosed : IsClosed {g : Lp ℂ 2 μ | ‖completeRead μ A g - v‖ = ‖g - a‖} :=
    isClosed_eq ((completeRead μ A).continuous.sub continuous_const).norm
      (continuous_id.sub continuous_const).norm
  have hall : ∀ g : Lp ℂ 2 μ, ‖completeRead μ A g - v‖ = ‖g - a‖ :=
    fun g => (inclusion_dense μ).induction hm hclosed g
  have ha := hall a
  simp only [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at ha
  exact ha

/-- The actual dense ground cyclic orbit forces the extended scalar
section isometry to be onto: its range is closed by completeness. -/
theorem scalar_surjective {W : Type*} (μ : Measure X)
    (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖)
    (F : W → Lp ℂ 2 μ) (eval : W → K) (hd : DenseRange eval)
    (h : ∀ a f, ‖A f - eval a‖ = ‖simpleInclusion μ f - F a‖) :
    Function.Surjective (scalarIsometry μ A hn) := by
  let L := scalarIsometry μ A hn
  have hr : Set.range eval ⊆ Set.range L := by
    rintro _ ⟨a,rfl⟩
    exact ⟨F a,word_read_from_simple_distances μ A hn _ _ (h a)⟩
  have hc : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
  have hall : Set.range L = Set.univ := hc.closure_eq.symm.trans ((Dense.mono hr hd).closure_eq)
  intro v
  have hv : v ∈ Set.range L := by rw [hall]; trivial
  exact hv

/-- The completed scalar section is an actual linear isometry
equivalence with the original ground space, as in (12), provided
the original simple-section and cyclic word norm reads are supplied. -/
noncomputable def scalarGroundEquiv {W : Type*} (μ : Measure X)
    (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖)
    (F : W → Lp ℂ 2 μ) (eval : W → K) (hd : DenseRange eval)
    (h : ∀ a f, ‖A f - eval a‖ = ‖simpleInclusion μ f - F a‖) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective (scalarIsometry μ A hn) (scalar_surjective μ A hn F eval hd h)

theorem equiv_original_word {W : Type*} (μ : Measure X)
    (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖)
    (F : W → Lp ℂ 2 μ) (eval : W → K) (hd : DenseRange eval)
    (h : ∀ a f, ‖A f - eval a‖ = ‖simpleInclusion μ f - F a‖) (a : W) :
    scalarGroundEquiv μ A hn F eval hd h (F a) = eval a :=
  word_read_from_simple_distances μ A hn _ _ (h a)

end DotD12Scalar
#print axioms DotD12Scalar.inclusion_dense
#print axioms DotD12Scalar.complete_read_simple
#print axioms DotD12Scalar.complete_read_norm
#print axioms DotD12Scalar.word_read_from_simple_distances
#print axioms DotD12Scalar.scalar_surjective
#print axioms DotD12Scalar.equiv_original_word

namespace DotD12Scalar
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.normedSpace Lp.simpleFunc.isBoundedSMul
variable {X K : Type*} [MeasurableSpace X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A diagonal multiplication read on all original simple sections
extends to the complete scalar L² realization of the ground center.
Both bounded maps are the original operators on their respective spaces. -/
theorem center_action_completion (μ : Measure X)
    (A : Lp.simpleFunc ℂ 2 μ →ₗ[ℂ] K)
    (hn : ∀ f, ‖A f‖ = ‖simpleInclusion μ f‖)
    (D : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (Z : K →L[ℂ] K)
    (h : ∀ f, Z (A f) = completeRead μ A (D (simpleInclusion μ f))) :
    ∀ g, Z (completeRead μ A g) = completeRead μ A (D g) := by
  intro g
  have hm : ∀ f ∈ Set.range (simpleInclusion μ),
      Z (completeRead μ A f) = completeRead μ A (D f) := by
    rintro _ ⟨f,rfl⟩
    rw [complete_read_simple μ A hn]
    exact h f
  exact (inclusion_dense μ).induction hm
    (isClosed_eq (Z.continuous.comp (completeRead μ A).continuous)
      ((completeRead μ A).continuous.comp D.continuous)) g

end DotD12Scalar
#print axioms DotD12Scalar.center_action_completion
