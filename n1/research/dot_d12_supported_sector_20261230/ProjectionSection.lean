import ScalarGround
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace DotD12Projection
variable {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev MSet (X : Type*) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

/-- The exact indicator of an original measurable set in scalar L². -/
noncomputable def indicator (μ : Measure X) [IsFiniteMeasure μ] (s : MSet X) : Lp ℂ 2 μ :=
  indicatorConstLp 2 s.property (by finiteness) 1

/-- Actual finite linear combinations of diagonal indicators. -/
noncomputable def scalarWords (μ : Measure X) [IsFiniteMeasure μ] :
    (MSet X →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
  Finsupp.linearCombination ℂ (indicator μ)

/-- Use the very same measurable-index combinations on the original
ground space via the diagonal projections and original vacuum. -/
noncomputable def vacuumWords (P : Set X → K →L[ℂ] K) (ω : K) :
    (MSet X →₀ ℂ) →ₗ[ℂ] K :=
  Finsupp.linearCombination ℂ (fun s : MSet X => P s ω)

/-- The actual normalized vacuum measure identifies the overlap of
two projection vectors with the corresponding indicator Gram entry. -/
theorem projection_gram (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (hstar : ∀ s, MeasurableSet s → (P s).adjoint = P s)
    (hmul : ∀ s t, MeasurableSet s → MeasurableSet t → P s * P t = P (s ∩ t))
    (hread : ∀ s, MeasurableSet s → ⟪ω,P s ω⟫_ℂ = μ.real s)
    (s t : MSet X) :
    ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ := by
  change ⟪P s ω,P t ω⟫_ℂ =
    ⟪indicatorConstLp 2 s.property _ (1 : ℂ),indicatorConstLp 2 t.property _ (1 : ℂ)⟫_ℂ
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one,← hstar s s.property,
      (P s).adjoint_inner_left]
  change ⟪ω,(P s * P t) ω⟫_ℂ = _
  rw [hmul s t s.property t.property,hread _ (s.property.inter t.property)]
  rfl

/-- Finite combinations have the same full Gram matrix, so all
relations between measurable indicators descend to the original
vacuum vectors without a choice of representation. -/
theorem word_gram (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (a b : MSet X →₀ ℂ) :
    ⟪vacuumWords P ω a,vacuumWords P ω b⟫_ℂ = ⟪scalarWords μ a,scalarWords μ b⟫_ℂ := by
  simp only [vacuumWords,scalarWords,Finsupp.linearCombination_apply,Finsupp.sum_inner,
    Finsupp.inner_sum,inner_smul_left,inner_smul_right,h]

theorem word_norm (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (a : MSet X →₀ ℂ) :
    ‖vacuumWords P ω a‖ = ‖scalarWords μ a‖ := by
  have hr := congrArg (RCLike.re (K := ℂ)) (word_gram μ P ω h a a)
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hr
  nlinarith [norm_nonneg (vacuumWords P ω a),norm_nonneg (scalarWords μ a)]

/-- Two finite indicator descriptions of the same L² class have
exactly the same vector in the original ground representation. -/
theorem projection_word_relations (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (a b : MSet X →₀ ℂ) (he : scalarWords μ a = scalarWords μ b) :
    vacuumWords P ω a = vacuumWords P ω b := by
  have hn := word_norm μ P ω h (a-b)
  rw [map_sub,map_sub,he,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at hn
  exact hn

/-- The scalar indicator family spans every actual Lp-simple
function and hence has dense range. -/
theorem scalar_words_dense (μ : Measure X) [IsFiniteMeasure μ] :
    DenseRange (scalarWords μ) := by
  have hs : ∀ f : Lp.simpleFunc ℂ 2 μ, (f : Lp ℂ 2 μ) ∈ LinearMap.range (scalarWords μ) := by
    intro f
    induction f using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
    | @indicatorConst c s hs hμs =>
      refine ⟨Finsupp.single ⟨s,hs⟩ c,?_⟩
      rw [scalarWords,Finsupp.linearCombination_single,Lp.simpleFunc.coe_indicatorConst]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c (indicator μ ⟨s,hs⟩),
        @indicatorConstLp_coeFn _ _ _ 2 μ _ s hs hμs.ne c,
        @indicatorConstLp_coeFn _ _ _ 2 μ _ s hs (by finiteness) (1 : ℂ)] with x h1 h2 h3
      change _ = _
      rw [h1,h2]
      have hh : indicator μ ⟨s,hs⟩ x = _ := h3
      rw [Pi.smul_apply,hh]
      by_cases hx : x ∈ s <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hx]
    | add hf hg hfg ihf ihg =>
      exact (LinearMap.range (scalarWords μ)).add_mem ihf ihg
  apply Dense.mono _ (Lp.simpleFunc.denseRange (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  rintro _ ⟨f,rfl⟩
  exact hs f

end DotD12Projection
#print axioms DotD12Projection.projection_gram
#print axioms DotD12Projection.word_gram
#print axioms DotD12Projection.word_norm
#print axioms DotD12Projection.projection_word_relations
#print axioms DotD12Projection.scalar_words_dense

namespace DotD12Projection
variable {X K : Type*} [MeasurableSpace X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- No simple-section map is postulated: extend the original finite
projection word map through its actual dense scalar L² map. -/
noncomputable def projectionRead (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K) : Lp ℂ 2 μ →L[ℂ] K :=
  (vacuumWords P ω).extendOfNorm (scalarWords μ)

theorem projection_read_word (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (a : MSet X →₀ ℂ) :
    projectionRead μ P ω (scalarWords μ a) = vacuumWords P ω a := by
  apply LinearMap.extendOfNorm_eq (scalar_words_dense μ)
  refine ⟨1,fun a => ?_⟩
  rw [word_norm μ P ω h,one_mul]

/-- The actual center projections are obtained at the measurable
indicator classes of the completed scalar space. -/
theorem projection_read_indicator (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (s : MSet X) :
    projectionRead μ P ω (indicator μ s) = P s ω := by
  have hh := projection_read_word μ P ω h (Finsupp.single s 1)
  simpa [scalarWords,vacuumWords,Finsupp.linearCombination_single] using hh

theorem projection_read_norm (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ) :
    ∀ f, ‖projectionRead μ P ω f‖ = ‖f‖ := by
  intro f
  have hm : ∀ a ∈ Set.range (scalarWords μ), ‖projectionRead μ P ω a‖ = ‖a‖ := by
    rintro _ ⟨a,rfl⟩
    rw [projection_read_word μ P ω h,word_norm μ P ω h]
  exact (scalar_words_dense μ).induction hm
    (isClosed_eq (projectionRead μ P ω).continuous.norm continuous_norm) f

end DotD12Projection
#print axioms DotD12Projection.projection_read_word
#print axioms DotD12Projection.projection_read_indicator
#print axioms DotD12Projection.projection_read_norm
