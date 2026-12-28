import XuGap.VacuumZoom

/-!
# Polarizing the differentiated measure with the same null sets for a finite list
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

variable (μ : Measure Momentum)

def MultipletLabels.polarDensity (v w : V) (k : Momentum) : ℂ :=
  ((a.density μ (v+w) k : ℂ) - a.density μ (v-w) k +
  ((a.density μ (v-Complex.I • w) k : ℂ) - a.density μ (v+Complex.I • w) k) * Complex.I) / 4

theorem MultipletLabels.polarDensity_measurable (v w : V) :
    Measurable (a.polarDensity μ v w) := by
  have h (x : V) : Measurable (fun k => (a.density μ x k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (a.density_measurable μ x)
  exact (((h _).sub (h _)).add (((h _).sub (h _)).mul_const _)).div_const _

variable [IsLocallyFiniteMeasure μ]

theorem MultipletLabels.zoom_complex (v : V) :
    ∀ᵐ k ∂μ, Tendsto (fun r => (‖a.zoom μ k r v‖ : ℂ)^2) (𝓝[>] 0)
      (𝓝 (a.density μ v k : ℂ)) := by
  filter_upwards [a.zoom_limit μ v] with k h
  simpa only [Function.comp_def,Complex.ofReal_pow] using
    (Complex.continuous_ofReal.tendsto _).comp h

theorem MultipletLabels.zoom_inner (v w : V) :
    ∀ᵐ k ∂μ, Tendsto (fun r => ⟪a.zoom μ k r v,a.zoom μ k r w⟫_ℂ) (𝓝[>] 0)
      (𝓝 (a.polarDensity μ v w k)) := by
  filter_upwards [a.zoom_complex μ (v+w),a.zoom_complex μ (v-w),
    a.zoom_complex μ (v-Complex.I • w),a.zoom_complex μ (v+Complex.I • w)]
    with k h1 h2 h3 h4
  refine (((h1.sub h2).add ((h3.sub h4).mul_const Complex.I)).div_const 4).congr' ?_
  filter_upwards with r
  rw [inner_eq_sum_norm_sq_div_four]
  simp only [map_add,map_sub,map_smul]
  rfl

theorem MultipletLabels.common_null_set {ι' : Type} [Fintype ι'] (b : ι' → V) :
    ∃ s : Set Momentum, MeasurableSet s ∧ μ s = 0 ∧ ∀ k ∉ s, ∀ i j : ι',
      Tendsto (fun r => ⟪a.zoom μ k r (b i),a.zoom μ k r (b j)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (a.polarDensity μ (b i) (b j) k)) := by
  have h : ∀ᵐ k ∂μ, ∀ i j : ι',
      Tendsto (fun r => ⟪a.zoom μ k r (b i),a.zoom μ k r (b j)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (a.polarDensity μ (b i) (b j) k)) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => a.zoom_inner μ (b i) (b j)
  obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨s,hm,hz,fun k hk => by_contra fun h' => hk (hs h')⟩

#print axioms XuGap.MultipletLabels.polarDensity_measurable
#print axioms XuGap.MultipletLabels.zoom_complex
#print axioms XuGap.MultipletLabels.zoom_inner
#print axioms XuGap.MultipletLabels.common_null_set

end XuGap
