import XuGap.VacuumGram

/-!
# Simultaneous amplitudes for finitely many fields on one null-set complement
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal ComplexOrder
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

variable {I : Type} [Fintype I] (μ : Measure Momentum) [IsLocallyFiniteMeasure μ] (b : I → V)

theorem MultipletLabels.finite_frame :
    ∃ y : Momentum → I → EuclideanSpace ℂ I,
      (∀ i j, Measurable fun k => ⟪y k i,y k j⟫_ℂ) ∧
      ∀ᵐ k ∂μ, ∀ i j, Tendsto (fun r => ⟪a.zoom μ k r (b i),a.zoom μ k r (b j)⟫_ℂ)
        (𝓝[>] 0) (𝓝 ⟪y k i,y k j⟫_ℂ) := by
  classical
  obtain ⟨s,hs,hz,h⟩ := a.common_null_set μ b
  let G : Momentum → Matrix I I ℂ := fun k =>
    Matrix.of (fun i j => sᶜ.indicator (a.polarDensity μ (b i) (b j)) k)
  have pos (k : Momentum) : (G k).PosSemidef := by
    by_cases hk : k ∈ s
    · have e : G k = 0 := by ext i j; simp [G,hk]
      rw [e]
      exact Matrix.PosSemidef.zero
    refine gram_positive (x := fun r i => a.zoom μ k r (b i)) ?_
    intro i j
    simpa only [G,Matrix.of_apply,indicator_of_mem (mem_compl hk)] using h k hk i j
  choose y hy using fun k => gram_realization (pos k)
  refine ⟨y,?_,?_⟩
  · intro i j
    simp only [hy]
    exact (a.polarDensity_measurable μ _ _).indicator hs.compl
  filter_upwards [show ∀ᵐ k ∂μ, k ∉ s by simpa only [ae_iff,not_not,setOf_mem_eq] using hz]
    with k hk
  intro i j
  rw [hy]
  simpa only [G,Matrix.of_apply,indicator_of_mem (mem_compl hk)] using h k hk i j

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  {x : ℝ → I → H} {y : I → Y}

omit [CompleteSpace H] in
theorem gram_norm_limit
    (h : ∀ i j, Tendsto (fun r => ⟪x r i,x r j⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪y i,y j⟫_ℂ))
    (c : I → ℂ) :
    Tendsto (fun r => ‖∑ i, c i • x r i‖^2) (𝓝[>] 0) (𝓝 (‖∑ j, c j • y j‖^2)) := by
  have g := gram_combination_limit (x := x) (G := Matrix.of (fun i j => ⟪y i,y j⟫_ℂ)) h c
  rw [← gram_combination] at g
  simpa only [Function.comp_def,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,
    RCLike.ofReal_re] using (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp g

theorem gram_norm_measurable {f : Momentum → I → Y}
    (h : ∀ i j, Measurable fun k => ⟪f k i,f k j⟫_ℂ) (c : I → ℂ) :
    Measurable fun k => ‖∑ j, c j • f k j‖^2 := by
  have hi : Measurable fun k => ⟪∑ i, c i • f k i,∑ j, c j • f k j⟫_ℂ := by
    simp only [gram_combination,dotProduct,Matrix.mulVec,Matrix.of_apply]
    exact Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_sum _ fun j _ => (h i j).mul_const _).const_mul _
  simpa only [Function.comp_def,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,
    RCLike.ofReal_re] using (RCLike.continuous_re (K := ℂ)).measurable.comp hi

#print axioms XuGap.MultipletLabels.finite_frame
#print axioms XuGap.gram_norm_limit
#print axioms XuGap.gram_norm_measurable

end XuGap
