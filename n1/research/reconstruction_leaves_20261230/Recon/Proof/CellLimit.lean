import Recon.Stmt.Fibres
import Mathlib.Probability.Process.PartitionFiltration
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-! # Averages over the cells of a countable partition converge to the density -/

noncomputable section

open MeasureTheory Filter Topology MeasurableSpace ProbabilityTheory

namespace Recon.Fib

variable {Λ : Type} [m : MeasurableSpace Λ] [CountablyGenerated Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]

/-- The conditional expectation on a cell of positive measure is the average. -/
theorem condExp_cell {g : Λ → ℝ} (hg : Integrable g μ) (n : ℕ) (a : Λ) (h : μ (countablePartitionSet n a) ≠ 0) :
    (μ[g|countableFiltration Λ n]) a = (∫ x in countablePartitionSet n a, g x ∂μ) / (μ (countablePartitionSet n a)).toReal := by
  set f := μ[g|countableFiltration Λ n]
  have le := (countableFiltration Λ).le n
  have hf : StronglyMeasurable[countableFiltration Λ n] f := stronglyMeasurable_condExp
  have hS := measurableSet_countableFiltration_countablePartitionSet n a
  have sub : ∀ x ∈ countablePartitionSet n a, f x = f a := by
    have mE : MeasurableSet[generateFrom (countablePartition Λ n)] (f ⁻¹' {f a}) := hf.measurable (measurableSet_singleton _)
    obtain ⟨S, hS, e⟩ := (measurableSet_generateFrom_countablePartition_iff n _).1 mE
    have ha : a ∈ f ⁻¹' {f a} := rfl
    rw [e] at ha
    obtain ⟨t, tS, at'⟩ := ha
    intro x hx
    rw [countablePartitionSet_of_mem (hS tS) at'] at hx
    have : x ∈ f ⁻¹' {f a} := by rw [e]; exact ⟨t, tS, hx⟩
    exact this
  have p : (μ (countablePartitionSet n a)).toReal ≠ 0 := (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
  rw [← setIntegral_condExp le hg hS, setIntegral_congr_fun (le _ hS) sub, setIntegral_const, eq_div_iff p, smul_eq_mul, mul_comm]
  rfl

theorem density_real (c : Set Λ → ℝ) (B : ℝ) (hB : ∀ E, MeasurableSet E → |c E| ≤ B * (μ E).toReal)
    (hc : ∀ E : ℕ → Set Λ, (∀ n, MeasurableSet (E n)) → Pairwise (Function.onFun Disjoint E) → HasSum (fun n => c (E n)) (c (⋃ n, E n))) :
    ∃ g : Λ → ℝ, Integrable g μ ∧ (∀ E, MeasurableSet E → ∫ a in E, g a ∂μ = c E) ∧
      ∀ᵐ a ∂μ, (∀ n, μ (countablePartitionSet n a) ≠ 0) → Tendsto (fun n => c (countablePartitionSet n a) / (μ (countablePartitionSet n a)).toReal) atTop (𝓝 (g a)) := by
  classical
  have z (E) (hE : MeasurableSet E) (h : μ E = 0) : c E = 0 := by have := hB E hE; rw [h] at this; simpa using this
  let s : SignedMeasure Λ :=
    { measureOf' := fun E => if MeasurableSet E then c E else 0
      empty' := by simp only [MeasurableSet.empty, if_true]; exact z _ MeasurableSet.empty measure_empty
      not_measurable' := fun E hE => if_neg hE
      m_iUnion' := fun E hE hd => by
        simp only [hE, MeasurableSet.iUnion hE, if_true]; exact hc E hE hd }
  have sE (E) (hE : MeasurableSet E) : s E = c E := if_pos hE
  have ac : s ≪ᵥ μ.toENNRealVectorMeasure := VectorMeasure.AbsolutelyContinuous.mk fun E hE h => by
    rw [sE E hE]; exact z E hE (by rwa [Measure.toENNRealVectorMeasure_apply_measurable hE] at h)
  have d := (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq s μ).1 ac
  have ig : Integrable (s.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv s μ
  have v (E) (hE : MeasurableSet E) : ∫ a in E, s.rnDeriv μ a ∂μ = c E := by rw [← withDensityᵥ_apply ig hE, d, sE E hE]
  refine ⟨s.rnDeriv μ, ig, v, ?_⟩
  have t := ig.tendsto_ae_condExp (ℱ := countableFiltration Λ) (by
    rw [iSup_countableFiltration]; exact (SignedMeasure.measurable_rnDeriv s μ).stronglyMeasurable)
  filter_upwards [t] with a ha h
  refine ha.congr fun n => ?_
  rw [condExp_cell ig n a (h n), v _ (measurableSet_countablePartitionSet n a)]

theorem cellLimit : CellLimit := by
  intro Λ _ _ μ _
  have nul : ∀ᵐ a ∂μ, ∀ n, μ (countablePartitionSet n a) ≠ 0 := by
    rw [ae_all_iff]
    intro n
    have : ∀ᵐ a ∂μ, ∀ S ∈ countablePartition Λ n, μ S = 0 → a ∉ S := by
      rw [ae_ball_iff (finite_countablePartition Λ n).countable]
      intro S _
      by_cases h : μ S = 0
      · exact (measure_zero_iff_ae_nmem.1 h).mono fun a ha _ => ha
      · exact Eventually.of_forall fun a h' => absurd h' h
    exact this.mono fun a ha h => ha _ (countablePartitionSet_mem n a) h (mem_countablePartitionSet n a)
  refine ⟨countablePartitionSet, measurableSet_countablePartitionSet, nul, fun c B hB hc => ?_⟩
  obtain ⟨g, ig, vg, tg⟩ := density_real (μ := μ) (fun E => (c E).re) B (fun E hE => (Complex.abs_re_le_norm _).trans (hB E hE))
    fun E hE hd => Complex.hasSum_re (hc E hE hd)
  obtain ⟨g', ig', vg', tg'⟩ := density_real (μ := μ) (fun E => (c E).im) B (fun E hE => (Complex.abs_im_le_norm _).trans (hB E hE))
    fun E hE hd => Complex.hasSum_im (hc E hE hd)
  refine ⟨fun a => g a + g' a * Complex.I, ig.ofReal.add (ig'.ofReal.mul_const _), fun E hE => ?_, ?_⟩
  · rw [integral_add ig.ofReal.integrableOn (ig'.ofReal.mul_const _).integrableOn, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, vg E hE, vg' E hE]
    exact Complex.re_add_im _
  · filter_upwards [tg, tg', nul] with a h h' ha
    have t := ((Complex.continuous_ofReal.tendsto _).comp (h ha)).add (((Complex.continuous_ofReal.tendsto _).comp (h' ha)).mul_const Complex.I)
    refine t.congr fun n => ?_
    simp only [Function.comp_apply, Complex.ofReal_div]
    conv_rhs => rw [← Complex.re_add_im (c (countablePartitionSet n a))]
    ring

end Recon.Fib
