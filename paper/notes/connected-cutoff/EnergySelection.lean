import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Select a common period subsequence with almost everywhere vanishing energy,
then a parameter-dependent subsequence with bounded compensated deficit.
Only the upper tail of a signed deficit is controlled by its exponential moment. -/
namespace Paper
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The first subsequence is independent of the parameter. -/
theorem energy_ae_subsequence (e : ℕ → X → ℝ) (he : ∀ i, Integrable (e i) μ)
    (hz : Tendsto (fun i => ∫ x, |e i x| ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => e (φ i) x) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => eLpNorm (e i - (0 : X → ℝ)) 1 μ) atTop (𝓝 0) := by
    simp only [sub_zero,eLpNorm_one_eq_lintegral_enorm]
    have hk := ENNReal.tendsto_ofReal hz
    simp only [ENNReal.ofReal_zero] at hk
    refine hk.congr' (Eventually.of_forall fun i => ?_)
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm (he i)
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun i => (he i).aestronglyMeasurable) aestronglyMeasurable_zero ht).exists_seq_tendsto_ae

/-- Fatou's lemma still applies after passing to any common subsequence. -/
theorem deficit_ae_subsequence (D : ℕ → X → ℝ) {c C : ℝ} (hc : 0 < c)
    (hi : ∀ i, Integrable (fun x => Real.exp (c * D i x)) μ)
    (hb : ∀ i, (∫ x, Real.exp (c * D i x) ∂μ) ≤ C) (φ : ℕ → ℕ) :
    ∀ᵐ x ∂μ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ B : ℝ, ∀ i, D (φ (ψ i)) x ≤ B := by
  let f (i : ℕ) (x : X) := ‖Real.exp (c * D (φ i) x)‖ₑ
  have hf (i : ℕ) : AEMeasurable (f i) μ := (hi (φ i)).aestronglyMeasurable.enorm
  have hu (i : ℕ) : (∫⁻ x, f i x ∂μ) ≤ ENNReal.ofReal C := by
    unfold f
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi (φ i))]
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact ENNReal.ofReal_le_ofReal (hb (φ i))
  have hm : AEMeasurable (fun x => liminf (fun i => f i x) atTop) μ := by
    simp only [liminf_eq_iSup_iInf_of_nat]
    exact .iSup fun _ => .iInf fun i => .iInf fun _ => hf i
  have hfin : (∫⁻ x, liminf (fun i => f i x) atTop ∂μ) < ∞ := by
    refine lt_of_le_of_lt ((lintegral_liminf_le' hf).trans ?_) (ENNReal.ofReal_lt_top (r:=C))
    exact (liminf_le_liminf (Eventually.of_forall hu)).trans_eq (liminf_const _)
  filter_upwards [ae_lt_top' hm hfin.ne] with x hx
  obtain ⟨R,hR⟩ := ENNReal.exists_frequently_lt_of_liminf_ne_top
    (x:=fun i => Real.exp (c * D (φ i) x)) hx.ne
  obtain ⟨ψ,hψ,hψR⟩ := extraction_of_frequently_atTop hR
  refine ⟨ψ,hψ,R/c,fun i => ?_⟩
  rw [le_div_iff₀ hc,mul_comm]
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((Real.add_one_le_exp _).trans (hψR i).le)

/-- A limit with the period index taken after all preceding limits. -/
theorem energy_selection (e D : ℕ → X → ℝ) {c C : ℝ} (hc : 0 < c)
    (he : ∀ i, Integrable (e i) μ) (hz : Tendsto (fun i => ∫ x, |e i x| ∂μ) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x => Real.exp (c * D i x)) μ)
    (hb : ∀ i, (∫ x, Real.exp (c * D i x) ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i => e (ψ i) x) atTop (𝓝 0) ∧ ∃ B : ℝ, ∀ i, D (ψ i) x ≤ B := by
  obtain ⟨φ,hφ,hφe⟩ := energy_ae_subsequence e he hz
  filter_upwards [hφe,deficit_ae_subsequence D hc hi hb φ] with x hx hD
  obtain ⟨ψ,hψ,B,hB⟩ := hD
  exact ⟨φ ∘ ψ,hφ.comp hψ,hx.comp hψ.tendsto_atTop,B,hB⟩

/-- For genuine nonnegative deficits the same bound controls absolute values. -/
theorem energy_selection_abs (e D : ℕ → X → ℝ) {c C : ℝ} (hc : 0 < c)
    (he : ∀ i, Integrable (e i) μ) (hz : Tendsto (fun i => ∫ x, |e i x| ∂μ) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x => Real.exp (c * D i x)) μ)
    (hb : ∀ i, (∫ x, Real.exp (c * D i x) ∂μ) ≤ C) (hD : ∀ i, 0 ≤ᵐ[μ] D i) :
    ∀ᵐ x ∂μ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i => e (ψ i) x) atTop (𝓝 0) ∧ ∃ B : ℝ, ∀ i, |D (ψ i) x| ≤ B := by
  filter_upwards [energy_selection e D hc he hz hi hb,ae_all_iff.mpr hD] with x hx hd
  obtain ⟨ψ,hψ,ht,B,hB⟩ := hx
  exact ⟨ψ,hψ,ht,B,fun i => (abs_of_nonneg (hd (ψ i))).trans_le (hB i)⟩

/-- If the fixed-word quotients converge on the selected periods, the original
Ward normalization gives zero stress constant and zero physical energy. -/
theorem ward_selected_limit (e m a : ℕ → ℝ) {M A : ℝ} (hA : 0 < A)
    (he : Tendsto e atTop (𝓝 0)) (hm : Tendsto m atTop (𝓝 M)) (ha : Tendsto a atTop (𝓝 A))
    (h : ∀ᶠ i in atTop, e i = -m i / a i) : M = 0 ∧ -M / A = 0 := by
  have hu : -M / A = 0 := tendsto_nhds_unique (hm.neg.div ha hA.ne') (he.congr' h)
  exact ⟨neg_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right hA.ne'),hu⟩

/-- The pointwise limit statement holds for every convergent further
subsequence. The exceptional sets for the ratio identities may vary with i. -/
theorem ward_energy_selection (e D m a : ℕ → X → ℝ) {c C : ℝ} (hc : 0 < c)
    (he : ∀ i, Integrable (e i) μ) (hz : Tendsto (fun i => ∫ x, |e i x| ∂μ) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x => Real.exp (c * D i x)) μ)
    (hb : ∀ i, (∫ x, Real.exp (c * D i x) ∂μ) ≤ C)
    (hr : ∀ i, ∀ᵐ x ∂μ, e i x = -m i x / a i x) :
    ∀ᵐ x ∂μ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i => e (ψ i) x) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ i, D (ψ i) x ≤ B) ∧
      ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ M A : ℝ, 0 < A →
        Tendsto (fun i => m (ψ (θ i)) x) atTop (𝓝 M) →
        Tendsto (fun i => a (ψ (θ i)) x) atTop (𝓝 A) → M = 0 ∧ -M / A = 0 := by
  filter_upwards [energy_selection e D hc he hz hi hb,ae_all_iff.mpr hr] with x hx h
  obtain ⟨ψ,hψ,ht,hB⟩ := hx
  refine ⟨ψ,hψ,ht,hB,fun θ hθ M A hA hm ha => ?_⟩
  exact ward_selected_limit _ _ _ hA (ht.comp hθ.tendsto_atTop) hm ha
    (Eventually.of_forall fun i => h (ψ (θ i)))

/-- Application when the bounded-deficit comparison identifies the fixed-word
limits M and A on a further subsequence. Only convergence at almost every
parameter is used. -/
theorem ward_energy_zero_ae (e D m a : ℕ → X → ℝ) (M A : X → ℝ) {c C : ℝ}
    (hc : 0 < c) (he : ∀ i, Integrable (e i) μ)
    (hz : Tendsto (fun i => ∫ x, |e i x| ∂μ) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x => Real.exp (c * D i x)) μ)
    (hb : ∀ i, (∫ x, Real.exp (c * D i x) ∂μ) ≤ C)
    (hr : ∀ i, ∀ᵐ x ∂μ, e i x = -m i x / a i x)
    (hA : ∀ᵐ x ∂μ, 0 < A x)
    (hlim : ∀ᵐ x ∂μ, ∀ ψ : ℕ → ℕ, StrictMono ψ → (∃ B : ℝ, ∀ i, D (ψ i) x ≤ B) →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧
        Tendsto (fun i => m (ψ (θ i)) x) atTop (𝓝 (M x)) ∧
        Tendsto (fun i => a (ψ (θ i)) x) atTop (𝓝 (A x))) :
    ∀ᵐ x ∂μ, M x = 0 ∧ -M x / A x = 0 := by
  filter_upwards [ward_energy_selection e D m a hc he hz hi hb hr,hA,hlim] with x hx hp h
  obtain ⟨ψ,hψ,_,hB,hu⟩ := hx
  obtain ⟨θ,hθ,hm,ha⟩ := h ψ hψ hB
  exact hu θ hθ (M x) (A x) hp hm ha

end
end Paper
