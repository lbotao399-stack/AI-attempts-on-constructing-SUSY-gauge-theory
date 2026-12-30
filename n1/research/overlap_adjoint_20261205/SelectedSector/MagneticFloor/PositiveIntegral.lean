import Mathlib

/-! A sequence of nonnegative densities with no eventual
integral floor has a subsequence tending to zero at almost every
terminal configuration. No upper bound on these densities is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : ℕ → Y → ℝ}

theorem zero_subsequence {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ¬ ∃ b > 0, ∀ᶠ n in atTop, b ≤ u n) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ Tendsto (fun j => u (c j)) atTop (𝓝 0) := by
  have ht (j : ℕ) : ∃ᶠ n in atTop, u n < Real.exp (-1:ℝ)^j := by
    intro h'
    exact h ⟨_,pow_pos (Real.exp_pos (-1)) j,h'.mono fun _ hn => le_of_not_gt hn⟩
  obtain ⟨c,hc,hb⟩ := extraction_forall_of_frequently ht
  exact ⟨c,hc,squeeze_zero (fun _ => hu _) (fun j => (hb j).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num)))⟩

theorem zero_ae_subsequence (int : ∀ n, Integrable (f n) μ) (pos : ∀ n y, 0 ≤ f n y)
    (h : ¬ ∃ b > 0, ∀ᶠ n in atTop, b ≤ ∫ y, f n y ∂μ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ᵐ y ∂μ, Tendsto (fun j => f (c j) y) atTop (𝓝 0) := by
  obtain ⟨c,hc,ht⟩ := zero_subsequence (fun n => integral_nonneg (pos n)) h
  have lim : TendstoInMeasure μ (fun j => f (c j)) atTop (0 : Y → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
      (fun j => (int (c j)).aestronglyMeasurable) aestronglyMeasurable_zero
    have he (j : ℕ) : eLpNorm (f (c j) - 0) 1 μ = ENNReal.ofReal (∫ y, f (c j) y ∂μ) := by
      rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,←ofReal_integral_norm_eq_lintegral_enorm (int _)]
      simp only [Real.norm_of_nonneg (pos _ _)]
    simp only [he]
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht
  obtain ⟨d,hd,he⟩ := lim.exists_seq_tendsto_ae
  exact ⟨c ∘ d,hc.comp hd,he⟩

#print axioms XuGap.SelectedSector.zero_subsequence
#print axioms XuGap.SelectedSector.zero_ae_subsequence
end XuGap.SelectedSector
