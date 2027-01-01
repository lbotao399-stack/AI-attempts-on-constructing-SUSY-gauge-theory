import XuGap.TimelikeBand

/-!
# The logarithmic displacement integral on the expanding interval

The coordinate t is log r, so dr/r is dt and the remaining majorant
is exp (-t). Only pointwise strict decay at a fixed separation is used.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E B : ℝ}

theorem log_radius (he : 0 < E) (hu : E ≤ 1) : 0 ≤ log E⁻¹ :=
  Real.log_nonneg (one_le_inv₀ he |>.mpr hu)

theorem radius_energy (he : 0 < E) {t : ℝ} (ht : t ≤ log E⁻¹) : exp t * E ≤ 1 := by
  rw [← le_div_iff₀ he, one_div]
  exact (Real.le_log_iff_exp_le (inv_pos.mpr he)).mp ht

theorem radial_integral_bound {f : ℝ → Y} {T : ℝ} (ht : 0 ≤ T)
    (hb : 0 ≤ B) (h : ∀ t, 0 < t → t ≤ T → ‖f t‖ ≤ B * exp (-t)) :
    ‖∫ t in (0:ℝ)..T, f t‖ ≤ B := by
  rw [intervalIntegral.integral_of_le ht]
  have hi : IntegrableOn (fun x => B * exp (-x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_Ioi 0).const_mul B
  have hsub : Set.Ioc 0 T ⊆ Set.Ioi 0 := fun _ hx => hx.1
  refine (norm_integral_le_of_norm_le (hi.mono_set hsub) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact h t ht'.1 ht'.2
  have hle := setIntegral_mono_set hi (Eventually.of_forall fun t => mul_nonneg hb
    (exp_pos (-t)).le) (Eventually.of_forall hsub)
  refine hle.trans_eq ?_
  rw [integral_const_mul,integral_exp_neg_Ioi,neg_zero,exp_zero,mul_one]

theorem radial_integral_strict {f : ℝ → ℝ → Y} {j : ℝ} (hb : 0 ≤ B)
    (hi : ∀ E : ℝ, 0 < E → E ≤ 1 → IntervalIntegrable (f E) volume 0 (log E⁻¹))
    (h : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ t, 0 < t → t ≤ log E⁻¹ →
      ‖f E t‖ ≤ B * exp (-t) * E^j)
    (hz : ∀ t, 0 < t → Tendsto (fun E => ‖f E t‖ / E^j) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E => ‖∫ t in (0:ℝ)..log E⁻¹, f E t‖ / E^j) (𝓝[>] 0) (𝓝 0) := by
  let F := fun E : ℝ => (Set.Ioc 0 (log E⁻¹)).indicator (fun t => ‖f E t‖ / E^j)
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have small : ∀ᶠ E : ℝ in 𝓝[>] 0, 0 < E ∧ E ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with E he he'
    exact ⟨he,le_of_lt he'⟩
  have hlim : Tendsto (fun E => ∫ t, F E t ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => B * exp (-t))
    · filter_upwards [small] with E he
      have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (log_radius he.1 he.2)).mp (hi E he.1 he.2)
      have hh : IntegrableOn (fun t => ‖f E t‖ / E^j) (Set.Ioc 0 (log E⁻¹)) volume :=
        h'.norm.div_const (E^j)
      exact (hh.integrable_indicator measurableSet_Ioc).restrict.aestronglyMeasurable
    · filter_upwards [small] with E he
      refine Eventually.of_forall fun t => ?_
      dsimp only [F]
      by_cases ht : t ∈ Set.Ioc 0 (log E⁻¹)
      · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _))]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos he.1 j)).mpr (h E he.1 he.2 t ht.1 ht.2)
      rw [Set.indicator_of_notMem ht,norm_zero]
      exact mul_nonneg hb (exp_pos _).le
    · exact (integrableOn_exp_neg_Ioi 0).const_mul B
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply (hz t ht).congr'
      have htop : Tendsto (fun E : ℝ => log E⁻¹) (𝓝[>] 0) atTop :=
        Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
      filter_upwards [htop.eventually (eventually_ge_atTop t)] with E he
      exact (Set.indicator_of_mem (show t ∈ Set.Ioc 0 (log E⁻¹) from ⟨ht,he⟩)
        (fun t => ‖f E t‖ / E^j)).symm
  rw [integral_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [small] with E he
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
  filter_upwards [small] with E he
  have hp := log_radius he.1 he.2
  have hsub : Set.Ioc 0 (log E⁻¹) ⊆ Set.Ioi 0 := fun _ hx => hx.1
  dsimp only [F, μ]
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    integral_div, intervalIntegral.integral_of_le hp]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _)
    (Real.rpow_nonneg he.1.le _)

end XuGap
