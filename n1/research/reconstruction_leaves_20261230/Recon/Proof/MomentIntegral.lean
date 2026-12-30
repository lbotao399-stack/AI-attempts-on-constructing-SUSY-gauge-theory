import Recon.Stmt.Moment

/-! # The moment of the zeros -/

noncomputable section
open scoped ENNReal ComplexConjugate Topology
open MeasureTheory Metric Set Filter

namespace Recon.Moment

theorem half_finite {ρ : ℝ} (hρ : 0 < ρ) : ∫⁻ u in Icc (-ρ) ρ, ENNReal.ofReal ((ρ / |u|) ^ (1 / 2 : ℝ)) ≠ ∞ := by
  have i := (intervalIntegral.intervalIntegrable_cpow' (a := -ρ) (b := ρ) (r := ((-(1 / 2) : ℝ) : ℂ)) (by
    rw [Complex.ofReal_re]; norm_num)).norm.const_mul (ρ ^ (1 / 2 : ℝ))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at i
  have e (u : ℝ) : (ρ / |u|) ^ (1 / 2 : ℝ) = ρ ^ (1 / 2 : ℝ) * ‖(u : ℂ) ^ ((-(1 / 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg (abs_nonneg _),
      Real.div_rpow hρ.le (abs_nonneg _), div_eq_mul_inv]
  simp only [e]
  exact i.lintegral_lt_top.ne

theorem zeroMoment : ZeroMoment := by
  intro l r ρ hρ
  let H (u : ℝ) : ℝ≥0∞ := (Icc (-ρ) ρ).indicator (fun u => ENNReal.ofReal ((ρ / |u|) ^ (1 / 2 : ℝ))) u
  have Hm : Measurable H := Measurable.indicator (by fun_prop) measurableSet_Icc
  have HJ : ∫⁻ u, H u ≠ ∞ := by rw [lintegral_indicator measurableSet_Icc]; exact half_finite hρ
  set K : ℝ≥0∞ := ENNReal.ofReal (r - l) + ∫⁻ u, H u with hK
  refine ⟨ENNReal.ofReal (r - l) + K, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, HJ⟩⟩,
    fun q c α α0 hα => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | q0
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact le_self_add
  have q1 : (0 : ℝ) < q := by exact_mod_cast q0
  set s := α * q with hs
  have s0 : 0 ≤ s := by positivity
  have pt (u : ℝ) : ENNReal.ofReal ((ρ / |u|) ^ s) ≤ 1 + H u := by
    have x0 : 0 ≤ ρ / |u| := by positivity
    by_cases h : ρ / |u| ≤ 1
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one x0 h s0)
    · push_neg at h
      have u0 : 0 < |u| := by
        by_contra k
        have : |u| = 0 := le_antisymm (not_lt.mp k) (abs_nonneg _)
        rw [this, div_zero] at h; linarith
      have : u ∈ Icc (-ρ) ρ := abs_le.mp ((one_lt_div u0).mp h).le
      refine le_trans ?_ le_add_self
      simp only [H, indicator_of_mem this]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h.le hα)
  have one (i : Fin q) : ∫⁻ t in Icc l r, ENNReal.ofReal ((ρ / |t - c i|) ^ s) ≤ K := by
    calc _ ≤ ∫⁻ t in Icc l r, (1 + H (t - c i)) := lintegral_mono fun t => pt _
      _ = ENNReal.ofReal (r - l) + ∫⁻ t in Icc l r, H (t - c i) := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ ENNReal.ofReal (r - l) + ∫⁻ t, H (t - c i) := by gcongr; exact setLIntegral_le_lintegral _ _
      _ = K := by rw [lintegral_sub_right_eq_self H (c i)]
  refine le_trans ?_ (le_add_self : K ≤ _)
  have am (t : ℝ) : ENNReal.ofReal (∏ i, (ρ / |t - c i|) ^ α) ≤ ∑ i, ENNReal.ofReal (1 / q) * ENNReal.ofReal ((ρ / |t - c i|) ^ s) := by
    have := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin q => (1 / q : ℝ)) (fun i => (ρ / |t - c i|) ^ s)
      (fun _ _ => by positivity) (by simp [q1.ne']) fun i _ => by positivity
    have e (i) : ((ρ / |t - c i|) ^ s) ^ (1 / q : ℝ) = (ρ / |t - c i|) ^ α := by
      rw [← Real.rpow_mul (by positivity)]; congr 1; rw [hs]; field_simp
    simp only [e] at this
    refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (by positivity)
  calc _ ≤ ∫⁻ t in Icc l r, ∑ i, ENNReal.ofReal (1 / q) * ENNReal.ofReal ((ρ / |t - c i|) ^ s) := lintegral_mono am
    _ = ∑ i, ENNReal.ofReal (1 / q) * ∫⁻ t in Icc l r, ENNReal.ofReal ((ρ / |t - c i|) ^ s) := by
        rw [lintegral_finset_sum _ fun i _ => by fun_prop]
        exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (by fun_prop)
    _ ≤ ∑ _i : Fin q, ENNReal.ofReal (1 / q) * K := by gcongr with i _; exact one i
    _ = K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul q1.le, mul_one_div, div_self q1.ne', ENNReal.ofReal_one, one_mul]

end Recon.Moment

#print axioms Recon.Moment.zeroMoment
