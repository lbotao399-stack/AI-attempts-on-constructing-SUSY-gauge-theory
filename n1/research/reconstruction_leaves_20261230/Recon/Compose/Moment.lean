import Recon.Stmt.Moment

/-! # `AnalyticMoment` from its nodes: shift and scaling to the unit disk -/

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Metric Set

namespace Recon.Moment

theorem factor_inv {a z : ℂ} (ha : ‖a‖ ≤ 2 / 3) (hz : ‖z‖ ≤ 1 / 3) (h : z.re ≠ a.re) :
    0 < ‖factor a z‖ ∧ ‖factor a z‖⁻¹ ≤ 2 / |z.re - a.re| := by
  have p : 0 < |z.re - a.re| := abs_pos.mpr (sub_ne_zero.mpr h)
  have l : |z.re - a.re| ≤ ‖z - a‖ := by simpa using Complex.abs_re_le_norm (z - a)
  have m : ‖conj a * z‖ ≤ 2 / 9 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  have u : ‖1 - conj a * z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have d : 0 < ‖1 - conj a * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj a * z)
    rw [norm_one] at this; linarith
  refine ⟨by rw [factor, norm_div]; exact div_pos (p.trans_le l) d, ?_⟩
  rw [factor, norm_div, inv_div]
  exact div_le_div₀ zero_le_two u p l

theorem analyticMoment_of (fac : Factorization) (har : Harnack) (mom : ZeroMoment) : LatticeDag.Energy.AnalyticMoment := by
  intro R hR M A
  set N := |M + A| with hN
  have L : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set θ := Real.log (3 / 2) / (2 * (N + 1)) with hθ
  have N0 : 0 ≤ N := abs_nonneg _
  have θ0 : 0 < θ := by positivity
  obtain ⟨K, K1, hK⟩ := mom (-(R / 8)) (R / 8) (2 * (3 * R / 4)) (by positivity)
  refine ⟨θ, θ0, ENNReal.ofReal (Real.exp (θ * (3 * N - M))) * K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top K1, ?_⟩
  rintro V V0 f df bf ⟨y, hy, ly⟩
  set ρ := 3 * R / 4 with hρ
  have ρ0 : 0 < ρ := by positivity
  let w (z : ℂ) : ℂ := y + ρ * z
  have wb {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : w z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖w z‖ ≤ ‖(y : ℂ)‖ + ‖(ρ : ℂ) * z‖ := norm_add_le _ _
      _ = |y| + ρ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ρ0.le]
      _ ≤ R / 8 + ρ * 1 := by gcongr
      _ < R := by rw [hρ]; linarith
  let F (z : ℂ) : ℂ := (Real.exp (-(M * V)) : ℂ) * f (w z)
  have nF (z : ℂ) : ‖F z‖ = Real.exp (-(M * V)) * ‖f (w z)‖ := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have sF : Schur F := by
    refine ⟨(df.comp (by fun_prop) fun z hz => wb hz).const_mul _, fun z hz => ?_⟩
    rw [nF]
    calc _ ≤ Real.exp (-(M * V)) * Real.exp (M * V) := by gcongr; exact bf _ (wb hz)
      _ = 1 := by rw [← Real.exp_add]; simp
  have w0 : w 0 = y := by simp [w]
  have F0 : Real.exp (-(N * V)) ≤ ‖F 0‖ := by
    rw [nF, w0]
    calc _ ≤ Real.exp (-(M * V)) * Real.exp (-(A * V)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right (le_abs_self (M + A)) V0.le
          rw [← hN] at this; linarith
      _ ≤ _ := by gcongr
  have p0 : 0 < ‖F 0‖ := (Real.exp_pos _).trans_le F0
  have l0 : -Real.log ‖F 0‖ ≤ N * V := by
    have := Real.log_le_log (Real.exp_pos _) F0
    rw [Real.log_exp] at this; linarith
  obtain ⟨q, a, g, sg, ha, Fg, g0, hq, hg⟩ := fac F sF (norm_pos_iff.mp p0)
  have lg : -Real.log ‖g 0‖ ≤ N * V := by
    have := Real.log_le_log p0 hg
    linarith
  have αq : θ / V * q ≤ 1 / 2 := by
    have : (q : ℝ) * Real.log (3 / 2) ≤ N * V := hq.trans l0
    rw [hθ, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let c (i : Fin q) : ℝ := y + ρ * (a i).re
  refine le_trans ?_ (mul_le_mul_left' (hK q c (θ / V) (by positivity) αq) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have ae : ∀ᵐ t ∂volume.restrict (Icc (-(R / 8)) (R / 8)), ∀ i, t ≠ c i :=
    ae_all_iff.mpr fun i => ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (c i)))
  refine lintegral_mono_ae ?_
  filter_upwards [ae, ae_restrict_mem measurableSet_Icc] with t tc ht
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set x : ℝ := (t - y) / ρ with hx
  have xt : y + ρ * x = t := by rw [hx]; field_simp
  have wx : w x = t := by simp only [w]; exact_mod_cast xt
  have x3 : ‖(x : ℂ)‖ ≤ 1 / 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hx, abs_div, abs_of_pos ρ0, div_le_iff₀ ρ0, hρ]
    have := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have xb : (x : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have diffc (i) : t - c i = ρ * (x - (a i).re) := by rw [← xt]; simp only [c]; ring
  have fi (i) := factor_inv (z := (x : ℂ)) (ha i) x3 (by
    rw [Complex.ofReal_re]; intro e; apply tc i
    have := diffc i; rw [e, sub_self, mul_zero] at this; linarith)
  have gp : 0 < ‖g x‖ := norm_pos_iff.mpr (g0 _ (by rw [mem_closedBall_zero_iff]; linarith))
  have prod : ‖f t‖ = Real.exp (M * V) * ((∏ i, ‖factor (a i) x‖) * ‖g x‖) := by
    have e := nF x
    rw [Fg _ xb, norm_mul, norm_prod, wx] at e
    rw [e, ← mul_assoc, ← Real.exp_add]; simp
  have P0 : 0 < ∏ i, ‖factor (a i) x‖ := Finset.prod_pos fun i _ => (fi i).1
  have lf : -Real.log ‖f t‖ = -(M * V) + -Real.log ‖g x‖ + ∑ i, Real.log ‖factor (a i) x‖⁻¹ := by
    rw [prod, Real.log_mul (Real.exp_pos _).ne' (mul_pos P0 gp).ne', Real.log_exp, Real.log_mul P0.ne' gp.ne',
      Real.log_prod _ _ fun i _ => (fi i).1.ne']
    simp only [Real.log_inv, Finset.sum_neg_distrib]; ring
  have hgx : -Real.log ‖g x‖ ≤ 3 * (N * V) :=
    (har g sg g0 x (by rw [mem_closedBall_zero_iff]; exact x3)).trans (by linarith)
  have E : θ * -(Real.log ‖f t‖ / V) ≤ θ * (3 * N - M) + ∑ i, Real.log ‖factor (a i) x‖⁻¹ * (θ / V) := by
    rw [← Finset.sum_mul, ← neg_div, lf]
    have : (-(M * V) + -Real.log ‖g x‖) / V ≤ 3 * N - M := by
      rw [div_le_iff₀ V0]; nlinarith
    have := mul_le_mul_of_nonneg_left this θ0.le
    rw [add_div, mul_add]
    refine add_le_add this (le_of_eq ?_)
    ring
  refine (Real.exp_le_exp.mpr E).trans ?_
  rw [Real.exp_add, Real.exp_sum]
  gcongr with i _
  rw [← Real.rpow_def_of_pos (inv_pos.mpr (fi i).1)]
  refine Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) ((fi i).2.trans_eq ?_) (by positivity)
  rw [Complex.ofReal_re, diffc, abs_mul, abs_of_pos ρ0, mul_comm 2 ρ, mul_div_mul_left _ _ ρ0.ne']

end Recon.Moment

#print axioms Recon.Moment.analyticMoment_of
