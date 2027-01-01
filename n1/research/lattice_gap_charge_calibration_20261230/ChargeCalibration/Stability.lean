import ChargeCalibration.Flux

namespace ChargeCalibration

variable {w : Direction} {v : Readings} {B δ a P : ℝ}

/-- A is the real action coefficient and P the positive reference
normalization, excluding the squared principal component. -/
def FluxIdentity (w : Direction) (v : Readings) (a P : ℝ) : Prop :=
  (a : ℂ) * v.Z = (P : ℂ) * flux w v

theorem exact_error (hf : FluxIdentity w v a P) (hP : 0 ≤ P) :
    |a - P * ‖w.σ‖^2| * ‖v.Z‖ =
      P * ‖flux w v - (↑(‖w.σ‖^2) : ℂ) * v.Z‖ := by
  have he : (↑(a - P * ‖w.σ‖^2) : ℂ) * v.Z =
      (P : ℂ) * (flux w v - (↑(‖w.σ‖^2) : ℂ) * v.Z) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, hf, mul_sub, mul_assoc]
  have hn := congrArg norm he
  rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP] at hn

theorem stable_action (h : Conserved w v) (hf : FluxIdentity w v a P)
    (hc : Close v B δ) (hB : 1 ≤ B) (hd : δ ≤ 1/2) (hP : 0 ≤ P) :
    |a - P * ‖w.σ‖^2| ≤ 20 * B * δ * (P * ‖w.σ‖^2) := by
  have hq := mul_le_mul_of_nonneg_left (test_floor hc.Z hd) (abs_nonneg (a - P * ‖w.σ‖^2))
  rw [exact_error hf hP] at hq
  have hu := hq.trans (mul_le_mul_of_nonneg_left (flux_error h hc hB hd) hP)
  linarith

theorem two_sided (h : Conserved w v) (hf : FluxIdentity w v a P)
    (hc : Close v B δ) (hB : 1 ≤ B) (hs : 64 * B * δ ≤ 1) (hP : 0 ≤ P) :
    1/2 ≤ ‖w.σ‖ ∧ (P * ‖w.σ‖^2) / 2 ≤ a ∧ a ≤ 3 * (P * ‖w.σ‖^2) / 2 ∧ P/4 ≤ a := by
  have hd := small_error hB ((norm_nonneg _).trans hc.S) hs
  have hu := current_floor h hc hd
  have hq := stable_action h hf hc hB hd hP
  have he := hq.trans (mul_le_mul_of_nonneg_right (show 20 * B * δ ≤ 1/2 by linarith)
    (by positivity))
  obtain ⟨hl, hr⟩ := abs_le.mp he
  exact ⟨hu.2, by linarith, by linarith,
    by linarith [mul_le_mul_of_nonneg_left hu.1 hP]⟩

end ChargeCalibration

#print axioms ChargeCalibration.exact_error
#print axioms ChargeCalibration.stable_action
#print axioms ChargeCalibration.two_sided
