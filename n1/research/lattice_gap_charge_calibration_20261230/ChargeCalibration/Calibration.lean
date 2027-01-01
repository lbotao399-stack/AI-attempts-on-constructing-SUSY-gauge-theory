import ChargeCalibration.Normalization

namespace ChargeCalibration

variable {p : Frame} {v : Readings} {w : Direction} {a d : ℝ} {b : Free}

theorem relative_flux (b : Free) (v : Readings) (w : Direction) :
    flux w (relative b v) = flux w v / b.lead := by
  unfold flux
  simp only [relative]
  ring

theorem relative_identity (h : FluxIdentity w v a (gain p)) (b : Free) :
    FluxIdentity w (relative b v) a (b.c * gain p) := by
  unfold FluxIdentity
  rw [relative_flux]
  change (a : ℂ) * (v.Z / b.Z) = _
  rw [← mul_div_assoc, h, Complex.ofReal_mul]
  have hc := Complex.ofReal_ne_zero.mpr b.hc.ne'
  have hz := b.hZ
  unfold Free.lead
  field_simp
  ring

noncomputable def physicalScale (p : Frame) (w : Direction) : ℝ :=
  gain p * ‖w.σ‖^2

/-- Relative error in a/s, without any phase convergence assumption. -/
theorem action_error (h : Ward p v w a) (hc : Compared (rescale p v) (freeValues b) d)
    (hs : d ≤ threshold b) :
    |a - b.c * physicalScale p w| ≤
      20 * budget b * (amplification b * d) * (b.c * physicalScale p w) := by
  have hr := relative_close hc hs
  have hd := small_error (budget_one b) ((norm_nonneg _).trans hr.S) (threshold_pay hs)
  rw [physicalScale, ← mul_assoc b.c]
  exact stable_action (normalized_conservation h b) (relative_identity (scaled_flux h) b)
    hr (budget_one b) hd (mul_pos b.hc (gain_pos p)).le

/-- (21) and an upper bound, for the very same scale giving the free
comparisons, including the normalization for the two mixed terms. -/
theorem calibrate (h : Ward p v w a) (hc : Compared (rescale p v) (freeValues b) d)
    (hs : d ≤ threshold b) :
    1/2 ≤ ‖w.σ‖ ∧ b.c * physicalScale p w / 2 ≤ a ∧
      a ≤ 3 * (b.c * physicalScale p w) / 2 ∧ b.c * gain p / 4 ≤ a := by
  rw [physicalScale, ← mul_assoc b.c]
  exact two_sided (normalized_conservation h b) (relative_identity (scaled_flux h) b)
    (relative_close hc hs) (budget_one b) (threshold_pay hs) (mul_pos b.hc (gain_pos p)).le

end ChargeCalibration

#print axioms ChargeCalibration.relative_flux
#print axioms ChargeCalibration.relative_identity
#print axioms ChargeCalibration.action_error
#print axioms ChargeCalibration.calibrate
