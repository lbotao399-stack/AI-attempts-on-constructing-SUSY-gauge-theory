import ChargeCalibration.Reference

namespace ChargeCalibration

variable {b : Free} {d : ℝ} {v : Readings}

theorem scale_test {x y z : ℂ} (h : ‖x-y‖ ≤ d) (hc : ‖z‖⁻¹ ≤ amplification b) :
    ‖x/z - y/z‖ ≤ amplification b * d := by
  rw [← sub_div, norm_div, div_eq_mul_inv, mul_comm]
  exact mul_le_mul hc h (norm_nonneg _) (amplification_pos b).le

theorem relative_errors (h : Compared v (freeValues b) d) :
    Compared (relative b v) (relative b (freeValues b)) (amplification b * d) := by
  have ht : ‖b.T‖⁻¹ ≤ amplification b := by
    unfold amplification
    linarith [inv_nonneg.mpr (norm_nonneg b.Z), inv_nonneg.mpr (norm_nonneg b.lead)]
  have hz : ‖b.Z‖⁻¹ ≤ amplification b := by
    unfold amplification
    linarith [inv_nonneg.mpr (norm_nonneg b.T), inv_nonneg.mpr (norm_nonneg b.lead)]
  have hf : ‖b.lead‖⁻¹ ≤ amplification b := by
    unfold amplification
    linarith [inv_nonneg.mpr (norm_nonneg b.T), inv_nonneg.mpr (norm_nonneg b.Z)]
  exact ⟨scale_test h.S ht, scale_test h.T ht, scale_test h.Z hz, scale_test h.SS hf,
    scale_test h.ST hf, scale_test h.TS hf, scale_test h.TT hf⟩

theorem relative_close (h : Compared v (freeValues b) d) (hs : d ≤ threshold b) :
    Close (relative b v) (budget b) (amplification b * d) := by
  have hd := (norm_nonneg _).trans h.S
  have hx := small_error (budget_one b) (mul_nonneg (amplification_pos b).le hd)
    (threshold_pay hs)
  have hc := relative_errors h
  have aux {x y : ℂ} (h : ‖x - y‖ ≤ amplification b * d) (hB : 1 + ‖y‖ ≤ budget b) :
      ‖x‖ ≤ budget b := by linarith [norm_sub_norm_le x y]
  refine ⟨?_, ?_, ?_, ?_, aux hc.ST ?_, aux hc.TS ?_, aux hc.TT ?_⟩
  · simpa only [relative, freeValues, zero_div, sub_zero] using hc.S
  · simpa only [relative, freeValues, div_self b.hT] using hc.T
  · simpa only [relative, freeValues, div_self b.hZ] using hc.Z
  · simpa only [relative, freeValues, div_self (lead_ne b)] using hc.SS
  all_goals
    simp only [relative, freeValues, budget]
    linarith [norm_nonneg (b.ST / b.lead), norm_nonneg (b.TS / b.lead),
      norm_nonneg (b.TT / b.lead)]

end ChargeCalibration

#print axioms ChargeCalibration.scale_test
#print axioms ChargeCalibration.relative_errors
#print axioms ChargeCalibration.relative_close
