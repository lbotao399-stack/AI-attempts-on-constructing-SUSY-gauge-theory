import ChargeCalibration.Transport

namespace ChargeCalibration

noncomputable def Costs.R (k : Costs) : ℝ := k.L^2

noncomputable def lower (k : Costs) (b : Free) : ℝ :=
  b.c * (k.initial / (k.U^k.J * k.spin)) / 4

theorem base_gt (k : Costs) : 1 < k.R := one_lt_pow₀ k.hL (by decide)

theorem lower_pos (k : Costs) (b : Free) : 0 < lower k b :=
  div_pos (mul_pos b.hc (div_pos k.hi (mul_pos (pow_pos (initial_cost_pos k) _) k.hs)))
    (by norm_num)

theorem loss_pair (k : Costs) (q : ℕ) :
    (k.R^q)^k.ν = k.loss^q * k.loss^q := by
  have h := (ratio_pos k).le
  rw [Costs.R, sq, mul_pow, Real.mul_rpow (pow_nonneg h _) (pow_nonneg h _),
    ← Real.rpow_natCast_mul h, mul_comm (q : ℝ), Real.rpow_mul_natCast h]
  rfl

theorem size_gain (p : Frame) : size p = gain p * (p.S^2 * p.h^2) := by
  have hr := p.hr
  have hs := p.hS
  have hh := p.hh
  unfold size gain
  field_simp
  ring

variable {k : Costs} (p : Chain k) (q : ℕ)

/-- One loss from the current transport and one from the two field factors.
The early-level cost does not occur in the exponent. -/
theorem gain_floor :
    (k.initial / (k.U^k.J * k.spin)) / (k.R^q)^k.ν ≤ gain (p.frame q) := by
  have hu := initial_cost_pos k
  have hs := k.hs
  have hg := gain_pos (p.frame q)
  have hl := loss_pos k
  have hU := pow_le_pow_right₀ k.hU (min_le_right q k.J)
  rw [loss_pair, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  apply (cumulative_size p q).trans
  rw [size_gain]
  calc
    _ ≤ k.U^k.J * k.loss^q * (gain (p.frame q) * (k.spin * k.loss^q)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hU (by positivity))
        (mul_le_mul_of_nonneg_left (p.spin q) hg.le)
        (mul_nonneg hg.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
    _ = _ := by ring

theorem calibrated_lower {v : Readings} {a d : ℝ} {b : Free}
    (hw : Ward (p.frame q) v (p.dir q) a)
    (hc : Compared (rescale (p.frame q) v) (freeValues b) d)
    (ht : d ≤ threshold b) :
    lower k b / (k.R^q)^k.ν ≤ a := by
  apply le_trans _ (calibrate hw hc ht).2.2.2
  calc
    _ = b.c * ((k.initial / (k.U^k.J * k.spin)) / (k.R^q)^k.ν) / 4 := by
      unfold lower
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gain_floor p q) b.hc.le) (by norm_num)

end ChargeCalibration

#print axioms ChargeCalibration.base_gt
#print axioms ChargeCalibration.lower_pos
#print axioms ChargeCalibration.loss_pair
#print axioms ChargeCalibration.size_gain
#print axioms ChargeCalibration.gain_floor
#print axioms ChargeCalibration.calibrated_lower
