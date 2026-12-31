import ChargeCalibration.Stability

namespace ChargeCalibration

/-- The two required nonzero free tests. The three mixed free amplitudes
can be arbitrary and need no lower bound. -/
structure Free where
  T : ℂ
  Z : ℂ
  c : ℝ
  ST : ℂ
  TS : ℂ
  TT : ℂ
  hT : T ≠ 0
  hZ : Z ≠ 0
  hc : 0 < c

noncomputable def Free.lead (b : Free) : ℂ := b.c * b.Z

theorem lead_ne (b : Free) : b.lead ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr b.hc.ne') b.hZ

noncomputable def freeValues (b : Free) : Readings :=
  ⟨0, b.T, b.Z, b.lead, b.ST, b.TS, b.TT⟩

noncomputable def relative (b : Free) (v : Readings) : Readings :=
  ⟨v.S / b.T, v.T / b.T, v.Z / b.Z, v.SS / b.lead, v.ST / b.lead,
    v.TS / b.lead, v.TT / b.lead⟩

noncomputable def amplification (b : Free) : ℝ :=
  1 + ‖b.T‖⁻¹ + ‖b.Z‖⁻¹ + ‖b.lead‖⁻¹

noncomputable def budget (b : Free) : ℝ :=
  1 + ‖b.ST / b.lead‖ + ‖b.TS / b.lead‖ + ‖b.TT / b.lead‖

noncomputable def threshold (b : Free) : ℝ :=
  1 / (64 * budget b * amplification b)

theorem amplification_pos (b : Free) : 0 < amplification b := by
  unfold amplification
  positivity

theorem budget_one (b : Free) : 1 ≤ budget b := by
  unfold budget
  linarith [norm_nonneg (b.ST / b.lead), norm_nonneg (b.TS / b.lead), norm_nonneg (b.TT / b.lead)]

theorem threshold_pos (b : Free) : 0 < threshold b := by
  have hB : 0 < budget b := lt_of_lt_of_le zero_lt_one (budget_one b)
  have hA := amplification_pos b
  unfold threshold
  positivity

theorem threshold_pay {b : Free} {d : ℝ} (h : d ≤ threshold b) :
    64 * budget b * (amplification b * d) ≤ 1 := by
  have hB : 0 < budget b := lt_of_lt_of_le zero_lt_one (budget_one b)
  have hA := amplification_pos b
  rw [threshold, le_div_iff₀ (by positivity)] at h
  linarith

/-- All entries are in physical field normalization, before division by
any free amplitude. -/
structure Compared (u v : Readings) (d : ℝ) : Prop where
  S : ‖u.S - v.S‖ ≤ d
  T : ‖u.T - v.T‖ ≤ d
  Z : ‖u.Z - v.Z‖ ≤ d
  SS : ‖u.SS - v.SS‖ ≤ d
  ST : ‖u.ST - v.ST‖ ≤ d
  TS : ‖u.TS - v.TS‖ ≤ d
  TT : ‖u.TT - v.TT‖ ≤ d

theorem compared_add {u v w : Readings} {d e : ℝ}
    (h : Compared u v d) (g : Compared v w e) : Compared u w (d+e) := by
  have aux {x y z : ℂ} (h : ‖x-y‖ ≤ d) (g : ‖y-z‖ ≤ e) : ‖x-z‖ ≤ d+e :=
    (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h g)
  exact ⟨aux h.S g.S, aux h.T g.T, aux h.Z g.Z, aux h.SS g.SS,
    aux h.ST g.ST, aux h.TS g.TS, aux h.TT g.TT⟩

end ChargeCalibration

#print axioms ChargeCalibration.lead_ne
#print axioms ChargeCalibration.amplification_pos
#print axioms ChargeCalibration.budget_one
#print axioms ChargeCalibration.threshold_pos
#print axioms ChargeCalibration.threshold_pay
#print axioms ChargeCalibration.compared_add
