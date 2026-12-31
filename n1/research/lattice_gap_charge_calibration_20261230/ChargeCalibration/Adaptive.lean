import ChargeCalibration.FiniteScale

namespace ChargeCalibration

noncomputable def weight (H M A : ℝ) := Real.exp ((H + M + 1) * A)

noncomputable def allowance (d : Cell) (q₀ : ℕ) (M η : ℝ) :=
  (d.C / ‖d.z‖ / lower d.k d.b) * (overhead d q₀)^d.k.ν * Real.exp ((M+1)*η)

variable {d : Cell} {q₀ : ℕ} {H M A η a m : ℝ}

theorem weight_one (hH : 0 ≤ H) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    1 ≤ weight H M A := Real.one_le_exp (mul_nonneg (by linarith) hA)

theorem allowance_nonneg (d : Cell) (q₀ : ℕ) (M η : ℝ) :
    0 ≤ allowance d q₀ M η :=
  mul_nonneg (mul_nonneg
    (div_nonneg (div_nonneg d.hC (norm_nonneg _)) (lower_pos d.k d.b).le)
    (Real.rpow_nonneg (overhead_pos d q₀).le _)) (Real.exp_pos _).le

/-- Feed the original adaptive theorem the per-level bound, the (19)
projection and positivity, all obtained from the same experiment. -/
theorem cell_bound (hq₀ : Ready d q₀) (hH : 0 ≤ H) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hη : (d.k.ν + 1) * A ≤ η) (E : Experiment d (weight H M A) a m) :
    0 < a ∧ |-m/a| ≤ allowance d q₀ M η * Real.exp (H*η) := by
  have hW := weight_one hH hM hA
  have ha := action_pos E hW
  have hw := zero_le_one.trans hW
  refine ⟨ha, XuGap.originalU05AdaptiveCalibration851 d.k.R d.C₀ (threshold d.b)
    (d.C / ‖d.z‖) (lower d.k d.b) a m d.k.ν H M A η
    (base_gt d.k) d.hC₀ (threshold_pos d.b) (div_nonneg d.hC (norm_nonneg _))
    (lower_pos d.k d.b) ha d.k.hν.le hH hM hA hη q₀ d.ε hq₀.2
    (mass_bound d.hz hw E.mass) ?_⟩
  exact fun q hq he => level_lower E hw (hq₀.1.trans_le hq) he

end ChargeCalibration

#print axioms ChargeCalibration.weight_one
#print axioms ChargeCalibration.allowance_nonneg
#print axioms ChargeCalibration.cell_bound
