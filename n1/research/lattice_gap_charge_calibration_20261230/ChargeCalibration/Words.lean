import ChargeCalibration.Gain

namespace ChargeCalibration

/-- Each entry of the fixed experiment is a finite linear combination
of words. The column 'partition' is the signed partition sum in (20). -/
structure Expansion where
  n : ℕ
  coeff : Fin n → ℂ
  observed : Fin n → ℂ
  partition : Fin n → ℂ
  wick : Fin n → ℂ
  price : Fin n → ℝ
  remainder : Fin n → ℝ

noncomputable def readSum {n : ℕ} (c z : Fin n → ℂ) : ℂ := ∑ j, c j * z j

theorem read_error {n : ℕ} (c x y : Fin n → ℂ) {d : Fin n → ℝ}
    (h : ∀ j, ‖x j - y j‖ ≤ d j) :
    ‖readSum c x - readSum c y‖ ≤ ∑ j, ‖c j‖ * d j := by
  unfold readSum
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

theorem scaled_sum {n : ℕ} (c x : Fin n → ℂ) (u : ℝ) :
    (u : ℂ) * readSum c x = readSum c (fun i => (u : ℂ) * x i) := by
  unfold readSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def decay (L : ℝ) (q : ℕ) : ℝ := L ^ ((14/5 : ℝ) * q)
noncomputable def envelope (L : ℝ) (q : ℕ) : ℝ := L ^ ((4/5 : ℝ) * q)

theorem power_split {L : ℝ} (h : 0 < L) (q : ℕ) :
    decay L q = envelope L q * (L^2)^q := by
  unfold decay envelope
  rw [show (14/5 : ℝ) * q = (4/5 : ℝ) * q + 2 * q by ring, Real.rpow_add h,
    Real.rpow_mul_natCast h.le 2 q, Real.rpow_two]

theorem absorb {L W C T : ℝ} {q : ℕ} (hL : 0 < L) (hw : 0 ≤ W)
    (hT : T ≤ C * envelope L q) :
    T * W / decay L q ≤ C * W / (L^2)^q := by
  have he : 0 < envelope L q := Real.rpow_pos_of_pos hL _
  rw [power_split hL]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hw)
    (mul_nonneg he.le (by positivity))).trans
  apply le_of_eq
  field_simp
  ring

end ChargeCalibration

#print axioms ChargeCalibration.read_error
#print axioms ChargeCalibration.scaled_sum
#print axioms ChargeCalibration.power_split
#print axioms ChargeCalibration.absorb
