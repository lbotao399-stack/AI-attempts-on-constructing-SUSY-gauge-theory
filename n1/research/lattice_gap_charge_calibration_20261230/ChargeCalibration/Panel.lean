import ChargeCalibration.Comparison

namespace ChargeCalibration

/-- The two divergence components, a differentiated bilinear and the
four possible nested current pairs, all tested at a common level. -/
structure Panel (p : Frame) (v : Readings) (b : Free) (L : ℝ) (q : ℕ)
    (W C₀ ε : ℝ) : Prop where
  S : Resolved v.S 0 (p.S^2 * p.h^2) L q W C₀ ε
  T : Resolved v.T b.T (p.S^2 * p.h^2) L q W C₀ ε
  Z : Resolved v.Z b.Z (p.h^4) L q W C₀ ε
  SS : Resolved v.SS b.lead (p.S^2 * p.h^6) L q W C₀ ε
  ST : Resolved v.ST b.ST (p.S^2 * p.h^6) L q W C₀ ε
  TS : Resolved v.TS b.TS (p.S^2 * p.h^6) L q W C₀ ε
  TT : Resolved v.TT b.TT (p.S^2 * p.h^6) L q W C₀ ε

theorem panel_error {p : Frame} {v : Readings} {b : Free} {L W C₀ ε : ℝ} {q : ℕ}
    (h : Panel p v b L q W C₀ ε) (hL : 0 < L) (hw : 0 ≤ W) :
    Compared (rescale p v) (freeValues b) (ε + C₀ * W / (L^2)^q) :=
  ⟨resolved_error h.S hL hw, resolved_error h.T hL hw, resolved_error h.Z hL hw,
   resolved_error h.SS hL hw, resolved_error h.ST hL hw, resolved_error h.TS hL hw,
   resolved_error h.TT hL hw⟩

/-- The fixed two-current projection in (19). Its cost includes the
profile sizes. The nonzero component and smear are held fixed. -/
def MassTest (z : ℂ) (C W m : ℝ) : Prop :=
  ∃ (n : ℕ) (c x : Fin n → ℂ) (D : Fin n → ℝ), (m : ℂ) * z = readSum c x ∧
    (∀ j, ‖x j‖ ≤ D j * W) ∧ (∑ j, ‖c j‖ * D j) ≤ C

theorem mass_bound {z : ℂ} {C W m : ℝ} (hz : z ≠ 0) (hW : 0 ≤ W)
    (h : MassTest z C W m) : |m| ≤ (C / ‖z‖) * W := by
  obtain ⟨n, c, x, D, he, hd, hc⟩ := h
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hz)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hW)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd j) (norm_nonneg _)

end ChargeCalibration

#print axioms ChargeCalibration.panel_error
#print axioms ChargeCalibration.mass_bound
