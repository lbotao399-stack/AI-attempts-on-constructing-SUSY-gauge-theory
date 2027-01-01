import ChargeCalibration.Words

namespace ChargeCalibration

/-- Per-word bounds, with the very same signed partition readings in both
comparisons. The normalization u is charged against the power 4/5. -/
structure Estimates (z : Expansion) (u L : ℝ) (q : ℕ) (W C₀ ε : ℝ) : Prop where
  cell : ∀ j, ‖z.observed j - z.partition j‖ ≤ z.price j * W / decay L q
  free : ∀ j, ‖(u : ℂ) * z.partition j - z.wick j‖ ≤ z.remainder j
  growth : |u| * (∑ j, ‖z.coeff j‖ * z.price j) ≤ C₀ * envelope L q
  tail : (∑ j, ‖z.coeff j‖ * z.remainder j) ≤ ε

variable {z : Expansion} {u L W C₀ ε : ℝ} {q : ℕ}

theorem cell_error (h : Estimates z u L q W C₀ ε) (hL : 0 < L) (hw : 0 ≤ W) :
    ‖(u : ℂ) * readSum z.coeff z.observed - (u : ℂ) * readSum z.coeff z.partition‖ ≤
      C₀ * W / (L^2)^q := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (read_error z.coeff _ _ h.cell) (abs_nonneg u)).trans
  apply le_trans _ (absorb hL hw h.growth)
  apply le_of_eq
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wick_error (h : Estimates z u L q W C₀ ε) :
    ‖(u : ℂ) * readSum z.coeff z.partition - readSum z.coeff z.wick‖ ≤ ε := by
  rw [scaled_sum]
  exact (read_error z.coeff _ _ h.free).trans h.tail

def Resolved (x y : ℂ) (u L : ℝ) (q : ℕ) (W C₀ ε : ℝ) : Prop :=
  ∃ z : Expansion, x = readSum z.coeff z.observed ∧ y = readSum z.coeff z.wick ∧
    Estimates z u L q W C₀ ε

theorem resolved_error {x y : ℂ} (h : Resolved x y u L q W C₀ ε)
    (hL : 0 < L) (hw : 0 ≤ W) :
    ‖(u : ℂ) * x - y‖ ≤ ε + C₀ * W / (L^2)^q := by
  obtain ⟨z, rfl, rfl, hs⟩ := h
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (cell_error hs hL hw) (wick_error hs))

end ChargeCalibration

#print axioms ChargeCalibration.cell_error
#print axioms ChargeCalibration.wick_error
#print axioms ChargeCalibration.resolved_error
