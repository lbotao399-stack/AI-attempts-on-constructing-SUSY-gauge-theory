import SoftRank.Entropy

/-! A supporting line for the exponential converts a comparison ratio to an endpoint first moment. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Real Finset
variable {A B H L R s m t u x : ℝ} {k p : ℕ}
variable {D C : ℝ}

theorem supporting_line (ha : 0 < A) (hb : 0 < B) (h : log A - log B ≤ L*C) (D : ℝ) :
    (1 + L*D) * A ≤ L*(A*C) + exp (L*D) * B := by
  have he : exp (L*D-L*C) * A ≤ exp (L*D) * B := by
    apply (log_le_log_iff (mul_pos (exp_pos _) ha) (mul_pos (exp_pos _) hb)).mp
    rw [log_mul (exp_pos _).ne' ha.ne',log_mul (exp_pos _).ne' hb.ne',log_exp,log_exp]
    linarith
  have hg := (mul_le_mul_of_nonneg_right (add_one_le_exp (L*D-L*C)) ha.le).trans he
  linarith

theorem remove_slope (hl : 0 < L)
    (h : (1 + L*D)*A ≤ L*H + exp (L*D)*B)
    (hc : exp (L*D)*B ≤ A) : D*A ≤ H := by
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem lift_power (hs : s^2 * (1-m^2) = m^2) (x : ℝ) :
    x+s^2 = (1+s^2)*(m^2 + (1-m^2)*x) := by
  nlinarith [congrArg (fun y => y * x) hs]

#print axioms SoftRank.supporting_line
#print axioms SoftRank.remove_slope
#print axioms SoftRank.lift_power

end SoftRank
end
