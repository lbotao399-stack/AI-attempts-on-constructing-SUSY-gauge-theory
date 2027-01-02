import ExactContacts.LogLoss

/-!
# Loss across a single trial coordinate at each dyadic value threshold
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {r h C : ℝ} {z w : ℂ}

theorem loss_transfer (p : 0 ≤ r) (t : 0 < h) (v : 1 ≤ C) (s : ‖w‖ ≤ C*‖z‖) :
    shortfall r h z ≤ Real.log C + shortfall r h w := by
  rw [shortfall,shortfall,←Real.log_mul (by positivity)
    (zero_lt_one.trans_le (le_max_left _ _)).ne']
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  refine max_le (one_le_mul_of_one_le_of_one_le v (le_max_left _ _)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans v))
  have b : max h ‖w‖ ≤ C*max h ‖z‖ := by
    exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) v))
      (s.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans v)))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left b p).trans_eq (by ring)

theorem price_layer (d k : ℕ) (p : 1 ≤ R) :
    Real.exp (severity d * Real.log (price d (4^k) R)) ≤ price d 1 R * 2^k := by
  have u := price_one d (by decide : 0 < 1) p
  have s : price d (4^k) R = price d 1 R * (2^k:ℝ)^(4*d) := by
    unfold price
    push_cast
    rw [show (4:ℝ)^k = (2^k:ℝ)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num,
      show 4*d = 2*(2*d) by omega,pow_mul (2^k:ℝ),mul_right_comm 3,mul_pow]
    ring
  rw [s,Real.log_mul (by positivity) (by positivity),mul_add,Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg u)
      (severity_le d))).trans_eq (Real.exp_log (by positivity))
  have a : severity d * ((4*d:ℕ):ℝ) ≤ 1 := by
    rw [severity,inv_mul_le_iff₀ (by positivity),mul_one]
    exact_mod_cast (show 4*d ≤ 4*d+1 by omega)
  rw [Real.log_pow,←mul_assoc]
  exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg
    (one_le_pow₀ (by norm_num))) a)).trans_eq (Real.exp_log (by positivity))

theorem inverse_trial (p : 0 ≤ r) (t : 0 < h) (b : 1 ≤ R) (s : ‖w‖ ≤ price d (4^k) R*‖z‖) :
    inverseTest d r h z ≤ (price d 1 R * inverseTest d r h w)*2^k := by
  have v := loss_transfer p t (price_one d (by positivity) b) s
  unfold inverseTest
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left v (severity_pos d).le)).trans ?_
  rw [mul_add,Real.exp_add,mul_right_comm (price d 1 R)]
  exact mul_le_mul_of_nonneg_right (price_layer d k b) (Real.exp_pos _).le

end ExactContacts.Fluctuation
