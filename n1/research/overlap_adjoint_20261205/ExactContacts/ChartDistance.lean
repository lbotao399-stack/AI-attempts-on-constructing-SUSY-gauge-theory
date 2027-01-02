import ExactContacts.ChartSurjection

/-!
# Small trial rotations in the original operator chord
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

theorem step_chord (q : Fin 4 → ℝ) (h : 0 < radiusSq q) :
    radiusSq q * ‖(1:Mat2) - fundamental (step q)‖^2 =
      4*((q 1)^2 + (q 2)^2 + (q 3)^2) := by
  rw [fundamental_chord_sq,step_matrix _ h,traceReal,Matrix.trace_smul,smul_eq_mul,
    ←Complex.ofReal_inv,Complex.re_ofReal_mul,mul_sub,←mul_assoc,mul_inv_cancel₀ h.ne',one_mul]
  rw [radiusSq,Fin.sum_univ_four,Matrix.trace_fin_two]
  simp [row,Matrix.mul_apply,Fin.sum_univ_two,Complex.add_re,Complex.mul_re,
    Complex.mul_im,Complex.add_im]
  ring

theorem step_distance (q : Fin 4 → ℝ) (p : 1 ≤ R)
    (h : 1 ≤ q 0) (e : ∀ i, i ≠ 0 → |q i| ≤ 1/R) :
    ‖(1:Mat2) - fundamental (step q)‖ ≤ 4/R := by
  have j : 1 ≤ radiusSq q := by
    rw [radiusSq,Fin.sum_univ_four]
    nlinarith [sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3)]
  have a (i) (t : i ≠ 0) : q i ^ 2 ≤ (1/R)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (e i t) 2
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity)]
  apply le_trans (le_mul_of_one_le_left (sq_nonneg _) j)
  rw [step_chord _ (zero_lt_one.trans_le j)]
  rw [show (4/R)^2 = 16*(1/R)^2 by ring]
  linarith only [a 1 (by decide),a 2 (by decide),a 3 (by decide),sq_nonneg (1/R)]

end ExactContacts.Fluctuation
