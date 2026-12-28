import XuGap.BufferSymbol

/-!
# A single positive time buffer controls every energy seminorm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem buffer_slice (j : ℕ) (p : FourMomentum) :
    ‖sliceSymbol j p * bufferSymbol p‖ ≤ Real.exp (-(j:ℝ)) := by
  rw [norm_mul,bufferSymbol_norm,sliceSymbol]
  split
  next h =>
    rw [norm_one,one_mul,Real.exp_le_exp,neg_le_neg_iff]
    rcases h.1 with rfl|hp
    · simpa only [Nat.cast_zero] using (le_max_right p.1 0)
    exact hp.le.trans (le_max_left _ _)
  rw [norm_zero,zero_mul]
  exact (Real.exp_pos _).le

theorem buffer_polynomial (m j : ℕ) :
    (1+(j:ℝ))^m * Real.exp (-(j:ℝ)) ≤ Real.exp 1 * m.factorial := by
  have h := Real.pow_div_factorial_le_exp (1+(j:ℝ)) (by positivity) m
  rw [div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))] at h
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,add_neg_cancel_right]

theorem JointSpectrum.buffer_bound (m j : ℕ) (v : H) :
    (1+(j:ℝ))^m * ‖S.resolution.band j (S.buffer v)‖ ≤
      (Real.exp 1 * m.factorial) * ‖v‖ := by
  have h : ‖S.resolution.band j * S.buffer‖ ≤ Real.exp (-(j:ℝ)) := by
    change ‖S.read (sliceSymbol j) * S.read bufferSymbol‖ ≤ _
    rw [← S.mul (slice_bounded _) bufferSymbol_bounded]
    exact S.cost ((slice_bounded _).product bufferSymbol_bounded) _ (buffer_slice _)
  refine (mul_le_mul_of_nonneg_left
    ((S.resolution.band j * S.buffer).le_of_opNorm_le h v) (by positivity :
      0 ≤ (1+(j:ℝ))^m)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (buffer_polynomial _ _) (norm_nonneg _)

#print axioms XuGap.buffer_slice
#print axioms XuGap.buffer_polynomial
#print axioms XuGap.JointSpectrum.buffer_bound

end XuGap
