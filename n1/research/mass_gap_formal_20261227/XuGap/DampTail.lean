import XuGap.DampKernel

/-!
# The cost of discarding energies above a positive cutoff
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable (D : H →L[ℂ] H) (k : ℕ)

theorem JointSpectrum.damp_tail (hc : 0 ≤ c) :
    ‖S.damp k - S.damp k * S.cut c‖ ≤ ((1+c)^k)⁻¹ := by
  rw [damp,cut,← S.mul (dampSymbol_bounded _) (energySymbol_bounded _),
    ← S.sub (dampSymbol_bounded _) ((dampSymbol_bounded _).product (energySymbol_bounded _))]
  apply S.cost ((dampSymbol_bounded _).diff
    ((dampSymbol_bounded _).product (energySymbol_bounded _)))
  intro p
  by_cases h : p.1 ≤ c
  · simp only [energySymbol,if_pos h,mul_one,sub_self,norm_zero]
    positivity
  simpa only [energySymbol,if_neg h,mul_zero,sub_zero] using
    dampSymbol_cost p k (le_of_not_ge h) hc

theorem JointSpectrum.damp_clip (c : ℝ) : ‖S.damp k * S.cut c‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ (S.damp_cost _) (norm_nonneg _) (S.cut_band c).contraction)

theorem JointSpectrum.lower_difference (c : ℝ) :
    S.lower k D - S.lower k (compressed (S.cut c) D) =
      (S.damp k - S.damp k * S.cut c) * D * S.damp k +
      S.damp k * S.cut c * D * (S.damp k - S.damp k * S.cut c) := by
  let a := S.damp k * S.cut c
  have e : S.lower k (compressed (S.cut c) D) = a * D * a := by
    rw [lower_eq,compressed,← mul_assoc,← mul_assoc,mul_assoc _ (S.cut c),
      ← (S.damp_cut k c).eq]
  rw [e,lower_eq,sub_mul,sub_mul,mul_sub]
  unfold a
  abel

theorem JointSpectrum.lower_error (hc : 0 ≤ c) :
    ‖S.lower k D - S.lower k (compressed (S.cut c) D)‖ ≤ 2 * ‖D‖ / (1+c)^k := by
  let a := S.damp k - S.damp k * S.cut c
  rw [S.lower_difference]
  apply (norm_add_le _ _).trans
  have h₁ : ‖a * D * S.damp k‖ ≤ ((1+c)^k)⁻¹ * ‖D‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (S.damp_cost k)).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (S.damp_tail k hc) (norm_nonneg _))))
  have h₂ : ‖S.damp k * S.cut c * D * a‖ ≤ ‖D‖ * ((1+c)^k)⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.damp_clip k c)))
      (S.damp_tail k hc) (norm_nonneg _) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by rw [div_eq_mul_inv]; ring)

#print axioms XuGap.JointSpectrum.damp_tail
#print axioms XuGap.JointSpectrum.damp_clip
#print axioms XuGap.JointSpectrum.lower_difference
#print axioms XuGap.JointSpectrum.lower_error

end XuGap
