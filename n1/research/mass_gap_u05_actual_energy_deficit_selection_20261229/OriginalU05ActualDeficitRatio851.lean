import XuGap.OriginalU05AdaptiveNormalization851
namespace XuGap
theorem originalU05ActualDeficitRatio851
    (R T C c a m ν H M A η : ℝ)
    (hR : 1 < R) (hT : 0 ≤ T) (hC : 0 ≤ C) (hc : 0 < c)
    (ha : 0 < a) (hν : 0 ≤ ν) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hη : (ν+1)*A ≤ η) (q0 : ℕ)
    (hm : |m| ≤ C*Real.exp ((H+M+1)*A))
    (hcal : ∀ q : ℕ, q0 ≤ q → T * Real.exp ((H+M+1)*A) ≤ R^q →
      c / (R^q)^ν ≤ a) :
    |-m/a| ≤ (C/c)*(R^q0+R*T)^ν * Real.exp ((M+1)*η) * Real.exp (H*η) := by
  let w := (H+M+1)*A
  have hw : 0 ≤ w := mul_nonneg (by linarith) hA
  have hW : 1 ≤ Real.exp w := Real.one_le_exp hw
  have h := originalU05AdaptiveNormalization851 R (Real.exp w) T C c a m ν hR hW hT hC hc ha hν q0 hm hcal
  have hw' : w*(ν+1) ≤ (H+M+1)*η := by
    dsimp [w]
    rw [mul_assoc,mul_comm A (ν+1)]
    exact mul_le_mul_of_nonneg_left hη (by linarith)
  have hK : 0 ≤ (C/c)*(R^q0+R*T)^ν := by
    exact mul_nonneg (div_nonneg hC hc.le) (Real.rpow_nonneg (add_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (by linarith) hT)) _)
  calc
    |-m/a| ≤ (C/c)*(R^q0+R*T)^ν * (Real.exp w)^(ν+1) := h
    _ = (C/c)*(R^q0+R*T)^ν * Real.exp (w*(ν+1)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    _ ≤ (C/c)*(R^q0+R*T)^ν * Real.exp ((H+M+1)*η) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw') hK
    _ = (C/c)*(R^q0+R*T)^ν * Real.exp ((M+1)*η) * Real.exp (H*η) := by
      rw [show (H+M+1)*η = (M+1)*η+H*η by ring,Real.exp_add]
      ring
#print axioms originalU05ActualDeficitRatio851
end XuGap
