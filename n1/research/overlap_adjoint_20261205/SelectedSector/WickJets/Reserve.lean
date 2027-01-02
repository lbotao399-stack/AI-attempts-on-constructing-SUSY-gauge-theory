import WickJets.Variation

/-! Spend a smaller length exponent on all marks at once. No loss is paid per unmarked path. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

theorem polynomial {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    1+x ≤ (1+ε⁻¹)*Real.exp (ε*x) := by
  have h := Real.add_one_le_exp (ε*x)
  have h₀ := Real.one_le_exp_iff.mpr (mul_nonneg hε.le hx)
  have h₁ : x ≤ ε⁻¹ * Real.exp (ε*x) := by
    rw [le_inv_mul_iff₀ hε]
    linarith
  rw [add_mul,one_mul]
  exact add_le_add h₀ h₁

theorem absorb {α β ε x D : ℝ} {K p j : ℕ}
    (hε : 0 < ε) (gap : ((p*K:ℕ):ℝ) * ε ≤ α-β) (hx : 0 ≤ x)
    (hd : 0 ≤ D) (hj : j ≤ K) :
    (D*(1+x)^p)^j ≤ (D*(1+ε⁻¹)^p)^j * Real.exp ((α-β)*x) := by
  have hp := pow_le_pow_left₀ (by positivity) (polynomial hε hx) (p*j)
  rw [mul_pow,←Real.exp_nat_mul] at hp
  have le : ((p*j:ℕ):ℝ) ≤ ((p*K:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hj
  have aux : ((p*j:ℕ):ℝ) * (ε*x) ≤ (α-β)*x := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right le hε.le).trans gap) hx
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr aux) (by positivity))) (by positivity)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.polynomial
#print axioms XuGap.WickJets.absorb
