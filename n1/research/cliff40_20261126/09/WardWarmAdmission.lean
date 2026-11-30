import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace WardWarmAdmission

/-- Compression, unitary transport and coefficient triangle yield these
scalar inequalities in the pinned physical proof. The lower stays positive
at a fixed supplied physical radius. -/
theorem contact_lower {c b k rho gamma p total : ℝ}
    (hp : 0 < p) (hgamma : 0 < gamma) (hrho : 0 < rho)
    (hc : 1/(2*p) ≤ c) (hb : gamma/100 ≤ b)
    (hk : c^2*b ≤ k) (ht : rho^2*k ≤ total) :
    rho^2*gamma/(400*p^2) ≤ total := by
  have hz : 0 ≤ 1/(2*p) := by positivity
  have hc2 : (1/(2*p))^2 ≤ c^2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ gamma/100 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg c)
  have hh : (1/(2*p))^2*(gamma/100) ≤ k := h1.trans (h2.trans hk)
  have he := (mul_le_mul_of_nonneg_left hh (sq_nonneg rho)).trans ht
  convert he using 1 <;> field_simp <;> ring

/-- Such a fixed strictly positive physical coefficient cannot meet an
arbitrarily late optional upper price below it. -/
theorem no_small_price {lower total theta : ℝ} (h : lower ≤ total)
    (ht : theta < lower) : ¬ total ≤ theta := by
  intro h'; linarith

/-- One may assign a smaller proof grade and pay its extraction separately;
this is not a small physical fixed-radius norm. -/
theorem degree_two_extraction {tau physical paid : ℝ} (htau : 0 < tau)
    (h : tau^2*physical ≤ paid) : physical ≤ paid/tau^2 := by
  exact (le_div_iff₀ (sq_pos_of_pos htau)).mpr (by simpa [mul_comm] using h)

/-- Cold compact polynomial source cost is paid once at its local nilpotence
cap, rather than charging a whole untruncated exponential. -/
theorem cold_polynomial_le (b : ℝ) (hb : 0 ≤ b) (d : ℕ) :
    (∑ k ∈ Finset.range (d+1), b^k/(k.factorial:ℝ)) ≤ (d+1:ℝ)*(1+b)^d := by
  calc
    _ ≤ ∑ k ∈ Finset.range (d+1), (1+b)^d := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hf : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      calc
        _ ≤ b^k := div_le_self (pow_nonneg hb _) hf
        _ ≤ (1+b)^k := pow_le_pow_left₀ hb (by linarith) _
        _ ≤ (1+b)^d := pow_le_pow_right₀ (by linarith) hkd
    _ = _ := by simp

#print axioms contact_lower
#print axioms no_small_price
#print axioms degree_two_extraction
#print axioms cold_polynomial_le
end WardWarmAdmission
