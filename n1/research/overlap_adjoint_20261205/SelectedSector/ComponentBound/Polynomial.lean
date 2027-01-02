import ComponentBound.Spare

/-! One polynomial on the component, with an explicit coefficient for any prescribed spare exponent. The size bound only enters at differentiated orders. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open scoped ENNReal
open Guarded (factor fourth)
variable {K R D B μ : ℝ} {d n : ℕ}

variable {f q : ℕ} {ρ Z U : ℝ}

def prefactor (K Z U ρ : ℝ) (q n : ℕ) :=
  Real.sqrt (((2*n).factorial:ℝ)*Real.exp (3/4)) *
    (Z*(4*(1+K)*(1+U)))^n * (1+(((q+1)*n:ℕ):ℝ)/ρ)^((q+1)*n)

theorem polynomial (hk : 0 < K) (hz : 0 ≤ Z) (hu : 0 ≤ U) (hd : 0 ≤ D)
    (size : (d:ℝ) ≤ U*f) (cost : D ≤ Z*(1+f:ℝ)^q) (hρ : 0 < ρ) (n : ℕ) :
    D^n * moment K n d ≤ prefactor K Z U ρ q n * Real.exp (ρ*f) := by
  unfold moment prefactor
  have a := active hu size
  calc
    _ ≤ (Z*(1+f:ℝ)^q)^n * (Real.sqrt (((2*n).factorial:ℝ)*Real.exp (3/4)) *
        (4*(1+K)*((1+U)*(1+f)))^n) := by gcongr
    _ = Real.sqrt (((2*n).factorial:ℝ)*Real.exp (3/4)) * (Z*(4*(1+K)*(1+U)))^n *
        (1+(f:ℝ))^((q+1)*n) := by rw [pow_mul,pow_succ]; simp only [mul_pow]; ac_rfl
    _ ≤ _ := by
      rw [mul_assoc _ ((1+(((q+1)*n:ℕ):ℝ)/ρ)^((q+1)*n))]
      exact mul_le_mul_of_nonneg_left (spare _ _ hρ) (by positivity)

theorem constant (K Z U ρ : ℝ) (q : ℕ) :
    prefactor K Z U ρ q 0 = Real.exp (3/8) := by
  simp only [prefactor,mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one]
  rw [Real.sqrt_eq_rpow,← Real.exp_mul]
  congr 1
  ring

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.prefactor
#print axioms XuGap.ComponentBound.polynomial
#print axioms XuGap.ComponentBound.constant
