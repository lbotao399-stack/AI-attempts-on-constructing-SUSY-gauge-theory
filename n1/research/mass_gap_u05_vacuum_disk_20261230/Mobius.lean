import SeaDisk.Positive

/-! Homogenize the mass polynomial and substitute the additive parameter. Every monomial contributes a binomial with nonnegative coefficients. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder
open Finset

def fugacityLift (d : ℕ) (P : ℂ[X]) :=
  ∑ j ∈ range (d+1), C (P.coeff j) * X^j * (1+X)^(d-j)

theorem Bright.lift (p : Bright P) (d : ℕ) : Bright (fugacityLift d P) := by
  have b : Bright 1 := by simpa using (bright_C (show (0:ℂ) ≤ 1 from zero_le_one))
  intro k
  rw [fugacityLift,finset_sum_coeff]
  exact sum_nonneg fun j _ =>
    (((bright_C (p j)).mul (bright_X.pow j)).mul ((b.add bright_X).pow (d-j))) k

theorem lift_value (p : P.natDegree ≤ d) (e : 1+z ≠ 0) :
    (fugacityLift d P).eval z = (1+z)^d * P.eval (z/(1+z)) := by
  rw [fugacityLift,eval_finset_sum,eval_eq_sum_range' (Nat.lt_succ_of_le p),mul_sum]
  apply sum_congr rfl
  intro j a
  have h := Nat.lt_succ_iff.mp (mem_range.mp a)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_X,eval_pow,eval_add,eval_one,eval_X,
    div_pow,← Nat.sub_add_cancel h,pow_add]
  field_simp
  ring

#print axioms SeaDisk.fugacityLift
#print axioms SeaDisk.Bright.lift
#print axioms SeaDisk.lift_value

end SeaDisk
end
