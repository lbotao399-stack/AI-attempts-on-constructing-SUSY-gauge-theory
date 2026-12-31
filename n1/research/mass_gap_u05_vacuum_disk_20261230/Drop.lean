import SeaDisk.Lowering

/-! The lowering operator drops one divided power, including the top monomial. -/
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
open Finset
variable {p r' : ℕ}

theorem lower_raw (j d : ℕ) :
    lowerAt (j+1+d) (X^(j+1) * (1-X)^d) =
      C ((j+1:ℕ):ℂ) * (X^j * (1-X)^(d+1)) := by
  rw [lowerAt,derivative_mul,derivative_X_pow,Nat.succ_sub_one,Nat.cast_add (j+1) d,map_add,
    pow_succ X,pow_succ (1-X)]
  linear_combination ((1-X) * X^j * X) * diff_complement d

theorem factorial_step (j : ℕ) :
    (((j+1).factorial:ℂ)⁻¹) * (↑(j+1:ℕ):ℂ) = (j.factorial:ℂ)⁻¹ := by
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j),mul_one]

theorem lower_next (h : j+1 ≤ p) :
    lowerAt p (physicalMonomial p (j+1)) = physicalMonomial p j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [physicalMonomial,lower_C,Nat.add_sub_cancel_left,lower_raw,← mul_assoc,← map_mul,
    factorial_step,physicalMonomial,show j+1+d-j=d+1 by omega]

#print axioms SeaDisk.lower_raw
#print axioms SeaDisk.factorial_step
#print axioms SeaDisk.lower_next

end SeaDisk
end
