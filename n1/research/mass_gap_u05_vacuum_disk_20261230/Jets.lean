import SeaDisk.Drop

/-! The factorial coefficient recursion exactly matches the ordered-pair recursion. -/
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

def jetAt (P : ℂ[X]) (k : ℕ) := P.coeff k * (k.factorial:ℂ)

theorem euler_coeff (P : ℂ[X]) (k : ℕ) :
    (X*derivative P).coeff k = P.coeff k * (k:ℂ) := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem lower_coeff (p : ℕ) (P : ℂ[X]) (k : ℕ) :
    (lowerAt p P).coeff (k+1) =
      P.coeff (k+2)*((k:ℂ)+2) + ((p:ℂ)-2*((k:ℂ)+1))*P.coeff (k+1) +
      ((k:ℂ)-p)*P.coeff k := by
  have t : lowerAt p P = derivative P - X*derivative P - X*derivative P +
      X*(X*derivative P) + C (p:ℂ)*(P-X*P) := by rw [lowerAt]; ring
  rw [t,coeff_add,coeff_add,coeff_sub,coeff_sub,coeff_derivative,
    coeff_X_mul,coeff_derivative,coeff_X_mul,euler_coeff,coeff_C_mul,coeff_sub,
    coeff_X_mul,Nat.cast_succ]
  ring

theorem jet_step (p : ℕ) (P : ℂ[X]) (k : ℕ) :
    jetAt P (k+1) = jetAt (lowerAt p P) k + (2*(k:ℂ)-p)*jetAt P k +
      (k:ℂ)*(p+1-(k:ℂ))*jetAt P (k-1) := by
  cases k with
  | zero =>
    simp [jetAt,lowerAt,coeff_derivative,coeff_zero_eq_eval_zero]
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  | succ k =>
    simp only [jetAt,lower_coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Nat.succ_sub_one]
    ring

#print axioms SeaDisk.jetAt
#print axioms SeaDisk.euler_coeff
#print axioms SeaDisk.lower_coeff
#print axioms SeaDisk.jet_step

end SeaDisk
end
