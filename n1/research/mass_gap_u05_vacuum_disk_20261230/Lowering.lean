import SeaDisk.ProductRule

/-! Polynomial form of differentiation in the additive parameter after returning to physical mass. -/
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

def lowerAt (p : ℕ) (P : ℂ[X]) :=
  (1-X)^2 * derivative P + C (p:ℂ)*(1-X)*P

def physicalMonomial (p j : ℕ) : ℂ[X] :=
  C ((j.factorial:ℂ)⁻¹) * (X^j * (1-X)^(p-j))

theorem lower_C (p : ℕ) (z : ℂ) (P : ℂ[X]) :
    lowerAt p (C z*P) = C z * lowerAt p P := by
  rw [lowerAt,lowerAt,derivative_C_mul]
  ring

theorem lower_sum {ι : Type} (s : Finset ι) (p : ℕ) (f : ι → ℂ[X]) :
    lowerAt p (∑ i ∈ s, f i) = ∑ i ∈ s, lowerAt p (f i) := by
  simp only [lowerAt,derivative_sum,mul_sum,sum_add_distrib]

theorem diff_complement (j : ℕ) :
    (1-X) * derivative ((1-X)^j : ℂ[X]) = -C (j:ℂ) * (1-X)^j := by
  cases j with
  | zero => simp
  | succ k =>
    rw [derivative_pow,Nat.succ_sub_one,derivative_sub,derivative_one,derivative_X,pow_succ]
    ring

theorem lower_constant (p : ℕ) : lowerAt p (physicalMonomial p 0) = 0 := by
  rw [physicalMonomial,lower_C,pow_zero,one_mul,Nat.sub_zero,lowerAt,pow_two,mul_assoc,
    diff_complement]
  ring

#print axioms SeaDisk.lowerAt
#print axioms SeaDisk.physicalMonomial
#print axioms SeaDisk.lower_C
#print axioms SeaDisk.lower_sum
#print axioms SeaDisk.diff_complement
#print axioms SeaDisk.lower_constant

end SeaDisk
end
