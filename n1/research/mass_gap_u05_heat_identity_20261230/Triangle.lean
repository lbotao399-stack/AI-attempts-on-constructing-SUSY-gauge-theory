import ThermalWords.RootCoefficients

/-! Cut a coefficient square along total degree. The triangular part is the exact target polynomial. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open Finset HasAntidiagonal
open scoped ComplexConjugate
variable {z : ℂ} {q : ℝ} {d i j : ℕ}

def squareSet (d : ℕ) := range (d+1) ×ˢ range (d+1)

theorem triangle (d : ℕ) (f : ℕ × ℕ → ℂ) :
    (∑ p ∈ squareSet d, if p.1 + p.2 ≤ d then f p else 0) =
      ∑ k ∈ range (d+1), ∑ p ∈ antidiagonal k, f p := by
  have h (p : ℕ × ℕ) :
      (if p.1 + p.2 ≤ d then f p else 0) =
      ∑ k ∈ range (d+1), if p.1+p.2 = k then f p else 0 := by
    simp [Nat.lt_succ_iff]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter]
  congr 1
  ext p
  simp only [squareSet,mem_filter,mem_product,mem_range,mem_antidiagonal]
  rw [mem_range] at hk
  omega

def crossTerm (z : ℂ) (p : ℕ × ℕ) :=
  ((radicalCoeff p.1 * radicalCoeff p.2 : ℝ) : ℂ) * z^(p.1+p.2)

theorem cross_sum (z : ℂ) (k : ℕ) :
    ∑ p ∈ antidiagonal k, crossTerm z p =
      ((convolve radicalCoeff radicalCoeff k:ℝ):ℂ) * z^k := by
  rw [convolve,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun p hp => by rw [crossTerm,mem_antidiagonal.mp hp]

theorem exact_cut (z : ℂ) (hd : 1 ≤ d) :
    (∑ p ∈ squareSet d, if p.1 + p.2 ≤ d then crossTerm z p else 0) = 1-z := by
  rw [triangle]
  simp only [cross_sum,radical_conv,Complex.ofReal_sub,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  simp [show d ≠ 0 by omega]

#print axioms ThermalWords.squareSet
#print axioms ThermalWords.triangle
#print axioms ThermalWords.crossTerm
#print axioms ThermalWords.cross_sum
#print axioms ThermalWords.exact_cut

end ThermalWords
end
