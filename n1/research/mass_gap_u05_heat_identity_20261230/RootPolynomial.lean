import ThermalWords.RootTail

/-! Approximate the square root on an entire complex disk using finite sums, including degree zero. There is no branch choice. -/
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

def partialRoot (d : ℕ) (z : ℂ) :=
  ∑ k ∈ range (d+1), (radicalCoeff k:ℂ) * z^k

theorem square_partial (z : ℂ) (d : ℕ) :
    partialRoot d z ^ 2 = ∑ p ∈ squareSet d, crossTerm z p := by
  rw [sq,partialRoot,squareSet,sum_product,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [crossTerm,Complex.ofReal_mul,pow_add]
  ring

theorem disk_error (hz : ‖z‖ = q) (hq : q ≤ 1) (d : ℕ) :
    ‖partialRoot d z ^ 2 - (1-z)‖ ≤ q^(d+1) := by
  by_cases hd : d = 0
  · subst d
    have e : partialRoot 0 z = 1 := by simp [partialRoot,radicalCoeff,diffSeq,delay,signCoeff]
    simp [e,hz]
  have hn : 0 ≤ q := hz ▸ norm_nonneg _
  rw [square_partial,← exact_cut z (show 1 ≤ d by omega),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (pair_tail hz hq)).trans ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (pow_nonneg hn _) (mass_square d)

theorem modulus_error (hz : ‖z‖ = q) (hq : q ≤ 1) (d : ℕ) :
    |‖partialRoot d z‖ ^ 2 - ‖1-z‖| ≤ q^(d+1) := by
  rw [← norm_pow]
  exact (abs_norm_sub_norm_le _ _).trans (disk_error hz hq d)

#print axioms ThermalWords.partialRoot
#print axioms ThermalWords.square_partial
#print axioms ThermalWords.disk_error
#print axioms ThermalWords.modulus_error

end ThermalWords
end
