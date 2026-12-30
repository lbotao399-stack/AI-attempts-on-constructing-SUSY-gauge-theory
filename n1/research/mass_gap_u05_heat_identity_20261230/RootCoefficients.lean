import XuGap.ActualU1SignScalarU01

/-! First differences of the route's binomial coefficients. Their finite convolution is the coefficient list of 1 − z. -/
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

def delay (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => a k

def diffSeq (a : ℕ → ℝ) (k : ℕ) := a k - delay a k

def convolve (a b : ℕ → ℝ) (k : ℕ) :=
  ∑ p ∈ antidiagonal k, a p.1 * b p.2

theorem left_diff (a b : ℕ → ℝ) : convolve (diffSeq a) b = diffSeq (convolve a b) := by
  funext k
  simp only [convolve,diffSeq,sub_mul,sum_sub_distrib]
  cases k with
  | zero => simp [delay]
  | succ k =>
    congr 1
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [delay,convolve]

theorem right_diff (a b : ℕ → ℝ) : convolve a (diffSeq b) = diffSeq (convolve a b) := by
  funext k
  simp only [convolve,diffSeq,mul_sub,sum_sub_distrib]
  cases k with
  | zero => simp [delay]
  | succ k =>
    congr 1
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp [delay,convolve]

def radicalCoeff := diffSeq signCoeff

theorem radical_conv (k : ℕ) : convolve radicalCoeff radicalCoeff k =
    (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) := by
  have h : convolve signCoeff signCoeff = fun _ => 1 := funext c_conv
  rw [radicalCoeff,left_diff,right_diff,h]
  rcases k with _|(_|k) <;> simp [diffSeq,delay]

#print axioms ThermalWords.delay
#print axioms ThermalWords.diffSeq
#print axioms ThermalWords.convolve
#print axioms ThermalWords.left_diff
#print axioms ThermalWords.right_diff
#print axioms ThermalWords.radicalCoeff
#print axioms ThermalWords.radical_conv

end ThermalWords
end
