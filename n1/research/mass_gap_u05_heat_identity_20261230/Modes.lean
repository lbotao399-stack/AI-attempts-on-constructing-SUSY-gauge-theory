import ThermalWords.RootPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Dist

/-! Chebyshev modes on a real contraction. A product of two circle powers contributes just their difference frequency. -/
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

def mode (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k+2 => 2*x*mode x (k+1) - mode x k

theorem inverse_phase (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj',h,Complex.ofReal_one,one_pow]

theorem phase_recurrence (h : ‖z‖ = 1) (k : ℕ) :
    z^(k+2) = ((2*z.re:ℝ):ℂ)*z^(k+1) - z^k := by
  rw [← Complex.add_conj]
  linear_combination -z^k * (inverse_phase h)

theorem circle_power (h : ‖z‖ = 1) : ∀ k : ℕ, (z^k).re = mode z.re k
  | 0 => by simp [mode]
  | 1 => by simp [mode]
  | k+2 => by
    rw [phase_recurrence h,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.ofReal_re,circle_power h (k+1),circle_power h k,mode]

theorem collapse_left (h : ‖z‖ = 1) (e : j ≤ i) :
    z^i * conj (z^j) = z^(i-j) := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel e,pow_add]
  rw [mul_assoc,map_pow,← mul_pow,inverse_phase h,one_pow,mul_one]

theorem mixed_phase (h : ‖z‖ = 1) (i j : ℕ) :
    (z^i * conj (z^j)).re = mode z.re (Nat.dist i j) := by
  rcases le_total j i with h1|h1
  · rw [collapse_left h h1,circle_power h,Nat.dist_comm,Nat.dist_eq_sub_of_le h1]
  · rw [← Complex.conj_re (z^i * _),map_mul,starRingEnd_self_apply,mul_comm,
      collapse_left h h1,circle_power h,Nat.dist_eq_sub_of_le h1]

#print axioms ThermalWords.mode
#print axioms ThermalWords.inverse_phase
#print axioms ThermalWords.phase_recurrence
#print axioms ThermalWords.circle_power
#print axioms ThermalWords.collapse_left
#print axioms ThermalWords.mixed_phase

end ThermalWords
end
