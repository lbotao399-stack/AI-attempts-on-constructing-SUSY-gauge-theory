import ExactContacts.InverseBlock
import ExactContacts.SmallWitness

/-!
# Absorbing the polynomial cost of the moving frame in a fixed exponential penalty
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {H α : ℝ}

theorem row_scale (d : ℕ) (B : ℝ) : rowPrice d B = rowPrice d 1 * B^(2*d) := by
  unfold rowPrice price
  rw [mul_pow,mul_one (3*(1:ℕ):ℝ)]
  ring

theorem power_penalty (k : ℕ) (p : 0 < α) (h : 0 ≤ H) :
    (H+1)^k * Real.exp (-(α*H)) ≤ (k.factorial:ℝ) * Real.exp α / α^k := by
  have a := (div_le_iff₀' (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp (α*(H+1)) (by positivity) k)
  rw [mul_pow] at a
  rw [le_div_iff₀' (by positivity),←mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans_eq (by
    rw [mul_assoc,←Real.exp_add,show α*(H+1)+ -(α*H) = α by ring])

theorem row_penalty (d K m : ℕ) (p : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℝ, 0 ≤ H →
      Real.exp (-(α*H)) * (rowPrice d (2+(8*m:ℕ)*(2*(H+1))+4) ^ 4)^K ≤ C := by
  let D : ℝ := 6+(8*m:ℕ)*2
  let k := 2*d*4*K
  let B := (rowPrice d 1 ^ 4)^K * D^k
  refine ⟨max 1 (B * ((k.factorial:ℝ) * Real.exp α / α^k)),le_max_left _ _,?_⟩
  intro H h
  have w := zero_le_one.trans (row_one d le_rfl)
  have a : 2+(8*m:ℕ)*(2*(H+1))+4 ≤ D*(H+1) := by unfold D; linarith
  apply le_trans _ (le_max_right _ _)
  rw [row_scale,mul_pow,mul_pow,←pow_mul _ (2*d) 4,←pow_mul _ (2*d*4) K]
  apply le_trans _ (mul_le_mul_of_nonneg_left (power_penalty k p h) (show 0 ≤ B by unfold B D;positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) a k) (by positivity : 0 ≤ (rowPrice d 1^4)^K))
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow D]
  unfold B
  ring

end ExactContacts.Fluctuation
