import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace NovemberMajoranaRescaleSupplier

theorem coefficient_radius {ι : Type*} (s : Finset ι) (a p : ι → ℝ)
    (d : ι → ℕ) (w h : ℝ) :
    ∑ i ∈ s, a i * w^(d i) * h^(d i) * p i =
    ∑ i ∈ s, a i * (w*h)^(d i) * p i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow]
  ring

theorem inverse_degree (w : ℝ) (hw : w ≠ 0) (d : ℕ) :
    w^d * (w⁻¹)^d = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]

theorem top_product (w : ℝ) (hw : w ≠ 0) (d e : ℕ) :
    w^e = w^(d+e) * (w⁻¹)^d := by
  rw [pow_add, mul_comm (w^d) (w^e), mul_assoc, inverse_degree w hw d, mul_one]

theorem normalized_cancel (w a z : ℝ) (hw : w ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    (w^n*a)/(w^n*z) = a/z := by
  field_simp [pow_ne_zero n hw]

theorem bounded_degree (w : ℝ) (hw : 0 ≤ w) (d n : ℕ) (hd : d ≤ n) :
    w^d ≤ (max 1 w)^n := by
  calc
    w^d ≤ (max 1 w)^d := pow_le_pow_left₀ hw (le_max_right _ _) _
    _ ≤ (max 1 w)^n := pow_le_pow_right₀ (le_max_left _ _) hd

theorem support_cover (w : ℝ) (hw : 0 ≤ w) (d y v c : ℕ)
    (hd : d ≤ 12*y) (hy : y ≤ v*c) :
    w^d ≤ (max 1 w)^(12*v*c) := by
  apply bounded_degree w hw
  calc
    d ≤ 12*y := hd
    _ ≤ 12*(v*c) := Nat.mul_le_mul_left 12 hy
    _ = 12*v*c := by rw [Nat.mul_assoc]

theorem exp_reserve (v δ cost : ℝ) (c : ℕ) (h : cost ≤ δ) :
    Real.exp (v*c) * Real.exp (cost*c) ≤ Real.exp ((v+δ)*c) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc : 0 ≤ (c : ℝ) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right h hc]

#print axioms coefficient_radius
#print axioms inverse_degree
#print axioms top_product
#print axioms normalized_cancel
#print axioms bounded_degree
#print axioms support_cover
#print axioms exp_reserve
end NovemberMajoranaRescaleSupplier
