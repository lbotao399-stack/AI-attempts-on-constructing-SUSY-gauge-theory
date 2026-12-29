import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! Integer weights in half units. The homogeneous price has exponent w−4. -/

def doubled (degree : ℤ) (p : ℕ) := 8 + degree - 2*p

theorem total_power (e f : ℤ) (p q : ℕ) :
    (doubled e p - 8) + (doubled f q - 8) = doubled (e+f) (p+q)-8 := by
  unfold doubled
  omega

theorem exact_face (p : ℕ) (hp : 1 ≤ p) : 7 ≤ doubled 1 p ↔ p = 1 := by
  unfold doubled
  omega

theorem no_derivative_face (p k : ℕ) (hp : 1 ≤ p) (hk : 7+2*(k : ℤ) ≤ doubled 1 p) :
    p=1 ∧ k=0 := by
  unfold doubled at hk
  omega

theorem no_soft_face (p : ℕ) (hp : 1 ≤ p) : doubled (-1) p < 7 := by
  unfold doubled
  omega

theorem tail_negative (e : ℤ) (p D : ℕ) (hd : e + 12 ≤ 2*(D : ℤ)) (h : D ≤ p) :
    doubled e p ≤ -4 := by
  unfold doubled
  omega

theorem truncate_union (D p q : ℕ) (h : D ≤ p+q) : D ≤ min D p + min D q := by omega

theorem truncate_exact (D p q : ℕ) (h : D ≤ p+q) :
    ∃ i j : ℕ, i ≤ p ∧ j ≤ q ∧ i+j=D := by
  exact ⟨min D p, D-min D p, by omega, by omega, by omega⟩

theorem scalar_order (w : ℤ) (e : ℕ) (hw : w=2*(e : ℤ)) :
    w - 2*((e : ℤ)+1) = -2 := by omega

theorem derivative_loss (k : ℕ) : (k : ℝ) ≤ 2^k := by
  have h : k < 2^k := Nat.lt_two_pow_self
  exact_mod_cast h.le

theorem one_contracting_step (T e P q : ℝ) (hT : 0 ≤ T)
    (h : T ≤ 2*P) (hq : q ≤ 1/2) (step : e ≤ q*T+P) : e ≤ 2*P := by
  nlinarith

theorem derivative_inside {ρ : ℝ} (h : 0 ≤ ρ) (k : ℕ) :
    k*ρ^k ≤ (2*ρ)^k := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (derivative_loss k) (pow_nonneg h _)

#print axioms Overlap.CommonSea.doubled
#print axioms Overlap.CommonSea.total_power
#print axioms Overlap.CommonSea.exact_face
#print axioms Overlap.CommonSea.no_derivative_face
#print axioms Overlap.CommonSea.no_soft_face
#print axioms Overlap.CommonSea.tail_negative
#print axioms Overlap.CommonSea.truncate_union
#print axioms Overlap.CommonSea.truncate_exact
#print axioms Overlap.CommonSea.scalar_order
#print axioms Overlap.CommonSea.derivative_loss
#print axioms Overlap.CommonSea.one_contracting_step
#print axioms Overlap.CommonSea.derivative_inside

end Overlap.CommonSea
