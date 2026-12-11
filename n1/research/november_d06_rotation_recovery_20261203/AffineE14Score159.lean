import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace D06AffineE14

theorem combined_score_sign (Yg haar Yf comm : ℚ) (hcomm : comm = 0) :
    -(Yg - haar) + (Yf + comm) = haar + (-Yg + Yf) := by
  rw [hcomm]
  ring

theorem cyclic_finite_ibp (k u v : ℚ) (h : u + v = 0) :
    k*u = -(k*v) := by
  calc
    k*u = k*(-v) := by rw [show u = -v by linarith]
    _ = -(k*v) := by ring

theorem volume_free_neighbor {E : Type*} [Fintype E] (σ : E ≃ E) (w : E → ℚ) :
    2 * (∑ e, w e * w (σ e)) ≤ 2 * (∑ e, w e ^ 2) := by
  classical
  have per : ∀ e ∈ (Finset.univ : Finset E),
      2*(w e * w (σ e)) ≤ w e^2 + w (σ e)^2 := by
    intro e _
    nlinarith [sq_nonneg (w e-w (σ e))]
  have hs := Finset.sum_le_sum per
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun e => w e ^ 2)] at hs
  linarith

theorem affine_geodesic_leibniz
    (F₁ F₂ F₃ h₁ h₂ k k₁ k₂ : ℚ) :
    (F₃*k)*h₁*h₁ + F₂*(k₁*h₁+h₁*k₁) + (F₂*k)*h₂ + F₁*k₂
      = F₃*k*h₁^2 + 2*F₂*k₁*h₁ + F₂*k*h₂ + F₁*k₂ := by ring

theorem fixed_direction_fourier_degree (tau : ℚ) (h : tau < 7/5) :
    2/5 < (11/10 - tau/2) := by linarith

theorem whole_sine_normalization :
    (3:ℚ)*2 = 6 ∧ (6:ℚ) - 1/2 > 0 := by norm_num

#print axioms combined_score_sign
#print axioms cyclic_finite_ibp
#print axioms volume_free_neighbor
#print axioms affine_geodesic_leibniz
#print axioms fixed_direction_fourier_degree
#print axioms whole_sine_normalization
end D06AffineE14
