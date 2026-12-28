import XuGap.EvenBoost
import Mathlib.Tactic.NoncommRing

/-!
# Both orders of the inner variations

The fields in the mixed identity are bounded operators on the whole
energy band. An inner variation in scaled energy units carries √r.
-/
noncomputable section
open Real Set
namespace XuGap
namespace SpatialInsertion

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "OpH" => H →L[ℂ] H
variable {A B X Y Q V P : H →L[ℂ] H} {e ρ u r C F : ℝ}

theorem mixed (hm : Q * V + V * Q = (2:ℂ) • P)
    (h : X = Q * A - A * Q ∧ Y = V * A - A * V) :
    Q*Y + Y*Q + (V*X + X*V) = (2:ℂ) • (P*A-A*P) := by
  rw [h.1,h.2,smul_sub,← smul_mul_assoc,← mul_smul_comm,← hm]
  noncomm_ring

theorem outer (hq : ‖Q‖ ≤ 2*√e) (Y : OpH) :
    ‖Q*Y + Y*Q‖ ≤ 4*√e*‖Y‖ := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hq (norm_nonneg Y)]

theorem two_orders (he : 0 < e) (hρ : 0 < ρ) (hq : ‖Q‖ ≤ 2*√e) (hv : ‖V‖ ≤ 2*√e)
    (hm : Q * V + V * Q = (2:ℂ) • P)
    (h : X = Q * A - A * Q ∧ Y = V * A - A * V)
    (deriv : P * A - A * P = (↑(e*ρ) : ℂ) • B) :
    e*ρ*‖B‖ ≤ 2*√e*(‖X‖+‖Y‖) := by
  have t := (norm_add_le _ _).trans (add_le_add (outer hq Y) (outer hv X))
  rw [mixed hm h,deriv,norm_smul (2:ℂ) ((↑(e*ρ):ℂ) • B),norm_smul (↑(e*ρ):ℂ) B,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (mul_pos he hρ).le] at t
  linarith

theorem scale_orders (hr : 0 < r) (hu : r*e = u)
    (h : e*ρ*‖B‖ ≤ 2*√e*(‖X‖+‖Y‖)) :
    u*ρ*‖B‖ ≤ 2*√u*(‖√r • X‖ + ‖√r • Y‖) := by
  rw [← hu,Real.sqrt_mul hr.le,norm_smul (√r) X,norm_smul (√r) Y,Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  calc
    _ = r * (e*ρ*‖B‖) := by ring
    _ ≤ r * (2*√e*(‖X‖+‖Y‖)) := mul_le_mul_of_nonneg_left h hr.le
    _ = _ := by
      have h' := Real.sq_sqrt hr.le
      linear_combination (-2*√e*(‖X‖+‖Y‖)) * h'

theorem even (hu : 0 < u) (hρ : 0 < ρ)
    (h : u*ρ*‖B‖ ≤ 2*√u*(‖√r • X‖ + ‖√r • Y‖))
    (hx : ‖√r • X‖ ≤ C * (u^3 * √u) * (ρ * √ρ))
    (hy : ‖√r • Y‖ ≤ F * (u^3 * √u) * (ρ * √ρ)) :
    ‖B‖ ≤ 2*(C+F) * u^3 * √ρ := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hρ)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)).trans_eq ?_)
  linear_combination (2*(C+F)*u^3*ρ*√ρ) * (Real.sq_sqrt hu.le)

#print axioms XuGap.SpatialInsertion.mixed
#print axioms XuGap.SpatialInsertion.outer
#print axioms XuGap.SpatialInsertion.two_orders
#print axioms XuGap.SpatialInsertion.scale_orders
#print axioms XuGap.SpatialInsertion.even
end SpatialInsertion
end XuGap
