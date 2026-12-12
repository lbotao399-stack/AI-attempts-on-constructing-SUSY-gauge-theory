import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- Only finite scalar calculus/normalization identities; no analytic Wilson dynamics. -/
namespace D06RetainedFermionHessian165

theorem normalized_covariance (du dz z ey m : ℚ)
    (hdu : du = z * ey) (hdz : dz = z * m) (hz : z ≠ 0) :
    du / z - (z * m) * dz / z^2 = ey - m^2 := by
  subst du
  subst dz
  field_simp [hz]

theorem covariance_expansion (x y z mx my : ℚ) :
    x + 2*z + y - (mx + my)^2
        = (x - mx^2) + 2*(z - mx*my) + (y - my^2) := by
  ring

theorem centered_radial_defect (one c1 c0 : ℚ) :
    c1 - c0 = (one - c0) - (one - c1) := by ring

theorem difference_contact (g1 g0 f cov1 cov0 : ℚ) :
    (g1 + f + cov1) - (g0 + cov0)
       = f + (g1 - g0) + cov1 - cov0 := by ring

theorem radial_product_scaling (beta a b : ℚ) (h : beta ≠ 0) :
    beta * a * (b / beta) = a*b := by
  field_simp [h]

theorem mixed_contact_sign (qscore q score direct : ℚ) :
    direct + qscore - q*score = direct + (qscore - q*score) := by ring

#print axioms normalized_covariance
#print axioms covariance_expansion
#print axioms centered_radial_defect
#print axioms difference_contact
#print axioms radial_product_scaling
#print axioms mixed_contact_sign
end D06RetainedFermionHessian165
