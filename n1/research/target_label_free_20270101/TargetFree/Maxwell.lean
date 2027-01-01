import TargetFree.Green
import TargetFree.Wick
import TargetFree.Spin

/-! Curl in both slots of the diagonal gauge potential covariance. -/

namespace TargetFree
open Matrix
noncomputable section

def curl (c : ℝ) (x : Axis → ℝ) : Matrix Plane Plane ℂ :=
  let D : Matrix Axis Axis ℂ := 1
  Matrix.of fun u v =>
    (mixed c x u.val.1 v.val.1 : ℂ) * D u.val.2 v.val.2
    - (mixed c x u.val.1 v.val.2 : ℂ) * D u.val.2 v.val.1
    - (mixed c x u.val.2 v.val.1 : ℂ) * D u.val.1 v.val.2
    + (mixed c x u.val.2 v.val.2 : ℂ) * D u.val.1 v.val.1

theorem complex_mixed {x : Axis → ℝ} (hx : x ≠ 0) (c : ℝ) (i j : Axis) :
    (mixed c x i j : ℂ) = 2 * c / (sqr x : ℂ)^2 *
      ((1 : Matrix Axis Axis ℂ) i j - 4 * proj x i j) := by
  rw [mixed_eq hx,one_apply]
  simp only [proj,of_apply]
  split <;> push_cast <;> rfl

theorem curl_eq {x : Axis → ℝ} (hx : x ≠ 0) (c : ℝ) :
    curl c x = (4 * (c : ℂ) / (sqr x : ℂ)^2) • compound (reflect x) := by
  ext i j
  simp only [curl,of_apply,complex_mixed hx,Matrix.smul_apply,smul_eq_mul,compound,reflect,
    Matrix.sub_apply,proj]
  ring

theorem curl_unit {x : Axis → ℝ} (hx : x ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (curl c x) := by
  rw [curl_eq hx]
  apply scale_unit _ (compound_unit (reflect_unit hx))
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hc))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sqr_pos hx).ne'))

/-- The scalar in the potential has the factor four in formula (4).
The spin normalization is free, subject only to being nonzero at the given point. -/
def point (x : Axis → ℝ) (s : ℂ) : Matrix Labels Labels ℂ :=
  wick (curl (4 / (4 * Real.pi ^ 2)) x) (spin x s)

theorem point_unit {x : Axis → ℝ} {s : ℂ} (hx : x ≠ 0) (hs : s ≠ 0) :
    IsUnit (point x s) :=
  wick_unit (curl_unit hx (by positivity)) (spin_unit hx hs)

end
end TargetFree

#print axioms TargetFree.curl
#print axioms TargetFree.complex_mixed
#print axioms TargetFree.curl_eq
#print axioms TargetFree.curl_unit
#print axioms TargetFree.point
#print axioms TargetFree.point_unit
