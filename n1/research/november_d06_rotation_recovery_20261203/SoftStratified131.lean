import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace D06SoftStratified131

theorem product_minorization (b j x y u v : ℝ)
    (hu : 0 ≤ u)
    (hx : b^2*x ≤ u) (hy : b^2*y ≤ v) (hj : b^2*u*v ≤ j)
    (hyy : 0 ≤ y) : b^6*x*y ≤ j := by
  have h1 : b^2*x*(b^2*y) ≤ u*v :=
    mul_le_mul hx hy (mul_nonneg (sq_nonneg b) hyy) hu
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
  calc
    b^6*x*y = b^2*(b^2*x*(b^2*y)) := by ring
    _ ≤ b^2*(u*v) := h2
    _ = b^2*u*v := by ring
    _ ≤ j := hj

theorem strict_loss (e l : ℝ) (he : 0 < e) (hl : 0 < l) (hl1 : l ≤ 1) :
    e - (1-l)^2*e = (2*l-l^2)*e ∧ 0 < (2*l-l^2)*e := by
  constructor
  · ring
  · have h : 0 < 2-l := by linarith
    have h' := mul_pos (mul_pos hl h) he
    convert h' using 1; ring

theorem stratified_risk (e loss err risk : ℝ)
    (h : risk = loss+err) : risk/e = loss/e + err/e := by rw [h, add_div]

theorem phase_constant (M t : ℝ) :
    (1+M*t/2)^2 ≤ 2*(1+M^2*t^2) := by
  nlinarith [sq_nonneg (1-M*t/2), sq_nonneg (M*t)]

theorem residual_lipschitz {E : Type*} [NormedAddCommGroup E]
    (r s d : E) (h : r-s=d) : |‖r‖-‖s‖| ≤ ‖d‖ := by
  simpa [h] using abs_norm_sub_norm_le r s

theorem local_margin : (4:ℚ)*(109845/64000)-3=61845/16000 ∧
    (61845/16000:ℚ)-3=13845/16000 ∧ (0:ℚ)<13845/16000 := by norm_num

end D06SoftStratified131
