import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace ThermalTimeTube

theorem cyclic_gap_total (P x y z : ℝ) :
    (y-x)+(z-y)+(P+x-z)=P := by ring

theorem gap_guard (δ x y u v : ℝ) (h : δ ≤ y-x)
    (hu : |u| ≤ δ/4) (hv : |v| ≤ δ/4) :
    δ/2 ≤ (y+v)-(x+u) := by
  have hu' := (abs_le.mp hu).2
  have hv' := (abs_le.mp hv).1
  linarith

theorem wrap_guard (P δ x y u v : ℝ) (h : δ ≤ P+x-y)
    (hu : |u| ≤ δ/4) (hv : |v| ≤ δ/4) :
    δ/2 ≤ P+(x+u)-(y+v) := by
  have hu' := (abs_le.mp hu).1
  have hv' := (abs_le.mp hv).2
  linarith

theorem holder_exponents_three (P u v w : ℝ) (hP : P ≠ 0)
    (h : u+v+w=P) : u/P+v/P+w/P=1 := by
  rw [← add_div, ← add_div, h, div_self hP]

theorem normalized_log_product (q u v w : ℝ) (h : u+v+w=1) :
    Real.exp (q*u) * Real.exp (q*v) * Real.exp (q*w) = Real.exp q := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  calc
    q*u+q*v+q*w = q*(u+v+w) := by ring
    _ = q := by rw [h, mul_one]

theorem tail_exponent (l δ P g : ℝ) (hl : l ≤ 0) (hP : 0<P)
    (hg : δ ≤ g) :
    Real.exp (l*(g/P)) ≤ Real.exp (l*(δ/P)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hg hP.le) hl

theorem rounding_guard (δ a x y u v : ℝ) (h : δ ≤ y-x)
    (ha : a ≤ δ/2) (hu : |u| ≤ a/2) (hv : |v| ≤ a/2) :
    δ/2 ≤ (y+v)-(x+u) := by
  have hu' := (abs_le.mp hu).2
  have hv' := (abs_le.mp hv).1
  linarith

theorem ap_cross_cancel (p q : ℕ) (hp : p≤1) (hq : q≤1)
    (he : (p+q)%2=0) : (p+p*q)%2=0 := by
  interval_cases p <;> interval_cases q <;> omega

#print axioms cyclic_gap_total
#print axioms gap_guard
#print axioms wrap_guard
#print axioms holder_exponents_three
#print axioms normalized_log_product
#print axioms tail_exponent
#print axioms rounding_guard
#print axioms ap_cross_cancel
end ThermalTimeTube
