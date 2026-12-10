import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace D06R121Blocks

theorem rate_physical : (199/200:ℚ)*(19/20)*(43/100)-2/81 > 3/8 := by norm_num

theorem endpoint_strict :
    (199/200:ℚ)*(19/20)*(43/100)-2/81 >
      (2*(101/100)^3+1/500)*(43/100)^2 := by norm_num

theorem gaussian_strict :
    (199/200:ℚ)^2/(4*(11/10)/27) > (2*(101/100)^3+1/500) := by norm_num

theorem switch_interval :
    0 < (2*(11/10:ℚ)/27*(19/20))/(199/200) ∧
    (2*(11/10:ℚ)/27*(19/20))/(199/200) < 43/100 := by norm_num

theorem switch_strict :
    let r := (2*(11/10:ℚ)/27*(19/20))/(199/200)
    (199/200)*(19/20)*r-2/81 >
        (2*(101/100)^3+1/500)*r^2 := by norm_num

theorem concave_rate (a b q c x y t : ℝ)
    (h0 : 0≤t) (h1 : t≤1) (hc : 0≤c) :
    (1-t)*(a*q*x-b-c*x^2)+t*(a*q*y-b-c*y^2) ≤
      a*q*((1-t)*x+t*y)-b-c*((1-t)*x+t*y)^2 := by
  have h : 0≤c*t*(1-t)*(x-y)^2 := by positivity
  nlinarith

theorem face_square_bound (a b c d R : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hR : a+b+c+d≤R) :
    (a+b+c+d)^2≤R*(a+b+c+d) := by
  rw [pow_two]
  apply mul_le_mul_of_nonneg_right hR
  exact add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd

theorem polar_young (x y : ℝ) :
    (x+y)^2 ≤ (101/100)*x^2+101*y^2 := by
  nlinarith [sq_nonneg (x-100*y)]

theorem coefficient_exact : (1/2:ℚ)*4*(101/100)^2*(101/100)=2*(101/100)^3 := by norm_num

theorem fourth_face_weight : (4:ℚ)*(1/2)*(101/100)^3 = 2*(101/100)^3 := by norm_num

theorem connected_local_cap :
    (2:ℚ)/60 ≤ 1/27 ∧ (3:ℚ)/60 > 1/27 := by norm_num

theorem pairing_noncomm {A : Type*} [Ring A] (t₁ t₂ a : A) :
    (a-t₂*a)-(t₁*a-t₂*t₁*a)=a-t₁*a-t₂*a+t₂*t₁*a := by
  noncomm_ring

#print axioms rate_physical
#print axioms endpoint_strict
#print axioms gaussian_strict
#print axioms switch_interval
#print axioms switch_strict
#print axioms concave_rate
#print axioms face_square_bound
#print axioms polar_young
#print axioms coefficient_exact
#print axioms fourth_face_weight
#print axioms connected_local_cap
#print axioms pairing_noncomm
end D06R121Blocks
