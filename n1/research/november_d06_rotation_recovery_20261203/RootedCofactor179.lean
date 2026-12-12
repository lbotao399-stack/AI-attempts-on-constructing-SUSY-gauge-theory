import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- R179 finite algebra only: neither spectral min-max, coarea, Haar,
   nor a gauge-integrated signed source theorem is formalized. -/
namespace D06RootedCofactor179

theorem repeated_pair_cancels (x P F Fprime J rest : ℚ) (hx : x≠0) :
    (P*J/x+rest)*(F/x)+P*((Fprime*x-F)/x^2)*J =
      rest*F/x+(P/x)*Fprime*J := by
  field_simp [hx]
  ring

theorem off_pair_quotient (x y F G : ℚ)
    (hx : x≠0) (hy : y≠0) (h : x-y≠0) :
    (F/x-G/y)/(x-y) = (y*F-x*G)/(x*y*(x-y)) := by
  field_simp [hx,hy,h]

theorem divided_difference_without_singular_x
    (x y F G : ℚ) (h : x-y≠0) :
    (y*F-x*G)/(x-y) = y*((F-G)/(x-y))-G := by
  field_simp [h]
  ring

theorem pair_floor_product (u a b c d : ℚ) (hu : 0≤u)
    (ha : u≤a) (hb : u≤b) (hc : 0≤c) (hcd : c≤d) :
    u^2*c ≤ a*b*d := by
  have hp : 0≤a*b := mul_nonneg (le_trans hu ha) (le_trans hu hb)
  calc
    _ = (u*u)*c := by ring
    _ ≤ (a*b)*c := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact mul_le_mul ha hb hu (le_trans hu ha)
    _ ≤ _ := mul_le_mul_of_nonneg_left hcd hp

theorem weighted_root_product (a b s : ℚ)
    (hx : a^2≤s) (hy : b^2≤s) : a*b≤s := by
  nlinarith [sq_nonneg (a-b)]

section Noncommutative
variable {R : Type*} [Ring R]

theorem skew_quadratic_split (A B s t : R) :
    (A+s)*(B+t)-(-B+t)*(-A+s) =
      (A*B-B*A)+(A*t+t*A)+(s*B+B*s)+(s*t-t*s) := by
  noncomm_ring

theorem mixed_adjoint_hop (K Ki Y : R) :
    (1+K)*Y*(1+Ki)-Y = K*Y+Y*Ki+K*Y*Ki := by
  noncomm_ring

theorem cube_linear_part_sign
    (A B C a b c L2 R2 L3 R3 : R)
    (h : A+B+C+L2+L3 = a+b+c+R2+R3) :
    (a+b+c)-(A+B+C) = (L2-R2)+(L3-R3) := by
  calc
    _ = (a+b+c+R2+R3)-(A+B+C)-R2-R3 := by noncomm_ring
    _ = _ := by rw [←h]; noncomm_ring
end Noncommutative

theorem cayley_unit_circle (t : ℚ) :
    (1-t^2)^2+(2*t)^2=(1+t^2)^2 := by ring

theorem upper_lower_bracket_difference (a b : ℚ) :
    -(2*(a/2)*(b/2)) - 2*(a/2)*(b/2) = -a*b := by ring

#print axioms repeated_pair_cancels
#print axioms off_pair_quotient
#print axioms divided_difference_without_singular_x
#print axioms pair_floor_product
#print axioms weighted_root_product
#print axioms skew_quadratic_split
#print axioms mixed_adjoint_hop
#print axioms cube_linear_part_sign
#print axioms cayley_unit_circle
#print axioms upper_lower_bracket_difference
end D06RootedCofactor179
