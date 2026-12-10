import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite algebra supporting the two-cut one-fixed-leg proof; no
unformalized thermal/DtN estimates are introduced as axioms. -/
namespace D06R118Outer

theorem central_cut_factor {R : Type*} [Monoid R]
    (k ki C a b : R) (inv : k * ki = 1) (inv' : ki * k = 1) :
    (k*C*k) * ((ki*a*k)*(k*b*ki)) * (k*C*k) =
      k*C*a*(k*k)*b*C*k  := by
  calc
    _ = k*C*(k*ki)*a*(k*k)*b*(ki*k)*C*k := by simp only [mul_assoc]
    _ = _ := by rw [inv, inv']; simp

theorem earlier_fixed_full_shift {R : Type*} [Monoid R]
    (k ki a b : R) (inv : k*ki = 1) :
    k * (((ki*ki)*a*(k*k))*b) * ki = (ki*a*k)*(k*b*ki) := by
  calc
    _ = ((k*ki)*ki)*a*(k*k)*b*ki := by simp only [mul_assoc]
    _ = (ki*a*k)*(k*b*ki) := by rw [inv, one_mul]; simp only [mul_assoc]

theorem site_intertwiner {R : Type*} [Monoid R] (k ki J Ji E : R)
    (hj : J*Ji=1) (hk : ki*k=1) :
    (k*J)*(Ji*E*J)=(k*E*ki)*(k*J) := by
  calc
    _ = k*(J*Ji)*E*J := by simp only [mul_assoc]
    _ = k*E*(ki*k)*J := by rw [hj,hk]; simp
    _ = _ := by simp only [mul_assoc]

theorem modulus_pair (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

theorem midpoint_pair_envelope (q v x y : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (hv : 0 ≤ v) (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    v*(1-q)*(x+y) ≤ v*(1-q)*(x+y/q) := by
  have hz : 0 ≤ v*(1-q) := mul_nonneg hv (sub_nonneg.mpr hq')
  have h : y ≤ y/q := (le_div_iff₀ hq).mpr (by nlinarith [mul_nonneg hy (sub_nonneg.mpr hq')])
  exact mul_le_mul_of_nonneg_left (add_le_add_right h x) hz

theorem joint_odd_contact {R : Type*} [Ring R] (u v u' v' g : R)
    (h : v*u'+u'*v=g) :
    (u+v)*(u'+v') - g = u*u'+u*v'-u'*v+v*v' := by
  have t : v*u'=g-u'*v := eq_sub_of_add_eq h
  calc
    _ = u*u'+u*v'+v*u'+v*v'-g := by noncomm_ring
    _ = _ := by rw [t]; noncomm_ring

theorem separated_even_words {R : Type*} [Ring R] (a b d e : R)
    (h : b*d= -(d*b)) : (a*b)*(d*e) = -(a*d*b*e) := by
  calc
    _ = a*(b*d)*e := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem two_bridge_defect {R : Type*} [Ring R] (U C a b V g : R)
    (h : U = b*C*a-C*g) : b*C*a*V-U*V = C*g*V := by
  rw [h]; noncomm_ring

theorem near_residual_square (N w c : ℝ) (h : N ^ (3:ℕ)*w^3 ≥ c)
    (Npos : 0 < N) : c / N^3 ≤ w^3 := by
  apply (div_le_iff₀ (pow_pos Npos 3)).mpr
  simpa only [mul_comm] using h

#print axioms central_cut_factor
#print axioms earlier_fixed_full_shift
#print axioms site_intertwiner
#print axioms modulus_pair
#print axioms midpoint_pair_envelope
#print axioms joint_odd_contact
#print axioms separated_even_words
#print axioms two_bridge_defect
#print axioms near_residual_square
end D06R118Outer
