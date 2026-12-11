import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite algebra in the pressure moment compression. No analytic measure theorem. -/
namespace D06PressureMoments151

theorem covariance_decomposition (c p t : ℚ) (h : c=p+t) : c-p=t := by linarith

theorem split_innovation (x y p q : ℚ) :
    x*y = p*q + p*(y-q)+(x-p)*q+(x-p)*(y-q) := by ring

theorem projection_cross (e q t : ℚ) :
    e*t*e-q*t*q = (e-q)*t*e + q*t*(e-q) := by ring

theorem bilinear_cross_budget (v w M e q r : ℚ)
    (hv : |v| ≤ M*r*e) (hw : |w| ≤ M*q*r)
    (hm : 0≤M) (hr : 0≤r) (he : e≤1) (hq : q≤1) :
    |v+w| ≤ 2*M*r := by
  calc
    |v+w| ≤ |v|+|w| := abs_add_le _ _
    _ ≤ M*r*e + M*q*r := add_le_add hv hw
    _ ≤ 2*M*r := by nlinarith [mul_nonneg hm hr,
                                mul_nonneg (mul_nonneg hm hr) (sub_nonneg.mpr he),
                                mul_nonneg (mul_nonneg hm hr) (sub_nonneg.mpr hq)]

theorem moment_reassembly (w1 w2 z1 z2 k11 k12 k21 k22 : ℚ) :
    w1*z1*(k11*w1*z1+k12*w2*z2)+w2*z2*(k21*w1*z1+k22*w2*z2) =
    w1*z1*k11*w1*z1+w1*z1*k12*w2*z2+
    w2*z2*k21*w1*z1+w2*z2*k22*w2*z2 := by ring

theorem innovation_a_power : (2:ℚ)-4/2=0 := by norm_num

theorem innovation_beta_power (eta : ℚ) :
    4*(-1/12-eta)+1/3 = -4*eta := by ring

theorem macro_physical_power : (-2:ℚ)+(1/4)*12=1 := by norm_num

theorem scale_separation : (3/4:ℚ)-1/2 = 1/4 := by norm_num

#print axioms covariance_decomposition
#print axioms split_innovation
#print axioms projection_cross
#print axioms bilinear_cross_budget
#print axioms moment_reassembly
#print axioms innovation_a_power
#print axioms innovation_beta_power
#print axioms macro_physical_power
#print axioms scale_separation
end D06PressureMoments151
