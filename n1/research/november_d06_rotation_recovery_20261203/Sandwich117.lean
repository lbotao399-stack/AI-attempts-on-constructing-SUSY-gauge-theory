import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite algebra supporting R117 nonbacktracking/rational source theorem.
No axiom for the continuous Bessel comparison, transport operator, or analytic estimate. -/
namespace D06R117Sandwich

theorem first_nb_coeff {R : Type*} [Ring R] (S : R) :
 (S*S-6)-S*S+5 = -1 := by noncomm_ring; norm_num

theorem higher_nb_coeff {R : Type*} [Ring R] (S N Nprev : R) :
 (S*N-5*Nprev)-S*N+5*Nprev = 0 := by noncomm_ring

theorem resolvent_parameter : (1:ℝ)/8 < (7/50)/(1+5*(7/50)^2) := by norm_num

theorem shift_exponent (j d : ℝ) :
 2*d*(2*j+2)+(2*d)*(2*d-1)/2 = 4*j*d+2*d^2+3*d := by ring

theorem riccati_slope (l n beta : ℝ)
 (h : 1 - 2*(n+1)*l/beta - l^2=0) :
 1-(2*n+1)*l/beta-l^2=l/beta := by
 calc
   1-(2*n+1)*l/beta-l^2 = (1-2*(n+1)*l/beta-l^2)+l/beta := by ring
   _ = l/beta := by rw [h, zero_add]

theorem riccati_initial_coeff (n : ℝ) (hn : 0≤n) :
 8*(n+1)^2*(n+1)<8*(n+1)^2*(n+2) := by
 have hp : 0 < 8*(n+1)^2 := by positivity
 exact mul_lt_mul_of_pos_left (by linarith) hp

theorem small_char_budget (eps y : ℝ) :
 eps*y-y^2/150 ≤ 38*eps^2 := by
 nlinarith [sq_nonneg (y-75*eps), sq_nonneg eps]

theorem large_char_budget :
 (1:ℝ)+(1/2)*(52/100)*(2/(95/100))^2 < 22/10 := by norm_num

theorem cosh_tail_budget :
 (1:ℝ)/2 + (9/25)/(24*(1-(9/25)/30)) < 52/100 := by norm_num

theorem weighted_return :
 (13:ℝ)*(18/25)^4/(25*(1-18/25)) < 1 := by norm_num

theorem visit_max_budget : (22:ℝ)/10*(111/100)<5/2 := by norm_num

theorem max_offset : (11:ℝ)/10/4 < 28/100 := by norm_num

theorem hazard_tail_margin : (2:ℝ)*(11/10)*(6/17)>3/4 := by norm_num

theorem inverse_derivative {R : Type*} [Ring R] (B H dB dH : R)
 (hHB : H*B=1) (h : dB*H+B*dH=0) :
 dH= -(H*dB*H) := by
 have hz : H*(dB*H+B*dH)=0 := by rw [h]; simp
 calc
  dH = (H*B)*dH := by rw [hHB,one_mul]
  _ = H*(dB*H+B*dH)-H*dB*H := by noncomm_ring
  _ = -(H*dB*H) := by rw [hz]; simp

theorem logarithmic_second {R : Type*} [Ring R] (F G D E Eprime : R)
 (hFG : F*G=1) :
 (Eprime*F+E*D*F)*G = Eprime+E*D := by
 calc
  _ = Eprime*(F*G)+E*D*(F*G) := by noncomm_ring
  _ = Eprime+E*D := by rw [hFG]; simp

theorem contact_relative {R : Type*} [Ring R] (F G V D E Dv Ev DEv : R)
 (hFG : F*G=1) :
 (V*D*E*F+DEv*F+Ev*D*F+Dv*E*F)*G =
 V*D*E+DEv+Ev*D+Dv*E := by
 calc
  _ = V*D*E*(F*G)+DEv*(F*G)+Ev*D*(F*G)+Dv*E*(F*G) := by noncomm_ring
  _ = V*D*E+DEv+Ev*D+Dv*E := by rw [hFG]; simp

theorem covariance_split (x y : ℝ) :
 (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

#print axioms first_nb_coeff
#print axioms higher_nb_coeff
#print axioms resolvent_parameter
#print axioms shift_exponent
#print axioms riccati_slope
#print axioms riccati_initial_coeff
#print axioms small_char_budget
#print axioms large_char_budget
#print axioms cosh_tail_budget
#print axioms weighted_return
#print axioms visit_max_budget
#print axioms max_offset
#print axioms hazard_tail_margin
#print axioms inverse_derivative
#print axioms logarithmic_second
#print axioms contact_relative
#print axioms covariance_split
end D06R117Sandwich
