import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

namespace D06R121Tilt

def p (j d : ℝ) := 4*j*d+2*d^2+3*d

theorem spin_gap (j d : ℝ) (h : 0 ≤ d) :
    (2*(j+d)+1)^2-(2*j+1)^2 ≤ 2*p j d := by
  unfold p
  nlinarith

theorem spin_compose (j a b : ℝ) : p j b + p (j+b) a = p j (a+b) := by
  unfold p
  ring

theorem degree_quadratic (a D : ℝ) (ha : 0 ≤ a) (hD : a ≤ D) :
    (D/2+(21/2)*a)^2 ≤ D^2/4+(483/4)*D*a := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hD)]

theorem tilted_price (D a : ℝ) (ha : 0 ≤ a) (hD : a ≤ D) :
 D^2+42*D*a+(3/10)*(4/(95/100))^2*(D/2+(21/2)*a)^2 ≤
 (234/100)*D^2+687*D*a := by
  have h1 := degree_quadratic a D ha hD
  have h2 : 0 ≤ D*a := mul_nonneg (le_trans ha hD) ha
  nlinarith [sq_nonneg D]

theorem deterministic (j a b : ℝ) :
    p j (a+b)/2+(21/2)*p (j+b) a ≤
    4*j*((a+b)/2+(21/2)*a)+(a+b)^2+42*(a+b)*a+3*(a+b)/2+(63/2)*a := by
  unfold p
  nlinarith [sq_nonneg a]

theorem tilted_mass_slack :
 (2*(3-2*(88/100 : ℝ)^2))^2 <
 ((63/2)*(1-(88/100:ℝ)^2)-88/100)^2*(1-(88/100:ℝ)^2) := by norm_num

theorem magnetic_window :
 (4:ℝ)*(16/100/2+(21/2)*(24/1000))/(95/100) < 14/10 := by norm_num

theorem cosh_tail_slack :
 (1/2:ℝ)+(14/10)^2/(24*(1-(14/10)^2/30)) < 60/100 := by norm_num

theorem shape_slack :
 (234/100:ℝ)*(60/100)/(4*(27/100)*(39/10)) < 34/100 := by norm_num

theorem path_slack : (34/100:ℝ)+687/(4000*(27/100)) < 99/100 := by norm_num

theorem gate_rate : (2:ℝ)*4*(88/100)*(428/1000) = 301312/100000 := by norm_num

theorem gate_pays : (3:ℝ) < 2*4*(88/100)*(428/1000) := by norm_num

#print axioms spin_gap
#print axioms spin_compose
#print axioms degree_quadratic
#print axioms tilted_price
#print axioms deterministic
#print axioms tilted_mass_slack
#print axioms magnetic_window
#print axioms cosh_tail_slack
#print axioms shape_slack
#print axioms path_slack
#print axioms gate_rate
#print axioms gate_pays
end D06R121Tilt
