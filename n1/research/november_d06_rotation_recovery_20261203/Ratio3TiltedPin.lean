import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

namespace Ratio3TiltedPin

theorem spatial_norm (x y z : ℝ) :
    (2*(x+y+z)-3*x)^2+(2*(x+y+z)-3*y)^2+(2*(x+y+z)-3*z)^2=9*(x^2+y^2+z^2) := by ring

theorem spatial_involution (x y z : ℝ) :
    2*((2*(x+y+z)-3*x)+(2*(x+y+z)-3*y)+(2*(x+y+z)-3*z))-3*(2*(x+y+z)-3*x)=9*x := by ring

theorem planar_denominator3 (u v : ℤ) (h : u^2+v^2=9) : u=0 ∨ v=0 := by
  have hu : -3≤u ∧ u≤3 := by constructor <;> nlinarith [sq_nonneg v]
  have hv : -3≤v ∧ v≤3 := by constructor <;> nlinarith [sq_nonneg u]
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  interval_cases u <;> interval_cases v <;> norm_num at h <;> norm_num

theorem winding_parity (x t : ℤ) : (2*t-x)-x=2*(t-x) := by ring

theorem cell_pin (S E q r : ℝ) (h1 : S≤2*E+162*r) (h2 : 81*r≤2*(q+E)) : S≤6*E+4*q := by linarith

theorem global_pin (S E W q : ℝ) (hE : E≤648*W) (hS : S≤6*E+4*q) : S≤3888*W+4*q := by linarith

theorem pin_floor (S W q a c : ℝ) (hW : 0≤W) (hq : 0≤q) (hc : 0≤c)
    (h1 : 3888*c≤1) (h2 : 4*c≤a) (hS : S≤3888*W+4*q) : c*S≤W+a*q := by
  calc c*S ≤ c*(3888*W+4*q) := mul_le_mul_of_nonneg_left hS hc
       _ ≤ W+a*q := by nlinarith [mul_le_mul_of_nonneg_right h1 hW,mul_le_mul_of_nonneg_right h2 hq]

theorem pinned_mass_margin (g m : ℝ) (hg : 0<g) (hm : -g/2≤m) : 0<g+m := by linarith

theorem schur_scalar (d a : ℝ) (h : d+a≠0) : a-a^2/(d+a)=a*d/(d+a) := by field_simp [h]; ring

theorem free_p2_coefficient (a : ℝ) (ha : a≠0) : (1/2+1/a)/9=1/18+1/(9*a) := by field_simp [ha]; ring

#print axioms spatial_norm
#print axioms spatial_involution
#print axioms planar_denominator3
#print axioms winding_parity
#print axioms cell_pin
#print axioms global_pin
#print axioms pin_floor
#print axioms pinned_mass_margin
#print axioms schur_scalar
#print axioms free_p2_coefficient
end Ratio3TiltedPin
