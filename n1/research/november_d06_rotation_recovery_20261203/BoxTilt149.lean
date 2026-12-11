import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite sign, orbit and power-accounting guards. No axiom concerning Wilson heat or clustering. -/
namespace D06BoxTiltIndependent149

def potential (δ s : ℚ) : ℚ := δ * (s^3/3 + δ*s^2/2)
theorem endpoint_normal (δ e : ℚ) :
    potential δ (e-δ) / 4 = δ^4/24 - δ^2*e^2/8 + δ*e^3/12 := by
  unfold potential
  ring

def harmonic (x y z w : ℚ) :=
  x^4+y^4+z^4+w^4-(x^2+y^2+z^2+w^2)^2/2

/-- One coordinate sign fixed by overall evenness; 8 pairs represent all 16 signs. -/
def diagFourth (x y z w : ℚ) :=
  ((x+y+z+w)^4+(x+y+z-w)^4+(x+y-z+w)^4+(x+y-z-w)^4+
   (x-y+z+w)^4+(x-y+z-w)^4+(x-y-z+w)^4+(x-y-z-w)^4)/8

theorem exact_orbit (x y z w : ℚ) :
    (4:ℚ)*((2*x)^4/4+(2*y)^4/4+(2*z)^4/4+(2*w)^4/4-
      diagFourth x y z w)/24 = harmonic x y z w := by
  unfold diagFourth harmonic
  ring

theorem old_mixed_price (η : ℚ) :
    (-3-15/96-η)+(2*((-1/2:ℚ)-15/96-η))+4+15/32 = -3*η := by ring

theorem old_cubic_price (η : ℚ) :
    (-6-15/48-2*η)+((-1/2:ℚ)-15/96-η)+6+15/16 = -1/32-3*η := by ring

theorem new_mixed_price (η : ℚ) :
    (-3-15/96-η)+(2*((-1:ℚ)-15/96-η))+4+15/32 = -1-3*η := by ring

theorem new_cubic_price (η : ℚ) :
    (-6-15/48-2*η)+((-1:ℚ)-15/96-η)+6+15/16 = -17/32-3*η := by ring

theorem smoothing_moment_scale :
    (2 * (3/2:ℚ)) = 3 := by norm_num

theorem clock_ratio_exponent (ε : ℚ) :
    (3-1-2*2:ℚ)/2 + (2-ε)/2 = -ε/2 := by ring

theorem refined_core_gain :
    (15/64:ℚ)-1/12 = 29/192 := by norm_num

theorem refined_early_time (ε : ℚ) :
    (3-1-2*2:ℚ)/2+(2+29/96-ε)/2-29/192 = -ε/2 := by ring

theorem enlarged_arbitrary_radius (ε : ℚ) :
    6*(2/3-ε:ℚ)-3-1 = -6*ε := by ring

theorem enlarged_zero_jet_radius (ε : ℚ) :
    8*(1/2-ε:ℚ)-3-1 = -8*ε := by ring

theorem selected_zero_quartic (η : ℚ) :
    6*(-1/18-η:ℚ)+1/3 = -6*η := by ring

theorem selected_guard (η : ℚ) :
    4*(-1/12-η:ℚ)+1/3 = -4*η := by ring

#print axioms endpoint_normal
#print axioms exact_orbit
#print axioms old_mixed_price
#print axioms old_cubic_price
#print axioms new_mixed_price
#print axioms new_cubic_price
#print axioms smoothing_moment_scale
#print axioms clock_ratio_exponent
#print axioms refined_core_gain
#print axioms refined_early_time
#print axioms enlarged_arbitrary_radius
#print axioms enlarged_zero_jet_radius
#print axioms selected_zero_quartic
#print axioms selected_guard
end D06BoxTiltIndependent149
