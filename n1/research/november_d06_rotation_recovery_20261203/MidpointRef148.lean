import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact real displacement and finite signed-orbit algebra, not Wilson estimates. -/
namespace D06MidpointIndependent148

def jetRead (A B c : ℚ) : ℚ :=
  A*B^2*c/2 + (A*B/2-B^2/4)*c^2

def midRead (a b c : ℚ) : ℚ := a*b^2*c/2

theorem remainder (A B c : ℚ) :
    jetRead A B c - midRead (A-c/2) (B+c/2) c =
    (-A/8+B/4)*c^3+c^4/16 := by unfold jetRead midRead; ring

theorem signed_root (a b c : ℚ) :
    (midRead a b c + midRead b a (-c))/2 = a*b*(b-a)*c/4 := by
  unfold midRead; ring

theorem midpoint_swap (A B c : ℚ) :
    (B-(-c)/2,A+(-c)/2) = (B+c/2,A-c/2) := by congr 1 <;> ring

theorem diag_guard (a c : ℚ) : (midRead a a c + midRead a a (-c))/2 = 0 := by
  unfold midRead; ring

/-- Collinear e1-source moments a=1,b=2 with e1 hopping c=2.
    Directional value after reversal/midpoint equals d1^4. -/
theorem signed_axis_guard (u : ℚ) : u*(2*u)*(2*u-u)*(2*u)/4 = u^4 := by ring

theorem signed_orbit_guard :
  (((2:ℚ)^4 + 0^4 + 0^4 + 0^4)/4 - ((1:ℚ)^4+(-1)^4)/2) = 3 := by norm_num

theorem selected_clock : ((-9:ℚ)-15/32+6+2+15/16) = -17/32 := by norm_num

def primitive (r x : ℚ) : ℚ := r*(x^3/3+r*x^2/2)

theorem primitive_difference (r a c : ℚ) :
    primitive r (a+c/2)-primitive r (a-c/2) = r*c*(a*(a+r)+c^2/12) := by
  unfold primitive; ring

theorem right_endpoint (r e : ℚ) :
    primitive r (e-r) = r^4/6-r^2*e^2/2+r*e^3/3 := by
  unfold primitive; ring

theorem left_endpoint (r e : ℚ) :
    primitive r e = r^2*e^2/2+r*e^3/3 := by
  unfold primitive; ring

end D06MidpointIndependent148

#print axioms D06MidpointIndependent148.remainder
#print axioms D06MidpointIndependent148.signed_root
#print axioms D06MidpointIndependent148.midpoint_swap
#print axioms D06MidpointIndependent148.diag_guard
#print axioms D06MidpointIndependent148.signed_axis_guard
#print axioms D06MidpointIndependent148.signed_orbit_guard
#print axioms D06MidpointIndependent148.selected_clock
#print axioms D06MidpointIndependent148.primitive_difference
#print axioms D06MidpointIndependent148.right_endpoint
#print axioms D06MidpointIndependent148.left_endpoint
