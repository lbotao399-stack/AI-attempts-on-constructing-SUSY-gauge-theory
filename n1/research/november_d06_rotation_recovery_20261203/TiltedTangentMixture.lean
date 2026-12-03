import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace TiltedTangentMixture
theorem periodic_green_recurrence_pair (r x y : ℝ) :
    (r+1/r)*(x+y)=(r*x+y/r)+(x/r+r*y) := by ring
theorem four_label_variance (a b c d k p q r s : ℝ) :
    (k+a+c-2*p)+(k+b+d-2*s)-(k+a+d-2*q)-(k+b+c-2*r)
      = -2*(p+s-q-r) := by ring
theorem variance_range (v1 v2 v3 v4 lo hi M : ℝ)
    (h1 : lo≤v1) (h2 : lo≤v2) (h3 : v3≤hi) (h4 : v4≤hi)
    (hd : v1+v2-v3-v4= -2*M) : M≤hi-lo := by linarith
theorem positive_pair (w v x y : ℝ) (hw : 0<w) (hv : 0<v) (hxy : x≠y) :
    0<w*v*(x-y)^2 := by
  have h : 0<(x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  positivity
theorem mixture_kurtosis (m s : ℝ) (hm : 0<m) (hs : m^2<s) :
    (5/3:ℝ)<(5/3)*(s/m^2) := by
  have hp : 0<m^2 := by positivity
  have h : 1<s/m^2 := (lt_div_iff₀ hp).2 (by linarith)
  linarith
theorem noise_retune (m s c : ℝ) : (s+2*c*m+c^2)-(m+c)^2=s-m^2 := by ring
theorem explicit_mode_square : (-2:ℝ)^2=4 := by norm_num
theorem mode_lower_positive (g V : ℝ) (hg : 0<g) (hV : 0<V) : 0<4*g/V := by positivity
#print axioms periodic_green_recurrence_pair
#print axioms four_label_variance
#print axioms variance_range
#print axioms positive_pair
#print axioms mixture_kurtosis
#print axioms noise_retune
#print axioms explicit_mode_square
#print axioms mode_lower_positive
end TiltedTangentMixture
