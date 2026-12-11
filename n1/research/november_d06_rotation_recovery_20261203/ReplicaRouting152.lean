import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact finite standard-representation identities. No assertion here about
the law of Wilson seam kernels or the frequency of strong-shell mixing. -/
namespace WilsonD06.ReplicaRouting152

/-- Conditional matching pullback on the three reference labels.
If pi enumerates S3 this is the true standard matching matrix before projection. -/
def pull (p : Fin 6 → ℝ) (pi : Fin 6 → Fin 3 → Fin 3) (u : Fin 3 → ℝ)
    (j : Fin 3) := ∑ s, p s * u (pi s j)

theorem actual_matching_composition (p q : Fin 6 → ℝ) (pi th : Fin 6 → Fin 3 → Fin 3)
    (u : Fin 3 → ℝ) (j : Fin 3) :
    pull p pi (pull q th u) j =
      ∑ s, ∑ t, (p s * q t) * u (th t (pi s j)) := by
  simp only [pull, Finset.mul_sum, mul_assoc]

def sq (x y z : ℝ) := x^2+y^2+z^2

theorem centered_three_cov (x y z u v w : ℝ) :
    3*(x*u+y*v+z*w)-(x+y+z)*(u+v+w) =
      (x-y)*(u-v)+(y-z)*(v-w)+(z-x)*(w-u) := by ring

theorem orbit_even_char (a b c : ℝ) :
    (2*a-b-c)^2+3*(b-c)^2 =
      4*((a+b+c)^2-3*(a*b+b*c+c*a)) := by ring

theorem cycle_mixing (x y z : ℝ) (h : x+y+z=0) :
    sq ((x+y)/2) ((y+z)/2) ((z+x)/2) = sq x y z / 4 := by
  have hh : z= -(x+y) := by linarith
  subst z
  unfold sq
  ring

theorem alternating_pair_axes (x y z : ℝ) (h : x+y+z=0) :
   let u := (y+z)/2
   let v := (x+u)/2
   sq x y z / 4 - sq v v u = (y-z)^2/8 := by
  have hh : z= -(x+y) := by linarith
  subst z
  dsimp [sq]
  ring

/- Probabilities of two distinct cyclically related routings at least u:
sum of remaining weights is 1-2u and the paired piece costs at most u. -/
theorem witness_budget (u rem : ℝ) (h : rem + 2*u = 1) :
    rem+2*u*(1/2:ℝ)=1-u := by linarith

/-! Row double-stochasticity is literal regrouping of six matching weights. -/
theorem row_marginal (a b c d e f g h i : ℝ) :
    a*(e*i+f*h) + b*(d*i+f*g) + c*(d*h+e*g) =
      a*e*i + a*f*h + b*d*i + b*f*g + c*d*h + c*e*g := by ring

theorem mobius_mass (s t u : ℝ) (h : t^2 = s^2-3*u) :
    (s-t)*(s+t)=3*u := by nlinarith

def det3 (a b c d e f g h i : ℝ) :=
    a*e*i+b*f*g+c*d*h-a*f*h-b*d*i-c*e*g

theorem signed_orientation (a b c d e f g h i : ℝ) :
    det3 b a c e d f h g i = -det3 a b c d e f g h i := by
  unfold det3
  ring

theorem response_area (d e f g h i : ℝ) :
    det3 1 1 1 d e f g h i = (e-d)*(i-g)-(f-d)*(h-g) := by
  unfold det3
  ring

#print axioms response_area
#print axioms actual_matching_composition
#print axioms cycle_mixing
#print axioms alternating_pair_axes
#print axioms orbit_even_char
end WilsonD06.ReplicaRouting152
