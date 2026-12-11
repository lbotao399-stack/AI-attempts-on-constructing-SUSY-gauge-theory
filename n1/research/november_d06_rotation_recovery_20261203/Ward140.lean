import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
namespace D06Ward140

/-- Sandwich the differentiated square, without commuting its factors. -/
theorem square_jet {R : Type*} [Ring R] (q i dq : R)
    (hi : i*q=1) (hj : q*i=1) :
    i*(dq*q+q*dq)*i = i*dq + dq*i := by
  calc
    _ = (i*dq)*(q*i)+(i*q)*(dq*i) := by noncomm_ring
    _ = _ := by rw [hi,hj]; simp

/-- Invert the B derivative only as a congruence, never by a scalar derivative ansatz. -/
theorem inverse_sandwich {R : Type*} [Ring R] (h i db : R)
    (hi : i*h=1) (hj : h*i=1) :
    i*(-(h*h*db*(h*h)))*i = -(h*db*h) := by
  calc
    _ = -((i*h)*(h*db*h)*(h*i)) := by noncomm_ring
    _ = _ := by rw [hi,hj]; simp

theorem dress_car_vertex (tr occ hole pair pairAdj : ℝ)
    (h : occ+hole=tr) :
    tr/2-occ/2-(pair+pairAdj)/4 =
      ((hole-pair)+(hole-pairAdj))/4 := by rw [← h]; ring

/-- Componentwise opposite Wilson spin polarizations, after both
same-type anticommutators vanish. -/
theorem opposite_direction {R : Type*} [Ring R] (a b c d : R)
    (h₁ : a*c+c*a=b*d+d*b) (h₂ : a*d+d*a=0) (h₃ : b*c+c*b=0) :
    (a+b)*(c-d)+(c-d)*(a+b)=0 := by
  calc
    _ = (a*c+c*a)-(b*d+d*b)-(a*d+d*a)+(b*c+c*b) := by noncomm_ring
    _ = 0 := by rw [h₁,h₂,h₃]; simp
/-- Numerator of the intrinsic positive-clock flip-force separation. -/
theorem full_flip_positive_clock {R : Type*} [Ring R] (o a t : R) :
  a*(t*o-o*t)-(t*o-o*t)*a + (o*(t*a-a*t)-(t*a-a*t)*o)
    + t*(a*o+o*a)+(a*o+o*a)*t = 2*(a*t*o+o*t*a) := by noncomm_ring
#print axioms full_flip_positive_clock
#print axioms square_jet
#print axioms inverse_sandwich
#print axioms dress_car_vertex
#print axioms opposite_direction
end D06Ward140
