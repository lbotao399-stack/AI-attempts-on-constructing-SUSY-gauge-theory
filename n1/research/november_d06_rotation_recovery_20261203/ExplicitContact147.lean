import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace D06ExplicitContact147

/-- Q GY: only this order is supplied by the second Ward coefficient. -/
theorem wardOutput {R : Type*} [Ring R] (b g y v w s t e : R)
    (h : g*y = g*v-w) (hw : b*w = -s-t+e) :
    b*(g*y) = b*(g*v)+s+t-e := by rw [h, mul_sub, hw]; noncomm_ring

/-- Terms actually priced in dropping the second source and two mixed ends. -/
theorem oneSided {R : Type*} [Ring R] (u z d f s t e : R) :
    (u+z)*d*(f+s+t+e)-z*d*s =
    (u+z)*d*f+u*d*s+(u+z)*d*t+(u+z)*d*e := by noncomm_ring

/-- Full penalty coefficient in adjoint-word order; d represents Dσ. -/
theorem penaltyDeficit {R : Type*} [Ring R] (b bs v vs t ts d : R) :
    (bs*v+vs*b)*bs*d*v-(bs*t+ts*b+vs*v) =
    bs*v*bs*d*v-bs*t-ts*b-vs*(1-b*bs*d)*v := by noncomm_ring

/-- The surviving left horizontal Y has no penalty contribution under the exact
first two Ward coefficients; analytic realization uses sp errors. -/
theorem outerProjected {R : Type*} [Ring R] (p b bs v vs t ts w x : R)
    (hp : p*bs=0) (h0 : b*w=0) (h1 : b*x= -(v*w)) :
    p*((bs*t+ts*b+vs*v)*w+(bs*v+vs*b)*x)=0 := by
  calc
    _ = (p*bs)*t*w + p*ts*(b*w)+p*vs*(v*w+b*x)+(p*bs)*v*x := by noncomm_ring
    _ = 0 := by simp [hp,h0,h1]

/-- Once scalar p(λ)=1−λq(λ), local inversion error on positive spectrum is p/λ. -/
theorem polyInverseError {p q l : ℚ} (hl : l ≠ 0) (h : 1-l*q=p) :
    1/l-q=p/l := by rw [← h, sub_div, mul_div_cancel_left₀ q hl]

/-- The algebra of the actual completely signed contact need not vanish even if
its penalized part cancels. -/
theorem signedGuard (a : ℚ) : (2+a)-(3+a) = -1 := by ring

theorem priceBareVertical : (-(9:ℚ)-15/32+1/2+2+2+15/32+4) = -1/2 := by norm_num
theorem pricePenaltyVertical : (-(9:ℚ)-15/32+1/2-3+4+2+15/32+4) = -3/2 := by norm_num
theorem priceMixed : (-(9:ℚ)-15/32+1/2+4+2+15/16) = -65/32 := by norm_num

#print axioms wardOutput
#print axioms oneSided
#print axioms penaltyDeficit
#print axioms outerProjected
#print axioms polyInverseError
#print axioms signedGuard
#print axioms priceBareVertical
#print axioms pricePenaltyVertical
#print axioms priceMixed
end D06ExplicitContact147
