import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite scalar algebra behind the actual full-star angular Ward.
   Compact-law IBP, transfer and all uniform moment estimates are analytic. -/
namespace D06StapleWard149

theorem sharedExpansion (k a b t z w ab S fp fq D0 Dz Dtq Dtp g : ℝ)
    (hg : 4*g = a*b + ab - (a*t+z)*(b*t+w))
    (h0 : k*(1-t^2) = 3*t+S+D0)
    (hz : k*z*w = t*ab+w*fp+Dz)
    (htq : k*t*w = -w+t*fq+Dtq)
    (htp : k*t*z = -z+t*fp+Dtp) :
    4*k*g = k*ab+(3*a*b-ab)*t+
      (a*b*S+a*w+b*z-a*t*fq-b*t*fp-w*fp)+
      (a*b*D0-a*Dtq-b*Dtp-Dz) := by
  calc
    4*k*g = k*(4*g) := by ring
    _ = k*(a*b+ab-(a*t+z)*(b*t+w)) := by rw [hg]
    _ = k*ab + a*b*(k*(1-t^2)) - a*(k*t*w) - b*(k*t*z) - k*z*w := by ring
    _ = _ := by rw [h0,htq,htp,hz]; ring

theorem nonshared (beta r t ell z f D : ℝ)
    (h : beta*r*z=f+D) :
    r*(beta*(ell*t+z)) = r*(beta*ell)+r*(beta*ell*(t-1))+f+D := by
  calc
    _ = r*(beta*ell)+r*(beta*ell*(t-1))+beta*r*z := by ring
    _ = _ := by rw [h]; ring

theorem rotationDerivative (t za zb ab : ℝ) :
    (t*ab-za*0)-0*zb=t*ab := by ring

theorem clusterPrice (r t I : ℝ)
    (hr : 1≤r) (hR : r≤6) (ht : t≤1)
    (hI : I=6-r*t) :
    6-r≤I ∧ 1-t≤I := by
  have h0 : 0 ≤ 1-t := by linarith
  have h1 : 0 ≤ r*(1-t) := mul_nonneg (by linarith) h0
  have h2 : (1-t)≤r*(1-t) := by nlinarith [mul_nonneg (show 0≤r-1 by linarith) h0]
  constructor <;> nlinarith

theorem transversePrice (a : ℝ) :
    1-a^2≤2*(1-a) := by nlinarith [sq_nonneg (1-a)]

theorem rareStar (r t I : ℝ)
    (hr0 : 0≤r) (hr : r≤2) (ht:t≤1) (hI:I=6-r*t) :
    4≤I := by nlinarith [mul_nonneg hr0 (show 0≤1-t by linarith)]

theorem alignedConstant : (3:ℚ)/(4*6)=1/8 := by norm_num

theorem weightedExponent (epsilon gamma x : ℚ)
    (he : epsilon≤1/16) (hg : gamma≤1/128) (hx : x≤1) :
    epsilon+gamma-3+2*x<0 := by linarith

#print axioms sharedExpansion
#print axioms nonshared
#print axioms rotationDerivative
#print axioms clusterPrice
#print axioms transversePrice
#print axioms rareStar
#print axioms alignedConstant
#print axioms weightedExponent
end D06StapleWard149
