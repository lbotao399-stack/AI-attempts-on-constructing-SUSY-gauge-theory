import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AllDegreeMaskedCommonLog

/-- Source-slot Woodbury identity on the embedded full noncommutative
matrix ring. `d` is zero away from the declared source slots. -/
theorem woodbury_left {R : Type*} [Ring R] (a g d n : R)
    (hag : a*g=1) (hn : (1+g*d)*n=1) :
    (a+d)*(g-g*d*n*g)=1 := by
  calc
    (a+d)*(g-g*d*n*g) = a*g + d*g-(a*g)*d*n*g-d*g*d*n*g := by noncomm_ring
    _ = 1+d*g-d*((1+g*d)*n)*g := by rw [hag]; noncomm_ring
    _ = 1 := by rw [hn]; noncomm_ring

/-- Compression of the dressed inverse on the source slots. -/
theorem slot_inverse {R : Type*} [Ring R] (r d n : R)
    (hl : (1+r*d)*n=1) (hr : n*(1+r*d)=1) :
    n = 1-(r-r*d*n*r)*d := by
  have hn : n = 1-r*d*n := by
    calc n = (1+r*d)*n-r*d*n := by noncomm_ring
    _ = 1-r*d*n := by rw [hl]
  have hnr : n = 1-n*r*d := by
    calc n = n*(1+r*d)-n*r*d := by noncomm_ring
    _ = 1-n*r*d := by rw [hr]
  calc n = 1-n*r*d := hnr
  _ = 1-(r-r*d*n*r)*d := by
    conv_lhs => rw [hn]
    noncomm_ring

/-- An admitted reference inverse transports across the small source-slot
matrix difference, without requiring a small full ambient difference. -/
theorem slot_perturb {R : Type*} [Ring R] (k n e m : R)
    (hkn : k*n=1) (hm : (1+n*e)*m=1) :
    (k+e)*(m*n)=1 := by
  -- need multiplication on correct side: (k+e)=k*(1+n*e)
  have h : k+e=k*(1+n*e) := by
    calc k+e = k+(k*n)*e := by rw [hkn, one_mul]
    _ = k*(1+n*e) := by noncomm_ring
  rw [h]
  calc k*(1+n*e)*(m*n) = k*((1+n*e)*m)*n := by noncomm_ring
  _ = 1 := by rw [hm, mul_one, hkn]

/-- Principal compression vs a full inverse block, with a boundary term. -/
theorem boundary_inverse {R : Type*} [Ring R] (k c b w x : R)
    (hck : c*k=1) (hfull : k*x+b*w=1) : c-x=c*b*w := by
  have h : c*(k*x+b*w)=c := by rw [hfull, mul_one]
  calc c-x = c*(k*x+b*w)-x := by rw [h]
    _ = (c*k)*x+c*b*w-x := by noncomm_ring
    _ = c*b*w := by rw [hck, one_mul]; noncomm_ring

/-- Resolvent difference keeping the exact middle mark. -/
theorem inverse_diff {R : Type*} [Ring R] (a b c d : R)
    (hca : c*a=1) (hbd : b*d=1) : c-d=c*(b-a)*d := by
  symm
  calc c*(b-a)*d = c*(b*d)-(c*a)*d := by noncomm_ring
    _ = c-d := by rw [hbd,hca,mul_one,one_mul]

/-- New deterministic relative compensation paid once. -/
theorem relative_tower {R : Type*} [CommRing R] (g f q t : R) :
    1+(q-1)+(1-g)*(f-q)+g*(t-q) = (1-g)*f+g*t := by ring

/-- Physical error from a proof disk β^(-4η) with η=1/100. -/
theorem rate_margin : (-3/2:ℝ)+(12/100:ℝ) < (-11/10:ℝ) := by norm_num

#print axioms woodbury_left
#print axioms slot_inverse
#print axioms slot_perturb
#print axioms boundary_inverse
#print axioms inverse_diff
#print axioms relative_tower
#print axioms rate_margin
end AllDegreeMaskedCommonLog
