import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06PivotRadialReview155

def dot (a b : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2

def plus (a b : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2.1+b.2.2.1, a.2.2.2+b.2.2.2)

def minus (a b : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (a.1-b.1, a.2.1-b.2.1, a.2.2.1-b.2.2.1, a.2.2.2-b.2.2.2)

def scale (t : ℝ) (a : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (t*a.1, t*a.2.1, t*a.2.2.1, t*a.2.2.2)

/-- Fundamental dot/chord identity, independent of hemisphere. -/
theorem radialIdentity (C d d' : ℝ × ℝ × ℝ × ℝ)
    (hd : dot d d = 1) (hd' : dot d' d' = 1) :
    dot (plus C d) (plus C d) - dot (plus C d') (plus C d') =
      2*dot (minus C (scale 5 d)) (minus d d') + 5*dot (minus d d') (minus d d') := by
  unfold dot plus minus scale at *
  linarith only [hd, hd']

/-- Transfer a squared difference-of-square bound using two true strong magnitudes. -/
theorem radialDivide (r s K : ℝ) (hm : 3/4 ≤ r+s)
    (hK : ((r-s)*(r+s))^2 ≤ K) : (r-s)^2 ≤ (16/9)*K := by
  have hm0 : 0 ≤ r+s := by linarith
  have hq : (3/4)^2 ≤ (r+s)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ r+s+3/4 by linarith)]
  have hp := mul_le_mul_of_nonneg_right hq (sq_nonneg (r-s))
  nlinarith only [hp, hK]

#print axioms radialIdentity
#print axioms radialDivide

end D06PivotRadialReview155
