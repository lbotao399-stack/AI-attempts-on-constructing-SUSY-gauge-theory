import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace D06R125StrandsSectorReview

-- Cold true totals, including the two-microscopic case; no saturated grade can be cold.
theorem single_floor (a b ga gb h t : ℕ) (hpaid : 2*h ≤ t)
    (ha : (a < h ∧ ga=0) ∨ ga=a) (hb : (b < h ∧ gb=0) ∨ gb=b)
    (hc : ga+gb<t) : a+b<t+h := by
  rcases ha with h1|h1 <;> rcases hb with h2|h2 <;> omega

-- One square carrying t on each edge and clock: per-leg spend, not nonvanishing.
theorem same_square (t : ℝ) : 4*t*(t+t) = (8*t)*t := by ring

-- Relative physical curvature equals one-bin/DC times two further denominators.
theorem rel_curvature (c u v w dc d1 d2 : ℝ) (hu:u ≠ 0) (hv:v ≠ 0)
    (hw:w ≠ 0) (hd:dc ≠ 0) :
    c*d1*d2/(u*v*w)/dc = (c/u/dc)*(d1*d2/(v*w)) := by
  field_simp

-- Two extra denominators each at least E>0 give the extra E^-2.
theorem extra_damping (w a u v E : ℝ) (hw:0≤w) (ha:0≤a)
    (hE:0<E) (hu:E≤u) (hv:E≤v) :
    w*a/(u*v) ≤ w*a/E^2 := by
  apply div_le_div_of_nonneg_left (mul_nonneg hw ha) (sq_pos_of_pos hE)
  rw [pow_two]
  exact mul_le_mul hu hv hE.le (hE.le.trans hu)

#print axioms single_floor
#print axioms same_square
#print axioms rel_curvature
#print axioms extra_damping

end D06R125StrandsSectorReview
