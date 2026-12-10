import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace D06R127SoftReview

theorem pair_swap (a b c d : ℝ) :
    (d*c-b*a) = -(a*b-c*d) := by ring

theorem mixture_reweight (k l : ℝ) (h : k+l ≠ 0) :
    ((k+l)/2) * (1+(k-l)/(k+l)) = k := by field_simp; ring

theorem crossed_overlap (k l : ℝ) (h : k+l ≠ 0) :
    1-((k-l)/(k+l))^2 = 4*k*l/(k+l)^2 := by field_simp; ring

theorem orientation_covariance (x y original : ℝ)
    (h1 : original=x+y) (h2 : x=0) : original=y := by linarith

theorem cancellation_to_loss (e g t : ℝ) (ht : 0 ≤ t)
    (hg : 0 ≤ g) (hcs : g^2 ≤ t*g) :
    e-t ≤ e-g := by
  by_cases he : g = 0
  · rw [he]; linarith
  · have hp : 0 < g := lt_of_le_of_ne hg (Ne.symm he)
    by_contra hx
    have hgt : t < g := by linarith
    have := mul_lt_mul_of_pos_right hgt hp
    nlinarith

theorem coarse_strength (e tf tc : ℝ) (hj : tc ≤ tf) :
    e-tf ≤ e-tc := by linarith

theorem rectangular_layer (e g t loss norm : ℝ)
    (hn : 0 < norm) (h : norm*loss=e-g) (hcs : e-t ≤ e-g) :
    (e-t)/norm ≤ loss := by
  apply (div_le_iff₀ hn).mpr
  nlinarith

#print axioms pair_swap
#print axioms mixture_reweight
#print axioms crossed_overlap
#print axioms orientation_covariance
#print axioms cancellation_to_loss
#print axioms coarse_strength
#print axioms rectangular_layer
end D06R127SoftReview
