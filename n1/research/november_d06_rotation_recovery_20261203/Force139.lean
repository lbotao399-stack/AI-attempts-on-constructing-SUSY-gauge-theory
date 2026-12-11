import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace D06CenterForce139

/-- A set of k faces of a cubic edge-star has 3k private edges
    and its one shared edge with parity k mod 2. -/
theorem star_ne_eight (k : ℕ) : 3*k + k % 2 ≠ 8 := by omega

/-- Signed mixed Walsh coefficient of a square, other two clover
    components held fixed. Apply in each of three color components. -/
theorem diagonal_clover_walsh (β a b c : ℝ) :
    ((-β/32)*(c+a+b)^2 - (-β/32)*(c-a+b)^2
      - (-β/32)*(c+a-b)^2 + (-β/32)*(c-a-b)^2)/4
      = -β/16*a*b := by ring

/-- The two incidences / corner, and the 3 fundamental color derivatives. -/
theorem spatial_hessian_weight (β u : ℝ) :
    (-(2:ℝ)*3*(-(1:ℝ)/4)*β*u) = (8*β)*((3:ℝ)/16*u) := by ring

/-- A Walsh component vanishes if the sign character flips but the term
    stays fixed on the corresponding sign-cube pair. -/
theorem pair_annihilation (w a : ℝ) : w*a+(-w)*a=0 := by ring

#print axioms star_ne_eight
#print axioms diagonal_clover_walsh
#print axioms spatial_hessian_weight
#print axioms pair_annihilation
end D06CenterForce139
