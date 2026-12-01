import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace GeneratedLocalComplexTube
/-- A total-volume action perturbation must spend the actual side gap. -/
theorem contour_gap (gap perturb : ℝ) (h : perturb ≤ gap/2) :
    gap-perturb ≥ gap/2 := by linarith

/-- Choosing independent proof radius inversely to the local dimension,
rather than a spatial total deformation not paid by a contour gap. -/
theorem dimension_radius (C N d c : ℝ)
    (hC : 0≤C) (hN : 0≤N) (hd : d ≤ c/(1+N)) :
    C*(1+N)*d ≤ C*c := by
  have hn : 0<1+N := by linarith
  have hh := (le_div_iff₀ hn).mp hd
  have hw := mul_le_mul_of_nonneg_left hh hC
  nlinarith

/-- Complex contour losses in the discarded real compact tail. -/
theorem raw_tail_reserve (gap loss : ℝ) (h : loss ≤ gap/2) :
    Real.exp (-gap+loss) ≤ Real.exp (-gap/2) := by
  apply Real.exp_le_exp.mpr
  linarith

/-- Exact scalar positive relative quotient; neither norm nor source
coefficient is divided by an individual signed atom. -/
theorem normalized_diff {R : Type*} [Field R] (N D N0 D0 : R)
    (hD : D≠0) (hD0 : D0≠0) :
    N/D-N0/D0 = ((N-N0)-(N0/D0)*(D-D0))/D := by
  field_simp
  ring

/-- Actual proof-radius exponent invoice through order 4: epsilon^6
and eighteen powers of beta^.01, not a source-radius reduction. -/
theorem order_four_rate : ((-50:Int)*6+18) = -282 := by decide

/-- Geometric Cauchy charge for a single independent coordinate. -/
theorem cauchy_coordinate (q : ℝ) (hq : 0≤q) (h : q≤1/4) :
    (1-q)⁻¹ ≤ 1+2*q := by
  have hp : 0<1-q := by linarith
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg hq (show 0≤1-2*q by linarith)]

#print axioms contour_gap
#print axioms dimension_radius
#print axioms raw_tail_reserve
#print axioms normalized_diff
#print axioms order_four_rate
#print axioms cauchy_coordinate
end GeneratedLocalComplexTube
