import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
namespace D06TubePrice149

/-- Finite weighted total mass estimate: no extra time-mode count. -/
theorem weight_cap (w u : ℝ) (hw : 0 ≤ w) (hu : 0 < u) :
    min u (w^2/u) ≤ w := by
  by_cases h : u ≤ w
  · exact (min_le_left _ _).trans h
  · have hwu : w ≤ u := le_of_not_ge h
    have hmul : w*w ≤ w*u := mul_le_mul_of_nonneg_left hwu hw
    exact (min_le_right _ _).trans ((div_le_iff₀ hu).2 (by simpa [pow_two] using hmul))

/-- Spectral weights bounded by w cost at most w times the total mass. -/
theorem total_mass {ι : Type*} (s : Finset ι) (mass fac : ι → ℝ) (w : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ mass i) (hf : ∀ i ∈ s, fac i ≤ w) :
    ∑ i ∈ s, fac i * mass i ≤ w * ∑ i ∈ s, mass i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hf i hi) (hm i hi))

/-- The spatially-local covariance row bound after summing signed shifts. -/
theorem spatial_row {ι : Type*} (s : Finset ι) (cov ov : ι → ℝ) (c d : ℝ)
    (hc : 0 ≤ c)
    (hcov : ∀ i ∈ s, |cov i| ≤ c) (hov : ∀ i ∈ s, |ov i| ≤ d) :
    |∑ i ∈ s, cov i * ov i| ≤ (s.card : ℝ)*c*d := by
  calc
    _ ≤ ∑ i ∈ s, |cov i * ov i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |cov i| * |ov i| := by simp only [abs_mul]
    _ ≤ ∑ _i ∈ s, c*d := by
      exact Finset.sum_le_sum (fun i hi =>
        mul_le_mul (hcov i hi) (hov i hi) (abs_nonneg _) hc)
    _ = _ := by simp [mul_assoc]

/-- The normalized soft count is multiplied once. -/
theorem budget (p b w amp : ℝ) :
    amp * (p*b^3*w^3) * w = p*amp*b^3*w^4 := by ring

/-- Both physical calendars pay a time-wrapped tube of spatial radius N^(1/8). -/
theorem joint_slack (eps gam : ℚ) (he : eps ≤ 1/16) (hg : gam < 1/128) :
    3/8 + eps + gam - 1/2 < -7/128 := by linarith
theorem fixed_slack (eps gam : ℚ) (he : eps ≤ 1/16) (hg : gam < 1/128) :
    3/8 + eps + gam - 1 < -71/128 := by linarith

/-- A closed modulo-two temporal cut contributes two equal seam bits to each face. -/
theorem two_seams (x : ZMod 2) : x+x = 0 := by
  fin_cases x <;> decide

#print axioms weight_cap
#print axioms total_mass
#print axioms spatial_row
#print axioms budget
#print axioms joint_slack
#print axioms fixed_slack
#print axioms two_seams
end D06TubePrice149
