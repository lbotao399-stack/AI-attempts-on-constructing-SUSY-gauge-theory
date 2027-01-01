import ThermalWords.Variation

/-! A numerator estimate with two explicit costs. Only the integrated response measures an interaction with the scalar change of action. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}

theorem three_errors {A D E S x y : ℂ} {a b c : ℝ} (p : E*x = S)
    (h : ‖S-A‖ ≤ a) (k : ‖E-D‖ ≤ b) (l : ‖y-x‖ ≤ c) :
    ‖A-D*y‖ ≤ a + b * ‖y‖ + ‖E‖ * c := by
  have e : A-D*y = (A-S) + (E-D)*y + E*(x-y) := by rw [← p]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_sub_rev A S,norm_mul]
    exact add_le_add h (mul_le_mul_of_nonneg_right k (norm_nonneg _))
  · rw [norm_mul,norm_sub_rev x y]
    exact mul_le_mul_of_nonneg_left l (norm_nonneg _)

def smoothingCost (β u m B : ℝ) (n : ℕ) [NeZero n] :=
  gaugeMass n β * (B * (|1-m| * Real.exp (-u)))

def estimate (β β' u m B C : ℝ) (P : Config n → Obs n) :=
  smoothingCost β u m B n +
    smoothingCost β u m C n * ‖thermalMean β' u m P‖ +
    ‖linkRead β (emptyValue n u m)‖ * variation β β' u m P

theorem separate (he : Even n) (g : P ∈ Good n) (p : Size P B)
    (q : Size (1 : Config n → Obs n) C) (β β' : ℝ) (hu : 0 ≤ u)
    (hm : 0 ≤ m) (h1 : m ≤ 1) :
    ‖linkRead β (sharpValue P m) - denominator (n:=n) β m * thermalMean β' u m P‖ ≤
      estimate β β' u m B C P := by
  have h : |m| ≤ 1 := by rw [abs_of_nonneg hm]; exact h1
  have t := integration_error (good_one n) q β hu h
  rw [sharp_one] at t
  exact three_errors (soft_sub he P β u hm h1) (integration_error g p β hu h) t
    (tilt_error he g β β' u hm h1)

#print axioms ThermalWords.three_errors
#print axioms ThermalWords.smoothingCost
#print axioms ThermalWords.estimate
#print axioms ThermalWords.separate

end ThermalWords
end
