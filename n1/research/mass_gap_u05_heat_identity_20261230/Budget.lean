import ThermalWords.CoeffContinuity
import ThermalWords.Separated

/-! An explicit integrated bound from word coefficients and the number of unsourced pairs. It requires no parameter chosen by compactness. -/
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
variable {β' : ℝ}

def cost (β : ℝ) (P : Config n → Obs n) :=
  ∫ U, gaugeDensity β U * pairCost (P U) ∂linkMeasure n

theorem cost_pos (β : ℝ) (P : Config n → Obs n) : 0 ≤ cost β P :=
  integral_nonneg fun U => mul_nonneg (gauge_density_nonnegative β U) (cost_nonneg _)

theorem cost_finite (g : P ∈ Good n) (β : ℝ) :
    Integrable (fun U => gaugeDensity β U * pairCost (P U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((gaugeDensity_continuous β).mul (pairCost_continuous g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sharp_cost (s : gaugeDensity β U ≠ 0) (P : Config n → Obs n) (hu : 0 ≤ u)
    (hm : |m| ≤ 1) :
    ‖softValue P u m U - sharpValue P m U‖ ≤
      pairCost (P U) * (|1-m| * Real.exp (-u)) := by
  rw [sharp_eq]
  refine (coeff_lipschitz (smooth_contraction U u hm) (massive_contraction s hm) (P U)).trans ?_
  exact mul_le_mul_of_nonneg_left (massive_error s hu m) (cost_nonneg _)

theorem cost_error (g : P ∈ Good n) (β : ℝ) (hu : 0 ≤ u) (hm : |m| ≤ 1) :
    ‖linkRead β (softValue P u m) - linkRead β (sharpValue P m)‖ ≤
      cost β P * (|1-m| * Real.exp (-u)) := by
  rw [linkRead,linkRead,cost,← integral_sub
    (show SummableLinks β (softValue P u m) from summable_links (soft_continuous g u m))
    (show SummableLinks β (sharpValue P m) from good_integrable β m g),← integral_mul_const]
  apply norm_integral_le_of_norm_le ((cost_finite g β).mul_const _)
  apply Eventually.of_forall
  intro U
  dsimp only
  by_cases h : gaugeDensity β U = 0
  · simp [h]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β U),mul_assoc]
  exact mul_le_mul_of_nonneg_left (sharp_cost h P hu hm) (gauge_density_nonnegative β U)

#print axioms ThermalWords.cost
#print axioms ThermalWords.cost_pos
#print axioms ThermalWords.cost_finite
#print axioms ThermalWords.sharp_cost
#print axioms ThermalWords.cost_error

end ThermalWords
end
