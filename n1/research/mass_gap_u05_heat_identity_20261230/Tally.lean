import ThermalWords.Nearby

/-! An integrated, finite coefficient budget for the endpoint error, with no division by a configuration weight. -/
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
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

def tally (β : ℝ) (P : Config n → Obs n) :=
  ∫ U, gaugeDensity β U * totalSize (P U) ∂linkMeasure n

theorem tally_nonneg (β : ℝ) (P : Config n → Obs n) : 0 ≤ tally β P :=
  integral_nonneg fun U => mul_nonneg (gauge_density_nonnegative β U)
    (mul_nonneg (by positivity) (total_nonneg _))

theorem tally_integrable (g : P ∈ Good n) (β : ℝ) :
    Integrable (fun U => gaugeDensity β U * totalSize (P U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((gaugeDensity_continuous β).mul
    (continuous_const.mul (totalCoeffs_continuous g))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem near_bound (hn : EvenBox n) (g : P ∈ Good n) (hu : 0 ≤ u)
    (hd : deep u d) (hr : smallHeatError n u) (β β' : ℝ) :
    ‖linkRead β (nearby β β' u d P) - linkRead β (sharpValue P 0)‖ ≤
      tally β P * Real.exp (-u) := by
  rw [linkRead,linkRead,tally,← integral_sub
    (show SummableLinks β (nearby β β' u d P) from summable_links (near_cont g β β' u d))
    (show SummableLinks β (sharpValue P 0) from good_integrable β 0 g),← integral_mul_const]
  apply norm_integral_le_of_norm_le ((tally_integrable g β).mul_const _)
  apply Eventually.of_forall
  intro U
  dsimp only
  by_cases h : gaugeDensity β U = 0
  · simp [h]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β U),mul_assoc]
  exact mul_le_mul_of_nonneg_left (near_error hn h hu hd hr β' P) (gauge_density_nonnegative β U)

#print axioms ThermalWords.tally
#print axioms ThermalWords.tally_nonneg
#print axioms ThermalWords.tally_integrable
#print axioms ThermalWords.near_bound

end ThermalWords
end
