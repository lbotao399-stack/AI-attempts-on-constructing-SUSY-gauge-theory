import ThermalWords.VacuumCost

/-! A logarithmic lower threshold on heat time. At fixed cutoff the two smoothing errors meet any prescribed absolute tolerance. -/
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
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}

def enoughTime (β ε : ℝ) (P : Config n → Obs n) :=
  max 0 (Real.log ((1 + vacuumCost n β + cost β P) / ε))

theorem enoughTime_nonneg (β ε : ℝ) (P : Config n → Obs n) : 0 ≤ enoughTime β ε P :=
  le_max_left _ _

theorem at_threshold {r : ℝ} (hr : 0 < r) (ht : enoughTime β r P ≤ u) :
    cost β P * Real.exp (-u) ≤ r ∧ vacuumCost n β * Real.exp (-u) ≤ r := by
  obtain ⟨_,h⟩ := max_le_iff.mp ht
  have a := cost_pos β P
  have b := vacuumCost_nonneg n β
  have e := (Real.log_le_iff_le_exp (div_pos (by linarith) hr)).mp h
  rw [div_le_iff₀ hr,mul_comm (Real.exp u)] at e
  rw [Real.exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith

theorem all_thresholds {I : Type} [Finite I] (P : I → Config n → Obs n) (β ε : ℝ) :
    ∀ᶠ u in atTop, 0 ≤ u ∧ ∀ i, enoughTime β ε (P i) ≤ u :=
  (eventually_ge_atTop 0).and (eventually_all.mpr fun _ => eventually_ge_atTop _)

#print axioms ThermalWords.enoughTime
#print axioms ThermalWords.enoughTime_nonneg
#print axioms ThermalWords.at_threshold
#print axioms ThermalWords.all_thresholds

end ThermalWords
end
