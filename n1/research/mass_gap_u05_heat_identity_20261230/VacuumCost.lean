import ThermalWords.Budget
import ThermalWords.GaugeCriterion

/-! An explicit smoothing error for the zero-source denominator, uniform in the ordinary gauge coupling. -/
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

def vacuumCost (n : ℕ) [NeZero n] (β : ℝ) := gaugeMass n β * (pairCount n:ℝ)

theorem vacuumCost_nonneg (n : ℕ) [NeZero n] (β : ℝ) : 0 ≤ vacuumCost n β :=
  mul_nonneg (mass_nonneg n β) (Nat.cast_nonneg _)

theorem vacuum_error (n : ℕ) [NeZero n] (β : ℝ) (hu : 0 ≤ u) :
    ‖linkRead β (emptyValue n u 0) - denominator (n:=n) β 0‖ ≤
      vacuumCost n β * Real.exp (-u) := by
  have a := integration_error (good_one n) (vacuum_size n) β hu (m:=0) (by simp)
  rw [sharp_one] at a
  simpa only [vacuumCost,mul_assoc,sub_zero,abs_one,one_mul] using a

theorem source_error (g : P ∈ Good n) (β : ℝ) (hu : 0 ≤ u) :
    ‖linkRead β (softValue P u 0) - linkRead β (sharpValue P 0)‖ ≤ cost β P * Real.exp (-u) := by
  simpa only [sub_zero,abs_one,one_mul] using cost_error g β hu (m:=0) (by simp)

def insertion (β β' u : ℝ) (P : Config n → Obs n) :=
  ∫ s in (0:ℝ)..1, responseAt β β' u 0 P s

theorem signed_error (he : Even n) (g : P ∈ Good n) (β β' : ℝ) (hu : 0 ≤ u) :
    ‖linkRead β (sharpValue P 0) - denominator (n:=n) β 0 * thermalMean β' u 0 P‖ ≤
      cost β P * Real.exp (-u) + vacuumCost n β * Real.exp (-u) * ‖thermalMean β' u 0 P‖ +
      ‖linkRead β (emptyValue n u 0)‖ * ‖insertion β β' u P‖ := by
  rw [insertion,between he g β β' u le_rfl zero_le_one]
  exact three_errors (soft_sub he P β u le_rfl zero_le_one) (source_error g β hu)
    (vacuum_error n β hu) le_rfl

#print axioms ThermalWords.vacuumCost
#print axioms ThermalWords.vacuumCost_nonneg
#print axioms ThermalWords.vacuum_error
#print axioms ThermalWords.source_error
#print axioms ThermalWords.insertion
#print axioms ThermalWords.signed_error

end ThermalWords
end
