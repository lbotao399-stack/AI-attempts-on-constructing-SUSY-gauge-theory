import ThermalWords.Tally

/-! Explicit cutoff-dependent heat time and degree, chosen simultaneously over any finite list of packets. -/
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

def resolution (β r : ℝ) (P : Config n → Obs n) :=
  max 0 (Real.log (1 + 10*(pairCount n:ℝ) + tally β P/r))

theorem resolved {r : ℝ} (h : 0 < r) (ht : resolution β r P ≤ u) :
    0 ≤ u ∧ smallHeatError n u ∧ tally β P * Real.exp (-u) ≤ r := by
  have a := tally_nonneg β P
  obtain ⟨hp,b⟩ := max_le_iff.mp ht
  rw [Real.log_le_iff_le_exp (by positivity)] at b
  have g := div_nonneg a h.le
  have j : 10*(pairCount n:ℝ) ≤ Real.exp u := by linarith
  have l : tally β P/r ≤ Real.exp u := by
    have p : 0 ≤ (pairCount n:ℝ) := by positivity
    linarith
  refine ⟨hp,?_,?_⟩
  · rw [smallHeatError,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ h).mp l

def resolves (β r u : ℝ) (d : ℕ) (P : Config n → Obs n) : Prop :=
  1 ≤ d ∧ deep u d ∧ resolution β r (1 : Config n → Obs n) ≤ u ∧ resolution β r P ≤ u

theorem common_resolution {I : Type} [Finite I] (P : I → Config n → Obs n) (β r : ℝ) :
    ∀ᶠ u in atTop, ∀ᶠ d in atTop, ∀ i, resolves β r u d (P i) := by
  have t := eventually_all.mpr fun i => eventually_ge_atTop (resolution β r (P i))
  filter_upwards [t,eventually_ge_atTop (resolution β r (1 : Config n → Obs n))] with u hu hv
  filter_upwards [enough_degree u] with d hd i
  exact ⟨hd.1,hd.2,hv,hu i⟩

#print axioms ThermalWords.resolution
#print axioms ThermalWords.resolved
#print axioms ThermalWords.resolves
#print axioms ThermalWords.common_resolution

end ThermalWords
end
