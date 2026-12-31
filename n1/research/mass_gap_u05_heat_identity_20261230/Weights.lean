import ThermalWords.LogCells
import ThermalWords.InsertionCells

/-! Local decomposition, exponential decay of dependence on distant links, and an exact site sum for the path response. -/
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
open XuGap.ActualU1AdmittedPolarityU01
open scoped ComplexOrder

def LocalWeights : Prop :=
  ∀ (n : ℕ) [NeZero n], EvenBox n → ∀ β β' u : ℝ, 0 ≤ u →
    (∀ (U : Config n), gaugeDensity β U ≠ 0 →
      (∑ x, logCell u x U) = Real.log (scalar U u) ∧
      (∀ d : ℕ, |actionChange β β' u U - actionCut β β' u d U| ≤ logBudget n d u) ∧
      (∀ V : Config n, gaugeDensity β' V ≠ 0 → ∀ l x, sameBall l x U V →
        |absoluteCell x U - absoluteCell x V| ≤ 96 * radius^(l+1))) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (x : Site n) (U V : Config n), sameBall d x U V →
      actionCell β β' u d x U = actionCell β β' u d x V) ∧
    (∀ (P : Config n → Obs n), P ∈ Good n → ∀ d : ℕ,
      localInsertion β β' u d P =
        ∑ x, influence β β' u d P (actionCell β β' u d x) ∧
      localInsertion β β' u d P = thermalMean β' u 0 P -
        nearRead β β' u d P / nearRead β β' u d (1 : Config n → Obs n))

theorem local_weights : LocalWeights := by
  intro n _ hn β β' u hu
  exact ⟨fun _ s => ⟨total_log hn s _,error_action hn s hu β',fun _ v _ _ e =>
    absolute_decay s v e⟩,fun _ hd _ _ _ e => density_local hd e _ _ _,
    fun _ p _ => ⟨site_insertion hn p _ _ _ _,local_integral hn p _ _ _ _⟩⟩

#print axioms ThermalWords.LocalWeights
#print axioms ThermalWords.local_weights

end ThermalWords
end
