import ThermalWords.Scaling

/-! Exact sum over sites of signed connected responses along a common path. Constants independent of the links can be subtracted locally. -/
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
variable {M K : Config n → ℝ} {ι : Type}

def influence (β β' u : ℝ) (d : ℕ) (P : Config n → Obs n) (M : Config n → ℝ) :=
  connected β (actionCut β β' u d) (nearby β β' u d P) (nearVac n β β' u d) M

theorem influence_sum (hn : EvenBox n) (p : P ∈ Good n) (β β' u : ℝ) (d : ℕ)
    (s : Finset ι) {J : ι → Config n → ℝ} (h : ∀ i ∈ s, Continuous (J i)) :
    influence β β' u d P (fun U => ∑ i ∈ s, J i U) =
      ∑ i ∈ s, influence β β' u d P (J i) :=
  connected_sum (cut_cont _ _ _ _ _) (near_cont p _ _ _ _) (nearVac_cont _ _ _ _ _)
    (adjusted_ne hn _ _ _ _) s h

theorem influence_shift (hn : EvenBox n) (p : P ∈ Good n) (β β' u : ℝ) (d : ℕ)
    (h : Continuous M) (c : ℝ) :
    influence β β' u d P (fun U => M U + c) = influence β β' u d P M :=
  connected_shift (cut_cont _ _ _ _ _) (near_cont p _ _ _ _) (nearVac_cont _ _ _ _ _)
    (adjusted_ne hn _ _ _ _) h c

theorem site_insertion (hn : EvenBox n) (p : P ∈ Good n) (β β' u : ℝ) (d : ℕ) :
    localInsertion β β' u d P =
      ∑ x, influence β β' u d P (actionCell β β' u d x) := by
  change influence β β' u d P (actionCut β β' u d) = _
  have e : actionCut β β' u d = fun U : Config n => ∑ x, actionCell β β' u d x U :=
    funext (action_cells _ _ _ _)
  rw [e]
  exact influence_sum hn p _ _ _ _ _ (fun i _ => density_cont _ _ _ _ i)

#print axioms ThermalWords.influence
#print axioms ThermalWords.influence_sum
#print axioms ThermalWords.influence_shift
#print axioms ThermalWords.site_insertion

end ThermalWords
end
