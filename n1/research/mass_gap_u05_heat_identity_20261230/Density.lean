import ThermalWords.Cells

/-! The comparison insertion is a finite sum of local action densities. Both terms have their original normalization. -/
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

def squareCell (x : Site n) (U : Config n) :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then traceReal (plaquette U x μ ν) / 2 else 0

def actionCell (β β' u : ℝ) (d : ℕ) (x : Site n) (U : Config n) :=
  (β' - β) * squareCell x U + u/2 * cutCell d x U

theorem action_cells (β β' u : ℝ) (d : ℕ) (U : Config n) :
    actionCut β β' u d U = ∑ x, actionCell β β' u d x U := by
  rw [actionCut,trace_sum]
  simp only [actionCell,plaquetteTotal,squareCell,Finset.sum_add_distrib,Finset.mul_sum]

theorem square_local (h : sameBall 1 x U V) : squareCell x U = squareCell x V := by
  have hs (μ : Fin 4) := (h.step (y:=advance x μ) (Or.inr ⟨μ,Or.inl rfl⟩)).here
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  simp only [plaquette,h.here,hs]

theorem density_local (hd : 1 ≤ d) (h : sameBall d x U V) (β β' u : ℝ) :
    actionCell β β' u d x U = actionCell β β' u d x V := by
  rw [actionCell,actionCell,square_local (h.shrink hd),cut_local h]

#print axioms ThermalWords.squareCell
#print axioms ThermalWords.actionCell
#print axioms ThermalWords.action_cells
#print axioms ThermalWords.square_local
#print axioms ThermalWords.density_local

end ThermalWords
end
