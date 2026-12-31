import BoundaryWords.Schedule

/-! A signed lower bound on the sum over the interface at each positive frequency replaces the matrix comparison. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}
variable {c : Fin k → ℂ} {ε : ℝ}

def Deficit (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∃ᶠ l in atTop, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ᶠ N in atTop,
    NegativeBudget (atTime D i μ W c l N) (μ-1)
      (depthFor (heatTime tr l N)) (cellBudget tr C ε N)

def Cells (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∃ᶠ l in atTop, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ᶠ N in atTop,
    SiteBudget (atTime D i μ W c l N) (μ-1)
      (depthFor (heatTime tr l N)) (cellBudget tr C ε N)

theorem Cells.deficit (h : Cells D i μ W) : Deficit D i μ W := by
  intro c
  refine (h c).mono fun l e => ?_
  obtain ⟨C,ε,p,g,t⟩ := e
  refine ⟨C,ε,p,g,?_⟩
  filter_upwards [t,boxes tr i] with N a hn
  exact a.total hn (time_probe hn D μ W c l) (budget_nn tr p ε N)

theorem Deficit.upper (h : Deficit D i μ W) : UpperResponse D i μ W := by
  intro c r hr _
  refine (h c).mono fun l e => ?_
  obtain ⟨C,ε,p,g,t⟩ := e
  filter_upwards [t,boxes tr i,time_nonneg tr,(area_cost tr i l C g).eventually (gt_mem_nhds hr)]
    with N a hn y b
  rw [log_impact]
  exact (a.estimate (time_probe hn D μ W c l) (budget_nn tr p ε N) (y l)).trans b.le

#print axioms BoundaryWords.Deficit
#print axioms BoundaryWords.Cells
#print axioms BoundaryWords.Cells.deficit
#print axioms BoundaryWords.Deficit.upper

end BoundaryWords
end
