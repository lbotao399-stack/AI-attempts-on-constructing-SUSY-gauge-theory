import MassBridge.ActualMean

/-! Concrete version for the exact nonzero-mass means. The scalar coefficients and their estimates are constructed internally. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}

structure ActualInputs (D : Notes tr) (R : Renormalization tr)
    (y : ℕ → ℕ → Label → Test → ℂ) : Prop where
  grid : Grid D
  conventions : Conventions D
  covariance : Covariant D.R
  label : ∀ μ V, D.θ μ V = lrefl (μ-1) V
  faces : ∀ᶠ i in atTop, Floor tr i ∧ PairFaces (actualNotes D) i
  filled : FilledMass (actualNotes D)
  contacts : Price R y (actualNotes D)

theorem ActualInputs.inputs (h : ActualInputs D R y) :
    Inputs (actualNotes D) (exactNumbers (restore D)) R y := by
  refine ⟨actual_grid h.grid,actual_conventions h.conventions,actual_numbers h.covariance h.label,
    ?_,h.filled,h.contacts⟩
  filter_upwards [h.faces] with i a
  exact ⟨a.1,actual_powers a.1 (restore D),a.2⟩

theorem ActualInputs.bounds (h : ActualInputs D R y) : FixedPeriodBound R ∧ LimitBound R :=
  h.inputs.bounds

theorem ActualInputs.selection (h : ActualInputs D R y) : Nonempty (LatticeGap.Selection R) :=
  h.inputs.selection

#print axioms MassBridge.ActualInputs
#print axioms MassBridge.ActualInputs.inputs
#print axioms MassBridge.ActualInputs.bounds
#print axioms MassBridge.ActualInputs.selection

end MassBridge
end
