import MassBridge.Normalize

/-! Physical input to joint convergence of the ordered lattice functions. All bounds below use the actual mass. -/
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
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}

structure Native (D : Notes tr) : Prop where
  grid : Grid D
  conventions : Conventions D
  covariance : Covariant D.R
  label : ∀ μ V, D.θ μ V = lrefl (μ-1) V
  faces : ∀ᶠ i in atTop, Floor tr i ∧ PairFaces (actualNotes D) i
  filled : FilledMass (actualNotes D)

theorem ActualInputs.native (h : ActualInputs D R y) : Native D :=
  ⟨h.grid,h.conventions,h.covariance,h.label,h.faces,h.filled⟩

theorem Native.positive (h : Native D) : PairPositive (actualNotes D) := by
  refine pair_positive (actual_conventions h.conventions)
    (actual_numbers h.covariance h.label) ?_
  filter_upwards [h.faces] with i a
  exact ⟨a.1,actual_powers a.1 (restore D),a.2⟩

theorem Native.words (h : Native D) (𝓥 : Finset Label) (e : ∀ V ∈ 𝓥, V ∈ D.G)
    (v : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥) (k : ℕ) (ρ ε : ℝ) (he : 0 < ε) :
    ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop,
        ‖corrAO (restore D) i N w‖ ≤ K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖corrAO (restore D) i N w‖ ≤ C :=
  ordered_word_bounds (actual_grid h.grid) (actual_conventions h.conventions)
    (grid_move (actual_grid h.grid) (actual_numbers h.covariance h.label))
    h.positive h.filled 𝓥 e v k ρ ε he

#print axioms MassBridge.Native
#print axioms MassBridge.ActualInputs.native
#print axioms MassBridge.Native.positive
#print axioms MassBridge.Native.words

end MassBridge
end
