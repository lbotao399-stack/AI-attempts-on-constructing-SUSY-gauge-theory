import MassBridge.Bounds

/-! A single set of hypotheses on the original mass trajectory for the two actual compactness bounds and a joint cutoff-then-period selection. -/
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
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}

structure Inputs (D : Notes tr) (z : Constants) (R : Renormalization tr)
    (y : ℕ → ℕ → Label → Test → ℂ) : Prop where
  grid : Grid D
  conventions : Conventions D
  fields : NumberData D z
  faces : Interface D z
  filled : FilledMass D
  contacts : Price R y D

theorem Inputs.bounds (h : Inputs D z R y) : FixedPeriodBound R ∧ LimitBound R :=
  massive_bounds h.grid h.conventions (grid_move h.grid h.fields)
    (pair_positive h.conventions h.fields h.faces) h.filled h.contacts

theorem Inputs.selection (h : Inputs D z R y) : Nonempty (LatticeGap.Selection R) :=
  LatticeDag.selection_of_bounds R h.bounds.1 h.bounds.2

theorem choose_from_contacts (g : Grid D) (v : Conventions D) (p : NumberData D z)
    (fx : Interface D z) (b : FilledMass D) (h : ContactIsLowerN D.G R y (restore D) D.z) :
    Nonempty (LatticeGap.Selection R) :=
  Inputs.selection ⟨g,v,p,fx,b,contact_price h⟩

#print axioms MassBridge.Inputs
#print axioms MassBridge.Inputs.bounds
#print axioms MassBridge.Inputs.selection
#print axioms MassBridge.choose_from_contacts

end MassBridge
end
