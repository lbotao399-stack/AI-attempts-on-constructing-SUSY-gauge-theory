import MassBridge.OuterPositive

/-! Joint compactness and exact reflection positivity for the actual positive residual sea. Every pointwise contact representative shares the selected limit. -/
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}

structure FaceInputs (D : Notes tr) : Prop where
  conventions : Conventions D
  covariance : Covariant D.R
  label : ∀ μ V, D.θ μ V = lrefl (μ-1) V
  faces : ∀ᶠ i in atTop, Floor tr i ∧ FaceCondition (actualNotes D) i

theorem FaceInputs.periods (h : FaceInputs D) : ∀ᶠ i in atTop, WholePeriod D i :=
  h.faces.mono fun _ t => all_period t.1 h.covariance h.label h.conventions t.2

theorem FaceInputs.native (h : FaceInputs D) (g : Grid D)
    (f : FilledMass (actualNotes D)) : Native D :=
  ⟨g,h.conventions,h.covariance,h.label,h.faces.mono fun _ t =>
    ⟨t.1,fun μ δ e => t.2 μ δ e 2⟩,f⟩

theorem FaceInputs.limit (h : FaceInputs D) (g : Grid D) (f : FilledMass (actualNotes D)) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c ∧
      Reflection D (outer (readings (restore D)) p c) ∧
      ∀ R : Renormalization tr, Near tr (Xi.corrA R) (corrAO (restore D)) →
        Joint R (readings (restore D)) p c ∧
        ∃ s : LatticeGap.Selection R, s.p = p ∧ s.c = c ∧ s.S = outer (readings (restore D)) p c := by
  obtain ⟨p,c,hp,hc,b,u⟩ := (h.native g f).common
  exact ⟨p,c,hp,hc,b,b.positive hp hc h.periods,u⟩

#print axioms MassBridge.FaceInputs
#print axioms MassBridge.FaceInputs.periods
#print axioms MassBridge.FaceInputs.native
#print axioms MassBridge.FaceInputs.limit

end MassBridge
end
