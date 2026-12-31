import MassBridge.ZeroPeriod

/-! One subsequence for both seas and all pointwise ordinary representatives at once. Neither comparison is used to choose a cutoff or a period. -/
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

def OrdinaryAt (R : Renormalization tr) (X : XuGap.CommonOS.ArrayOf Label)
    (p c : ℕ → ℕ) : Prop :=
  ∀ T : Renormalization tr, Near tr (Xi.corrA T) (corrAO R) →
    Joint T X p c ∧ ∃ s : LatticeGap.Selection T, s.p = p ∧ s.c = c ∧ s.S = outer X p c

theorem FaceInputs.together (h : FaceInputs D) (g : Grid D) (f : FilledMass (actualNotes D)) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c ∧
      Reflection D (outer (readings (restore D)) p c) ∧
      OrdinaryAt (restore D) (readings (restore D)) p c ∧
      ∀ D₀ : Notes tr, AgreesAtZero (restore D) D₀ →
        Shares D₀.R (readings (restore D)) p c ∧
        OrdinaryAt D₀.R (readings (restore D)) p c := by
  obtain ⟨p,c,hp,hc,b,r,u⟩ := h.limit g f
  refine ⟨p,c,hp,hc,b,r,u,fun D₀ q => ?_⟩
  have t := b.shares hp hc (compare_all q.1 q.2)
  exact ⟨t,fun _ a => ⟨t.joint hp hc a,t.selected b hp hc a⟩⟩

#print axioms MassBridge.OrdinaryAt
#print axioms MassBridge.FaceInputs.together

end MassBridge
end
