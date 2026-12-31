import MassBridge.Shared

/-! The same two subsequences and reflection-positive outer limit serve every exactly centered ordered massless comparison and every ordinary representative of it. -/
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
variable {σ : Trajectory} {R' : Renormalization σ} {D₀ : Notes tr}

def AgreesAtZero (R : Renormalization tr) (D₀ : Notes tr) : Prop :=
  Submodule.span ℂ D₀.G = ⊤ ∧ MassComparisonO R (meanO R) (exactNotes D₀)

theorem FaceInputs.shared_limit (h : FaceInputs D) (g : Grid D) (f : FilledMass (actualNotes D)) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c ∧
      Reflection D (outer (readings (restore D)) p c) ∧
      ∀ D₀ : Notes tr, AgreesAtZero (restore D) D₀ →
        Shares D₀.R (readings (restore D)) p c ∧
        ∀ T : Renormalization (massless tr), Near (massless tr) (Xi.corrA T) (corrAO D₀.R) →
          ∃ s : LatticeGap.Selection T, s.p = p ∧ s.c = c ∧ s.S = outer (readings (restore D)) p c := by
  obtain ⟨p,c,hp,hc,b,r,_⟩ := h.limit g f
  refine ⟨p,c,hp,hc,b,r,fun D₀ q => ?_⟩
  have t := b.shares hp hc (compare_all q.1 q.2)
  exact ⟨t,fun _ => t.selected b hp hc⟩

theorem contact_match (q : Near tr (corrAO R) (corrAO R'))
    {T : Renormalization σ} (a : Near σ (Xi.corrA T) (corrAO R')) :
    Near tr (Xi.corrA T) (corrAO R) := by
  intro w v
  filter_upwards [q w v,a w v] with i r s
  have b := s.sub r
  rw [sub_zero] at b
  exact b.congr fun N => sub_sub_sub_cancel_right _ _ _

#print axioms MassBridge.AgreesAtZero
#print axioms MassBridge.FaceInputs.shared_limit
#print axioms MassBridge.contact_match

end MassBridge
end
