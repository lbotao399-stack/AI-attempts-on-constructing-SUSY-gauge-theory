import MassBridge.Transfer

/-! The pointwise transfer also works for an independent selection. No claim of uniformity over all torus families at one fixed period is needed. -/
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

theorem FaceInputs.representative (h : FaceInputs D)
    (a : Near tr (Xi.corrA R') (corrAO (restore D)))
    (s : LatticeGap.Selection R') (W : Fin k → Word) (hw : ∀ j, FieldNodes.Positive (W j)) :
    Gram (schwingerMatrix D s.S 0 W) := by
  obtain ⟨B,b⟩ := selected_time s
  have t : PairedLimit D s.p s.c B s.S 0 W := by
    intro x y
    have g := time_doubled D (hw x) (hw y)
    obtain ⟨u,v⟩ := b _ g
    refine ⟨?_,v⟩
    filter_upwards [u,s.hp.tendsto_atTop.eventually (a _ (time_separated g))] with i e f
    have q := e.sub (f.comp s.hc.tendsto_atTop)
    rw [sub_zero] at q
    exact q.congr fun N => sub_sub_cancel _ _
  exact cone_limit s.hp s.hc t (eventually_cone h.periods fun j => time_upper (hw j))

theorem FaceInputs.zero_time (h : FaceInputs D) (q : AgreesAtZero (restore D) D₀)
    {T : Renormalization (massless tr)} (a : Near (massless tr) (Xi.corrA T) (corrAO D₀.R))
    (s : LatticeGap.Selection T) (W : Fin k → Word) (hw : ∀ j, FieldNodes.Positive (W j)) :
    Gram (schwingerMatrix D s.S 0 W) :=
  h.representative (contact_match (compare_all q.1 q.2) a) s W hw

#print axioms MassBridge.FaceInputs.representative
#print axioms MassBridge.FaceInputs.zero_time

end MassBridge
end
