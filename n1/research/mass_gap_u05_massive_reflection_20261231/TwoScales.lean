import MassBridge.Cutoffs

/-! At fixed support distance the first bound is uniform in tests on each torus. The second is a common bound on limits of individual readings. -/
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

def TwoScales (X : ArrayOf Label) (V : Fin k → Label) : Prop :=
  ∀ ρ ε : ℝ, 0 < ε → ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
    (∀ f, Apart ρ ε f → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖X i N k V f‖ ≤ A * semi s f + η) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f, Apart ρ ε f → ‖X i N k V f‖ ≤ C * semi s f

theorem region_bound {B : Set Label} {V : Fin k → B} (hc : StrictMono c)
    (h : ReadyAt B X c) (u : TwoScales X (fun j => V j)) {b : CoverCode k}
    (he : 0 < ε) (hb : ∀ f, Fits (region b) f → Apart ρ ε f) :
    (∀ᶠ i in atTop, ConvergesOn X c i (fun j => V j) b) ∧
      Control (region b) (fun i => XuGap.CommonOS.box X c i k (fun j => V j)) := by
  obtain ⟨A,s,_,t⟩ := u ρ ε he
  have a : ∀ᶠ i in atTop, ConvergesOn X c i (fun j => V j) b := by
    filter_upwards [t] with i z
    obtain ⟨C,_,v⟩ := z.2
    exact h i k V b ⟨C,s,v.mono fun _ e f hf => e f (hb f hf)⟩
  refine ⟨a,A,s,?_⟩
  filter_upwards [t,a] with i t e f hf
  apply le_of_forall_pos_le_add
  intro η hη
  exact le_of_tendsto (e f hf).norm (hc.tendsto_atTop.eventually (t.1 f (hb f hf) η hη))

#print axioms MassBridge.TwoScales
#print axioms MassBridge.region_bound

end MassBridge
end
