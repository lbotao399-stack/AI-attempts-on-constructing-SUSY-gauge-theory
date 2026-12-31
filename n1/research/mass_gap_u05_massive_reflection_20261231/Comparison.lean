import MassBridge.Factor

/-! Use Ordered.MassComparisonO on the exact one-point subtractions at their respective masses. The large period may depend on a word. -/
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

def Matched (R : Renormalization tr) (R' : Renormalization σ)
    (V : Fin k → Label) (f : Tests k) : Prop :=
  ∀ᶠ i in atTop, Tendsto (fun N => readings R i N k V f - readings R' i N k V f) atTop (𝓝 0)

theorem compare_generators (h : MassComparisonO R (meanO R) (exactNotes D₀))
    (V : Fin k → Label) (e : ∀ j, V j ∈ D₀.G) (a : OffDiagonal f) :
    Matched R D₀.R V f := by
  classical
  obtain ⟨ρ,ε,p,q⟩ := a
  let A := Finset.univ.image V
  have z : ∀ j, V j ∈ A := fun j => Finset.mem_image_of_mem V (Finset.mem_univ j)
  have y : ∀ v ∈ A, v ∈ D₀.G := by
    intro v u
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp u
    exact e j
  obtain ⟨r,t⟩ := h A k ρ ε y p
  obtain ⟨g,hg,hg1,c,rfl⟩ := factor_apart r q zero_lt_one
  have u := apart_unit z hg hg1
  filter_upwards [t] with i h
  apply undo_scale
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h _ (half_pos hη)] with N b
  rw [dist_zero_right]
  exact lt_of_le_of_lt (b _ u) (half_lt_self hη)

#print axioms MassBridge.Matched
#print axioms MassBridge.compare_generators

end MassBridge
end
