import SeaGeometry.Bilinear
import SeaGeometry.Stretch
import SeaGeometry.Neighbors

/-! Inputs for one fixed measured route list. The small bound is only requested on a literal isolated traversal of one of the two paths. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {ι : Type*} {I : Finset ι} {k : Label s.reference.geometry.n}
    {p : ι → Route k.1} {D R B : ℕ} {N F : ℝ}

def entry (s : ActualU1ResidualStage) (k : Label s.reference.geometry.n)
    (p : ι → Route k.1) (i j : ι) : ℂ := balanced s (ray k (p i)) (ray k (p j))

structure SignedBounds (s : ActualU1ResidualStage) (k : Label s.reference.geometry.n)
    (I : Finset ι) (p : ι → Route k.1) (D R : ℕ) (N F : ℝ) : Prop where
  near : ∀ i ∈ I, ∀ j ∈ I, tube R (p i).stop (p j).stop → ‖entry s k p i j‖ ≤ N
  far : ∀ i ∈ I, ∀ j ∈ I, ¬tube R (p i).stop (p j).stop →
    traversal D (p i).path (p j).path → ‖entry s k p i j‖ ≤ F

include hs in
theorem of_orders
    (hn : ∀ i ∈ I, ∀ j ∈ I, tube R (p i).stop (p j).stop →
      ‖physical s (ray k (p i)) (ray k (p j))‖ ≤ N)
    (hf : ∀ i ∈ I, ∀ j ∈ I, ¬tube R (p i).stop (p j).stop →
      traversal D (p i).path (p j).path →
      ‖physical s (ray k (p i)) (ray k (p j))‖ ≤ F ∧
      ‖physical s (ray k (p j)) (ray k (p i))‖ ≤ F) :
    SignedBounds s k I p D R N F where
  near i hi j hj h := of_two_orders hs (hn i hi j hj h) (hn j hj i hi (tube_flip.mp h))
  far i hi j hj h ht := of_two_orders hs (hf i hi j hj h ht).1 (hf i hi j hj h ht).2

theorem entry_far (h : SignedBounds s k I p D R N F)
    (hp : ∀ i ∈ I, shortest (p i).path) (hr : 4*D ≤ R)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hf : ¬tube R (p i).stop (p j).stop) :
    ‖entry s k p i j‖ ≤ F := by
  rcases either_order (hp i hi) (hp j hj) hr hf with h₁|h₂
  · exact h.far i hi j hj hf h₁
  · rw [entry,flip_norm]
    exact h.far j hj i hi (mt tube_flip.mp hf) h₂

theorem row_bound (h : SignedBounds s k I p D R N F) (hF : 0 ≤ F)
    (hp : ∀ i ∈ I, shortest (p i).path) (hr : 4*D ≤ R)
    (ho : occupancy I (fun i => (p i).stop) B) {i : ι} (hi : i ∈ I) :
    ∑ j ∈ I, ‖entry s k p i j‖ ≤ cap s.reference.geometry.n B R N F :=
  row_cap (x:=(p i).stop) ho hF (h.near i hi) fun _ hj => entry_far h hp hr hi hj

#print axioms XuGap.SeaGeometry.entry
#print axioms XuGap.SeaGeometry.SignedBounds
#print axioms XuGap.SeaGeometry.of_orders
#print axioms XuGap.SeaGeometry.entry_far
#print axioms XuGap.SeaGeometry.row_bound

end XuGap.SeaGeometry
