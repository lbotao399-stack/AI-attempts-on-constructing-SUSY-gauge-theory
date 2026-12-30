import SeaGeometry.SignedBounds

/-! The integrated price at a single root. The diagonal is real and the endpoint cross terms are retained through the integral. -/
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

include hs in
theorem packet_identity (k : Label s.reference.geometry.n)
    (I : Finset ι) (p : ι → Route k.1) (c : ι → ℂ) :
    budget s (packet k I c p) =
      (∑ i ∈ I, ∑ j ∈ I, c i * star (c j) * entry s k p i j).re := by
  have hc : ∀ i, Continuous (ray k (p i)) := fun i => ray_cont _
  rw [← diagonal hs (packet_cont I c p)]
  unfold packet
  rw [expand hs I I hc hc]
  rfl

include hs in
theorem packet_bound (h : SignedBounds s k I p D R N F)
    (hF : 0 ≤ F) (hp : ∀ i ∈ I, shortest (p i).path) (hr : 4*D ≤ R)
    (ho : occupancy I (fun i => (p i).stop) B) (c : ι → ℂ) :
    budget s (packet k I c p) ≤
      (∑ i ∈ I, ‖c i‖ ^ 2) * cap s.reference.geometry.n B R N F := by
  rw [packet_identity hs]
  exact real_bound (entry s k p) (fun _ _ => flip_norm _ _)
    (fun _ hi => row_bound h hF hp hr ho hi) c

theorem cap_nonneg (n B R : ℕ) (N : ℝ) {F : ℝ} (hF : 0 ≤ F) : 0 ≤ cap n B R N F := by
  unfold cap
  positivity

include hs in
theorem unit_packet (h : SignedBounds s k I p D R N F)
    (hF : 0 ≤ F) (hp : ∀ i ∈ I, monotone (p i).path) (hr : 4*D ≤ R)
    (ho : occupancy I (fun i => (p i).stop) B) {c : ι → ℂ}
    (hc : ∑ i ∈ I, ‖c i‖ ^ 2 ≤ 1) :
    budget s (packet k I c p) ≤ cap s.reference.geometry.n B R N F := by
  exact (packet_bound hs h hF (fun i hi => monotone_shortest (hp i hi)) hr ho c).trans
    (mul_le_of_le_one_left (cap_nonneg _ _ _ _ hF) hc)

#print axioms XuGap.SeaGeometry.packet_identity
#print axioms XuGap.SeaGeometry.packet_bound
#print axioms XuGap.SeaGeometry.cap_nonneg
#print axioms XuGap.SeaGeometry.unit_packet

end XuGap.SeaGeometry
