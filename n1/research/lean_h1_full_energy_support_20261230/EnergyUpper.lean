import EnergySections
import EnergyRay

/-!
# A positive-energy vector measure sees a whole upper ray after boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem upper_null (A : LorentzAction S L) {s : Set ℝ} (hs : MeasurableSet s)
    (z : ∀ x : H, S.μ x (Prod.fst ⁻¹' s) = 0) (x : H) :
    ∀ᵐ p ∂S.μ x, 0 < p.1 → volume (s ∩ Ioi p.1) = 0 := by
  let n : Spatial := EuclideanSpace.single 0 (1:ℝ)
  have hn : ‖n‖ = 1 := by simp [n]
  filter_upwards [ray_sections A hs z n hn x,
    ray_sections A hs z (-n) (by rw [norm_neg, hn]) x] with p h k
  intro hp
  have pick (q : Spatial) (hq : ⟪p.2,q⟫_ℝ ≤ 0)
      (v : volume {u : ℝ | 0 < u ∧ (rapidityMap q u p).1 ∈ s} = 0) :
      volume (s ∩ Ioi p.1) = 0 := by
    have out := ray_null (p.1 - ⟪p.2,q⟫_ℝ) (p.1 + ⟪p.2,q⟫_ℝ) (by linarith) (s := s) v
    rwa [show (p.1 - ⟪p.2,q⟫_ℝ + (p.1 + ⟪p.2,q⟫_ℝ))/2 = p.1 by ring] at out
  rcases le_total ⟪p.2,n⟫_ℝ 0 with a|a
  · exact pick n a h
  · exact pick (-n) (by rw [inner_neg_right];exact neg_nonpos.mpr a) k

#print axioms GoT.Energy.upper_null
end GoT.Energy
