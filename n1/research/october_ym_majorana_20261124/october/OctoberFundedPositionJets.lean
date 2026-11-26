-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.ConstructionRun
import YM.FullVolume.Literal

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Filter Lattice Cells Wilson FullVolume

/-- Every normalized forward difference of a bounded label row has one root
price at each sufficiently fine budget level. The price controls all periods,
compatible checkerboards, cells, and positions with the stated margin. -/
theorem funded_position_jet_root {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b)
    {d : ℕ} (w : Bid.Rowe (Independent.fundedRun hG hb).family d)
    {B : ℝ} (hw : ∀ᶠ i in FullVolume.mesh, ‖w i‖ ≤ B) (axes : List Axis) :
    let C := (Independent.fundedRun hG hb).family
    let F := FullVolume.hops (Bid.upper C w) axes
    ∃ price : ℕ → ℝ, ∀ᶠ k in atTop, ∀ᶠ N in atTop, ∀ p : ℕ,
      ∃ hk : k ≤ N, ∀ T : Tiling (C.side N p), Cells.span C.S hk p ∣ T.side.val →
        ∀ (v : T.Cell) (y : Lattice.Site (C.side N p)), y ∈ T.margin v (3 * Cells.span C.S hk p) →
          ∃ Q : Config G (C.side N p) → ℂ,
            T.copy v Q = F N p y ∧ Interior (T.chamber 0) Q ∧
              T.rootTest (C.beta N p) Q ≤ price k := by
  let R := Independent.fundedRun hG hb
  let C := R.family
  let F := FullVolume.hops (Bid.upper C w) axes
  obtain ⟨price, paid⟩ := R.financed hG d (w := w) hw axes
  obtain ⟨_, placements⟩ := paid.1
  refine ⟨price, paid.2.mono fun k centered => ?_⟩
  filter_upwards [FullVolume.late.mp (centered.and placements)] with N cutoff
  intro p
  obtain ⟨⟨hk, inside, bound⟩, placement⟩ := cutoff p
  refine ⟨hk, fun T divides v y margin => ?_⟩
  exact FullVolume.staff T F R.makes divides placement.translates v y margin inside bound

end YM.OctoberReview
#print axioms YM.OctoberReview.funded_position_jet_root
