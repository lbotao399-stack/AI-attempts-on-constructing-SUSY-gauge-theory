import MassLift.Telescoping

/-! Continuity at one fixed period, for contiguous products in their given order. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

/-- A fixed-period input before any positivity or volume argument.
The constants and onset can depend on the period, labels and margin. -/
def BoxControl (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (labels : List Label) (δ : ℝ), 0 < δ → ∃ (B : ℝ) (r : ℕ), 0 ≤ B ∧
    ∀ᶠ N in atTop, ∀ w : Word, w.map Prod.fst = labels → Inside tr i δ w →
      w.Pairwise (Sep δ) → ‖wordVal D.R D.z i N w‖ ≤ B * amount r w

theorem box_continuity {i : ℕ} (u : testLinear D.z) (b : BoxControl D i) {w : Word}
    {δ : ℝ} (hδ : 0 < δ) (hin : Inside tr i δ w) (hs : w.Pairwise (Sep δ))
    {v : ℕ → E4} (hv : Tendsto (fun N => ‖v N‖) atTop (𝓝 0)) :
    Tendsto (fun N => wordVal D.R D.z i N (w.map (shiftM (v N))) - wordVal D.R D.z i N w)
      atTop (𝓝 0) := by
  obtain ⟨B,r,hB,h⟩ := b (w.map Prod.fst) (δ/2) (by positivity)
  refine squeeze_zero_norm' ?_
    (show Tendsto (fun N => B * w.length * amount (r+1) w * ‖v N‖) atTop (𝓝 0) by
      simpa using hv.const_mul (B * w.length * amount (r+1) w))
  filter_upwards [h,hv.eventually (ge_mem_nhds (show 0 < δ/4 by positivity))] with N hb hn
  refine telescoping (increment_slot u _ _) (show ‖v N‖ ≤ δ/4 from hn) hB ?_
  intro t ht
  obtain ⟨e,a,g⟩ := perturbed hδ hin hs ht
  exact hb _ e a g

#print axioms MassLift.BoxControl
#print axioms MassLift.box_continuity

end MassLift
end
