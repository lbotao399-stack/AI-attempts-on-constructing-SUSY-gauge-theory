import MassLift.BoxControl
import MassLift.Mesh

/-! Lattice translation in the spin bundle, with moving test functions only inside the reference box. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

/-- Words on the covering space. The lift must include the spin sign
when a field has crossed a period. Only simultaneous microscopic
translations are assumed. Inside the box the integral is the original one. -/
structure Lifted (D : Notes tr) (i : ℕ) (Z : ℕ → Word → ℂ) : Prop where
  interior : ∀ (labels : List Label) (δ : ℝ), 0 < δ → ∀ᶠ N in atTop, ∀ w : Word,
    w.map Prod.fst = labels → Inside tr i δ w → Z N w = wordVal D.R D.z i N w
  micro : ∀ (labels : List Label), ∀ᶠ N in atTop, ∀ w : Word, w.map Prod.fst = labels →
    ∀ q, Z N (w.map (shiftM (MassLift.micro tr N q))) = Z N w

theorem lifted_compare {i : ℕ} {Z : ℕ → Word → ℂ}
    (u : testLinear D.z) (h : Lifted D i Z) (b : BoxControl D i)
    {w : Word} {δ : ℝ} (hδ : 0 < δ) (hin : Inside tr i δ w)
    (hs : w.Pairwise (Sep δ)) (v : E4) :
    Tendsto (fun N => Z N (w.map (shiftM v)) - wordVal D.R D.z i N w)
      atTop (𝓝 0) := by
  have hv := vanish_shift tr v
  apply (box_continuity u b hδ hin hs hv).congr'
  filter_upwards [h.interior (w.map Prod.fst) (δ/2) (by positivity),
    h.micro (w.map Prod.fst), hv.eventually (ge_mem_nhds (show 0 < δ/4 by positivity))]
    with N agree step hn
  obtain ⟨e,a,_⟩ := perturbed hδ hin hs
    (shift_all (show ‖remainderAt tr N v‖ ≤ δ/4 from hn) w)
  have eq := step _ e (snap tr N v)
  rw [shift_join,agree _ e a] at eq
  simp only [eq]

#print axioms MassLift.Lifted
#print axioms MassLift.lifted_compare

end MassLift
end
