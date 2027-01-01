import ChargeLimit.GreenTail
import ChargeLimit.GreenDifferential

/-! The linear response uniquely minimizes the background Hessian over the affine space of perturbations. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma symmetry (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y Z : Field N) :
    hessian (action c s) X Y Z = hessian (action c s) X Z Y :=
  (L.ready hs hx).smooth.isSymmSndFDerivAt (by simp) Y Z

lemma orthogonal (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) (hz : Free Z) :
    hessian (action c s) X (L.response hs hx Y) Z = 0 := by
  rw [← block_eval _ _ hz,L.response_eq hs hx]
  simp [inner]

lemma splitting (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) (hz : Free Z) :
    diag (action c s) X (L.response hs hx Y + Z) =
      diag (action c s) X (L.response hs hx Y) + diag (action c s) X Z := by
  unfold diag
  rw [map_add (hessian (action c s) X),add_apply,map_add,map_add,
    L.symmetry hs hx Z (L.response hs hx Y),L.orthogonal hs hx Y hz,add_zero,zero_add]

theorem variational (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hd : Free (Z-Y)) :
    diag (action c s) X (L.response hs hx Y) + sq (Z - L.response hs hx Y)/128 ≤
      diag (action c s) X Z := by
  have he : Free (Z - L.response hs hx Y) := by
    simpa only [sub_sub_sub_cancel_right] using hd.sub (L.response_free hs hx Y)
  have ht := L.splitting hs hx Y he
  rw [add_sub_cancel] at ht
  rw [ht]
  exact add_le_add le_rfl (L.coercive hs hx he).1

end Bounds

end ChargeLimit.Chart
