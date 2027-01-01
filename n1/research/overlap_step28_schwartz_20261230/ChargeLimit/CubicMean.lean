import ChargeLimit.CubicDrift

/-! Keep the intermediate point of the derivative comparison in the smaller ball. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

namespace Modulus
variable {L : Bounds c} (P : Modulus L) {A : Tree.Links N}

lemma slope_at (hr : r ≤ P.radius) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) (Y : Field N) :
    ∃ W : Field N, ‖W‖ ≤ r ∧
      fderiv ℝ (action c s) X Y = hessian (action c s) W X Y := by
  have hu := hr.trans P.le
  have h0 : ‖(0:Field N)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg X).trans hx
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖line 0 X t‖ ≤ r := by
    simpa only [sub_zero] using between hx h0 ht
  obtain ⟨t,ht,he⟩ := mvt (f:=fun t => fderiv ℝ (action c s) (line 0 X t) Y)
    (g:=fun t => hessian (action c s) (line 0 X t) X Y)
    (fun t ht => second (L.ready (hs.trans hu) ((h t ht).trans hu)).smooth Y)
  rw [start,show line 0 X 1 = X by simp [line],L.stationary (hs.trans hu),
    sub_zero] at he
  exact ⟨_,h t (Ioo_subset_Icc_self ht),he⟩

end Modulus

end Bounds

end ChargeLimit.Chart
