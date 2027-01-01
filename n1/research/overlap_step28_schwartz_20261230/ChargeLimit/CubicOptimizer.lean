import ChargeLimit.CubicStability

/-! A direction-dependent intermediate point suffices for the nonlinear stationary section and its true derivative. -/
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

lemma optimizer (hr : r ≤ P.width) (hs : |s| ≤ r) (hy : Fiber A Y)
    (he : ∀ Z, Free Z → ∃ X, ‖X‖ ≤ r ∧ hessian (action c s) X Y Z = 0) :
    sq (Y - encode (Forest.optimum N A)) ≤ (768*P.K*r)^2 * sq (encode (Forest.optimum N A)) := by
  have hz := hy.sub (optimum_mem A)
  obtain ⟨X,hx,hn⟩ := he _ hz
  have ho := L.orthogonal L.zero_le L.origin (seed N A) hz
  rw [L.identify] at ho
  apply P.stable hr hs hx hz ho
  rw [← add_apply,← map_add,add_sub_cancel]
  exact hn

lemma displacement (hr : r ≤ P.width) (hs : |s| ≤ r) (ha : ‖A‖ ≤ L.margin)
    (hh : (1+L.K) * ‖A‖ ≤ r) :
    sq (L.lift s A - encode (Forest.optimum N A)) ≤
      (768*P.K*r)^2 * sq (encode (Forest.optimum N A)) := by
  have hu := hs.trans (P.within hr)
  have hx := (L.lift_small hu ha).trans hh
  refine P.optimizer hr hs (L.fiber hu ha) fun Z hz => ?_
  obtain ⟨W,hw,he⟩ := P.slope_at (hr.trans (min_le_left _ _)) hs hx Z
  exact ⟨W,hw,he.symm.trans (grad_eq_zero.mp (L.critical hu ha) Z hz)⟩

lemma differential (hr : r ≤ P.width) (hs : |s| ≤ r) (ha : ‖A‖ < L.margin)
    (hh : (1+L.K) * ‖A‖ ≤ r) (B : Tree.Links N) :
    sq (fderiv ℝ (L.lift s) A B - encode (Forest.optimum N B)) ≤
      (768*P.K*r)^2 * sq (encode (Forest.optimum N B)) := by
  have hu := hs.trans (P.within hr)
  have hx := (L.lift_small hu ha.le).trans hh
  rw [(L.lift_derivative hu ha).fderiv,ContinuousLinearMap.comp_apply]
  refine P.optimizer hr hs (L.response_free _ _ _) fun Z hz => ?_
  exact ⟨_,hx,L.orthogonal hu (L.lift_le hu ha.le) _ hz⟩

end Modulus

end Bounds

end ChargeLimit.Chart
