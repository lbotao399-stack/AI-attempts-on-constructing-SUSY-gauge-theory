import ChargeLimit.ChartGap
import ChargeLimit.ChartGradient

/-! Mean value formulae on segments in the closed coordinate box. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma between (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖line Y (X-Y) t‖ ≤ r := by
  have h := convex_closedBall (0:Field N) r
    (show Y ∈ closedBall 0 r by rwa [mem_closedBall,dist_zero_right])
    (show X ∈ closedBall 0 r by rwa [mem_closedBall,dist_zero_right])
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [mem_closedBall,dist_zero_right] at h
  rw [show line Y (X-Y) t = (1-t) • Y + t • X by unfold line; module]
  exact h

lemma last (X Y : Field N) : line Y (X-Y) 1 = X := by
  simp [line]

lemma mvt {f g : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, f 1 - f 0 = g t := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨t,ht,by simpa using e.symm⟩

lemma mean (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (Z : Field N) :
    ∃ W : Field N, ‖W‖ ≤ L.radius ∧
      fderiv ℝ (action c s) X Z - fderiv ℝ (action c s) Y Z =
        hessian (action c s) W (X-Y) Z := by
  obtain ⟨t,ht,h⟩ := mvt (f:=fun t => fderiv ℝ (action c s) (line Y (X-Y) t) Z)
    (g:=fun t => hessian (action c s) (line Y (X-Y) t) (X-Y) Z)
    (fun _ ht => second (L.ready hs (between hx hy ht)).smooth Z)
  rw [start,last] at h
  exact ⟨_,between hx hy (Ioo_subset_Icc_self ht),h⟩

lemma mean_action (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius) :
    ∃ t ∈ Ioo (0:ℝ) 1, action c s X - action c s Y =
      fderiv ℝ (action c s) (line Y (X-Y) t) (X-Y) := by
  obtain ⟨t,ht,h⟩ := mvt (f:=fun t => action c s (line Y (X-Y) t))
    (g:=fun t => fderiv ℝ (action c s) (line Y (X-Y) t) (X-Y))
    (fun _ ht => first (L.ready hs (between hx hy ht)).smooth)
  rw [start,last] at h
  exact ⟨t,ht,h⟩

theorem increasing (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (hd : Free (X-Y)) : sq (X-Y) ≤ 128 * inner (grad c s X - grad c s Y) (X-Y) := by
  obtain ⟨W,hw,h⟩ := L.mean hs hx hy (X-Y)
  rw [inner_sub,grad_apply X hd,grad_apply Y hd,h]
  exact L.lower hs hw hd

end Bounds

end ChargeLimit.Chart
