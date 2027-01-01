import ChargeLimit.ChartMean

/-! A sharp-in-order quadratic remainder inequality on each free affine section, hence uniqueness of small stationary points. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma sq_smul (X : Field N) (t : ℝ) : sq (t • X) = t^2 * sq X := by
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma sq_pos (h : X ≠ Y) : 0 < sq (X-Y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

theorem quadratic (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (hd : Free (X-Y)) :
    fderiv ℝ (action c s) Y (X-Y) + sq (X-Y)/256 ≤ action c s X - action c s Y := by
  let D := X-Y
  have ht (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :=
    first (L.ready hs (between hx hy h)).smooth
  have hq (t : ℝ) : HasDerivAt (fun t : ℝ => t^2 * (sq D/256))
      (2*t * (sq D/256)) t := by
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one] using
      ((hasDerivAt_pow 2 t).mul_const (sq D/256))
  obtain ⟨t,ht0,he⟩ := mvt (f:=fun t => action c s (line Y (X-Y) t) - t^2 * (sq D/256))
    (g:=fun t => fderiv ℝ (action c s) (line Y (X-Y) t) D - 2*t * (sq D/256))
    (fun t h => (ht t h).sub (hq t))
  obtain ⟨W,hw,hw'⟩ := L.mean hs (between hx hy (Ioo_subset_Icc_self ht0)) hy D
  rw [show line Y (X-Y) t - Y = t • D by simp [D,line],map_smul,smul_apply,smul_eq_mul] at hw'
  rw [start,last,one_pow,one_mul,zero_pow (by decide),zero_mul,sub_zero] at he
  have hl := mul_le_mul_of_nonneg_left (L.lower hs hw hd) ht0.1.le
  change fderiv ℝ (action c s) Y D + sq D/256 ≤ _
  change t * sq D ≤ t * (128 * hessian (action c s) W D D) at hl
  linarith

theorem unique (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (hd : Free (X-Y)) (he : grad c s X = grad c s Y) : X = Y := by
  by_contra h
  have k := L.increasing hs hx hy hd
  rw [he,sub_self] at k
  simp only [inner,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero] at k
  exact (sq_pos h).not_ge k

theorem minimum (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (hd : Free (X-Y)) (he : grad c s Y = 0) :
    action c s Y + sq (X-Y)/256 ≤ action c s X := by
  have k := L.quadratic hs hx hy hd
  rw [grad_eq_zero.mp he _ hd] at k
  linarith

end Bounds

end ChargeLimit.Chart
