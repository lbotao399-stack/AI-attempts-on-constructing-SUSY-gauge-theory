import ChargeLimit.WallEnergy
import ChargeLimit.WallCompose
import ChargeLimit.WallSecant
import ChargeLimit.WallFree

/-! Uniform coercivity for the exact reference potential at every period and every positive inverse coupling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}

theorem energy_second (L : Bounds c) (hx : ‖X‖ ≤ radius L) (β : ℝ) (Y Z : Chart.Field N) :
    hessian (energy β) X Y Z = β/4 * hessian (action c 0) X Y Z +
      ∑ e, secSq (X (mid e)) * Y (mid e) * Z (mid e) := by
  rw [energy_eq c,linear_second (L.ready L.zero_le (within L hx)).smooth
      (barrier_smooth (small L hx)),barrier_second (small L hx)]

theorem energy_first (L : Bounds c) (hx : ‖X‖ ≤ radius L) (β : ℝ) (Y : Chart.Field N) :
    fderiv ℝ (energy β) X Y = β/4 * fderiv ℝ (action c 0) X Y +
      ∑ e, Real.tan (X (mid e)) * Y (mid e) := by
  rw [energy_eq c,linear_first (L.ready L.zero_le (within L hx)).smooth
      (barrier_smooth (small L hx)),barrier_first (cos_pos (small L hx))]

theorem lower (L : Bounds c) (hr : r ≤ radius L) (hb : 0 < β) (hw : Slow (tolerance L) W) :
    Lower r (β/1024) (metric W) (potential β) := by
  intro u hu v
  have hx := in_cube hr hu
  change _ ≤ hessian (potential β) u (metric W * v) v
  rw [pull L hx,energy_second L hx]
  apply le_add_of_le_of_nonneg
  · linarith only [mul_le_mul_of_nonneg_left (free_gap L hw (within L hx) v) hb.le]
  refine Finset.sum_nonneg fun e _ => ?_
  have hp := (sec_range (middle_bound (small L hx) e)).1
  have hm := hw.metric_pos (e,1)
  simp only [mid,embedded,Pi.mul_apply] at hp ⊢
  exact (mul_nonneg hp.le (mul_nonneg hm.le (sq_nonneg (v (e,1))))).trans_eq (by ring)

theorem gap (L : Bounds c) (hr : r ≤ radius L) (hb : 0 < β) (N : ℕ+) :
    Lower r (β/1024) (fun _ => 1) (potential (N:=N) β) := by
  have he : metric (1:Chart.Field N) = fun _ => 1 := by ext; simp [metric]
  rw [← he]
  exact lower L hr hb (weight_one L N)

end ChargeLimit.BoxLaw
