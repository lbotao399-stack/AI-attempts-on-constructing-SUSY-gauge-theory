import ChargeLimit.WallWeight

/-! Both row and column weights are removed face by face, at a uniform cost. -/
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

lemma perturb (H : Chart.Local →L[ℝ] Chart.Local →L[ℝ] ℝ) (hb : 0 < b)
    (hc : ∀ u v, |H u v| ≤ b * ‖u‖ * ‖v‖) (hd : 0 ≤ δ) (hl : δ ≤ 1)
    {u v w : Chart.Local} (hu : ‖u-w‖ ≤ δ*‖w‖) (hv : ‖v-w‖ ≤ δ*‖w‖) :
    |H u v - H w w| ≤ 3*b*δ*‖w‖^2 := by
  have ht := (norm_sub_norm_le v w).trans hv
  have hn : ‖v‖ ≤ 2*‖w‖ := by nlinarith [norm_nonneg w]
  rw [show H u v - H w w = H (u-w) v + H w (v-w) by
    rw [map_sub,sub_apply,map_sub];ring]
  refine (abs_add_le _ _).trans ((add_le_add (hc _ _) (hc _ _)).trans ?_)
  calc
    _ ≤ b * (δ*‖w‖) * (2*‖w‖) + b * ‖w‖ * (δ*‖w‖) := by gcongr
    _ = _ := by ring

lemma local_error (L : Bounds c) (hw : Slow δ W) (hd : 0 ≤ δ) (hl : δ ≤ 1)
    (hx : ‖X‖ ≤ L.radius) (f : Face N) (Y : Chart.Field N) :
    |hessian (Chart.atom c) (here f X) (here f (W * Y)) (here f (W⁻¹ * Y)) -
      hessian (Chart.atom c) (here f X) (here f Y) (here f Y)| ≤
      3*L.B*δ*‖here f Y‖^2 := by
  have he := perturb _ L.B_pos (L.cap (Chart.window_le f L.zero_le hx)) hd hl
    (here_diff hw hd f Y) (here_diff hw.inv hd f Y)
  rw [Pi.inv_apply,inv_inv,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    mul_inv_cancel_left₀ (hw.pos _).ne'] at he
  exact he

end ChargeLimit.BoxLaw
