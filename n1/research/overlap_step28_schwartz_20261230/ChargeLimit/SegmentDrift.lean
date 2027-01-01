import ChargeLimit.SegmentRules
import ChargeLimit.PulseScale

/-! The derivative on a short segment costs the score plus the radial square divided by the square root of volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}

lemma scale_cost (hk : 1 ≤ K) (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N) :
    K * budget β u ≤ (K * controlScale β F u)^2 := by
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ hk (by decide)) (scale_square hb F u)
    (budget_pos hb u).le (sq_nonneg _)

lemma scale_change (hk : 1 ≤ K) (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N)
    (ht : ‖t‖ ≤ 1 / area N) :
    |F u| + K * budget β u * ‖t‖ ≤ K * controlScale β F u := by
  have hh := zero_le_one.trans hk
  have hs := (budget_pos hb u).le
  have hu : K * budget β u * ‖t‖ ≤ K * (budget β u / area N) :=
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hh hs)).trans_eq (by ring)
  rw [controlScale,mul_add]
  refine add_le_add ?_ hu
  exact ((le_add_of_nonneg_left (area_pos N).le).trans
    (le_mul_of_one_le_left (add_nonneg (area_pos N).le (abs_nonneg _)) hk))

lemma score_drift {f : ℝ → ℝ} (hk : 1 ≤ K) (hb : 0 ≤ β)
    (ht : |t| ≤ 1 / area N) (hf : _root_.deriv f 0 = F u)
    (h : ∀ z : ℝ, ‖z‖ ≤ ‖t‖ → Through 4 f z (K * budget β u) 1) :
    ‖fderiv ℝ f t‖ ≤ K * controlScale β F u := by
  have he := Through.drift (x:=t) h
  rw [← norm_deriv_eq_norm_fderiv (x:=0),hf,Real.norm_eq_abs] at he
  exact he.trans (scale_change hk hb F u (by rwa [Real.norm_eq_abs]))

end ChargeLimit.BoxLaw
