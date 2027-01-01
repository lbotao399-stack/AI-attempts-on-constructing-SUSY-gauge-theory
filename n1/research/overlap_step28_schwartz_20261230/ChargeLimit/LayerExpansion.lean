import ChargeLimit.LayerEstimate
import ChargeLimit.LayerLog

/-! A genuine quadratic coefficient of the normalized layer. Its error is quartic along every color-reversed ray. -/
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

def layerForm (r β : ℝ) (c : SU2 → ℝ) (N : ℕ+) : Bilinear N :=
  (-1 / (2 * surface r β c (0:Chart.Field N))) • curvature r β c N

def layerLog (r β : ℝ) (c : SU2 → ℝ) (X : Chart.Field N) :=
  -Real.log (surface r β c X / surface r β c (0:Chart.Field N))

lemma layerForm_eq (r β : ℝ) (c : SU2 → ℝ) (Y Z : Chart.Field N) :
    layerForm r β c N Y Z =
      -(curvature r β c N Y Z / (2 * surface r β c (0:Chart.Field N))) := by
  rw [layerForm,smul_apply,smul_apply,smul_eq_mul]
  ring

structure Expansion (r β : ℝ) (c : SU2 → ℝ) (N : ℕ+) (δ B : ℝ) : Prop where
  retained : 1/2 ≤ surface r β c (0:Chart.Field N)
  bounded : ∀ {Y : Chart.Field N}, Reversed Y → ‖Y‖ ≤ 1 →
    |layerForm r β c N Y Y| ≤ B * area N^2
  estimate : ∀ {Y : Chart.Field N} {t : ℝ}, Reversed Y → ‖Y‖ ≤ 1 → |t| * area N ≤ δ →
    1/2 ≤ surface r β c (t • Y) / surface r β c (0:Chart.Field N) ∧
    |layerLog r β c (t • Y) - layerForm r β c N Y Y * t^2| ≤ B * area N^4 * t^4

lemma relative_range (ht : |t| * area N ≤ logRange C) :
    area N^2*t^2 ≤ logRange C := by
  have h1 := ht.trans (min_le_left _ _)
  have h2 := pow_le_of_le_one (mul_nonneg (abs_nonneg t) (area_pos N).le) h1
    (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_abs,mul_comm] at h2
  exact h2.trans ht

lemma layer_estimate (hc : 0 < C) (hp : 1/2 ≤ surface r β c (0:Chart.Field N))
    (ht : |t| * area N ≤ logRange C) (hb : |curvature r β c N Y Y| ≤ C * area N^2)
    (he : |2 * (surface r β c (t • Y) - surface r β c (0:Chart.Field N)) -
        curvature r β c N Y Y * t^2| ≤ C * area N^4 * t^4) :
    1/2 ≤ surface r β c (t • Y) / surface r β c (0:Chart.Field N) ∧
    |layerLog r β c (t • Y) - layerForm r β c N Y Y * t^2| ≤
      logCost C * area N^4 * t^4 := by
  have hq : |curvature r β c N Y Y * t^2| ≤ C * (area N^2 * t^2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hh := log_quadratic hc hp (by positivity) (relative_range ht) hq (q:=surface r β c (t • Y))
    (he.trans_eq (by ring))
  refine ⟨hh.1,?_⟩
  rw [layerLog,layerForm_eq,neg_mul,sub_neg_eq_add,div_mul_eq_mul_div]
  exact hh.2.trans_eq (by ring)

end ChargeLimit.BoxLaw
