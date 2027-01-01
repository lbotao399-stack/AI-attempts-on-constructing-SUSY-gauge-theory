import ChargeLimit.RadialBudget

/-! Splitting at a fixed multiple of the volume absorbs a quadratic weight outside the typical region. -/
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

lemma radial_excess {n x y : ℝ} (hh : 1000000 * n^2 ≤ x) (hy : y ≤ x/8192) :
    y + x/8192 ≤ x/2048 - 200 * n^2 := by
  linarith only [hy,hh,sq_nonneg n]

lemma radial_weight {n x y : ℝ} (hh : 1000000 * n^2 ≤ x) (hy : y ≤ x/8192) :
    x * Real.exp y ≤ 8192 * Real.exp (x/2048 - 200 * n^2) := by
  have h := Real.exp_le_exp.mpr (radial_excess hh hy)
  rw [Real.exp_add] at h
  have h' : x/8192 ≤ Real.exp (x/8192) := by linarith [Real.add_one_le_exp (x/8192)]
  linarith only [h,mul_le_mul_of_nonneg_left h' (Real.exp_pos y).le]

lemma radial_mild {n x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hθ : s ≤ 1/16384) :
    Real.exp (2*s*x/n^2) ≤ Real.exp 128 + Real.exp (x/2048 - 200 * n^2) := by
  have hd : 1 ≤ n^2 := one_le_pow₀ hn
  have hp : 0 < n ^ 2 := by linarith
  have h : 2*s*x/n^2 ≤ x/8192/n^2 := by
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hθ hx]) hp.le
  rcases le_total x (1000000*n^2) with hh|hh
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (h.trans ?_)) (Real.exp_pos _).le
    exact (div_le_iff₀ hp).mpr (by linarith)
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
  have hy := h.trans (div_le_self (by positivity) hd)
  linarith only [radial_excess hh hy,hx]

end ChargeLimit.BoxLaw
