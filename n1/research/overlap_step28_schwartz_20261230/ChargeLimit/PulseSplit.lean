import ChargeLimit.PulsePair
import ChargeLimit.PulseFar

/-! A scalar absorption lemma for the even exponential cost. -/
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

lemma pulse_split {n x y : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hy : |2*y| ≤ x/8192) :
    x * twins (2*y) ≤ 1000000*n^2 * (twins (2*y) + Real.exp (x/2048 - 200*n^2)) := by
  have hd : 1 ≤ n^2 := one_le_pow₀ hn
  have hd' : 0 ≤ 1000000*n^2 := by positivity
  rcases le_total x (1000000*n^2) with h|h
  · exact mul_le_mul h (le_add_of_nonneg_right (Real.exp_pos _).le)
      (twins_pos _).le hd'
  have h₁ := mul_le_mul_of_nonneg_left (twins_le (2*y)) hx
  have h₂ := radial_weight h hy
  rw [mul_add]
  refine le_add_of_nonneg_of_le (mul_nonneg hd' (twins_pos _).le) ?_
  exact le_trans (b:=16384 * Real.exp (x/2048 - 200*n^2)) (by linarith only [h₁,h₂])
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

lemma pulse_argument {x y : ℝ} (hy : |y| ≤ K*x) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hk : s*K ≤ 1/16384) : |2*(s*y)| ≤ x/8192 := by
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hs]
  linarith only [mul_le_mul_of_nonneg_left hy hs,mul_le_mul_of_nonneg_right hk hx]

lemma pulse_bound {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ K*x)
    (hn : 1 ≤ a) (hb : 0 < β) (hk : 0 < K) (hs : 0 ≤ s) (hl : s*K ≤ 1/16384) :
    (twins (s*y)*s)^2 * (K*β*x) ≤
      (2000000*K*β*(s*a)^2) * (twins (2*(s*y)) + Real.exp (x/2048 - 200*a^2)) := by
  rw [mul_pow]
  have hi := pulse_split hn hx (pulse_argument hy hs hx hl)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (twins_sq _) (sq_nonneg s)) (by positivity : 0 ≤ K*β*x))
    (by linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*s^2*K*β)])

end ChargeLimit.BoxLaw
