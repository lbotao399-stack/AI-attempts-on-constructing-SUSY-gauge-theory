import ChargeLimit.PulseRate
import ChargeLimit.PulseGap

/-! A uniform two-sided Laplace bound from the reflecting gap and the exponential moment of the radial square. -/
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

lemma Controlled.point (H : Controlled r β K F) (R : Region L r β)
    (hu : u ∈ closedBall 0 r) :
    Brascamp.Mesh.cost (fun _ => 1) (testFn (rate K / area N) F) u ≤
      (β/2048) * (evenWeight (rate K / area N) F u + far β u) := by
  obtain ⟨hs,ht⟩ := rate_location H.pos N
  have hi := pulse_bound (budget_pos R.beta.le u).le (H.size u hu)
    (area_one N) R.beta H.pos hs ht
  rw [div_mul_cancel₀ _ (area_pos N).ne'] at hi
  unfold testFn
  rw [pulse_cost ((H.smooth u hu).differentiableAt one_ne_zero)]
  refine (mul_le_mul_of_nonneg_left (H.slope u hu) (sq_nonneg _)).trans (hi.trans ?_)
  exact mul_le_mul_of_nonneg_right (rate_cost H.pos R.beta)
    (add_nonneg (twins_pos _).le (Real.exp_pos _).le)

theorem Controlled.twice (H : Controlled r β K F) (R : Region L r β) :
    avg r β (evenWeight (rate K / area N) F) ≤ 5 := by
  let s := rate K / area N
  have hf : Regular r (Brascamp.Mesh.cost (fun _ => 1) (testFn s F)) :=
    fun _ hu => (H.test s).cost_cont _ hu
  have hg := (H.regular s).add (far_regular r β N)
  have hh := R.mono hf (G:=fun u => β/2048 * (evenWeight s F u + far β u))
    (fun u hu => continuousAt_const.mul (hg u hu)) (fun _ hu => H.point R hu)
  rw [avg_scale,R.add (H.regular s) (far_regular r β N)] at hh
  apply le_of_mul_le_mul_left _ R.beta
  linarith only [(H.poincare R s).trans hh,mul_le_mul_of_nonneg_left (R.radial N) R.beta.le]

end ChargeLimit.BoxLaw
