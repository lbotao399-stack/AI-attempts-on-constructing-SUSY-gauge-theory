import ChargeLimit.PulsePair
import ChargeLimit.PulseCenter

/-! Using color parity to apply the gap to the square root of an exponential. -/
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

structure Controlled (r β K : ℝ) (F : Flat N → ℝ) : Prop where
  pos : 0 < K
  smooth : Smooth r F
  odd : ∀ u, F (reflect N 0 u) = -F u
  size : ∀ u ∈ closedBall 0 r, |F u| ≤ K * budget β u
  slope : ∀ u ∈ closedBall 0 r, Brascamp.Mesh.cost (fun _ => 1) F u ≤ K*β * budget β u

def evenWeight (s : ℝ) (F : Flat N → ℝ) (u : Flat N) := twins (2*(s*F u))

def testFn (s : ℝ) (F : Flat N → ℝ) (u : Flat N) := pulse (s*F u)

lemma Controlled.regular (H : Controlled r β K F) (s : ℝ) :
    Regular r (evenWeight s F) := by
  intro u hu
  have hh : ContinuousAt (fun v => 2*(s*F v)) u :=
    continuousAt_const.mul (continuousAt_const.mul (H.smooth.regular _ hu))
  exact hh.rexp.add hh.neg.rexp

lemma Controlled.test (H : Controlled r β K F) (s : ℝ) : Smooth r (testFn s F) := by
  intro u hu
  exact pulse_smooth.contDiffAt.comp u (contDiffAt_const.mul (H.smooth _ hu))

lemma Controlled.test_zero (H : Controlled r β K F) (hr : 0 < r) (s : ℝ) :
    avg r β (testFn s F) = 0 := by
  refine avg_odd hr β 0 fun u => ?_
  rw [testFn,H.odd,mul_neg,pulse_neg]
  rfl

lemma Controlled.var (H : Controlled r β K F) (R : Region L r β) (s : ℝ) :
    covariance r (potential β) (testFn s F) (testFn s F) =
      avg r β (evenWeight s F) - 2 := by
  have he : testFn s F * testFn s F = (fun u => evenWeight s F u - 2) :=
    funext fun u => pulse_sq _
  rw [Brascamp.Mesh.covariance,he]
  change avg r β _ - avg r β _ * avg r β _ = _
  rw [H.test_zero R.pos,zero_mul,sub_zero,
    R.sub (G:=fun _ => 2) (H.regular s) (fun _ _ => continuousAt_const),R.const]

theorem Controlled.poincare (H : Controlled r β K F) (R : Region L r β) (s : ℝ) :
    β/1024 * (avg r β (evenWeight s F) - 2) ≤
      avg r β (Brascamp.Mesh.cost (fun _ => 1) (testFn s F)) := by
  have hp : 0 < β/1024 := div_pos R.beta (by norm_num)
  have h := (gap L R.within R.beta N).poincare R.pos hp (R.law N) (H.test s)
  rw [H.var R] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans h

end ChargeLimit.BoxLaw
