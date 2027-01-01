import ChargeLimit.PulseControl
import ChargeLimit.PulseScale

/-! A uniform exponential moment for the combined scale, at all inverse couplings at least one. -/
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

lemma fuel_le (hb : 0 ≤ β) (hk : 0 < K) (F : Flat N → ℝ) (u : Flat N) :
    fuel K β F u ≤ Real.exp 1 *
      (evenWeight (rate K / area N) F u + (Real.exp 128 + far β u)) := by
  have hn := area_pos N
  have hs := (rate_location hk N).1
  have h := radial_mild (area_one N) (budget_pos hb u).le (rate_small K)
  let y := rate K / area N * F u
  let x := rate K * budget β u / area N^2
  have e : rate K * controlScale β F u / area N = rate K + (|y| + x) := by
    unfold controlScale y x
    rw [abs_mul,abs_of_nonneg hs]
    field_simp
    ring
  rw [fuel,e,Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr (rate_one K)) ((exp_double _ _).trans
    (add_le_add ?_ ?_)) (Real.exp_pos _).le (Real.exp_pos _).le
  · have h' := twins_ge (2*y)
    rwa [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
  · rw [show 2*x = 2*rate K * budget β u / area N^2 by unfold x; ring]
    exact h

def fuelBound := Real.exp 1 * (5 + (Real.exp 128 + 1))

lemma fuelBound_pos : 0 < fuelBound := by unfold fuelBound; positivity

theorem Controlled.moment (H : Controlled r β K F) (R : Region L r β) :
    avg r β (fuel K β F) ≤ fuelBound := by
  have hh : Regular r (fun _ : Flat N => Real.exp 128) := fun _ _ => continuousAt_const
  have hi := hh.add (far_regular r β N)
  have he := H.regular (rate K / area N)
  have h := R.mono H.fuel_regular (G:=fun u => Real.exp 1 *
      (evenWeight (rate K / area N) F u + (Real.exp 128 + far β u)))
    (fun u hu => continuousAt_const.mul (he.add hi u hu)) (fun u _ => fuel_le R.beta.le H.pos F u)
  rw [avg_scale,R.add he hi,R.add hh (far_regular r β N),R.const] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (H.twice R) (add_le_add le_rfl (R.radial N))) (Real.exp_pos _).le)

end ChargeLimit.BoxLaw
