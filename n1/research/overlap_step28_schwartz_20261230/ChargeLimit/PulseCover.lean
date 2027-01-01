import ChargeLimit.PulseShade
import ChargeLimit.PulseMoment

/-! A joint majorant for variations of the centered integrand and of the actual cutoff. -/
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

def jetScale (β a : ℝ) (F : Flat N → ℝ) (u : Flat N) :=
  max (controlScale β F u) (area N^2 * shade a u)

def cover (K β a : ℝ) (F : Flat N → ℝ) (u : Flat N) :=
  fuel K β F u + area N^8 * shade a u

lemma jet_ge (a β : ℝ) (F : Flat N → ℝ) (u : Flat N) :
    controlScale β F u ≤ jetScale β a F u := le_max_left _ _

lemma jet_one (hb : 0 ≤ β) (a : ℝ) (F : Flat N → ℝ) (u : Flat N) :
    1 ≤ jetScale β a F u := (scale_one hb F u).trans (jet_ge a β F u)

lemma jet_outer (ha : 0 < a) (hu : a/2 ≤ ‖u‖) (β : ℝ) (F : Flat N → ℝ) :
    area N^2 ≤ jetScale β a F u := by
  rw [jetScale,shade_outer ha hu,mul_one]
  exact le_max_right _ _

lemma cover_floor (K β a : ℝ) (F : Flat N → ℝ) (u : Flat N) :
    fuel K β F u ≤ cover K β a F u :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (shade_range a u).1)

lemma cover_pos (K β a : ℝ) (F : Flat N → ℝ) (u : Flat N) :
    0 < cover K β a F u :=
  (Real.exp_pos _).trans_le (cover_floor K β a F u)

lemma Controlled.cover_regular (H : Controlled r β K F) (a : ℝ) : Regular r (cover K β a F) :=
  H.fuel_regular.add fun _ hu => continuousAt_const.mul (shade_regular r a N _ hu)

theorem Controlled.cover_bound (H : Controlled r β K F) (R : Region L r β) (ha : 0 < a)
    (ht : area N^8 * risk N β (a/4) ≤ 1) :
    avg r β (cover K β a F) ≤ fuelBound + 1 := by
  have hi : Regular r (fun u : Flat N => area N^8 * shade a u) :=
    fun _ hu => continuousAt_const.mul (shade_regular r a N _ hu)
  unfold cover
  rw [R.add H.fuel_regular hi]
  exact add_le_add (H.moment R) (R.shade_bound ha ht)

end ChargeLimit.BoxLaw
