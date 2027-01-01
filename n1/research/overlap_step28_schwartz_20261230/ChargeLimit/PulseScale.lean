import ChargeLimit.PulseRate
import ChargeLimit.PulseGap

/-! One scale for the odd first variation and for all higher extensive variations. -/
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

def controlScale (β : ℝ) (F : Flat N → ℝ) (u : Flat N) :=
  area N + |F u| + budget β u / area N

lemma scale_floor (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N) :
    area N ≤ controlScale β F u := by
  have hn := area_pos N
  have hd := budget_pos hb u
  unfold controlScale
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

lemma scale_one (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N) :
    1 ≤ controlScale β F u := (area_one N).trans (scale_floor hb F u)

lemma scale_pos (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N) :
    0 < controlScale β F u := (area_pos N).trans_le (scale_floor hb F u)

lemma scale_square (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N) :
    budget β u ≤ controlScale β F u ^ 2 := by
  have hn := area_pos N
  have he : budget β u / area N ≤ controlScale β F u :=
    le_add_of_nonneg_left (by positivity)
  rw [sq]
  exact ((div_le_iff₀ hn).mp he).trans
    (mul_le_mul_of_nonneg_left (scale_floor hb F u) (scale_pos hb F u).le)

def fuel (K β : ℝ) (F : Flat N → ℝ) (u : Flat N) :=
  Real.exp (rate K * controlScale β F u / area N)

lemma Controlled.fuel_regular (H : Controlled r β K F) : Regular r (fuel K β F) := by
  intro u hu
  have hf := H.smooth.regular u hu
  have hb := (budget_cont β N).continuousAt (x:=u)
  exact ((continuousAt_const.mul ((continuousAt_const.add hf.abs).add
    (hb.div_const _))).div_const _).rexp

lemma exp_double (x y : ℝ) :
    Real.exp (x+y) ≤ Real.exp (2*x) + Real.exp (2*y) := by
  rcases le_total x y with h|h
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
  exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le

end ChargeLimit.BoxLaw
