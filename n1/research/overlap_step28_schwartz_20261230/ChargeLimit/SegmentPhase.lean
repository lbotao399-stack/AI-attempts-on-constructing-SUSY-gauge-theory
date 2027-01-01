import ChargeLimit.FourthControl
import ChargeLimit.SegmentCut
import ChargeLimit.SegmentRange
import ChargeLimit.SegmentDrift
import ChargeLimit.SegmentExp

/-! A bounded first variation along the actual ray, despite the extensive pointwise bounds at higher orders. -/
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

def phaseRay (β : ℝ) (Y : Chart.Field N) (u : Flat N) (t : ℝ) := phase β u (t • Y)

lemma phaseRay_deriv (β : ℝ) (Y : Chart.Field N) (u : Flat N) :
    _root_.deriv (phaseRay β Y u) 0 = centeredScore β Y u := by
  have he := (along_first (phase_two β u 0) Y).deriv
  unfold phaseRay centeredScore
  simpa only [line,zero_add] using! he

lemma PhaseBound.ray (h : PhaseBound K) (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1)
    (hy : ‖Y‖ ≤ 1) (ht : |t| ≤ 1) :
    Through 4 (phaseRay β Y u) t (K * budget β u) 1 :=
  (h.through hb ((unit_ray hy t).trans ht) hu).ray hy

lemma PhaseBound.drift (h : PhaseBound K) (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1)
    (hy : ‖Y‖ ≤ 1) (ht : Segment K a N t) :
    ‖fderiv ℝ (phaseRay β Y u) t‖ ≤ K * controlScale β (centeredScore β Y) u := by
  refine score_drift h.one hb ht.area (phaseRay_deriv β Y u) (fun s hs =>
    h.ray hb hu hy ?_)
  simp only [Real.norm_eq_abs] at hs
  exact hs.trans ht.one

lemma PhaseBound.exp_value (h : PhaseBound K) (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1)
    (hy : ‖Y‖ ≤ 1) (ht : Segment K a N t) :
    Real.exp (-phaseRay β Y u t) ≤
      density (potential β) u * halfFuel K β (centeredScore β Y) u := by
  have hs := (h.ray hb hu hy ht.one).smooth
  have he := Through.exp_difference (x:=t) (K:=K * controlScale β (centeredScore β Y) u)
    hs fun s hh => h.drift hb hu hy
      (ht.mono h.pos (by simpa only [Real.norm_eq_abs] using hh))
  rw [show phaseRay β Y u 0 = potential β u by rw [phaseRay,zero_smul,phase_zero β hu]] at he
  exact he.trans (mul_le_mul_of_nonneg_left (ht.exp hb _ u) (Real.exp_pos _).le)

theorem PhaseBound.weight (h : PhaseBound K) (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1)
    (hy : ‖Y‖ ≤ 1) (ht : Segment K a N t) :
    Through 4 (fun s => Real.exp (-phaseRay β Y u s)) t
      (24 * (density (potential β) u * halfFuel K β (centeredScore β Y) u))
      (K * controlScale β (centeredScore β Y) u) := by
  have he := (h.ray hb hu hy ht.one).negative_exp
    (one_le_mul_of_one_le_of_one_le h.one (scale_one hb (centeredScore β Y) u))
    (scale_cost h.one hb _ _) (h.drift hb hu hy ht)
  exact he.mono (mul_le_mul_of_nonneg_left (h.exp_value hb hu hy ht) (by norm_num)) le_rfl

end ChargeLimit.BoxLaw
