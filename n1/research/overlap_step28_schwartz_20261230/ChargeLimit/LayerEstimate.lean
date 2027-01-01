import ChargeLimit.LayerAverage
import ChargeLimit.LayerBound

/-! Integration preserves the two volume scales for the curvature and the fourth-order remainder. -/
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

def layerFactor (K M : ℝ) := jetFactor K M * (fuelBound+1)

lemma layerFactor_pos (hk : 0 < K) (hm : 0 < M) : 0 < layerFactor K M :=
  mul_pos (jetFactor_pos hk hm) (add_pos fuelBound_pos one_pos)

lemma Setup.cube (T : Setup c) (hu : u ∈ closedBall 0 T.r) : ‖u‖ ≤ 1 := by
  rw [mem_closedBall,dist_zero_right] at hu
  exact hu.trans T.fit.le_one

lemma Scores.curvature (h : Scores K) (b : CutBound c M) (T : Setup c)
    (hb : 1 ≤ β) (ho : Reversed Y) (hy : ‖Y‖ ≤ 1)
    (hg : avg T.r β (cover K β T.a (centeredScore β Y)) ≤ fuelBound + 1) :
    |BoxLaw.curvature T.r β c N Y Y| ≤ layerFactor K M * area N^2 := by
  have R := T.region hb
  have hr := h.controlled R T.fit.lt_one ho hy
  rw [curvature_eq T.profile.valid R.pos]
  have he := R.integrate_bound (curvature_int T.profile.valid R.pos β Y Y) (hr.cover_regular T.a)
    (C:=jetFactor K M * area N^2) (fun u hu => h.phase.layer_second b T R.beta.le (T.cube hu) hy)
  have hp := jetFactor_pos h.phase.pos b.pos
  exact he.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq
    (by unfold layerFactor; ring))

lemma Scores.taylor (h : Scores K) (b : CutBound c M) (T : Setup c)
    (hb : 1 ≤ β) (ho : Reversed Y) (hy : ‖Y‖ ≤ 1) (ht : Segment K T.a N t)
    (hg : avg T.r β (cover K β T.a (centeredScore β Y)) ≤ fuelBound + 1) :
    |2 * (surface T.r β c (t • Y) - surface T.r β c (0:Chart.Field N)) -
        BoxLaw.curvature T.r β c N Y Y * t^2| ≤
      layerFactor K M * area N^4 * t^4 := by
  have R := T.region hb
  have hr := h.controlled R T.fit.lt_one ho hy
  rw [← surface_taylor T.profile.valid R.pos β t ho]
  have hi := (layer_int T.profile.valid R.pos β (t • Y)).add
    (layer_int T.profile.valid R.pos β (-(t • Y)))
  have hj := (layer_int T.profile.valid R.pos β (0:Chart.Field N)).const_mul 2
  have hk := (curvature_int T.profile.valid R.pos β Y Y).mul_const (t^2)
  have he := R.integrate_bound ((hi.sub hj).sub hk) (hr.cover_regular T.a)
    (C:=jetFactor K M * area N^4 * t^4) (fun u hu => h.phase.taylor b T R.beta.le (T.cube hu) hy ht)
  have hp := jetFactor_pos h.phase.pos b.pos
  exact he.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq
    (by unfold layerFactor; ring))

end ChargeLimit.BoxLaw
