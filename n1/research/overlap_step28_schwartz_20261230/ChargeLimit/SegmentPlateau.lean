import ChargeLimit.SegmentCut
import ChargeLimit.SegmentRange
import ChargeLimit.SegmentRules

/-! Separate treatment of the plateau and the rare shell for translated product cutoffs. -/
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

def cutRay (c : SU2 → ℝ) (Y : Chart.Field N) (u : Flat N) (s : ℝ) :=
  cutoff c (s • Y + embed N u)

lemma cutRay_smooth (hc : IsCutoff c) (Y : Chart.Field N) (u : Flat N) :
    ContDiff ℝ ∞ (cutRay c Y u) :=
  (cutoff_all hc N).comp ((contDiff_id.smul contDiff_const).add contDiff_const)

lemma Plateau.translated (h : Plateau a c) (hu : ‖u‖ < a/2)
    (hy : ‖Y‖ ≤ 1) (ht : |t| ≤ a/2) :
    cutRay c Y u =ᶠ[𝓝 t] (fun _ => 1) := by
  have he : ‖t • Y + embed N u‖ < a :=
    (norm_add_le _ _).trans_lt (by linarith only [unit_ray hy t,ht,embed_norm u,hu])
  have hc : Continuous (fun s : ℝ => s • Y + embed N u) := by fun_prop
  filter_upwards [hc.continuousAt.norm.eventually (gt_mem_nhds he)] with s hs
  exact h (X:=s • Y + embed N u) hs

lemma CutBound.scale (h : CutBound c M) (T : Setup c)
    (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (ht : Segment K T.a N t) (F : Flat N → ℝ) :
    Through 4 (cutRay c Y u) t 1 (M * jetScale β T.a F u) := by
  rcases lt_or_ge ‖u‖ (T.a/2) with hl|hl
  · have hh := Through.flat (m:=4) (cutRay_smooth T.profile.valid Y u)
      (Plateau.translated T.plateau hl hy ht.inner)
    exact hh.mono le_rfl (mul_nonneg h.pos.le (zero_le_one.trans (jet_one hb _ _ _)))
  have hh := (h.through ((unit_ray hy t).trans ht.one) hu).ray hy
  exact hh.mono le_rfl (mul_le_mul_of_nonneg_left (jet_outer T.pos hl β F) h.pos.le)

end ChargeLimit.BoxLaw
