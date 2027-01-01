import ChargeLimit.LayerWeight
import ChargeLimit.SegmentPhase
import ChargeLimit.SegmentPlateau
import ChargeLimit.SegmentTaylor

/-! A pointwise Taylor bound measured in the reference density with a uniformly integrable weight. -/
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

def layerRay (β : ℝ) (c : SU2 → ℝ) (Y : Chart.Field N) (u : Flat N) (s : ℝ) :=
  layer β c u (s • Y)

lemma layerRay_smooth (hc : IsCutoff c) (β : ℝ) (Y : Chart.Field N) (u : Flat N) :
    ContDiff ℝ ∞ (layerRay β c Y u) :=
  (layer_smooth hc β u).comp (contDiff_id.smul contDiff_const)

lemma layerRay_second (hc : IsCutoff c) (β : ℝ) (Y : Chart.Field N) (u : Flat N) :
    iteratedDeriv 2 (layerRay β c Y u) 0 = hessian (layer β c u) 0 Y Y := by
  have he := Chart.along (x:=0) (contDiff_infty.mp (layer_smooth hc β u) 2).contDiffAt Y
  unfold layerRay
  simpa only [line,zero_add,Chart.diag] using! he

lemma PhaseBound.jet (h : PhaseBound K) (b : CutBound c M) (T : Setup c)
    (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ht : Segment K T.a N t) :
    Through 4 (layerRay β c Y u) t
      (24 * (density (potential β) u * halfFuel K β (centeredScore β Y) u))
      ((K+M) * jetScale β T.a (centeredScore β Y) u) := by
  have he := (h.weight hb hu hy ht).mul (b.scale T hb hu hy ht (centeredScore β Y))
  rw [mul_one] at he
  refine he.mono le_rfl ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (jet_ge _ _ _ _) h.pos.le) le_rfl

def jetFactor (K M : ℝ) := 24 * (K+M)^4 * fourthFactor K

lemma jetFactor_pos (hk : 0 < K) (hm : 0 < M) : 0 < jetFactor K M := by
  have hp := fourthFactor_pos K
  unfold jetFactor
  positivity

lemma fourth_scale (hk : 0 < K) (hb : 0 ≤ β) (a M : ℝ) (F : Flat N → ℝ) (u : Flat N) :
    24 * (density (potential β) u * halfFuel K β F u) * ((K+M) * jetScale β a F u)^4 ≤
      (jetFactor K M * area N^4) * (density (potential β) u * cover K β a F u) := by
  have h := density_pos β u
  have hh := mul_le_mul_of_nonneg_left (fourth_cover hb hk a F u)
    (by positivity : 0 ≤ 24 * density (potential β) u * (K+M)^4)
  unfold jetFactor
  linarith only [hh]

end ChargeLimit.BoxLaw
