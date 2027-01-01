import ChargeLimit.FourthControl
import ChargeLimit.SegmentCut

/-! The translated density, with the stationary linear term removed before taking variations. -/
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

def layer (β : ℝ) (c : SU2 → ℝ) (u : Flat N) (X : Chart.Field N) :=
  Real.exp (-phase β u X) * cutoff c (X + embed N u)

lemma layer_joint (hc : IsCutoff c) (β : ℝ) (N : ℕ+) :
    ContDiff ℝ ∞ (fun p : Chart.Field N × Flat N => layer β c p.2 p.1) := by
  have he : ContDiff ℝ ∞ (fun p : Chart.Field N × Flat N => embed N p.2) :=
    (embed N).contDiff.comp contDiff_snd
  exact (phase_joint N β).neg.exp.mul ((cutoff_all hc N).comp (contDiff_fst.add he))

lemma smooth_slice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → E → ℝ}
    (h : ContDiff ℝ ∞ (fun p : E × F => g p.2 p.1)) (y : F) :
    ContDiff ℝ ∞ (g y) := by
  have hp : ContDiff ℝ ∞ (fun x : E => (x,y)) := contDiff_id.prodMk contDiff_const
  exact h.comp hp

lemma continuous_slice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → E → ℝ}
    (h : ContDiff ℝ ∞ (fun p : E × F => g p.2 p.1)) (x : E) :
    Continuous (fun y => g y x) := by
  have hp : Continuous (fun y : F => (x,y)) := continuous_const.prodMk continuous_id
  exact h.continuous.comp hp

lemma layer_smooth (hc : IsCutoff c) (β : ℝ) (u : Flat N) :
    ContDiff ℝ ∞ (layer β c u) := by
  exact smooth_slice (g:=layer β c) (layer_joint hc β N) u

lemma layer_cont (hc : IsCutoff c) (β : ℝ) (X : Chart.Field N) :
    Continuous (fun u => layer β c u X) := by
  exact continuous_slice (g:=layer β c) (layer_joint hc β N) X

lemma layer_hessian (hc : IsCutoff c) (β : ℝ) (N : ℕ+) :
    Continuous (fun u : Flat N => hessian (layer β c u) 0) := by
  let g := fun p : Chart.Field N × Flat N => layer β c p.2 p.1
  have h : ContDiff ℝ ∞ g := layer_joint hc β N
  have h' := Laplace.Probe.horiz_smooth h
  have e (u : Flat N) :
      hessian (layer β c u) 0 =
        Laplace.Probe.horiz (Laplace.Probe.horiz g) (0,u) := by
    have he := Laplace.Probe.horiz_eq h' u
    rw [Laplace.Probe.horiz_eq h u] at he
    exact (congrFun he 0).symm
  simp_rw [e]
  exact (Laplace.Probe.horiz_smooth h').continuous.comp (continuous_const.prodMk continuous_id)

lemma layer_zero (β : ℝ) (c : SU2 → ℝ) (hu : ‖u‖ ≤ 1) :
    layer β c u 0 = density (potential β) u * retain c u := by
  rw [layer,phase_zero β hu,zero_add]
  rfl

lemma layer_reflect (hc : IsCutoff c) (β : ℝ) (u : Flat N) (X : Chart.Field N) :
    layer β c (reflect N 0 u) ((turns N).act (some 0) X) = layer β c u X := by
  rw [layer,inv_phase,reflected_embed,← map_add,inv_cutoff hc N]
  rfl

end ChargeLimit.BoxLaw
