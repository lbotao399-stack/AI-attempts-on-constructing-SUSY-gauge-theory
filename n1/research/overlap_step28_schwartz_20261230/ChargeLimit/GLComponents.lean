import ChargeLimit.GLGradient
import ChargeLimit.GLProducts

/-! Componentwise regularity of the rescaled link differences and the ghost operator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {R H : E → ℝ} {U V W : E → Space}
variable {P Q : Jet A B} {T : Jet B D}

lemma cast_smooth (hr : ContDiffAt ℝ ∞ R x) :
    ContDiffAt ℝ ∞ (fun y => (R y:ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hr

lemma diff_smooth (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x) (a : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => diff (R y) (U y) a) x := by
  have hi := Infrared.eval hu a
  have hs := Infrared.sinc_smooth
  have hd : ContDiffAt ℝ ∞ (fun y => oddPart (R y) (U y) a) x :=
    contDiffAt_pi.mp (Infrared.odd_smooth hr hu) a
  unfold diff
  exact (cast_smooth (by fun_prop)).add ((cast_smooth hd).mul contDiffAt_const)

lemma z_component (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x) (a : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => z (R y) (U y) a) x :=
  contDiffAt_pi.mp (Infrared.z_smooth hr hu) a

lemma works_grad (l r h : ℝ) (i : Fin 4) (u : Space) :
    Works (grad l i) r h u := by
  constructor
  intro E _ _ x R H U W y
  refine ⟨fun a _ => (diff_smooth y.r_s y.u_s a).neg,fun a _ =>
    contDiffAt_const.mul (z_component y.r_s y.u_s a),fun a _ => ?_⟩
  exact (((cast_smooth y.r_s).mul contDiffAt_const).mul contDiffAt_const).mul
    (z_component y.r_s y.u_s a)

lemma works_ghost (l r h : ℝ) (i : Fin 4) (u : Space) :
    Works (ghost l i) r h u :=
  let p := works_grad l r h i u
  (p.adj.mul p).add (works_unit Sc r h u).mass

lemma denom_smooth (y : Point x R H U W r h u) :
    ContDiffAt ℝ ∞ (fun z => denom (R z) (H z) (U z)) x :=
  (contDiffAt_const.mul (Infrared.even_smooth y.r_s y.u_s)).add (y.h_s.pow 2)

end ChargeLimit.VectorLoop
