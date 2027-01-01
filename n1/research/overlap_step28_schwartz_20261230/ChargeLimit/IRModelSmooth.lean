import ChargeLimit.IRHopSmooth
import ChargeLimit.IRScaledSmooth
import ChargeLimit.IRBubble

/-! Smoothness of the complete radial expression at and away from zero. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {f g : E → Phase} {a : E → ℝ} {U W : E → Space}

lemma trace_smooth {B : E → Screening.Block} (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => trace (B y)) x :=
  (traceLinearMap Screening.Slot ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp x hb

theorem smooth (i : Fin 4) (ha : ContDiffAt ℝ ∞ a x)
    (hu : ContDiffAt ℝ ∞ U x) (hw : ContDiffAt ℝ ∞ W x)
    (su : Safe (a x) (U x)) (sw : Safe (a x) (W x)) :
    ContDiffAt ℝ ∞ (fun y => reduced i (a y) (U y) (W y)) x := by
  have hl := spin_smooth (scaled_smooth ha hu su)
  have hm := spin_smooth (scaled_smooth ha hw sw)
  have hf := z_smooth ha hu
  have hg := z_smooth ha hw
  have h₁ := trace_smooth (hl.mul (second_smooth i hf hg (unitary _ _) (unitary _ _)))
  have h₂ := trace_smooth ((hl.mul (first_smooth i hf hg (unitary _ _) (unitary _ _))).mul
    (hm.mul (first_smooth i hg hf (unitary _ _) (unitary _ _))))
  exact re_smooth.contDiffAt.comp x
    ((((cast_smooth.contDiffAt.comp x ha).mul h₁).div_const 2).sub (h₂.div_const 4))

abbrev Data := ℝ × Space × ℝ
def model (i j : Fin 4) (p : Data) :=
  reduced i p.1 p.2.1 (p.2.1 + p.2.2 • Annulus.axis j)

lemma model_smooth (i j : Fin 4) {p : Data} (h : Safe p.1 p.2.1)
    (k : Safe p.1 (p.2.1 + p.2.2 • Annulus.axis j)) :
    ContDiffAt ℝ ∞ (model i j) p :=
  smooth i (a:=Prod.fst) (U:=fun p : Data => p.2.1)
    (W:=fun p => p.2.1 + p.2.2 • Annulus.axis j)
    (by fun_prop) (by fun_prop) (by fun_prop) h k

end ChargeLimit.Infrared
