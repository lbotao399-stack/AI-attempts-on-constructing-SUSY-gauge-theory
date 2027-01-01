import ChargeLimit.IRSpinSmooth
import ChargeLimit.IRScale

/-! Smoothness of the gapped symbol, polar factors and one-hop Wilson symbol. -/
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
open Screening (Block strike)

lemma h_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => spin (Screening.h (f y))) x :=
  spin_smooth (contDiffAt_const.mul (block_smooth hf))

lemma v_smooth (hf : ContDiffAt ℝ ∞ f x) (hu : Dispersion.Unitary (f x)) :
    ContDiffAt ℝ ∞ (fun y => spin (Screening.v (f y))) x :=
  spin_smooth (((radius_smooth hf hu).inv hu.pos.ne').smul (block_smooth hf))

lemma strike_smooth (i : Fin 4) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => strike i (f y) (g y)) x := by
  have hs : ContDiffAt ℝ ∞ (fun y => star (f y i)) x :=
    (starL' ℝ).contDiff.contDiffAt.comp x (contDiffAt_pi.mp hf i)
  unfold strike strike.stepB
  fun_prop

lemma cross_smooth (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hu : Dispersion.Unitary (f x)) (hv : Dispersion.Unitary (g x))
    {B : E → Block} (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => Screening.crossing (f y) (g y) (B y)) x := by
  have hr := (radius_smooth hf hu).add (radius_smooth hg hv)
  have hh : ContDiffAt ℝ ∞ (fun y => Screening.grade (B y)) x := contDiffAt_const.mul hb
  exact (hr.inv (add_pos hu.pos hv.pos).ne').smul
    ((hh.mul (h_smooth hg)).add ((h_smooth hf).mul hh))

end ChargeLimit.Infrared
