import ChargeLimit.IRBandSmooth

/-! Smooth two-insertion overlap kernel, including the full gapped second variation. -/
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

variable (i : Fin 4) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
  (hu : Dispersion.Unitary (f x)) (hv : Dispersion.Unitary (g x))

include hf hg hu hv

lemma first_smooth : ContDiffAt ℝ ∞ (fun y => first i (f y) (g y)) x := by
  have hr := (contDiffAt_const (c:=(2:ℝ))).mul (radius_smooth hg hv)
  have hb := strike_smooth i hf hg
  exact (hr.inv (mul_pos (by norm_num) hv.pos).ne').smul
    (hb.sub ((v_smooth hf hu).mul (cross_smooth hf hg hu hv hb)))

lemma two_smooth : ContDiffAt ℝ ∞ (fun y => Screening.two (f y) (g y)
    (strike i (f y) (g y)) (strike i (g y) (f y))) x := by
  have hr := (contDiffAt_const (c:=(2:ℝ))).mul (radius_smooth hf hu)
  have hb := strike_smooth i hf hg
  have hc := strike_smooth i hg hf
  exact (hr.inv (mul_pos (by norm_num) hu.pos).ne').smul
    (((contDiffAt_const.mul hb).mul (contDiffAt_const.mul hc)).sub
      ((cross_smooth hf hg hu hv hb).mul (cross_smooth hg hf hv hu hc)))

lemma second_smooth : ContDiffAt ℝ ∞ (fun y => second i (f y) (g y)) x := by
  have hr := (contDiffAt_const (c:=(2:ℝ))).mul (radius_smooth hf hu)
  have hvx := first_smooth i hf hg hu hv
  have hx := cross_smooth hg hf hv hu (strike_smooth i hg hf)
  exact (hr.inv (mul_pos (by norm_num) hu.pos).ne').smul
    (((((contDiffAt_const (c:=(2:ℝ))).smul hvx).mul hx).neg).sub
      ((v_smooth hf hu).mul (two_smooth i hf hg hu hv)))

end ChargeLimit.Infrared
