import ChargeLimit.IRCoefficient

/-! Pointwise identification of the subtracted coefficient, before angular averaging. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis)

lemma angular (e : i ≠ j) (hu : ‖u‖ = 1) :
    coefficient i j u - coefficient i i u = Annulus.lead i j u := by
  have hh : axis j i = 0 := (PiLp.single_apply 2 ℝ j 1 i).trans (if_neg e)
  have he : axis i i = 1 := (PiLp.single_apply 2 ℝ i 1 i).trans (if_pos rfl)
  simp only [coefficient,slope,hh,he,Annulus.lead,Annulus.coord,Annulus.mixed,hu,
    one_pow,div_one]
  ring

end ChargeLimit.Infrared
