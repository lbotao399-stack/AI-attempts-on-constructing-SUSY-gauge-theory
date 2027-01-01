import ChargeLimit.IRSpinSmooth
import ChargeLimit.IRScalarSmooth

/-! All derivatives of the rescaled propagator on the safe chart. -/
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

lemma denom_smooth (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun x => denom (a x) (U x)) x := by
  have hz := z_smooth ha hu
  have hr := radius_smooth hz (unitary _ _)
  have hm : ContDiffAt ℝ ∞ (fun x => mass (z (a x) (U x))) x :=
    mass_smooth.contDiffAt.comp x hz
  have ho := odd_smooth ha hu
  have he := even_smooth ha hu
  have hp := (unitary (a x) (U x)).pos
  unfold denom Screening.gap
  fun_prop (disch:=positivity)

lemma scaled_smooth (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ U x)
    (h : Safe (a x) (U x)) :
    ContDiffAt ℝ ∞ (fun x => scaled (a x) (U x)) x :=
  (ha.smul contDiffAt_const).sub (((denom_smooth ha hu).inv (positive h).ne').smul
    (slash_smooth.contDiffAt.comp x (odd_smooth ha hu)))

end ChargeLimit.Infrared
