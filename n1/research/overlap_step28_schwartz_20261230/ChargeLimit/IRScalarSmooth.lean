import ChargeLimit.IRRegular

/-! Smoothness of the phase and both radial quotients through the origin. -/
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

lemma z_smooth (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun x => z (a x) (U x)) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [z,phase,Pi.smul_apply,smul_eq_mul]
  have hh : ContDiffAt ℝ ∞ (fun x => (↑(a x * U x i) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (ha.mul (show ContDiffAt ℝ ∞ (fun x => U x i) x by fun_prop))
  fun_prop

lemma eval (hu : ContDiffAt ℝ ∞ U x) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun x => U x i) x := by fun_prop

lemma odd_smooth (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun x => oddPart (a x) (U x)) x := by
  apply contDiffAt_pi.mpr
  intro i
  exact (eval hu i).mul (sinc_smooth.contDiffAt.comp x (ha.mul (eval hu i)))

lemma even_smooth (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun x => evenPart (a x) (U x)) x := by
  have h := sinc_smooth
  unfold evenPart
  fun_prop

end ChargeLimit.Infrared
