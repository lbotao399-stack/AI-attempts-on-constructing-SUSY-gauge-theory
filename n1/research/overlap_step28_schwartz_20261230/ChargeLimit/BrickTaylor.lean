import ChargeLimit.WallLaw
import ChargeLimit.ProbeQuadratic

/-! First-order Taylor control with quadratic remainder in the fixed plaquette space. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Laplace.Probe (diff variation D)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : E → F} {M : ℝ} {x : E}

lemma growth (h : ContDiff ℝ ∞ g) (hb : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ g z‖ ≤ M)
    (hx : ‖x‖ ≤ 1) : ‖g x - g 0‖ ≤ M * ‖x‖ := by
  simpa only [sub_zero] using variation h (x:=0) (y:=x) (r:=1)
    (fun z hz => hb z (by simpa using hz)) (by simpa using hx)

lemma remainder (h : ContDiff ℝ ∞ g) (hm : 0 ≤ M)
    (hb : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M)
    (hx : ‖x‖ ≤ 1) :
    ‖g x - g 0 - fderiv ℝ g 0 x‖ ≤ M * ‖x‖^2 := by
  let G := fun z => g z - g 0 - fderiv ℝ g 0 z
  have hg : ContDiff ℝ ∞ G := (h.sub contDiff_const).sub (fderiv ℝ g 0).contDiff
  have he (z) (hz : ‖z - 0‖ ≤ ‖x‖) : ‖fderiv ℝ G z‖ ≤ M * ‖x‖ := by
    rw [sub_zero] at hz
    have hd := ((D h z).sub_const (g 0)).sub (fderiv ℝ g 0).hasFDerivAt
    change ‖fderiv ℝ ((fun z => g z - g 0) - ⇑(fderiv ℝ g 0)) z‖ ≤ _
    rw [hd.fderiv]
    exact (growth (diff h) hb (hz.trans hx)).trans (mul_le_mul_of_nonneg_left hz hm)
  simpa only [G,map_zero,sub_self,sub_zero,sq,mul_assoc] using
    variation hg he (y:=x) (by simp)
end

end ChargeLimit.BoxLaw
