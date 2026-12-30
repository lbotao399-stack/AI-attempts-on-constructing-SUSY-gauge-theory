import Calibration.Curve

/-! Least squares for a complex Hilbert space with a real fit parameter. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H}

def normCurve (x y : H) : Curve := ⟨‖x‖^2,(⟪x,y⟫_ℂ).re,‖y‖^2⟩

theorem norm_eval (x y : H) (r : ℝ) :
    quad (normCurve x y) r = ‖r • x + y‖^2 := by
  rw [← Complex.coe_smul,norm_add_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left]
  simp only [quad,normCurve,RCLike.re_to_complex,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  ring

theorem norm_convex (x y : H) : convexData (normCurve x y) := by
  refine ⟨sq_nonneg _,fun h => ?_⟩
  have hx : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  simp [normCurve,hx]

theorem faithful {p : Curve} {x y : H}
    (h : ∀ r : ℝ, quad p r = ‖r • x + y‖^2) :
    p = normCurve x y := by
  calc p = interpolate (quad p 1) (quad p 2) (quad p 3) := (recover_curve _).symm
       _ = normCurve x y := by
          rw [h,h,h,← norm_eval,← norm_eval,← norm_eval,recover_curve]

#print axioms XuGap.Calibration.normCurve
#print axioms XuGap.Calibration.norm_eval
#print axioms XuGap.Calibration.norm_convex
#print axioms XuGap.Calibration.faithful

end XuGap.Calibration
