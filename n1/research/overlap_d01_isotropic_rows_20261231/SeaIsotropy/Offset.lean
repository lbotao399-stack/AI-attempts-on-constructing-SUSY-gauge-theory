import SeaIsotropy.Deficit

/-! The squared norm keeps the real part of the cross term from the original circle identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

def offset (U : Config n) (x y : ℝ) (v : Vec n) : Vec n :=
  (((vacuum U y).re - (vacuum U x).re : ℝ) : ℂ) • v -
  (((y-x)*(vacuum U x).re : ℝ) : ℂ) • act (center U x) v

omit [NeZero n] in
theorem real_norm_sq (v : Vec n) (a : ℝ) : ‖(a:ℂ) • v‖^2 = a^2 * ‖v‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

include ax in
theorem offset_sq (v : Vec n) :
    ‖offset U x y v‖^2 = ((vacuum U y).re - (vacuum U x).re)^2 * ‖v‖^2 +
      ((((y-x)*(vacuum U x).re)^2 - 2*((vacuum U y).re - (vacuum U x).re) *
      ((y-x)*(vacuum U x).re)*x)) * ‖act (star (center U x)) v‖^2 := by
  unfold offset
  rw [norm_sub_sq (𝕜:=ℂ),real_norm_sq,real_norm_sq,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,center_length ax]
  simp only [Complex.re_ofReal_mul, RCLike.re_to_complex, real_diagonal ax]
  ring

include ax in
theorem offset_block (v : Vec n) (c : ℝ) :
    ‖offset U x y (act (heightProjection U c) v)‖^2 =
      shear x y (vacuum U x).re (vacuum U y).re c * component U v c ^ 2 := by
  rw [offset_sq ax,shear,add_mul,mul_assoc _ (intensity _ _),← speed_eq ax]
  rfl

#print axioms XuGap.SeaIsotropy.offset
#print axioms XuGap.SeaIsotropy.real_norm_sq
#print axioms XuGap.SeaIsotropy.offset_sq
#print axioms XuGap.SeaIsotropy.offset_block

end XuGap.SeaIsotropy
