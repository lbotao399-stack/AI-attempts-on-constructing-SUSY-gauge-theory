import SeaChiral.Affine

/-! The zero height uses the unsquared ratio. One unmatched pair suffices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaIsotropy
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax in
theorem null_value (f k : Row n) :
    sliced U x f (partnerRow k) 0 =
      -(((vacuum U x).re / x : ℝ) : ℂ) * contactAt U f k 0 := by
  rw [vacuum_line ax,project_right ax,center_kernel ax,apply_smul,inner_smul_right,
    contactAt,project_inner,Complex.ofReal_div,div_eq_mul_inv]
  ring

include ax ay h px py in
theorem null_increment (f k : Row n) (hc : (0:ℝ) ∈ spectrumRows U) :
    ‖sliced U y f (partnerRow k) 0 - sliced U x f (partnerRow k) 0‖ ≤
      ((vacuum U y).re / y - (vacuum U x).re / x) *
        (component U (dual f) 0 * component U (dual k) 0) := by
  have g := sub_nonneg.mpr ((div_le_div_iff₀ ax.2.1 ay.2.1).mpr (zero_removal ax h px py hc))
  rw [null_value ax,null_value ay,← sub_mul,show ∀ a b : ℂ, -a - -b = -(a-b) from fun a b => by ring,← Complex.ofReal_sub,norm_mul,
    norm_neg,Complex.norm_real,Real.norm_of_nonneg g]
  exact mul_le_mul_of_nonneg_left (contact_bound U f k 0) g

#print axioms XuGap.SeaChiral.null_value
#print axioms XuGap.SeaChiral.null_increment

end XuGap.SeaChiral
