import SeaFour.Arc

/-! Rotate the normalized centered contraction without any reciprocal at a zero mass node. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
variable (f k : Row n) (ax : Active β U x)
def transverse (U : Config n) (f k : Row n) (c : ℝ) : ℂ :=
  (piece U (center U 1) f (partnerRow k) c - ((1-c^2:ℝ):ℂ) * contactAt U f k c) / (c:ℂ)

def turn (U : Config n) (f k : Row n) (c m : ℝ) : ℂ :=
  (across c m : ℂ) * transverse U f k c +
    (along c m : ℂ) * ((rim c : ℂ) * contactAt U f k c)

include a hc in
theorem turn_cont : Continuous (turn U f k c) := by
  apply Continuous.add
  · exact (Complex.continuous_ofReal.comp (across_cont a hc)).mul continuous_const
  exact (Complex.continuous_ofReal.comp (along_cont a hc)).mul continuous_const

theorem turn_zero (U : Config n) (m : ℝ) :
    turn U f k 0 m = contactAt U f k 0 := by
  simp [turn,across,along,rim]

include ax in
theorem raw_kernel_line :
    piece U (center U x) f (partnerRow k) 0 =
      (x:ℂ)⁻¹ * contactAt U f k 0 := by
  rw [project_right ax,center_kernel ax,apply_smul,inner_smul_right,contactAt,project_inner]

include ax hc in
theorem turn_eq :
    turn U f k c x = (radius c x : ℂ) * piece U (center U x) f (partnerRow k) c := by
  by_cases e : c = 0
  · subst c
    rw [turn_zero,raw_kernel_line f k ax,show radius 0 x = x by
      simp [radius, SeaRows.cost,Real.sqrt_sq ax.2.1.le]]
    rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ax.2.1.ne'),one_mul]
  have u : Active β U 1 := ⟨ax.1,one_pos,le_rfl⟩
  have z := affine_line u ax f k c
  rw [show SeaRows.cost 1 c = 1 by simp [SeaRows.cost],Complex.ofReal_one,one_mul,← radius_sq ax] at z
  have w : (rim c:ℂ)^2 = ((1-c^2:ℝ):ℂ) := by rw [← Complex.ofReal_pow,rim_sq ax.1 hc]
  have p := Complex.ofReal_ne_zero.mpr (radius_pos ax c).ne'
  have q := Complex.ofReal_ne_zero.mpr e
  rw [turn,across,along,if_neg e,transverse]
  push_cast at z w ⊢
  field_simp
  linear_combination -((c:ℂ) * (radius c x:ℂ)) * z + ((c:ℂ) * (radius c x:ℂ) * x * contactAt U f k c) * w

#print axioms XuGap.SeaFour.transverse
#print axioms XuGap.SeaFour.turn
#print axioms XuGap.SeaFour.turn_cont
#print axioms XuGap.SeaFour.turn_zero
#print axioms XuGap.SeaFour.raw_kernel_line
#print axioms XuGap.SeaFour.turn_eq

end XuGap.SeaFour
