import SeaLocal.Kernel

/-! An original Pfaffian increment pays the centered square, including every zero line. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (h : x ≤ y)

def intensity (x c : ℝ) := (1-c^2) / cost x c
def slope (U : Config n) (x c : ℝ) := x / 2 * count U c * intensity x c

include ax
theorem intensity_nonneg (hc : c ∈ spectrumRows U) : 0 ≤ intensity x c :=
  div_nonneg (sub_nonneg.mpr (gap_to_one ax.1 hc)) (cost_pos ax c).le

theorem slope_nonneg (hc : c ∈ spectrumRows U) : 0 ≤ slope U x c :=
  mul_nonneg (mul_nonneg (div_nonneg ax.2.1.le (by norm_num)) (count_nonneg _ _))
    (intensity_nonneg ax hc)

include h

theorem kernel_slope :
    (1+(y-x)*slope U x 0)^4 * cost x 0 ^ copies U 0 ≤ cost y 0 ^ copies U 0 := by
  obtain ⟨k,hk⟩ := native_even ax.1
  have xp := ax.2.1
  have r : 0 ≤ (y-x)/x := div_nonneg (sub_nonneg.mpr h) xp.le
  have z : (y-x)*slope U x 0 = (k:ℝ) * ((y-x)/x) := by
    rw [slope,count_eq,hk,intensity,cost]
    push_cast
    field_simp
    ring
  have a := one_add_mul_le_pow (le_trans (by norm_num) r) k
  have e : (1+(y-x)/x)*x = y := by rw [add_mul,div_mul_cancel₀ _ xp.ne'];ring
  have t : (1+(k:ℝ)*((y-x)/x))*x^k ≤ y^k := by
    apply (mul_le_mul_of_nonneg_right a (pow_nonneg xp.le _)).trans_eq
    rw [← mul_pow,e]
  rw [z,hk,show cost x 0 = x^2 by simp [cost],show cost y 0 = y^2 by simp [cost],
    ← pow_mul,← pow_mul,show 2 * (2*k) = k*4 by omega,pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) t 4

theorem spectral_slope (hc : c ∈ spectrumRows U) :
    (1+(y-x)*slope U x c)^4 * cost x c ^ copies U c ≤ cost y c ^ copies U c := by
  by_cases hz : c = 0
  · subst c;exact kernel_slope ax h
  have w : (y-x)*slope U x c ≤ (y^2-x^2)*fee U x c := by
    rw [slope,fee,if_neg hz]
    change _ ≤ (y^2-x^2)*(count U c/4*intensity x c)
    linarith only [mul_nonneg (sq_nonneg (y-x))
      (mul_nonneg (count_nonneg U c) (intensity_nonneg ax hc))]
  apply le_trans _ (block_price ax h hc)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr h) (slope_nonneg ax hc)))
    (add_le_add_left w _) 4) (pow_nonneg (cost_pos ax c).le _)

#print axioms XuGap.SeaLocal.intensity
#print axioms XuGap.SeaLocal.slope
#print axioms XuGap.SeaLocal.intensity_nonneg
#print axioms XuGap.SeaLocal.slope_nonneg
#print axioms XuGap.SeaLocal.kernel_slope
#print axioms XuGap.SeaLocal.spectral_slope

end XuGap.SeaLocal
