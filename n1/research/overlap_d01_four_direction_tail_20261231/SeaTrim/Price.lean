import SeaTrim.Meshes

/-! The interpolation charge when four of the directions are retained exactly. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare

def fee (s : ℕ) (a : ℝ) : ℝ := (1+a)^(s+2) / a^2

variable (s : ℕ) {a T W : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hw : 0 < W)

include ha in
theorem fee_nn : 0 ≤ fee s a := by unfold fee; positivity

include ha in
theorem fee_lower : a^s ≤ fee s a := by
  rw [fee,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_left₀ ha.le (by linarith) _

include ha ht hw in
theorem no_rotation (h : T ≤ a * W) :
    T^(s+2) ≤ fee s a * T^2 * W^s := by
  calc
    _ = T^2 * T^s := by rw [pow_add,mul_comm]
    _ ≤ T^2 * (a*W)^s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h _) (sq_nonneg _)
    _ = a^s * T^2 * W^s := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact fee_lower s ha

include ha hw in
theorem radius_choice (h : a * W < T) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r^2*T = a*W := by
  have p := mul_pos ha hw
  have v : 0 < T := p.trans h
  refine ⟨Real.sqrt (a*W/T), Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · exact Real.sqrt_le_one.mpr ((div_le_one v).mpr h.le)
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ v.ne']

include ha in
theorem rotated_charge {r : ℝ} (hr : 0 < r) (e : r^2*T = a*W) :
    ((1+a)*W)^(s+2) / r^4 = fee s a * T^2 * W^s := by
  have p := congrArg (fun x : ℝ => x^2) e
  simp only [mul_pow,← pow_mul] at p
  rw [show (2:ℕ)*2=4 from rfl] at p
  rw [fee,div_eq_iff (by positivity),mul_pow,pow_add W]
  calc
    _ = (1+a)^(s+2) / a^2 * (a^2*W^2) * W^s := by field_simp; ring
    _ = _ := by rw [← p]; ring

#print axioms XuGap.SeaTrim.fee
#print axioms XuGap.SeaTrim.fee_nn
#print axioms XuGap.SeaTrim.fee_lower
#print axioms XuGap.SeaTrim.no_rotation
#print axioms XuGap.SeaTrim.radius_choice
#print axioms XuGap.SeaTrim.rotated_charge

end XuGap.SeaTrim
