import SeaTrim.Closure
import SeaTrim.Price

/-! Remove the first four directions from all but two factors, including the case of a zero tail. -/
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

variable (s : ℕ) {a t D T B C : ℝ} (ha : 0 < a) (hd : 0 ≤ D) (ht : 0 ≤ T)
variable {V : ℂ → ℝ → ℂ} (degree : ∀ m, ReverseAt 4 (fun z => V z m))
variable (plain : PathBound t (D * T^(s+2)) C (V 1))
variable (disk : ∀ z, PathBound t (D * (‖z‖^2*T+B)^(s+2)) C (V z))

include ha hd ht degree plain disk in
theorem positive_trim {W : ℝ} (hw : 0 < W) (bw : B ≤ W) (hb : 0 ≤ B) :
    PathBound t (D * (fee s a * T^2 * W^s)) C (V 1) := by
  rcases le_or_gt T (a*W) with h|h
  · exact inflate plain (mul_le_mul_of_nonneg_left (no_rotation s ha ht hw h) hd)
  obtain ⟨r,hr,hr',e⟩ := radius_choice ha hw h
  have q (z : ℂ) (hz : ‖z‖ = r) : PathBound t (D * ((1+a)*W)^(s+2)) C (V z) := by
    refine inflate (disk z) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hd)
    rw [hz,e]
    linarith
  have j := circle_path (k:=4) (V:=V) hr hr' degree q
  rwa [mul_div_assoc,rotated_charge s ha hr e] at j

include ha hd ht degree plain disk in
theorem trim (hb : 0 ≤ B) :
    PathBound t (D * (fee s a * T^2 * B^s)) C (V 1) := by
  apply close_budget (A:=fun W => D * (fee s a * T^2 * W^s)) (B:=B) (by fun_prop)
  intro W h
  exact positive_trim s ha hd ht degree plain disk (hb.trans_lt h) h.le hb

#print axioms XuGap.SeaTrim.positive_trim
#print axioms XuGap.SeaTrim.trim

end XuGap.SeaTrim
