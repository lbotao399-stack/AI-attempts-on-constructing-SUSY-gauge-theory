import SeaTrim.Complement

/-! Only the projected low area outside the retained directions needs the inverse endpoint scale. -/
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
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)

def leak (U : Config n) (b : ℝ) :=
  ∑ c ∈ spectrumRows U, if c < b then area I F U c else 0

theorem leak_nn (U : Config n) (b : ℝ) : 0 ≤ leak I F U b := by
  exact Finset.sum_nonneg (fun c _ => by split; exact area_nn _ _ _ _; exact le_rfl)

theorem high_weight {b c : ℝ} (hb : 0 < b) (h : b ≤ c) (ht : 0 < t) (hu : t ≤ 1) :
    SeaLocal.weight t c ≤ 1/b := by
  have p : 0 < SeaRows.cost t c := by
    rw [SeaRows.cost]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ht)
      (mul_nonneg (by nlinarith) (sq_nonneg _))
  rw [SeaLocal.weight,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [intensity,div_pow,one_pow,div_le_div_iff₀ p (sq_pos_of_pos hb),one_mul]
  by_cases e : 1-c^2 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg _)).trans p.le
  rw [SeaRows.cost]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ c+b by linarith),
    mul_nonneg (sq_nonneg c) (sq_nonneg b),mul_nonneg (not_le.mp e).le (sq_nonneg t)]

variable (H R : ι → Row n)

theorem rest_area (h : Split I F H R k U) (c : ℝ) (hc : c ∈ spectrumRows U) :
    area I R U c ≤ area I F U c := by
  have y := area_warp I H R h.2.1 c hc 1
  rw [warp_one F H R h.1,norm_one,one_pow,one_mul] at y
  rw [y]
  exact le_add_of_nonneg_left (area_nn I H U c)

#print axioms XuGap.SeaTrim.leak
#print axioms XuGap.SeaTrim.leak_nn
#print axioms XuGap.SeaTrim.high_weight
#print axioms XuGap.SeaTrim.rest_area

end XuGap.SeaTrim
