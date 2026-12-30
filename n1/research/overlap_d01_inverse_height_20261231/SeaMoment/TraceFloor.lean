import SeaMoment.Pencil
import SeaMoment.Price

/-! A compulsory amount of spectral weight away from the upper endpoint on each supported field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

def deficitAt (U : Config n) (c : ℝ) := count U c * (1-c^2)
def deficit (U : Config n) := ∑ c ∈ spectrumRows U, deficitAt U c

variable (adm : gaugeDensity β U ≠ 0)
include adm

theorem gap_to_one (hc : c ∈ spectrumRows U) : c^2 ≤ 1 := by
  have a : Active β U 1 := ⟨adm,one_pos,le_rfl⟩
  nlinarith [height_nonneg hc,height_unit a hc]

theorem bulk_to_deficit (hc : c ∈ spectrumRows U) :
    bulk U c ≤ 28 * deficitAt U c := by
  have y := gap_to_one adm hc
  have m := magnitude_nonneg adm c
  have s := discounted_magnitude adm hc
  have b : magnitude U c ≤ 7 * count U c := by
    linarith only [s,mul_le_mul_of_nonneg_right
      (show 1/7 ≤ discount c from le_max_left _ _) m]
  have v : c^2 * magnitude U c ≤ 7 * count U c :=
    (mul_le_of_le_one_left m y).trans b
  unfold bulk bell deficitAt
  linarith only [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr y)]

theorem deficit_floor (hn : 2 ≤ n) :
    (Fintype.card (Slot n):ℝ) * SeaHopping.rate n / 28 ≤ deficit U := by
  have e := (bulk_floor adm hn).trans
    (Finset.sum_le_sum (s:=spectrumRows U) (fun c hc => bulk_to_deficit adm hc))
  rw [← Finset.mul_sum] at e
  unfold deficit
  linarith only [e]

#print axioms XuGap.SeaMoment.deficitAt
#print axioms XuGap.SeaMoment.deficit
#print axioms XuGap.SeaMoment.gap_to_one
#print axioms XuGap.SeaMoment.bulk_to_deficit
#print axioms XuGap.SeaMoment.deficit_floor

end XuGap.SeaMoment
