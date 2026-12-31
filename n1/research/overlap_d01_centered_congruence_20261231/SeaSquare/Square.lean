import SeaSquare.Charge

/-! The sum of the local roots squares to the full overlap complement. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable (c : Colour U)
include a in
theorem split_right :
    splitRoot U * heightProjection U c = branch U c * heightProjection U c := by
  rw [splitRoot,Finset.sum_mul,Finset.sum_eq_single_of_mem c.val c.property]
  · rw [(height_commutes (energy_branch a c.val) c.val).eq,mul_assoc,height_idem]
  intro h hh ne
  rw [(height_commutes (energy_branch a h) h).eq,mul_assoc,
    separate_heights hh c.property ne,mul_zero]

include a in
theorem split_height : Commute (heightProjection U c) (splitRoot U) := by
  change heightProjection U c * splitRoot U = splitRoot U * heightProjection U c
  rw [split_right a c,splitRoot,Finset.mul_sum,Finset.sum_eq_single_of_mem c.val c.property]
  · rw [← mul_assoc,height_idem,(height_commutes (energy_branch a c.val) c.val).eq]
  intro h hh ne
  rw [← mul_assoc,separate_heights c.property hh (Ne.symm ne),zero_mul]

include a in
theorem split_square : splitRoot U * splitRoot U = limb U := by
  have e (h : ℝ) (hh : h ∈ spectrumRows U) :
      splitRoot U * splitRoot U * heightProjection U h = limb U * heightProjection U h := by
    let q : Colour U := ⟨h,hh⟩
    change splitRoot U * splitRoot U * heightProjection U q = limb U * heightProjection U q
    rw [mul_assoc,split_right a q,← (height_commutes (energy_branch a q.val) q.val).eq,
      ← mul_assoc,split_right a q,mul_assoc,(height_commutes (energy_branch a q.val) q.val).eq,
      ← mul_assoc,square_height a q]
  have j := Finset.sum_congr (show spectrumRows U = spectrumRows U from rfl) e
  rw [← Finset.mul_sum,← Finset.mul_sum,spectral_partition,mul_one,mul_one] at j
  exact j

#print axioms XuGap.SeaSquare.split_right
#print axioms XuGap.SeaSquare.split_height
#print axioms XuGap.SeaSquare.split_square

end XuGap.SeaSquare
