import SeaFour.Survivors
import SeaFour.Endpoint

/-! The entire nonzero kernel must be used at zero mass. No mere product of propagator bounds is needed. -/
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
variable (f k h l : Row n) (b e : Mark) (ax : Active β U x)
include a hc hd in
theorem atom_support (miss : copies U 0 ≠ debit c + debit d) :
    atom U f k h l c d b e 0 = 0 := by
  by_cases w : Available U c d
  · have p := le_of_not_gt (mt (survives a hc hd w).mp miss)
    have z := p.antisymm (reserve_nonneg U c d 0)
    simp [atom,w,z]
  exact excluded f k h l b e w

include a hc hd in
theorem assembly_support (miss : copies U 0 ≠ debit c + debit d) :
    assembly U f k h l c d 0 = 0 := by
  simp only [assembly,block,atom_support a hc hd _ _ _ _ _ _ miss,sub_zero,add_zero]

theorem four_selection (r : FixedRegulator) (U : r.gaugeConfig) (f g h k : Row r.geometry.n) :
    (gaugeDensity r.beta U : ℂ) * fieldWord U 0 4 ![f,g,h,k] =
      (gaugeDensity r.beta U : ℂ) * ∑ c ∈ spectrumRows U,
        ∑ d ∈ (spectrumRows U).filter (fun d => copies U 0 = debit c + debit d),
          assembly U f g h k c d 0 := by
  rw [← readout r U f g h k ⟨le_rfl,zero_le_one⟩]
  by_cases z : gaugeDensity r.beta U = 0
  · simp [z]
  congr 1
  exact Finset.sum_congr rfl fun _ p =>
    (Finset.sum_filter_of_ne fun _ q nz => by
      by_contra miss
      exact nz (assembly_support z p q f g h k miss)).symm

theorem too_many (r : FixedRegulator) (U : r.gaugeConfig) (f g h k : Row r.geometry.n)
    (big : 4 < copies U 0) :
    (gaugeDensity r.beta U : ℂ) * fieldWord U 0 4 ![f,g,h,k] = 0 := by
  rw [four_selection]
  suffices ∀ c d : ℝ, copies U 0 ≠ debit c + debit d by simp [this]
  intro i j
  unfold debit
  split_ifs <;> omega

#print axioms XuGap.SeaFour.atom_support
#print axioms XuGap.SeaFour.assembly_support
#print axioms XuGap.SeaFour.four_selection
#print axioms XuGap.SeaFour.too_many

end XuGap.SeaFour
