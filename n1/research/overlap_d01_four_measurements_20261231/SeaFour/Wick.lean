import SeaFour.Draw

/-! Eliminate the fourth physical source slot in the supplied order by the native exterior equation. -/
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
variable (f g h k : Row n) (ax : Active β U x)
open OriginalMeasure.Occupied hiding raw

def pairBra (f g : Row n) :=
  OriginalMeasure.Occupied.raw g (OriginalMeasure.Occupied.raw f 1)

theorem pair_ket (U : Config n) (m : ℝ) :
    fieldKet U m (pairBra f g) = fieldWord U m 2 ![f,g] := by
  rw [← field_read]
  simp [pairBra,blade,raw_apply,gen,ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail]

theorem four_ket (U : Config n) (m : ℝ) :
    fieldWord U m 4 ![f,g,h,k] = fieldKet U m (OriginalMeasure.Occupied.raw k
      (OriginalMeasure.Occupied.raw h (pairBra f g))) := by
  rw [← field_read]
  simp [pairBra,blade,raw_apply,gen,ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail,mul_assoc]

include ax

theorem four_step :
    fieldWord U x 4 ![f,g,h,k] =
      line (SeaRows.raw U x) k h * fieldWord U x 2 ![f,g] -
      (line (SeaRows.raw U x) k g * fieldWord U x 2 ![f,h] -
        line (SeaRows.raw U x) k f * fieldWord U x 2 ![g,h]) := by
  rw [four_ket,remove_last ax]
  have p (r : Row n) : raised U x k ⬝ᵥ r = line (SeaRows.raw U x) k r := by
    rw [raised,line,Matrix.dotProduct_mulVec]
  rw [← pair_ket,← pair_ket,← pair_ket]
  simp only [pairBra,remove_raw,remove_empty,sub_zero,map_zero,map_sub,map_smul,
    smul_eq_mul,p]

theorem four_word :
    fieldWord U x 4 ![f,g,h,k] = vacuum U x *
      (line (SeaRows.raw U x) f g * line (SeaRows.raw U x) h k -
        line (SeaRows.raw U x) f h * line (SeaRows.raw U x) g k +
        line (SeaRows.raw U x) f k * line (SeaRows.raw U x) g h) := by
  rw [four_step f g h k ax,two_field ax,two_field ax,two_field ax]
  rw [flip_row (raw_charge ax) k h,flip_row (raw_charge ax) k g,flip_row (raw_charge ax) k f,
    flip_row (raw_charge ax) g f,flip_row (raw_charge ax) h f,flip_row (raw_charge ax) h g]
  ring

#print axioms XuGap.SeaFour.pairBra
#print axioms XuGap.SeaFour.pair_ket
#print axioms XuGap.SeaFour.four_ket
#print axioms XuGap.SeaFour.four_step
#print axioms XuGap.SeaFour.four_word

end XuGap.SeaFour
