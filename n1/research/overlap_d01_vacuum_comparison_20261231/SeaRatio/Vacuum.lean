import SeaZero.Result
import XuGap.WardGramPfaffian

/-! The ordinary ordered Pfaffian and the massive Gram determinant use the original ordering and charge matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open OriginalMeasure ActualU1SourceWellDefinedU01
variable {n : ℕ} [NeZero n] (U : Config n) {β : ℝ} (adm : gaugeDensity β U ≠ 0)
theorem charge_gram (m : ℝ) :
    star (majoranaMatrix U m) * majoranaMatrix U m =
      star (massive U m) * massive U m := by
  have h : star (charge (n:=n)) * ActualFiniteSU2OverlapU01.charge = 1 := by
    rw [SeaRows.charge_star,neg_mul,SeaRows.charge_square,neg_neg]
  rw [majoranaMatrix,star_mul,mul_assoc,← mul_assoc _ ActualFiniteSU2OverlapU01.charge,h,one_mul]

include adm

theorem actual_square (m : ℝ) : vacuum U m ^ 2 = (majoranaMatrix U m).det := by
  haveI := slot_nonzero n
  rw [vacuum,WardGram.pfaffian_square _ (slot_even n) (skew_majorana β U m adm),order_det]

theorem real_vacuum (m : ℝ) : ((vacuum U m).re : ℂ) = vacuum U m := by
  apply Complex.ext
  · simp
  · simp [ActualU2VacuumSign.vacuum_im_zero β U adm]

theorem gram_fourth (m : ℝ) :
    (((vacuum U m).re ^ 4 : ℝ) : ℂ) = Matrix.det (star (massive U m) * massive U m) := by
  have hh : star (majoranaMatrix U m) * majoranaMatrix U m =
      star (massive U m) * massive U m := charge_gram U m
  rw [← hh,Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,
    ← actual_square U adm,← real_vacuum U adm m,Complex.ofReal_re]
  simp only [star_pow,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

#print axioms XuGap.SeaRatio.charge_gram
#print axioms XuGap.SeaRatio.actual_square
#print axioms XuGap.SeaRatio.real_vacuum
#print axioms XuGap.SeaRatio.gram_fourth

end XuGap.SeaRatio
