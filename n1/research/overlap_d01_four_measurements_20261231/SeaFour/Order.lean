import SeaFour.Physical

/-! Move a defect to the first slot using the actual alternating ket. -/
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
variable (r : FixedRegulator) (U : r.gaugeConfig)
variable (f g h k : Row r.geometry.n) (m : ℝ)
open OriginalMeasure.Occupied hiding raw

theorem first_flip :
    wordAt r U g f h k m = - wordAt r U f g h k m := by
  rw [wordAt,wordAt,four_ket,four_ket,pairBra,pairBra,raw_anti f g]
  simp only [map_neg,mul_neg,neg_neg]

theorem middle_flip :
    wordAt r U f h g k m = - wordAt r U f g h k m := by
  rw [wordAt,wordAt,four_ket,four_ket,pairBra,pairBra,raw_anti g h]
  simp only [map_neg,mul_neg,neg_neg]

theorem last_flip :
    wordAt r U f g k h m = - wordAt r U f g h k m := by
  rw [wordAt,wordAt,four_ket,four_ket,raw_anti h k]
  simp only [map_neg,mul_neg,neg_neg]

theorem defect_word (f' : Row r.geometry.n) :
    wordAt r U f g h k m - wordAt r U f' g h k m = wordAt r U (f-f') g h k m := by
  simp only [wordAt,four_ket,pairBra,map_sub,LinearMap.sub_apply,mul_sub]

def positioned (i : Fin 4) (m : ℝ) :=
  if i.val = 0 then wordAt r U f g h k m else
  if i.val = 1 then wordAt r U g f h k m else
  if i.val = 2 then wordAt r U g h f k m else wordAt r U g h k f m

theorem reorder (i : Fin 4) :
    positioned r U f g h k i m = (-1:ℂ)^i.val * wordAt r U f g h k m := by
  fin_cases i <;> norm_num [positioned]
  · exact first_flip r U f g h k m
  · rw [middle_flip r U g f h k,first_flip,neg_neg]
  · rw [last_flip r U g h f k,middle_flip r U g f h k,first_flip,neg_neg]

#print axioms XuGap.SeaFour.first_flip
#print axioms XuGap.SeaFour.middle_flip
#print axioms XuGap.SeaFour.last_flip
#print axioms XuGap.SeaFour.defect_word
#print axioms XuGap.SeaFour.positioned
#print axioms XuGap.SeaFour.reorder

end XuGap.SeaFour
