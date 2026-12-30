import SeaHopping.Bands

/-! All six positive Wilson Gram terms commute with the grading. The small square error controls the entire remaining commutator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

open ActualU1AdmittedPolarityU01

theorem color_gram (W : ActualU1WilsonGapAlgebraU01.WilsonFrame (Slot n)) (i j : Fin 4) :
    Commute W.chir (W.crossGram i j) := by
  unfold ActualU1WilsonGapAlgebraU01.WilsonFrame.crossGram
  rw [star_sub,star_one]
  exact (((Commute.one_right _).sub_right (W.chir_star i)).mul_right (W.chir_lap j)).mul_right
    ((Commute.one_right _).sub_right (W.signs i))

theorem gram_comm (W : ActualU1WilsonGapAlgebraU01.WilsonFrame (Slot n)) :
    Commute W.chir W.gramSum := by
  unfold ActualU1WilsonGapAlgebraU01.WilsonFrame.gramSum
  repeat' first | apply Commute.add_right | exact color_gram _ _ _

theorem grade_square :
    square (chir : Op n) = Fintype.card (Slot n) := by
  rw [← product_self,product,actual_chir_star,actual_chir_sq,Matrix.trace_one]
  simp

theorem grade_error (adm : gaugeDensity β U ≠ 0) :
    square (skew chir ((wilsonH U)^2)) ≤ 9/4 * (Fintype.card (Slot n) : ℝ) := by
  let W := actualWilsonFrame U
  let E := W.H^2 - 1 - W.gramSum
  have he : ‖E‖ ≤ 3/4 := by
    have e := W.H_square_error (e:=1/40)
      (fun i j hij => shift_commutator_admitted β U adm i j hij)
    dsimp only [E]
    linarith
  have hc : Commute (chir : Op n) W.gramSum := gram_comm W
  have hh : skew chir ((wilsonH U)^2) = chir * E - E * chir := by
    unfold skew
    change chir * W.H^2 - W.H^2 * chir = _
    dsimp only [E]
    rw [mul_sub,mul_sub,mul_one,sub_mul,sub_mul,one_mul,hc.eq]
    abel
  rw [hh]
  apply (square_comm _ _).trans
  rw [grade_square]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [norm_nonneg E]

#print axioms XuGap.SeaHopping.color_gram
#print axioms XuGap.SeaHopping.gram_comm
#print axioms XuGap.SeaHopping.grade_square
#print axioms XuGap.SeaHopping.grade_error

end XuGap.SeaHopping
