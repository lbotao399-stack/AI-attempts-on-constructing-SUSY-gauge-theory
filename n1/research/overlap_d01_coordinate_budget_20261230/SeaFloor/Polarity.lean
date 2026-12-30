import SeaFloor.Difference

/-! The totalized sign commutes with its argument directly from the original power series. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ}

theorem sign_commutes (H : Op n) : Commute H (polarity H) := by
  have hs : Commute H (slack H) := by
    unfold Commute SemiconjBy slack
    rw [mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,
      (Commute.refl H |>.pow_right 2).eq]
  unfold polarity
  apply Commute.mul_right
  · change H * _ = _ * H
    rw [mul_smul_comm,smul_mul_assoc]
  · apply Commute.tsum_right
    intro k
    change H * _ = _ * H
    rw [mul_smul_comm,smul_mul_assoc,(hs.pow_right k).eq]

variable [NeZero n]
theorem sign_delta (U : Config n) :
    chir - polarity (wilsonH U) = (2 : ℂ) • (chir * (1 - overlap U)) := by
  rw [mul_sub,mul_one,overlap,mul_smul_comm,mul_add,mul_one,
    ← mul_assoc,actual_chir_sq,one_mul]
  module

theorem square_delta (U : Config n) :
    square (chir - polarity (wilsonH U)) = 4 * square (1 - overlap U) := by
  rw [sign_delta,square_smul,Complex.norm_two,square_unitary chir _ (by
    rw [actual_chir_star,actual_chir_sq])]
  norm_num

#print axioms XuGap.SeaFloor.sign_commutes
#print axioms XuGap.SeaFloor.sign_delta
#print axioms XuGap.SeaFloor.square_delta

end XuGap.SeaFloor
