import SeaHopping.Scalar

/-! The real trace pairing and the column sum use the same order of the full spin, colour and site indices. -/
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
variable {n : ℕ}

def product (A B : Op n) := (Matrix.trace (star A * B)).re

theorem trace_entries (A B : Op n) :
    product A B = ∑ j, ∑ i, (star (A i j) * B i j).re := by
  simp only [product,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,
    Complex.re_sum]

theorem product_self (A : Op n) : product A A = square A := by
  rw [trace_entries]
  simp only [square,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    neg_mul,sub_neg_eq_add,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem product_change (V A B : Op n) (h : V * star V = 1) :
    product (star V * A * V) (star V * B * V) = product A B := by
  unfold product
  simp only [star_mul,star_star]
  rw [show star V * (star A * V) * (star V * B * V) =
      star V * (star A * (V * star V) * B) * V by noncomm_ring,h,mul_one,
    Matrix.trace_mul_comm,← mul_assoc,h,one_mul]

theorem square_change (V A : Op n) (h : V * star V = 1) :
    square (star V * A * V) = square A := by
  rw [← product_self,product_change V A A h,product_self]

theorem real_entry (z : ℂ) (x y : ℝ) :
    (star (z * x) * (z * y)).re = (x * y) * ‖z‖ ^ 2 := by
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

#print axioms XuGap.SeaHopping.product
#print axioms XuGap.SeaHopping.trace_entries
#print axioms XuGap.SeaHopping.product_self
#print axioms XuGap.SeaHopping.product_change
#print axioms XuGap.SeaHopping.square_change
#print axioms XuGap.SeaHopping.real_entry

end XuGap.SeaHopping
