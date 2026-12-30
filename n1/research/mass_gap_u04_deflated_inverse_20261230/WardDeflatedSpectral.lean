import XuGap.WardDeflatedWeights
import XuGap.WardDeflatedDistance

/-!
# The energy left after projecting out a subspace
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem turned_sum (P : Matrix I I ℂ) (v : I → ℝ) :
    (P * spec (frame A) v).trace.re = ∑ i, v i * (turn A P i i).re := by
  change (P * (frame A * Matrix.diagonal _ * (frame A)ᴴ)).trace.re = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc]
  simp only [turn,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero,mul_comm]

variable [Nonempty I]

theorem projected_sum (v : I → ℝ) {P : Matrix I I ℂ} (hs : Pᴴ = P) (hp : P * P = P) :
    remaining (fun i => v i ^ 2) (diagLoss A P) =
      1 + energy (P * spec (frame A) v) := by
  let B := spec (frame A) v
  have he : P * B * (P * B)ᴴ = P * (B * B) * P := by
    have ht : Bᴴ = B := self_spec A _
    rw [Matrix.conjTranspose_mul,hs,ht]
    simp only [Matrix.mul_assoc]
  rw [energy,he,Matrix.trace_mul_cycle,hp]
  unfold B
  rw [spec_mul _ (frame_unit A),turned_sum,remaining]
  simp only [diagLoss,sub_sub_cancel,Pi.mul_apply,pow_two]

theorem spectral_sum (v : I → ℝ) :
    energy (spec (frame A) v) = ∑ i, v i ^ 2 := by
  have h := projected_sum A v (P := 1) Matrix.conjTranspose_one (Matrix.one_mul _)
  simp only [remaining,diagLoss,turn,Matrix.mul_one,frame_unit,Matrix.one_apply_eq,
    Complex.one_re,sub_self,sub_zero,mul_one,Matrix.one_mul] at h
  exact (add_left_cancel h).symm

#print axioms XuGap.WardDeflated.turned_sum
#print axioms XuGap.WardDeflated.projected_sum
#print axioms XuGap.WardDeflated.spectral_sum

end XuGap.WardDeflated
