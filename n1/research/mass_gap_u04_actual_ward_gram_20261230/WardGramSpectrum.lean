import XuGap.WardGramBlend

/-!
# One singular system for the entire word

Only finite spectral theory is needed. No measurable choice of
eigenvectors will be used in the integral.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def levels := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues

def frame : Matrix I I ℂ :=
  (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvectorUnitary.val

theorem levels_nonneg (i : I) : 0 ≤ levels A i :=
  (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i

theorem frame_unit : (frame A)ᴴ * frame A = 1 :=
  (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvectorUnitary.property.1

theorem frame_onto : frame A * (frame A)ᴴ = 1 :=
  (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvectorUnitary.property.2

theorem spectral : Aᴴ * A =
    frame A * Matrix.diagonal (fun i => (levels A i:ℂ)) * (frame A)ᴴ :=
  (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.spectral_theorem

theorem frame_volume : ‖(frame A).det‖ = 1 := by
  have h := congrArg (fun M : Matrix I I ℂ => ‖M.det‖) (frame_unit A)
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,
    Matrix.det_one,norm_one] at h
  nlinarith [norm_nonneg (frame A).det]

omit [DecidableEq I] in
theorem energy_gram (X Y : Matrix I I ℂ) :
    energy (X * Y) = (Yᴴ * (Xᴴ * X) * Y).trace.re := by
  rw [← energy_adjoint,energy,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem diagonal_energy (v : I → ℝ) (Y : Matrix I I ℂ) :
    (Yᴴ * Matrix.diagonal (fun i => (v i:ℂ)) * Y).trace.re =
      ∑ i, v i * ∑ j, ‖Y i j‖ ^ 2 := by
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,mul_comm]

#print axioms XuGap.WardGram.levels
#print axioms XuGap.WardGram.frame
#print axioms XuGap.WardGram.levels_nonneg
#print axioms XuGap.WardGram.frame_unit
#print axioms XuGap.WardGram.frame_onto
#print axioms XuGap.WardGram.spectral
#print axioms XuGap.WardGram.frame_volume
#print axioms XuGap.WardGram.energy_gram
#print axioms XuGap.WardGram.diagonal_energy

end XuGap.WardGram
