import XuGap.WilsonRemainder
import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus

/-!
# Vector and spectral lower bounds for the Hermitian Wilson kernel

All vectors are in the full complex Euclidean space. No low-mode
projection or choice of an eigenvalue branch occurs in the bound.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev SpinSpace (S : Type*) [Fintype S] := EuclideanSpace ℂ S

local notation "hOp" => (toEuclideanCLM (n := S) (𝕜 := ℂ))

def realForm (v : SpinSpace S) (A : CBlock S) : ℝ :=
  (⟪v, hOp A v⟫_ℂ).re

theorem realForm_one (v : SpinSpace S) : realForm v 1 = ‖v‖^2 := by
  rw [realForm, map_one, ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

theorem realForm_add (v : SpinSpace S) (A B : CBlock S) :
    realForm v (A + B) = realForm v A + realForm v B := by
  simp only [realForm, map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]

theorem realForm_sub (v : SpinSpace S) (A B : CBlock S) :
    realForm v (A - B) = realForm v A - realForm v B := by
  simp only [realForm, map_sub, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]

theorem realForm_scale (v : SpinSpace S) (c : ℝ) (A : CBlock S) :
    realForm v (c • A) = c * realForm v A := by
  rw [realForm, ← Complex.coe_smul c A, map_smul, ContinuousLinearMap.smul_apply,
    inner_smul_right, realForm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem realForm_star_right (u v : SpinSpace S) (A : CBlock S) :
    (⟪u, hOp (star A) v⟫_ℂ).re = (⟪hOp A u, v⟫_ℂ).re := by
  rw [map_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem realForm_star (v : SpinSpace S) (A : CBlock S) :
    realForm v (star A) = realForm v A := by
  rw [realForm, realForm_star_right, realForm]
  simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (hOp A v) v).symm

theorem realForm_square (v : SpinSpace S) (A : CBlock S) :
    realForm v (star A * A) = ‖hOp A v‖ ^ 2 := by
  rw [realForm, map_mul, ContinuousLinearMap.mul_apply, realForm_star_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (hOp A v)

theorem realForm_lower (v : SpinSpace S) (A : CBlock S) {e : ℝ} (h : ‖A‖ ≤ e) :
    -(e * ‖v‖ ^ 2) ≤ realForm v A := by
  have hv := (hOp A).le_opNorm v
  rw [← Matrix.cstar_norm_def] at hv
  apply (abs_le.mp (show |realForm v A| ≤ e * ‖v‖ ^ 2 from ?_)).1
  calc
    _ ≤ ‖v‖ * ‖hOp A v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖v‖ * (e * ‖v‖) := mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = e * ‖v‖ ^ 2 := by ring

theorem matrixEigen_action {A : CBlock S} (h : A.IsHermitian) (i : S) :
    hOp A (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
  apply (WithLp.equiv 2 (S → ℂ)).injective
  exact h.mulVec_eigenvectorBasis i

theorem matrixEigen_norm {A : CBlock S} (h : A.IsHermitian) (i : S) :
    ‖h.eigenvectorBasis i‖ = 1 :=
  h.eigenvectorBasis.orthonormal.norm_eq_one i

theorem realForm_eigen_square {A : CBlock S} (h : A.IsHermitian) (i : S) :
    realForm (h.eigenvectorBasis i) (A * A) = (h.eigenvalues i)^2 := by
  calc
    _ = realForm (h.eigenvectorBasis i) (star A * A) := by
      rw [show star A = A from h]
    _ = _ := by
      rw [realForm_square, matrixEigen_action h, norm_smul, matrixEigen_norm, mul_one,
        Real.norm_eq_abs, sq_abs]

variable (F : SpinTransport S)

theorem SpinTransport.reference_nonneg (v : SpinSpace S) (i j : Fin 4) :
    0 ≤ realForm v (F.reference i j) := by
  rw [SpinTransport.reference, realForm_scale, realForm_square]
  positivity

theorem SpinTransport.reference_lower (v : SpinSpace S) :
    ‖v‖ ^ 2 ≤ realForm v F.squareReference := by
  simp only [SpinTransport.squareReference, realForm_add, realForm_one]
  exact le_add_of_nonneg_right (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (F.reference_nonneg v _ _) (F.reference_nonneg v _ _))
    (F.reference_nonneg v _ _)) (F.reference_nonneg v _ _))
    (F.reference_nonneg v _ _)) (F.reference_nonneg v _ _))

theorem SpinTransport.kernel_hermitian : F.kernel.IsHermitian := F.kernel_star

theorem SpinTransport.kernel_lower [Nonempty S] {e : ℝ}
    (h : ∀ i j, i ≠ j → exchangeBound (F.step i) (F.step j) e) (v : SpinSpace S) :
    (1 - 30 * e) * ‖v‖ ^ 2 ≤ realForm v (F.kernel * F.kernel) := by
  have he := realForm_lower v _ (F.square_error h)
  rw [realForm_sub] at he
  linarith only [he, F.reference_lower v]

theorem SpinTransport.kernel_spectral [Nonempty S] {e : ℝ}
    (h : ∀ i j, i ≠ j → exchangeBound (F.step i) (F.step j) e)
    {r : ℝ} (hr : r ∈ spectrum ℝ F.kernel) : 1 - 30 * e ≤ r ^ 2 := by
  rw [F.kernel_hermitian.eigenvalues_eq_spectrum_real] at hr
  obtain ⟨i,rfl⟩ := hr
  have hl := F.kernel_lower h (F.kernel_hermitian.eigenvectorBasis i)
  rwa [matrixEigen_norm, one_pow, mul_one, realForm_eigen_square] at hl

end XuGap

#print axioms XuGap.realForm_one
#print axioms XuGap.realForm_add
#print axioms XuGap.realForm_sub
#print axioms XuGap.realForm_scale
#print axioms XuGap.realForm_star_right
#print axioms XuGap.realForm_star
#print axioms XuGap.realForm_square
#print axioms XuGap.realForm_lower
#print axioms XuGap.matrixEigen_action
#print axioms XuGap.matrixEigen_norm
#print axioms XuGap.realForm_eigen_square
#print axioms XuGap.SpinTransport.reference_nonneg
#print axioms XuGap.SpinTransport.reference_lower
#print axioms XuGap.SpinTransport.kernel_hermitian
#print axioms XuGap.SpinTransport.kernel_lower
#print axioms XuGap.SpinTransport.kernel_spectral
