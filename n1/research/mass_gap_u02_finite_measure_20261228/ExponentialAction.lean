import XuGap.RealPolarity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# An exact finite change of variables for bilinear forms
-/

open scoped Matrix.L2OpNorm
open NormedSpace

variable {I : Type} [Fintype I] [DecidableEq I] (A X Y : Matrix I I ℂ)

theorem intertwine_exp (h : SemiconjBy A X Y) : A * exp ℂ X = exp ℂ Y * A := by
  have sx := expSeries_summable' (𝕂 := ℂ) X
  have sy := expSeries_summable' (𝕂 := ℂ) Y
  rw [exp_eq_tsum]
  dsimp only
  rw [← sx.tsum_mul_left A,← sy.tsum_mul_right A]
  apply tsum_congr
  intro k
  rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,(h.pow_right k).eq]

theorem preserve_exp (h : Xᵀ * A + A * X = 0) :
    (exp ℂ X)ᵀ * A * exp ℂ X = A := by
  have t : SemiconjBy A X (-Xᵀ) := by
    rw [add_comm,← eq_neg_iff_add_eq_zero] at h
    show A*X = -Xᵀ*A
    rw [neg_mul,h]
  rw [← Matrix.exp_transpose,mul_assoc,intertwine_exp _ _ _ t,← mul_assoc,
    ← Matrix.exp_add_of_commute _ _ _ (Commute.refl _).neg_right,
    add_neg_cancel,exp_zero,one_mul]

theorem diagonal_exp_det (d : I → ℂ) :
    (exp ℂ (Matrix.diagonal d)).det = Complex.exp (Matrix.diagonal d).trace := by
  rw [Matrix.exp_diagonal,Matrix.det_diagonal,Matrix.trace_diagonal,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp ℂ (Pi.evalRingHom (fun _ : I => ℂ) i) (continuous_apply _) d

theorem changed_exp_det (V : (Matrix I I ℂ)ˣ) (d : I → ℂ) :
    (exp ℂ (V.val * Matrix.diagonal d * (V⁻¹).val)).det =
      Complex.exp (V.val * Matrix.diagonal d * (V⁻¹).val).trace := by
  have hv : (V⁻¹).val * V.val = 1 := V.inv_val
  have t : (V⁻¹).val.det * V.val.det = 1 := by rw [← Matrix.det_mul,hv,Matrix.det_one]
  rw [Matrix.exp_units_conj,Matrix.det_mul,Matrix.det_mul,
    Matrix.trace_mul_cycle,hv,one_mul,diagonal_exp_det]
  rw [mul_comm _ (V⁻¹).val.det,← mul_assoc,t,one_mul]

theorem hermitian_exp_det (h : star A = A) (c : ℂ) :
    (exp ℂ (c • A)).det = Complex.exp (c * A.trace) := by
  have hs : A.IsHermitian := h
  let W := hs.eigenvectorUnitary
  let V : (Matrix I I ℂ)ˣ := ⟨W.val,star W.val,W.property.2,W.property.1⟩
  let d : I → ℂ := RCLike.ofReal ∘ hs.eigenvalues
  have e : c • A = V.val * Matrix.diagonal (c • d) * (V⁻¹).val := by
    rw [Matrix.diagonal_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
    exact congrArg (fun M : Matrix I I ℂ => c • M) hs.spectral_theorem
  rw [e,changed_exp_det,← e,Matrix.trace_smul,smul_eq_mul]

#print axioms XuGap.OriginalMeasure.intertwine_exp
#print axioms XuGap.OriginalMeasure.preserve_exp
#print axioms XuGap.OriginalMeasure.diagonal_exp_det
#print axioms XuGap.OriginalMeasure.changed_exp_det
#print axioms XuGap.OriginalMeasure.hermitian_exp_det

end XuGap.OriginalMeasure
