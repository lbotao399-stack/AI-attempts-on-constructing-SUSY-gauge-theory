import XuGap.ActualU1MatrixSpectralU01
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Determinants at unit mean squared size

The index may be empty. We use the trace estimate only after
compression, so it does not charge the number of background modes.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open Finset
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J]

def energy (F : Matrix I J ℂ) : ℝ := (F * Fᴴ).trace.re

theorem energy_adjoint (F : Matrix I J ℂ) : energy Fᴴ = energy F := by
  rw [energy, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rfl

theorem energy_eq (F : Matrix I J ℂ) :
    energy F = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  simp only [energy, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem energy_transpose (F : Matrix I J ℂ) : energy Fᵀ = energy F := by
  rw [energy_eq, energy_eq, sum_comm]
  rfl

variable [DecidableEq I]

theorem positive_unit (G : Matrix I I ℂ) (hG : G.PosSemidef)
    (h : G.trace.re ≤ Fintype.card I) : ‖G.det‖ ≤ 1 := by
  cases isEmpty_or_nonempty I with
  | inl hI => simp
  | inr hI =>
    let x := hG.isHermitian.eigenvalues
    have hx : ∀ i, 0 ≤ x i := hG.eigenvalues_nonneg
    have hs : ∑ i, (x i - 1) ≤ 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_nonpos]
      rw [XuGap.ActualU1MatrixSpectralU01.trace_eigenvalues G hG.isHermitian] at h
      exact h
    rw [hG.isHermitian.det_eq_prod_eigenvalues, norm_prod]
    calc
      _ = ∏ i, x i := by
        refine prod_congr rfl ?_
        intro i _
        change ‖(x i : ℂ)‖ = x i
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i)]
      _ ≤ ∏ i, Real.exp (x i - 1) := by
        refine prod_le_prod (fun i _ => hx i) ?_
        intro i _
        simpa only [sub_add_cancel] using Real.add_one_le_exp (x i - 1)
      _ ≤ 1 := by rw [← Real.exp_sum, Real.exp_le_one_iff]; exact hs

theorem det_unit (F : Matrix I I ℂ) (h : energy F ≤ Fintype.card I) :
    ‖F.det‖ ≤ 1 := by
  have ht := positive_unit _ (Matrix.posSemidef_self_mul_conjTranspose F) h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star] at ht
  nlinarith

#print axioms XuGap.WardGram.energy
#print axioms XuGap.WardGram.energy_adjoint
#print axioms XuGap.WardGram.energy_eq
#print axioms XuGap.WardGram.energy_transpose
#print axioms XuGap.WardGram.positive_unit
#print axioms XuGap.WardGram.det_unit

end XuGap.WardGram
