import XuGap.SeaLength
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A sharp bilinear estimate on a compressed column

Use the conjugate transpose for the Gram identity and keep the
two end tests complex bilinear in the measured line.
-/

noncomputable section
open scoped Matrix
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] {G P : Matrix I I ℂ} {d b : ℝ}

theorem column_cost (u : I → ℂ) (hp : P *ᵥ u = u)
    (hg : (((d^2:ℝ):ℂ)) • (star G * G * P) = (b:ℂ) • P) :
    (d * len (G *ᵥ u))^2 = b * (len u)^2 := by
  have h := congrArg (fun A : Matrix I I ℂ => A *ᵥ u) hg
  dsimp only at h
  rw [Matrix.smul_mulVec_assoc,Matrix.smul_mulVec_assoc,← Matrix.mulVec_mulVec,hp] at h
  apply Complex.ofReal_injective
  rw [mul_pow,Complex.ofReal_mul,Complex.ofReal_mul,len_column,len_dot,
    ← smul_eq_mul,← dotProduct_smul,h,dotProduct_smul,smul_eq_mul,dotProduct_comm]

theorem column_le (u : I → ℂ) (hp : P *ᵥ u = u)
    (hg : (((d^2:ℝ):ℂ)) • (star G * G * P) = (b:ℂ) • P) (hb : b ≤ 1) :
    d * len (G *ᵥ u) ≤ len u := by
  apply le_of_sq_le_sq _ (len_nonneg u)
  rw [column_cost u hp hg]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (one_mul _)

theorem pair_le (u v : I → ℂ) (hp : P *ᵥ v = v)
    (hg : (((d^2:ℝ):ℂ)) • (star G * G * P) = (b:ℂ) • P) (hd : 0 ≤ d) (hb : b ≤ 1) :
    d * ‖u ⬝ᵥ (G *ᵥ v)‖ ≤ len u * len v := by
  refine (mul_le_mul_of_nonneg_left (dot_len u (G *ᵥ v)) hd).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (column_le v hp hg hb) (len_nonneg u)

theorem inverse_level {Z : Matrix I I ℂ} [DecidableEq I]
    (hz : IsUnit Z) (hc : P * Z = Z * P)
    (hi : star Z * Z * P = (((d^2:ℝ):ℂ)) • P) :
    (((d^2:ℝ):ℂ)) • (star Z⁻¹ * Z⁻¹ * P) = (1:ℂ) • P := by
  have hr := Matrix.mul_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det _).mp hz)
  have e : P * Z⁻¹ = Z⁻¹ * P := by
    apply hz.mul_left_cancel
    rw [← mul_assoc,← hc,mul_assoc,hr,mul_one,← mul_assoc,hr,one_mul]
  calc
    _ = star Z⁻¹ * (star Z * Z * P) * Z⁻¹ := by
      rw [hi,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
        mul_assoc (star Z⁻¹) P,e,← mul_assoc]
    _ = _ := by
      rw [mul_assoc (star Z⁻¹),mul_assoc _ P,e,← mul_assoc,← mul_assoc,
        ← mul_assoc,← star_mul,mul_assoc (star (Z * Z⁻¹)),hr,star_one,one_mul,one_mul,one_smul]

#print axioms XuGap.Measured.Sea.column_cost
#print axioms XuGap.Measured.Sea.column_le
#print axioms XuGap.Measured.Sea.pair_le
#print axioms XuGap.Measured.Sea.inverse_level

end XuGap.Measured.Sea
