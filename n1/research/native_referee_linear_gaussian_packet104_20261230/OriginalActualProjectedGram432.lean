import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Literal projected metric adjoint transfer of Original U08:
   G = L^-1 Eᴴ W_f E ; Tᴴ = L^-1 C_f E G^-1/2.
   C_f and inverse square root are the actual same band stationary
   positive metric factors (their analytic construction is separate). -/
namespace OriginalActualProjectedGram
open scoped Matrix BigOperators

variable {F C : Type*} [Fintype F] [Fintype C]

def fineGram (k : ℂ) (E : Matrix F C ℂ) (W : Matrix F F ℂ) : Matrix C C ℂ :=
  k • (Eᴴ * W * E)

def measuredAdj (k : ℂ) (E : Matrix F C ℂ) (A : Matrix F F ℂ) (B : Matrix C C ℂ) :
    Matrix F C ℂ := k • (A * E * B)

theorem actual_projected_gram (k : ℝ) (E : Matrix F C ℂ) (A W : Matrix F F ℂ)
    (B P : Matrix C C ℂ) (ha : Aᴴ = A) (hw : A*A = W)
    (hb : Bᴴ = B) (hg : B * fineGram (k : ℂ) E W * B = P) :
    (measuredAdj (k : ℂ) E A B)ᴴ * measuredAdj (k : ℂ) E A B = (k : ℂ) • P := by
  unfold measuredAdj fineGram at *
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ha, hb]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hprod : B * (Eᴴ * A) * (A * E * B) = B * (Eᴴ * W * E) * B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A (E*B), hw]
  rw [hprod]
  rw [← hg]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

def countSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)
def quad {I : Type*} [Fintype I] (Q : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (dotProduct (star v) (Q.mulVec v)).re

theorem count_dot {I : Type*} [Fintype I] (v : I → ℂ) :
    (dotProduct (star v) v).re = countSq v := by
  unfold dotProduct countSq
  change Complex.reAddGroupHom (∑ i, star v i * v i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (star (v i) * v i).re = Complex.normSq (v i)
  simp [Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]

theorem gram_read (M : Matrix F C ℂ) (v : C → ℂ) :
    countSq (M.mulVec v) = quad (Mᴴ*M) v := by
  rw [← count_dot, Matrix.star_mulVec, quad, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem count_nonneg {I : Type*} [Fintype I] (v : I → ℂ) :
    0 ≤ countSq v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem quad_add {I : Type*} [Fintype I] (A B : Matrix I I ℂ) (v : I → ℂ) :
    quad (A+B) v = quad A v + quad B v := by
  unfold quad dotProduct
  simp [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quad_real_smul {I : Type*} [Fintype I] (k : ℝ) (A : Matrix I I ℂ) (v : I → ℂ) :
    quad ((k : ℂ) • A) v = k*quad A v := by
  unfold quad dotProduct
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have h (i : I) : star (v i) * (k : ℂ) * A.mulVec v i =
      (k : ℂ) * (star (v i) * A.mulVec v i) := by ring
  change (∑ i, star (v i) * (k : ℂ) * A.mulVec v i).re = _
  simp only [h, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem projector_read_le [DecidableEq C] (P : Matrix C C ℂ) (v : C → ℂ)
    (hp : Pᴴ = P) (hi : P*P=P) : quad P v ≤ countSq v := by
  have hcp : (1-P)ᴴ = 1-P := by simp [hp]
  have hci : (1-P)*(1-P)=1-P := by simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have hnon : 0 ≤ quad (1-P) v := by
    have h := count_nonneg ((1-P).mulVec v)
    rw [gram_read, hcp, hci] at h
    exact h
  have hs : quad P v + quad (1-P) v = countSq v := by
    rw [← quad_add]
    have h : P+(1-P)=1 := by rw [add_comm P, sub_add_cancel]
    rw [h]
    unfold quad
    rw [Matrix.one_mulVec, count_dot]
  linarith

theorem actual_measured_norm [DecidableEq C] (k : ℝ) (E : Matrix F C ℂ)
    (A W : Matrix F F ℂ) (B P : Matrix C C ℂ) (v : C → ℂ)
    (hk : 0 ≤ k) (ha : Aᴴ=A) (hw : A*A=W) (hb : Bᴴ=B)
    (hg : B*fineGram (k : ℂ) E W*B=P) (hp : Pᴴ=P) (hi : P*P=P) :
    countSq ((measuredAdj (k : ℂ) E A B).mulVec v) ≤ k*countSq v := by
  rw [gram_read, actual_projected_gram k E A W B P ha hw hb hg, quad_real_smul]
  exact mul_le_mul_of_nonneg_left (projector_read_le P v hp hi) hk

#print axioms actual_projected_gram
#print axioms count_dot
#print axioms gram_read
#print axioms count_nonneg
#print axioms quad_add
#print axioms quad_real_smul
#print axioms projector_read_le
#print axioms actual_measured_norm
end OriginalActualProjectedGram
