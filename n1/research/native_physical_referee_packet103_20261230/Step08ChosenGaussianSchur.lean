import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
namespace Paper
open Matrix
noncomputable section
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Determinant-one skew shear, using the actual upper off-diagonal B and solved displacement X. -/
theorem positive_noise_skew_shear (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix m m ℂ) (X : Matrix n m ℂ) (hA : Aᵀ = -A) (hx : A * X + B = 0) :
    let R : Matrix (n ⊕ m) (n ⊕ m) ℂ := fromBlocks 1 X 0 1
    det R = 1 ∧ Rᵀ * fromBlocks A B (-Bᵀ) C * R = fromBlocks A 0 0 (C - Bᵀ * X) := by
  classical
  have ht := congrArg Matrix.transpose hx
  rw [transpose_add,transpose_mul,transpose_zero,hA,Matrix.mul_neg] at ht
  have hl : Xᵀ * A = Bᵀ := by
    have h' : -(Xᵀ*A) + Bᵀ = 0 := ht
    exact neg_add_eq_zero.mp h'
  dsimp only
  constructor
  · rw [det_fromBlocks_zero₂₁,det_one,det_one,mul_one]
  · rw [Matrix.mul_assoc,fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,hx,Matrix.neg_mul]
    rw [fromBlocks_transpose,fromBlocks_multiply]
    simp only [transpose_one,transpose_zero,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,hl,add_neg_cancel,neg_zero,sub_eq_add_neg,Matrix.mul_neg]
    rw [add_comm (-(Bᵀ * X)) C]

/-- In the literal author's +½ Grassmann convention, the CHOSEN positive normalized coarse noise
    gives A=C_f(D+QᵀQ), B=−QᵀC_c. This is distinct from the negative contact σ kernel. -/
theorem chosen_positive_majorana_schur (Cf D : Matrix n n ℂ) (Cc : Matrix m m ℂ)
    (Q : Matrix m n ℂ) (hCc : Ccᵀ = -Cc) (hCD : (Cf*D)ᵀ = -(Cf*D))
    (hQ : Qᵀ*Cc = Cf*Qᵀ) (hK : IsUnit (D+Qᵀ*Q).det) :
    let K := D + Qᵀ*Q
    let A := Cf*D+Qᵀ*Cc*Q
    let R : Matrix (n ⊕ m) (n ⊕ m) ℂ := fromBlocks 1 (K⁻¹*Qᵀ) 0 1
    A = Cf*K ∧ det R=1 ∧
      Rᵀ * fromBlocks A (-Qᵀ*Cc) (-Cc*Q) Cc * R =
        fromBlocks A 0 0 (Cc*(1-Q*K⁻¹*Qᵀ)) := by
  classical
  dsimp only
  let K := D+Qᵀ*Q
  let A := Cf*D+Qᵀ*Cc*Q
  let B := -Qᵀ*Cc
  let X := K⁻¹*Qᵀ
  have ha : A = Cf*K := by dsimp only [A,K]; rw [hQ,Matrix.mul_add, Matrix.mul_assoc]
  have hsk : Aᵀ = -A := by
    dsimp only [A]
    rw [transpose_add,hCD,transpose_mul,transpose_mul,transpose_transpose,hCc]
    simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    abel
  have hx : A*X+B=0 := by
    rw [ha]
    dsimp only [X,B]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc K, mul_nonsing_inv K hK,Matrix.one_mul,←hQ,Matrix.neg_mul,add_neg_cancel]
  have hb : -Bᵀ = -Cc*Q := by
    dsimp only [B]
    rw [transpose_mul,transpose_neg,transpose_transpose,hCc]
    simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hs : Cc-Bᵀ*X = Cc*(1-Q*K⁻¹*Qᵀ) := by
    dsimp only [X,B]
    rw [transpose_mul,transpose_neg,transpose_transpose,hCc]
    simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
  refine ⟨ha,?_⟩
  have e := positive_noise_skew_shear A B Cc X hsk hx
  dsimp only at e
  rw [hb,hs] at e
  exact e
end
end Paper
#print axioms Paper.positive_noise_skew_shear
#print axioms Paper.chosen_positive_majorana_schur
