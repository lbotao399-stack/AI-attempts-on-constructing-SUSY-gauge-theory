import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
namespace Paper
open Matrix
noncomputable section
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Actual real rectangular spin-preserving block: its Gram commutes with
the fine charge-conjugation matrix and contributes a skew Majorana term. -/
theorem real_rectangular_majorana_gram
    (Q : Matrix m n ℂ) (Cf : Matrix n n ℂ) (Cc : Matrix m m ℂ)
    (hf : Cfᵀ = -Cf) (hc : Ccᵀ = -Cc)
    (hQ : ∀ i j, star (Q i j)=Q i j)
    (hspin : Cc*Q=Q*Cf) :
    (Qᴴ*Q)ᵀ=Qᴴ*Q ∧ Cf*(Qᴴ*Q)=(Qᴴ*Q)*Cf ∧
      (Cf*(Qᴴ*Q))ᵀ=-(Cf*(Qᴴ*Q)) := by
  have hreal : Qᴴ=Qᵀ := by ext i j; exact hQ j i
  have htrans : Qᵀ*Cc=Cf*Qᵀ := by
    have ht := congrArg Matrix.transpose hspin
    rw [transpose_mul, transpose_mul, hf,hc, Matrix.mul_neg,Matrix.neg_mul] at ht
    exact neg_injective ht
  have hs : (Qᴴ*Q)ᵀ=Qᴴ*Q := by rw [hreal,transpose_mul,transpose_transpose]
  have hcomm : Cf*(Qᴴ*Q)=(Qᴴ*Q)*Cf := by
    rw [hreal,← Matrix.mul_assoc,← htrans,Matrix.mul_assoc,hspin,← Matrix.mul_assoc]
  refine ⟨hs,hcomm,?_⟩
  rw [transpose_mul,hs,hf,mul_neg,← hcomm]

/-- Adding the true real Gram preserves the genuine Majorana skew relation. -/
theorem real_rectangular_majorana_fluctuation
    (D : Matrix n n ℂ) (Q : Matrix m n ℂ) (Cf : Matrix n n ℂ) (Cc : Matrix m m ℂ)
    (hf : Cfᵀ = -Cf) (hc : Ccᵀ = -Cc)
    (hQ : ∀ i j, star (Q i j)=Q i j)
    (hspin : Cc*Q=Q*Cf) (hD : (Cf*D)ᵀ=-(Cf*D)) :
    (Cf*(D+Qᴴ*Q))ᵀ=-(Cf*(D+Qᴴ*Q)) := by
  have h := (real_rectangular_majorana_gram Q Cf Cc hf hc hQ hspin).2.2
  rw [mul_add,transpose_add,hD,h,neg_add]

#print axioms real_rectangular_majorana_gram
#print axioms real_rectangular_majorana_fluctuation
end
end Paper
