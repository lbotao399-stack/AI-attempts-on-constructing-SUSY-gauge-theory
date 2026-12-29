import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
namespace XuGap
noncomputable section
open Matrix
variable {m n:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Literal original Window (2)-(3) rooted fine/coarse Hessian
factorization, A=K_f+αQ*Q, X=αQ*, T stationary lift, D=αI+d_c d_c*.
Coarse C is exactly the Schur complement (K_c+d_c d_c*).
No independent Gaussian choice. -/
theorem actualWindowGaugeSchur
    (A:Matrix m m ℝ) (D C:Matrix n n ℝ) (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T):
    Matrix.fromBlocks (1:Matrix m m ℝ) 0 (-T.transpose) (1:Matrix n n ℝ)*
      Matrix.fromBlocks A 0 0 C*
      Matrix.fromBlocks (1:Matrix m m ℝ) (-T) 0 (1:Matrix n n ℝ)=
      Matrix.fromBlocks A (-X) (-X.transpose) D:=by
  simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,Matrix.neg_mul,Matrix.mul_neg,neg_neg,hTA,hAT]
  have hh:X.transpose*T+C=D:=by rw [hC,←hTA];abel
  rw [hh]
/-- Literal covariance from the same Schur square, in the original
fine/coarse coordinates. If u=Z+TB with independent Z,B covariance
Ai,Ci, the actual full matrix is as written, hence fine covariance
Ai+T Ci T^*. -/
theorem actualWindowGaugeCovariance (Ai:Matrix m m ℝ) (Ci:Matrix n n ℝ)
    (T:Matrix m n ℝ):
    Matrix.fromBlocks (1:Matrix m m ℝ) T 0 (1:Matrix n n ℝ)*
      Matrix.fromBlocks Ai 0 0 Ci*
      Matrix.fromBlocks (1:Matrix m m ℝ) 0 T.transpose (1:Matrix n n ℝ)=
      Matrix.fromBlocks (Ai+T*Ci*T.transpose) (T*Ci) (Ci*T.transpose) Ci:=by
  simp [Matrix.fromBlocks_multiply]
#print axioms actualWindowGaugeSchur
#print axioms actualWindowGaugeCovariance
end
end XuGap
