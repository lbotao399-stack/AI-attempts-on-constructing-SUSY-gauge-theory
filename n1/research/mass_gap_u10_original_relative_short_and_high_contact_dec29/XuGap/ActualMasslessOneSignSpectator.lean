import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing
namespace XuGap
noncomputable section
open Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
/-- Literal one-chirality mass insertion in the regular massless half-overlap:
P is its Weyl projector, K the centered inverse, off-diagonality PKP=0.
There is no extensive determinant factor from the one-sign insertion. -/
theorem actualMasslessOneSignVacuum (K P:Matrix n n ℂ) (z:ℂ)
    (hP:P*P=P) (hK:P*K*P=0):
    (1+z • (K*P)).det=1:=by
  let A:=z • (K*P)
  have hAB:A*P=A:=by simp [A,smul_mul_assoc,Matrix.mul_assoc,hP]
  have hBA:P*A=0:=by simp [A,Matrix.mul_smul,←Matrix.mul_assoc,hK]
  rw [show (1+z • (K*P))=1+A*P by rw [hAB],
      Matrix.det_one_add_mul_comm,hBA,add_zero,Matrix.det_one]
/-- Exact nilpotent inverse for the same chiral insertion. No inverse of K
is used, so the centered covariance may vanish on the top height. -/
theorem actualMasslessOneSignNilpotent (K P:Matrix n n ℂ) (z:ℂ)
    (hK:P*K*P=0):
    (1-z • (K*P))*(1+z • (K*P))=1 ∧
    (1+z • (K*P))*(1-z • (K*P))=1:=by
  let A:=z • (K*P)
  have hA:A*A=0:=by
    simp only [A,smul_mul_assoc,Matrix.mul_smul]
    rw [show K*P*(K*P)=K*(P*K*P) by noncomm_ring,hK,mul_zero,smul_zero,smul_zero]
  change (1-A)*(1+A)=1 ∧ (1+A)*(1-A)=1
  constructor <;> calc
    _=1-A*A:=by noncomm_ring
    _=1:=by rw [hA,sub_zero]
/-- Same actual covariance update, including the original charge matrix
inverse. Exact positive Gram update since K is skew-Hermitian. -/
theorem actualMasslessOneSignCovariance (K P Cinv:Matrix n n ℂ) (z:ℂ)
    (hK:K.conjTranspose= -K):
    (1-z • (K*P))*(K*Cinv)=K*Cinv+z • (K*P*K.conjTranspose*Cinv):=by
  rw [hK]
  rw [sub_mul,one_mul,smul_mul_assoc,Matrix.mul_neg,Matrix.neg_mul,smul_neg]
  congr 1
  congr 1
  noncomm_ring
#print axioms actualMasslessOneSignVacuum
#print axioms actualMasslessOneSignNilpotent
#print axioms actualMasslessOneSignCovariance
end
end XuGap
