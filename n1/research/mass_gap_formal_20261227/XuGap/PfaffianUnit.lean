import XuGap.BlockShuffle
import XuGap.ChargeSquare

/-!
# Unit skew form for an arbitrary finite set of pairs

Near this form the contracting square root gives the exact
Pfaffian square identity for any skew perturbation.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Kronecker
namespace XuGap

variable {P : Type*} [Fintype P] [DecidableEq P]

def unitSkew (P : Type*) [DecidableEq P] : CBlock (Paired P) :=
  (1 : CBlock P) ⊗ₖ skewTwo

theorem unitSkew_pf (P : Type*) [Fintype P] [DecidableEq P] :
    orderedPf (unitSkew P) = 1 := by
  have he : unitSkew P = pairedCharge (fun _ : P => 1) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [unitSkew, pairedCharge, kronecker_apply, Matrix.one_apply, of_apply,
      ite_mul, zero_mul]
  rw [he, orderedPf_pairedCharge, Finset.prod_const_one]

theorem unitSkew_det (P : Type*) [Fintype P] [DecidableEq P] :
    (unitSkew P).det = 1 := by
  have he : skewTwo.det = 1 := by simp [skewTwo, det_fin_two]
  rw [unitSkew, det_kronecker, det_one, he, one_pow, one_pow, one_mul]

theorem unitSkew_transpose (P : Type*) [DecidableEq P] :
    (unitSkew P)ᵀ = -unitSkew P := by
  ext ⟨x,i⟩ ⟨y,j⟩
  fin_cases i <;> fin_cases j <;> simp [unitSkew, kronecker_apply, skewTwo, Matrix.one_apply,
    eq_comm (a := y)]

theorem unitSkew_square (P : Type*) [Fintype P] [DecidableEq P] :
    unitSkew P * unitSkew P = -1 := by
  rw [unitSkew, ← mul_kronecker_mul, one_mul, skewTwoSquare]
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j <;> simp [kronecker_apply, Matrix.one_apply, h]

theorem orderedPf_square_near (A : CBlock (Paired P)) (ha : Aᵀ = -A)
    (hd : ‖(-unitSkew P) * A - 1‖ < 1) : orderedPf A ^ 2 = A.det := by
  let C := unitSkew P
  have hc : C * (-C) = 1 := by rw [mul_neg, unitSkew_square, neg_neg]
  have he : C * (-C * A) = A := by rw [← mul_assoc, hc, one_mul]
  have hs : (-C * A)ᵀ * C = C * (-C * A) := by
    rw [he, transpose_mul, transpose_neg, unitSkew_transpose, neg_neg, ha, mul_assoc,
      unitSkew_square, neg_mul_neg, mul_one]
  obtain ⟨R,_,hr,ht⟩ := charge_congruence_root hd hs
  rw [he] at ht
  have hp : orderedPf A = R.det := by
    rw [← ht, orderedPf_congruence, unitSkew_pf, one_mul]
  have hd' := congrArg det he
  rw [← hr, det_mul, unitSkew_det, one_mul, det_mul] at hd'
  rw [hp, pow_two, hd']

end XuGap

#print axioms XuGap.unitSkew_pf
#print axioms XuGap.unitSkew_det
#print axioms XuGap.unitSkew_transpose
#print axioms XuGap.unitSkew_square
#print axioms XuGap.orderedPf_square_near
