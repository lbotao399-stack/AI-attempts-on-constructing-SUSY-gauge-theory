import Paper.NullShear
import Paper.Discard

/-! # Cancellation of the two auxiliary contacts for every ordered word

The independent input column has skew form -C. The independent
output column has skew form F. If the average Q is a coisometry,
the observable of their sum has the same integral as the raw observable.
The fine Gaussian need not be invertible. -/
namespace Paper.Split
open Matrix
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (C D : Matrix n n ℂ) (F : Matrix m m ℂ) (Q : Matrix m n ℂ)

/-- Order of the integration variables: raw field, input noise, output noise. -/
def withContacts (C D : Matrix n n ℂ) (F : Matrix m m ℂ) :=
  fromBlocks (C*D) 0 0 (fromBlocks (-C) 0 0 F)

/-- No reference division is needed for the polynomial identity. -/
theorem contacts (c : Cᵀ= -C) (f : Fᵀ= -F) (d : Dᵀ*C=C*D)
    (q : Q*Qᵀ=1) (t : Q*C=F*Q) (O : Grass m) :
    berezinOn (gaussianOn (withContacts C D F)*subst (fromCols Q (fromCols Q 1)) O) =
    berezinOn (gaussianOn (withContacts C D F)*subst (fromCols Q (0 : Matrix m (n ⊕ m) ℂ)) O) := by
  let U := Qᵀ*fromCols Q (1 : Matrix m m ℂ)
  let V := fromRows Qᵀ (-1 : Matrix m m ℂ)*(Q*D)
  let J := fromBlocks (-C) 0 0 F
  have p : Q*U=fromCols Q (1 : Matrix m m ℂ) := by
    unfold U
    rw [← Matrix.mul_assoc,q,Matrix.one_mul]
  have z : U*V=0 := by
    unfold U V
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (fromCols _ _),fromCols_mul_fromRows,q,
      Matrix.one_mul,add_neg_cancel,Matrix.zero_mul,Matrix.mul_zero]
  have a : (C*D)ᵀ= -(C*D) := by rw [transpose_mul,c,Matrix.mul_neg,d]
  have j : Jᵀ= -J := by
    unfold J
    rw [fromBlocks_transpose,transpose_neg,c,f,fromBlocks_neg]
    simp
  have ct : C*Qᵀ=Qᵀ*F := by
    have e := congrArg Matrix.transpose t
    rwa [transpose_mul,transpose_mul,c,f,Matrix.neg_mul,Matrix.mul_neg,neg_inj] at e
  have k : J*V= -(Uᵀ*(C*D)) := by
    unfold J U V
    rw [← Matrix.mul_assoc,fromBlocks_mul_fromRows,transpose_mul,transpose_transpose,
      transpose_fromCols,transpose_one,Matrix.mul_assoc (fromRows _ _),← Matrix.mul_assoc Q,t,
      Matrix.mul_assoc F,fromRows_mul,fromRows_mul,fromRows_neg]
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,
      neg_zero,zero_add,add_zero,ct,Matrix.mul_assoc]
  have e := add_null U V (C*D) J z a j k Q O
  rw [p] at e
  exact e

/-- Source integral with both unit references and their original signs. -/
def contactIntegral (O : Grass m) : ℂ :=
  berezinOn (gaussianOn (withContacts C D F)*subst (fromCols Q (fromCols Q 1)) O) /
    berezinOn (gaussianOn (withContacts C 1 F))

/-- Evaluate the two independent Gaussian factors using the same reference
basis as in the original theory. -/
theorem cancel (u : IsUnit C.det) (c : Cᵀ= -C) (v : IsUnit F.det) (f : Fᵀ= -F)
    (d : Dᵀ*C=C*D) (q : Q*Qᵀ=1) (t : Q*C=F*Q) (O : Grass m) :
    contactIntegral C D F Q O =
    berezinOn (gaussianOn (C*D)*subst Q O)/berezinOn (gaussianOn C) := by
  unfold contactIntegral
  let J := fromBlocks (-C) 0 0 F
  have j : Jᵀ= -J := by
    unfold J
    rw [fromBlocks_transpose,transpose_neg,c,f,fromBlocks_neg]
    simp
  have b : IsUnit J.det := by
    rw [show J=fromBlocks (-C) 0 0 F from rfl,det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_iff_isUnit_det _).mpr u).neg).mul v
  have p : Q*(left (m:=n ⊕ m))=fromCols Q 0 := by
    unfold left
    erw [mul_fromCols,Matrix.mul_one,Matrix.mul_zero]
  have e := relative C J u c b j (gaussianOn (C*D)*subst Q O) (gaussianOn J)
  rw [div_self (gaussian_both b j).2,mul_one,map_mul (subst (left (m:=n ⊕ m) (n:=n))),subst_comp] at e
  erw [p] at e
  rw [contacts C D F Q c f d q t,withContacts,withContacts,Matrix.mul_one,blocks]
  change berezinOn (subst left (gaussianOn (C*D))*subst right (gaussianOn J)*_) / _ = _
  have w : subst (right (n:=n)) (gaussianOn J) ∈ Central (n ⊕ (n ⊕ m)) := by
    change subst right (grassExp (form J)) ∈ _
    rw [exp_subst _ (form_body J),subst_form]
    exact exp_central (form_even _)
  rw [mul_assoc,← Subalgebra.mem_center_iff.mp w,← mul_assoc]
  exact e

end
end Paper.Split

namespace Paper.Center
open Matrix Split
variable {N : ℕ+} (cut : Lattice (N*3)) (U : GaugeField (N*3*2))

/-- The two contacts cancel for the literal centered block even on a
background with zero modes. Regularity suffices. -/
theorem cancel_contacts (h : Regular (fermionLinks U)) (O : Grassmann N) :
    let C := onSpin (N:=N*3) chargeConj
    let D := overlap cut (fermionLinks U)
    let F := onSpin (N:=N) chargeConj
    let Q := blockGluino U
    contactIntegral C D F Q O =
    berezin (gaussian (C*D)*subst Q O)/massIntegral (N*3) :=
  Split.cancel (onSpin (N:=N*3) chargeConj) (overlap cut (fermionLinks U)) (onSpin (N:=N) chargeConj) (blockGluino U) field_unit charge_transpose field_unit charge_transpose
    (overlap_transpose _ _ h) (orthonormal U) (blockGluino_spin U _).symm O

end Paper.Center
