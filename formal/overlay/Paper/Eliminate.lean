import Paper.Split

/-! # A quadratic block step with a real rectangular average

The two fields may have different numbers of coordinates. The joint
integral is divided by its value at unit mass and zero coupling between
the blocks. Neither D nor the output operator is inverted. -/

namespace Paper.Split
open Matrix
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (C D : Matrix n n ℂ) (F : Matrix m m ℂ) (Q : Matrix m n ℂ) (K : Matrix n n ℂ)

/-- Fine field first. The two exponents have matrices CD on the fine
field and F on the difference of the output field and its prediction. -/
def joint (C K : Matrix n n ℂ) (F : Matrix m m ℂ) (Q : Matrix m n ℂ) :
    Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  fromBlocks (C*K) (-(C*Qᵀ)) (-(F*Q)) F

private lemma free (e : K=D+Qᵀ*Q) (ct : Qᵀ*F=C*Qᵀ) :
    (fromBlocks (1 : Matrix n n ℂ) 0 Q (1 : Matrix m m ℂ))ᵀ *
      joint C K F Q * fromBlocks 1 0 Q 1 = fromBlocks (C*D) 0 0 F := by
  rw [joint,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
    add_zero,zero_add,Matrix.mul_neg,← Matrix.mul_assoc,ct,e,Matrix.mul_add,neg_add_cancel,neg_zero,
    add_neg_cancel_right]

private lemma fixed (X : Matrix n m ℂ) (k : Kᵀ*C=C*K) (cq : Q*C=F*Q)
    (x : K*X=Qᵀ) :
    (fromBlocks (1 : Matrix n n ℂ) X 0 (1 : Matrix m m ℂ))ᵀ *
      joint C K F Q * fromBlocks 1 X 0 1 = fromBlocks (C*K) 0 0 (F*(1-Q*X)) := by
  have a : Xᵀ*(C*K)=F*Q := by
    rw [← k,← Matrix.mul_assoc,← transpose_mul,x,transpose_transpose,cq]
  have b : Xᵀ*(C*Qᵀ)=F*(Q*X) := by
    rw [← x,← Matrix.mul_assoc C,← Matrix.mul_assoc,a,Matrix.mul_assoc]
  have t : C*K*X=C*Qᵀ := by rw [Matrix.mul_assoc,x]
  rw [joint,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
    add_zero,zero_add,Matrix.mul_neg,a,b,t,add_neg_cancel,neg_zero]
  congr 1
  noncomm_ring

/-- Integrate the fine field with an arbitrary ordered output observable. -/
theorem observable (u : IsUnit C.det) (a : Cᵀ= -C) (w : IsUnit F.det) (b : Fᵀ= -F)
    (k : Kᵀ*C=C*K) (cq : Q*C=F*Q) (v : IsUnit K.det) (O : Grass m) :
    berezinOn (gaussianOn (joint C K F Q) * subst right O) /
        berezinOn (gaussianOn (fromBlocks C 0 0 F)) =
      (berezinOn (gaussianOn (C*K))/berezinOn (gaussianOn C)) *
      (berezinOn (gaussianOn (F*(1-Q*(K⁻¹*Qᵀ))) * O)/berezinOn (gaussianOn F)) := by
  have x : K*(K⁻¹*Qᵀ)=Qᵀ := by rw [← Matrix.mul_assoc,mul_nonsing_inv _ v,Matrix.one_mul]
  rw [shear _ (fixed C F Q K _ k cq x),relative C F u a w b]

/-- An exact factorization through zero modes. The last factor may vanish. -/
theorem factor (u : IsUnit C.det) (a : Cᵀ= -C) (w : IsUnit F.det) (b : Fᵀ= -F)
    (e : K=D+Qᵀ*Q) (k : Kᵀ*C=C*K) (cq : Q*C=F*Q) (v : IsUnit K.det) :
    berezinOn (gaussianOn (C*D))/berezinOn (gaussianOn C) =
      (berezinOn (gaussianOn (C*K))/berezinOn (gaussianOn C)) *
      (berezinOn (gaussianOn (F*(1-Q*(K⁻¹*Qᵀ))))/berezinOn (gaussianOn F)) := by
  have ct : Qᵀ*F=C*Qᵀ := by
    have h := congrArg Matrix.transpose cq
    rw [transpose_mul,transpose_mul,a,b,Matrix.neg_mul,Matrix.mul_neg,neg_inj] at h
    exact h.symm
  have f := berezin_change (free C D F Q K e ct) (by simp) 1
  have g := observable C F Q K u a w b k cq v 1
  rw [map_one,mul_one,mul_one,blocks] at f
  rw [map_one,mul_one,mul_one,← f,relative C F u a w b,div_self (gaussian_both w b).2,mul_one] at g
  exact g

end
end Paper.Split
