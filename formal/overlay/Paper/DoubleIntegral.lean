import Paper.Hyperbolic

/-! # The absolute Pfaffian identity for an arbitrary complex skew form

Change variables in two copies of the integral to obtain the skew form
with the matrix in the two off-diagonal blocks. This argument also works
when the matrix is singular and in odd dimension. -/

namespace Paper.Berezin
open Matrix Complex
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma opposite_norm (A : Matrix n n ℂ) :
    ‖berezinOn (gaussianOn (-A))‖=‖berezinOn (gaussianOn A)‖ := by
  have h := congrArg norm (berezin_subst (I • (1 : Matrix n n ℂ)) (gaussianOn A))
  rw [gaussian_subst,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,I_mul_I,neg_one_smul,det_smul,det_one,mul_one,
    norm_mul,norm_pow,norm_I,one_pow,one_mul] at h
  exact h

private lemma offdiag (A : Matrix n n ℂ) (a : Aᵀ= -A) :
    berezinOn (gaussianOn (fromBlocks (0 : Matrix n n ℂ) A A 0)) =
      det A * berezinOn (gaussianOn (hyperbolic (n:=n))) := by
  have h := berezin_subst (fromBlocks (1 : Matrix n n ℂ) 0 0 A) (gaussianOn (hyperbolic (n:=n)))
  rw [gaussian_subst,det_fromBlocks_zero₂₁,det_one,one_mul,hyperbolic,fromBlocks_transpose,
    fromBlocks_multiply,fromBlocks_multiply] at h
  simpa [a,hyperbolic] using h

/-- The Berezin normalization is the ordinary Pfaffian normalization.
Taking absolute values removes the sign of the chosen top monomial. -/
theorem square_norm (A : Matrix n n ℂ) (a : Aᵀ= -A) :
    ‖berezinOn (gaussianOn A)‖^2=‖det A‖ := by
  let B := (1/2:ℂ) • (1 : Matrix n n ℂ)
  let R := fromBlocks (1 : Matrix n n ℂ) (-B) 1 B
  have d : det R=1 := by
    have b : B+B=1 := by rw [show B+B=(1/2+1/2:ℂ) • (1 : Matrix n n ℂ) by rw [add_smul]]; norm_num
    letI : Invertible (1 : Matrix n n ℂ) := ⟨1,one_mul _,one_mul _⟩
    unfold R
    rw [det_fromBlocks₁₁,invOf_one,det_one,one_mul,one_mul,one_mul,sub_neg_eq_add,b,det_one]
  have e : Rᵀ*fromBlocks (-A) 0 0 A*R=fromBlocks 0 A A 0 := by
    unfold R B
    rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
    simp only [transpose_one,transpose_neg,transpose_smul,one_mul,mul_one,mul_zero,zero_add,
      add_zero,neg_mul,mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_neg]
    congr 1
    · abel
    · rw [← add_smul]; norm_num
    · rw [← add_smul]; norm_num
    · abel
  have h := congrArg norm (berezin_subst R (gaussianOn (fromBlocks (-A) 0 0 A)))
  rw [gaussian_subst,e,d,one_mul,offdiag A a,norm_mul,hyperbolic_norm,mul_one,
    Split.blocks,product_norm,opposite_norm,← pow_two] at h
  exact h.symm

/-- The complement of the prescribed insertion, with its actual order.
Neither side divides by a vacuum amplitude. -/
theorem minor_square {k r : ℕ} (e : ((Fin k × Bool) ⊕ Fin r) ≃ n)
    (A : Matrix n n ℂ) (a : Aᵀ= -A) :
    ‖berezinOn (gaussianOn A * insertion (fun j => e (.inr j)))‖^2 =
      ‖det (A.submatrix (fun i => e (.inl i)) (fun i => e (.inl i)))‖ := by
  let f := fun i : Fin k × Bool => e (.inl i)
  have b : (A.submatrix f f)ᵀ= -(A.submatrix f f) := by
    exact congrArg (fun M : Matrix n n ℂ => M.submatrix f f) a
  rw [ordered_minor,← square_norm (A.submatrix f f) b,gaussian_coefficient (Equiv.refl _)]
  simp only [norm_mul,orientation_norm,f]

end
end Paper.Berezin
