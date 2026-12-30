import XuGap.AxialKernel

/-!
# Whole singular spaces without a choice of individual modes

The transfer lemma is rectangular. It propagates an intertwining
identity to the full kernel projector at each level, including zero.
-/

noncomputable section
open scoped Matrix
open XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A P : Matrix I I ℂ} {D Q : Matrix J J ℂ}

theorem transfer (p : ZeroProjection A P) (q : ZeroProjection D Q) (B : Matrix I J ℂ)
    (h : A * B = B * D) : P * B = B * Q := by
  obtain ⟨G,g,w⟩ := p.witness
  obtain ⟨L,l,_⟩ := q.witness
  have left : (1-P) * (B*Q) = 0 := by
    rw [g,w,Matrix.mul_assoc,← Matrix.mul_assoc A,h,Matrix.mul_assoc B,q.right,
      Matrix.mul_zero,Matrix.mul_zero]
  have right : P * B * (1-Q) = 0 := by
    rw [l,← Matrix.mul_assoc,Matrix.mul_assoc P,← h,← Matrix.mul_assoc,
      p.left,Matrix.zero_mul,Matrix.zero_mul]
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at left
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at right
  exact right.trans ((Matrix.mul_assoc _ _ _).trans left.symm)

theorem transfer_transpose (p : ZeroProjection A P) : ZeroProjection Aᵀ Pᵀ := by
  obtain ⟨G,g,w⟩ := p.witness
  refine ⟨?_,?_,?_,Gᵀ,?_,?_⟩
  · rw [← Matrix.transpose_mul,p.idempotent]
  · rw [← Matrix.transpose_mul,p.right,Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul,p.left,Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul,← w,← g,Matrix.transpose_sub,Matrix.transpose_one]
  · rw [← Matrix.transpose_mul,← Matrix.transpose_mul,w]

theorem transfer_star (p : ZeroProjection A P) : ZeroProjection (star A) (star P) := by
  obtain ⟨G,g,w⟩ := p.witness
  refine ⟨?_,?_,?_,star G,?_,?_⟩
  · rw [← star_mul,p.idempotent]
  · rw [← star_mul,p.right,star_zero]
  · rw [← star_mul,p.left,star_zero]
  · rw [← star_mul,← w,← g,star_sub,star_one]
  · rw [← star_mul,← star_mul,w]

def level (A : Matrix I I ℂ) (x : ℝ) := A - (x:ℂ) • (1 : Matrix I I ℂ)

variable {x : ℝ}

theorem level_move (B : Matrix I J ℂ) (h : A * B = B * D) :
    level A x * B = B * level D x := by
  rw [level,level,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,h]

theorem level_left (p : ZeroProjection (level A x) P) : P * A = (x:ℂ) • P := by
  have h := p.left
  rwa [level,mul_sub,Algebra.mul_smul_comm,mul_one,sub_eq_zero] at h

theorem level_right (p : ZeroProjection (level A x) P) : A * P = (x:ℂ) • P := by
  have h := p.right
  rwa [level,sub_mul,Algebra.smul_mul_assoc,one_mul,sub_eq_zero] at h

theorem level_hermitian (h : star A = A) : star (level A x) = level A x := by
  rw [level,star_sub,star_smul,h,star_one]
  simp

theorem projection_hermitian (p : ZeroProjection (level A x) P) (h : star A = A) :
    star P = P := by
  have h' := transfer (transfer_star p) p 1 (by rw [level_hermitian h,mul_one,one_mul])
  rwa [mul_one,one_mul] at h'

theorem level_transpose (p : ZeroProjection (level A x) P) (B : Matrix I I ℂ)
    (h : Aᵀ * B = B * A) : Pᵀ * B = B * P := by
  have ht : (level A x)ᵀ = level Aᵀ x := by
    rw [level,level,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one]
  exact transfer (transfer_transpose p) p B (ht.symm ▸ level_move B h)

#print axioms XuGap.Measured.Sea.transfer
#print axioms XuGap.Measured.Sea.transfer_transpose
#print axioms XuGap.Measured.Sea.transfer_star
#print axioms XuGap.Measured.Sea.level
#print axioms XuGap.Measured.Sea.level_move
#print axioms XuGap.Measured.Sea.level_left
#print axioms XuGap.Measured.Sea.level_right
#print axioms XuGap.Measured.Sea.level_hermitian
#print axioms XuGap.Measured.Sea.projection_hermitian
#print axioms XuGap.Measured.Sea.level_transpose

end XuGap.Measured.Sea
