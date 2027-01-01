import B7ActualOldAuthorSymmetricSquareColorExtended432

/-! Coefficient reconstruction in actual old i-Pauli basis. The exact real
adjoint definition is the real part of this complex trace coefficient. -/
noncomputable section
open Matrix Complex
open scoped Matrix
namespace B7ActualOldAuthorColor

def coord (X : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) : ℂ :=
  -(1/2:ℂ)*Matrix.trace (B a*X)

theorem coord_reconstruct (X : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : X.trace=0) :
    ∑ a : Fin 3, coord X a • B a = X := by
  simp [Matrix.trace,Fin.sum_univ_two] at htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coord,B,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> first | ring1 | linear_combination htr/2 | linear_combination -htr/2

theorem coord_basis (a b : Fin 3) :
    coord (B b) a = if a=b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [coord,B,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]
theorem basis_anti (a : Fin 3) : star (B a) = - B a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [B]
theorem coord_real (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : star X = -X) (a : Fin 3) :
    star (coord X a) = coord X a := by
  unfold coord
  rw [star_mul]
  have ht : star (Matrix.trace (B a*X)) = Matrix.trace (B a*X) := by
    rw [← Matrix.trace_conjTranspose, show (B a*X)ᴴ=star (B a*X) from rfl,
      star_mul,hX,basis_anti,neg_mul_neg,Matrix.trace_mul_comm]
  simp [ht,mul_comm]
theorem coord_smul (c:ℂ) (X:Matrix (Fin 2) (Fin 2) ℂ) (a:Fin 3) :
    coord (c • X) a=c*coord X a := by
  simp [coord,Matrix.mul_smul,Matrix.trace_smul]
  ring
theorem coord_sum {ι:Type*} (s:Finset ι)
    (X:ι→Matrix (Fin 2) (Fin 2) ℂ) (a:Fin 3) :
    coord (∑ i ∈ s, X i) a=∑ i ∈ s,coord (X i) a := by
  unfold coord
  rw [Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
end B7ActualOldAuthorColor
